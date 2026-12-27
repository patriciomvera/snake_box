import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2712254 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126456722931776) (lf 57349) (lf 57349)) (lf 12550824083) (lf 1153045214564843680) (lf 3293443)) (node (node (lf 82814444134824463330082835) (lf 16643981419) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 139100905971885) (lf 1925347) (lf 3277139)) (node (lf 8191075032088930599054) (lf 127008023109831) (lf 1007667) (lf 86871082516496)) (node (lf 10994736881380318609442) (lf 16376168596) (lf 16980599003) (lf 15301640227))) (node (node (node (lf 2483134469) (lf 15436636262) (lf 2483134469) (lf 2483134469)) (lf 11437512784544503578646) (lf 9003056068993060733092) (lf 3293467)) (node (lf 12147990677) (lf 69823350956063) (lf 139104396091565) (lf 3457381)) (node (lf 6510092321) (lf 1794255) (lf 8389566565) (lf 10940022812)) (node (lf 7315234829) (lf 6376087635) (lf 1153060609606975676) (lf 1376323))) (node (node (node (lf 13355786375) (lf 16107044936) (lf 13355786375) (lf 13355786375)) (lf 16711590057) (lf 9076843046387410583718) (lf 3178801)) (node (lf 819742003734659206) (lf 7084410014100092207262) (lf 140203907735783) (lf 3375473)) (node (lf 1859747) (lf 5436465223) (lf 8121147447) (lf 10940039198)) (node (lf 7449468967) (lf 69825498701855) (lf 140204578824383) (lf 13087703092))) (node (node (node (lf 112710479126669) (lf 15772418144) (lf 112710479126669) (lf 112710479126669)) (lf 33539064504349) (lf 136904835916005) (lf 3408193)) (node (lf 85837127663781805736280084) (lf 811075) (lf 13577312604388730732592) (lf 3539321)) (node (lf 10847144907794593103878) (lf 53331750363153) (lf 16577650871) (lf 1376419)) (node (lf 132503030849705) (lf 140202699612375) (lf 141304224751857) (lf 117659958689846)))) (node (node (node (node (lf 1106053) (lf 136352327729216) (lf 1106053) (lf 1106053)) (lf 11363716799950764785700) (lf 15504023779) (lf 3416479)) (node (node (lf 10403111059) (lf 17047576702) (lf 10403111059) (lf 10403111059)) (lf 9298023808194401697964) (lf 62129722662989) (lf 3277149)) (node (lf 1318945) (lf 1035945575395639430) (lf 2023669) (lf 9664225296)) (node (lf 1925293) (lf 122060220711062) (lf 16846119099) (lf 1925283))) (node (node (node (lf 10000343173) (lf 16643981379) (lf 10000343173) (lf 10000343173)) (lf 12282388631) (lf 108203214782563847118798918) (lf 3178789)) (node (lf 3691175955) (lf 69823216672799) (lf 139104127393965) (lf 3424615)) (node (lf 123708011454623) (lf 6241787981) (lf 16712114405) (lf 105563585773596)) (node (lf 11611185293) (lf 137453853434010) (lf 2089087) (lf 15033761888))) (node (node (node (lf 13356032135) (lf 123159664394326) (lf 13356032135) (lf 13356032135)) (lf 4228358203) (lf 62129454243941) (lf 3473717)) (node (lf 270357) (lf 35738356260913) (lf 132507191861423) (lf 3539313)) (node (lf 10773348923200854310916) (lf 7449862223) (lf 7986798679) (lf 105563719991326)) (node (lf 11879702695) (lf 69825364418591) (lf 9445881521099197104318) (lf 125356405981236))) (node (node (node (lf 96216999387271) (lf 139653010145376) (lf 96216999387271) (lf 96216999387271)) (lf 35738221977629) (lf 136904835915945) (lf 3547567)) (node (lf 88521223348365) (lf 1613893) (lf 9445818464106941382832) (lf 3391869)) (node (lf 127004935774343) (lf 123709085573265) (lf 16712130793) (lf 12215148598)) (node (lf 132504104607913) (lf 122609976598687) (lf 141304224686273) (lf 12214689846)))) (node (node (node (node (lf 1204359) (lf 1597512) (lf 1204359) (lf 1204359)) (lf 12148170901) (lf 107598678076773038304280644) (lf 3383707)) (node (node (lf 3556941843) (lf 139654620758136) (lf 3556941843) (lf 3556941843)) (lf 35738356244535) (lf 68726792429645) (lf 3244383)) (node (lf 2214846481) (lf 99135754491495030974873608) (lf 2056439) (lf 125353990062096)) (node (lf 1532067) (lf 794711) (lf 14020088513050675347516) (lf 16644333688))) (node (node (node (lf 13221798021) (lf 17046683715) (lf 13221798021) (lf 13221798021)) (lf 12953510069) (lf 131407277777095) (lf 3227943)) (node (lf 5838921751) (lf 140200686117051) (lf 69826572574823) (lf 3211625)) (node (lf 1335331) (lf 7315628109) (lf 2072821) (lf 123155772080156)) (node (lf 15906218125) (lf 68725718491165) (lf 14093884496544902398014) (lf 1925288))) (node (node (node (lf 1140924421) (lf 15772336214) (lf 1140924421) (lf 1140924421)) (lf 12685107355) (lf 62129454243913) (lf 3408183)) (node (lf 10404369013426501148690) (lf 1441187619047604256) (lf 8855513644349823500462) (lf 3506547)) (node (lf 125906229502117) (lf 14966972615) (lf 16712130791) (lf 123155906297886)) (node (lf 1450033) (lf 140202833862875) (lf 141304359002337) (lf 131953475846196))) (node (node (node (lf 1187857) (lf 138553766936676) (lf 1187857) (lf 1187857)) (lf 68723570810925) (lf 136905372803241) (lf 3293511)) (node (lf 846764701413228684) (lf 13758931077) (lf 958563) (lf 3506557)) (node (lf 11342766245) (lf 132505178579089) (lf 1153058410315284712) (lf 1335363)) (node (lf 3959857203) (lf 1843297) (lf 141303956119745) (lf 138550679928886)))) (node (node (node (node (lf 1597587) (lf 15033983072) (lf 1597587) (lf 1597587)) (lf 9002857884217955877012) (lf 130307497435301) (lf 3408153)) (node (lf 99516339626131) (lf 35738356211743) (lf 139104396091621) (lf 3195235)) (node (lf 4362346525) (lf 1695949) (lf 1126035163149254834) (lf 138548129792016)) (node (lf 4094042157) (lf 991329) (lf 141304224768237) (lf 17046986878))) (node (node (node (lf 4764917767) (lf 15301640264) (lf 4764917767) (lf 4764917767)) (lf 16711688375) (lf 131407143297191) (lf 3260715)) (node (lf 118209782145171) (lf 140200551866551) (lf 69826572574767) (lf 3342701)) (node (lf 811043) (lf 15906480325) (lf 2007221) (lf 136349911810076)) (node (lf 4228259887) (lf 1826911) (lf 141304358985951) (lf 17047027838))) (node (node (node (lf 92918464454789) (lf 139652339056726) (lf 92918464454789) (lf 92918464454789)) (lf 16845856923) (lf 66527500738633) (lf 3522871)) (node (lf 120407194820755) (lf 1597507) (lf 62129856946225) (lf 3408249)) (node (lf 1368103) (lf 1712209) (lf 17114783959) (lf 136350046027806)) (node (lf 62126769446929) (lf 123710025162911) (lf 141304358969537) (lf 105565330604086))) (node (node (node (lf 7674638256168252850316) (lf 136354877866086) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 139100906021045) (lf 876643) (lf 3244363)) (node (lf 34636696870935) (lf 1630279) (lf 974931) (lf 3408255)) (node (lf 11342749833) (lf 1999044) (lf 8389615675) (lf 14362001443)) (node (lf 12282405043) (lf 141302345375905) (lf 3162371) (lf 12885491776))))) (node (node (node (node (node (lf 155653) (lf 12885778496) (lf 155653) (lf 155653)) (lf 6863008549520194945170) (lf 140752589553824) (lf 3318163)) (node (node (lf 10134659219) (lf 16644923512) (lf 10134659219) (lf 10134659219)) (lf 139100905971869) (lf 2056427) (lf 3490135)) (node (lf 8191210140627843104918) (lf 127008023044231) (lf 811059) (lf 98965710602256)) (node (lf 1433773) (lf 1761367) (lf 16980598971) (lf 15302156388))) (node (node (node (lf 2483200005) (lf 1925187) (lf 2483200005) (lf 2483200005)) (lf 11437512780695877238806) (lf 9003074085041038983332) (lf 3490077)) (node (lf 12147925125) (lf 69823216705591) (lf 132507057627309) (lf 3539301)) (node (lf 106113677910173) (lf 1794243) (lf 8389566517) (lf 11275567132)) (node (lf 12685025453) (lf 8255135771) (lf 1153060609606910140) (lf 1597608))) (node (node (node (lf 13355835527) (lf 16643981384) (lf 13355835527) (lf 13355835527)) (lf 16711688361) (lf 9076870068535266164902) (lf 3375413)) (node (lf 2214780949) (lf 9371810785588751548590) (lf 132507192058063) (lf 3408241)) (node (lf 1351717) (lf 6376005711) (lf 8523800679) (lf 11275583518)) (node (lf 4228243471) (lf 69825364451415) (lf 9445881521099734106334) (lf 12080185396))) (node (node (node (lf 112711552868493) (lf 131956428636256) (lf 112711552868493) (lf 112711552868493)) (lf 68723570860085) (lf 128108608659625) (lf 3440961)) (node (lf 85837127663781805736230924) (lf 1614019) (lf 141303419363565) (lf 3187075)) (node (lf 96218610196615) (lf 62127843385361) (lf 2039929) (lf 12080021539)) (node (lf 132504104607919) (lf 122610245099679) (lf 141304224751841) (lf 123157516910646)))) (node (node (node (node (lf 1204357) (lf 138551351017536) (lf 1204357) (lf 1204357)) (lf 11363716799950764785684) (lf 1876069) (lf 3457285)) (node (node (lf 12013756563) (lf 136355548954736) (lf 12013756563) (lf 12013756563)) (lf 9298023808194401697948) (lf 62129722662957) (lf 3293533)) (node (lf 2214846493) (lf 44535120453701) (lf 2056437) (lf 9664266256)) (node (lf 1433763) (lf 135254830145686) (lf 9372081034554964132026) (lf 16107044899))) (node (node (node (lf 13221601413) (lf 16644595832) (lf 13221601413) (lf 13221601413)) (lf 12819292311) (lf 108203214782563847118798886) (lf 3227941)) (node (lf 3691241495) (lf 69823216607263) (lf 8855504637150434525356) (lf 3457383)) (node (lf 123705863938193) (lf 7315529805) (lf 2040053) (lf 13087506460)) (node (lf 15906218149) (lf 68725718605853) (lf 69826438225983) (lf 15302197348))) (node (node (node (lf 1122313) (lf 125358687682646) (lf 1122313) (lf 1122313)) (lf 4228341787) (lf 66527500755045) (lf 3506485)) (node (lf 1261025489326342152) (lf 35738356260897) (lf 140203773452495) (lf 3359091)) (node (lf 125905692598437) (lf 14027448519) (lf 7986798647) (lf 10603749406)) (node (lf 12819243183) (lf 69825364353055) (lf 9445881518900173848766) (lf 126455917625396))) (node (node (node (lf 113809185431687) (lf 126459138850916) (lf 113809185431687) (lf 113809185431687)) (lf 68723839311925) (lf 136905372803301) (lf 3293509)) (node (lf 103914654638229) (lf 55530505183301) (lf 9445818463007429755056) (lf 3416479)) (node (lf 127005875364007) (lf 132505178595473) (lf 17249018101) (lf 12885426211)) (node (lf 132503030800529) (lf 140202699579551) (lf 141304224555201) (lf 15772074038)))) (node (node (node (node (lf 1335431) (lf 14362001475) (lf 1335431) (lf 1335431)) (lf 12685058213) (lf 107598678076773038304280612) (lf 3293453)) (node (node (lf 29139004465171) (lf 139654889193596) (lf 29139004465171) (lf 29139004465171)) (lf 35738356244511) (lf 68726792429613) (lf 3318163)) (node (lf 4362346527) (lf 745549) (lf 2023651) (lf 126453501706256)) (node (lf 1925307) (lf 712777) (lf 14020088513050675216444) (lf 16912449571))) (node (node (node (lf 1105927) (lf 17047249022) (lf 1105927) (lf 1105927)) (lf 12282405033) (lf 128108608413863) (lf 3162411)) (node (lf 47832447049751) (lf 140200686117047) (lf 62129856897103) (lf 3260777)) (node (lf 303139) (lf 7315496973) (lf 16980549813) (lf 125354795368476)) (node (lf 8707709976289488437388) (lf 12839366271999406604316) (lf 14093884496544365527102) (lf 16107503728))) (node (node (node (lf 4899020805) (lf 131955757547606) (lf 4899020805) (lf 4899020805)) (lf 12819325083) (lf 66527500755017) (lf 3424567)) (node (lf 87421711769747) (lf 1441187618913386528) (lf 9372026984762365821102) (lf 3539315)) (node (lf 125906229436549) (lf 16040714439) (lf 16712130775) (lf 125354929586206)) (node (lf 35737416622097) (lf 123710025195679) (lf 141304359002305) (lf 136351522422836))) (node (node (node (lf 6493974569610265067656) (lf 139653278580836) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 68723570810909) (lf 1080992019110461608) (lf 3375433)) (node (lf 846764701413179532) (lf 125907840311429) (lf 958515) (lf 3539325)) (node (lf 11879653543) (lf 132506252353681) (lf 2056315) (lf 1597603)) (node (lf 3557187603) (lf 53332690051153) (lf 141303419248833) (lf 139650191573046)))) (node (node (node (node (lf 873787397950718084) (lf 15301640259) (lf 873787397950718084) (lf 873787397950718084)) (lf 1499191) (lf 9003074085041039229124) (lf 3424537)) (node (lf 10537312403) (lf 69823350956087) (lf 132507057823949) (lf 3342691)) (node (lf 35736342732817) (lf 1679555) (lf 8389599349) (lf 139647641436176)) (node (lf 4094009381) (lf 991305) (lf 141304224768189) (lf 12080971828))) (node (node (node (lf 4765048839) (lf 15435874376) (lf 4765048839) (lf 4765048839)) (lf 16711606441) (lf 9076870068535266394310) (lf 3309867)) (node (lf 118208171532423) (lf 140200551866527) (lf 69826438291535) (lf 3211631)) (node (lf 1351843) (lf 13758931085) (lf 8523817079) (lf 138548935098396)) (node (lf 7449485359) (lf 69825498701915) (lf 141304358953199) (lf 100067638165556))) (node (node (node (lf 92368171745412) (lf 125359358771296) (lf 92368171745412) (lf 92368171745412)) (lf 1548349) (lf 66528037642313) (lf 3211583)) (node (lf 837756402579759250) (lf 565315) (lf 13577312605488510992464) (lf 3424633)) (node (lf 56628540203047) (lf 62127843418185) (lf 17114783927) (lf 138549069316126)) (node (lf 11215908654132681342992) (lf 140202833862863) (lf 141304358904033) (lf 12214362166))) (node (node (node (lf 7674638256168252850312) (lf 138553901154406) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 139100906021021) (lf 1007723) (lf 3293515)) (node (lf 86441664369572614550798358) (lf 56630151028807) (lf 974899) (lf 3441023)) (node (lf 15637749925) (lf 1605780) (lf 8523833435) (lf 14362632278)) (node (lf 12550840499) (lf 140752589668560) (lf 3187075) (lf 117660629778496))))) (node (node (node (node (node (lf 155655) (lf 15772155968) (lf 155655) (lf 155655)) (lf 1482805) (lf 6913040483) (lf 3326211)) (node (node (lf 10403094675) (lf 16913358972) (lf 10403094675) (lf 10403094675)) (lf 139100905906333) (lf 1941613) (lf 3539287)) (node (lf 8191210140627843104910) (lf 963883583311200390) (lf 679987) (lf 100065222246416)) (node (lf 1417379) (lf 103367511432038389123694614) (lf 17114816731) (lf 15435874339))) (node (node (node (lf 4630814725) (lf 16107044931) (lf 4630814725) (lf 4630814725)) (lf 11437512784544503480342) (lf 1892455) (lf 3490079)) (node (lf 810733704834072708) (lf 69823216705567) (lf 139104127590605) (lf 3359079)) (node (lf 123705863954589) (lf 1053962173398220994) (lf 7852564533) (lf 98966515908636)) (node (lf 15906250925) (lf 16846151899) (lf 1139548161054703804) (lf 1376328))) (node (node (node (lf 11208417415) (lf 16912449608) (lf 11208417415) (lf 11208417415)) (lf 105565331554472) (lf 9076870067985174806694) (lf 3391797)) (node (lf 188437) (lf 9371810785588751483038) (lf 132507192058031) (lf 3457393)) (node (lf 55528894341157) (lf 6375989319) (lf 8523800663) (lf 98966650126366)) (node (lf 7449600047) (lf 69825364451359) (lf 9445881521099734106302) (lf 117659824472116))) (node (node (node (lf 1171471) (lf 136354475212896) (lf 1171471) (lf 1171471)) (lf 68723570860061) (lf 136905372803303) (lf 3473729)) (node (lf 88521223397525) (lf 1630403) (lf 9445818464107210014896) (lf 3219847)) (node (lf 127005338443943) (lf 62128917192721) (lf 1693419988264583272) (lf 12080930868)) (node (lf 97318390276241) (lf 140202699612319) (lf 141304224751809) (lf 125356540198966)))) (node (node (node (node (lf 1335429) (lf 139650862661696) (lf 1335429) (lf 1335429)) (lf 11363716796102272647188) (lf 59930430972003) (lf 3514795)) (node (node (lf 801725406134829203) (lf 139654083887216) (lf 801725406134829203) (lf 801725406134829203)) (lf 9298023808193998979228) (lf 68727060930637) (lf 3342685)) (node (lf 35736342749213) (lf 4899528713) (lf 2007267) (lf 117657408552976)) (node (lf 1532079) (lf 135254360244374) (lf 2072701) (lf 16107462768))) (node (node (node (lf 11074183301) (lf 16912449603) (lf 11074183301) (lf 11074183301)) (lf 12282290327) (lf 108203214755541699262988326) (lf 3162407)) (node (lf 5838725143) (lf 96111964126363120197550110) (lf 9298240007368015970476) (lf 3539303)) (node (lf 123708011454621) (lf 6241755205) (lf 16712114357) (lf 10469572636)) (node (lf 12684992653) (lf 68725987057741) (lf 14093884496544902529118) (lf 15436415078))) (node (node (node (lf 1140924423) (lf 126458199326806) (lf 1140924423) (lf 1140924423)) (lf 8254873627) (lf 57731273498697) (lf 3522869)) (node (lf 1269787) (lf 1441187619047702576) (lf 140203773452463) (lf 3391859)) (node (lf 125906229469349) (lf 14966989007) (lf 7986667575) (lf 10603790366)) (node (lf 16040452263) (lf 105784551419033653416149022) (lf 9408965512754617893054) (lf 12080472116))) (node (node (node (lf 113810124972175) (lf 131956697071716) (lf 113810124972175) (lf 113810124972175)) (lf 68723839311917) (lf 132506789388457) (lf 3211591)) (node (lf 720662262378037388) (lf 11953832472922519257092) (lf 974965) (lf 3441021)) (node (lf 127005875298439) (lf 132506252353741) (lf 16712114409) (lf 12886237248)) (node (lf 1466419) (lf 140202699514015) (lf 141303956250849) (lf 131953610063926)))) (node (node (node (node (lf 1597575) (lf 14362894422) (lf 1597575) (lf 1597575)) (lf 12685058197) (lf 107598678058756990325784612) (lf 3358995)) (node (lf 3557007381) (lf 69823350956091) (lf 110016382146554406048989228) (lf 3342687)) (node (lf 35736342749201) (lf 745551) (lf 2056419) (lf 131951059927056)) (node (lf 1053944579064430754) (lf 991319) (lf 14020088513050138345532) (lf 16912769148))) (node (node (node (lf 2617319431) (lf 14362001480) (lf 2617319431) (lf 2617319431)) (lf 16711606453) (lf 131407143526599) (lf 3195179)) (node (lf 84023517546408279781031942) (lf 140200686117039) (lf 62129856897071) (lf 3178861)) (node (lf 319523) (lf 14027432133) (lf 2007269) (lf 126454307012636)) (node (lf 1433647) (lf 12839492374438441861148) (lf 14093884494345342271550) (lf 16644374648))) (node (node (node (lf 4899086345) (lf 136353804124246) (lf 4899086345) (lf 4899086345)) (lf 16845889723) (lf 66528037642341) (lf 3473719)) (node (lf 120407194837147) (lf 12953575585) (lf 1974385) (lf 3252619)) (node (lf 6641602578041397330052) (lf 13893165199) (lf 16712130743) (lf 126454441230366)) (node (lf 62126769446959) (lf 123710025162959) (lf 141304358969585) (lf 138550545711156))) (node (node (node (lf 7674566190327676371080) (lf 15772467302) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 68723570745373) (lf 893035) (lf 3162443)) (node (lf 1302559) (lf 15369543813) (lf 1007735) (lf 3359103)) (node (lf 11342766217) (lf 1080978823360118928) (lf 8523849851) (lf 589859)) (node (lf 3959873587) (lf 141302345490641) (lf 9482770506747171700928) (lf 12885450816)))) (node (node (node (node (lf 1089541) (lf 15302418532) (lf 1089541) (lf 1089541)) (lf 11437260579116744491030) (lf 9003074085041039229092) (lf 3490073)) (node (lf 12147925139) (lf 35738356146207) (lf 132507057823917) (lf 3391845)) (node (lf 53330676293661) (lf 1794253) (lf 8121131109) (lf 86871887822876)) (node (lf 7315234853) (lf 1794139) (lf 1153060609606975724) (lf 12215189558))) (node (node (node (lf 9597689991) (lf 876616) (lf 9597689991) (lf 9597689991)) (lf 12953493673) (lf 9076870068535266394278) (lf 3326251)) (node (lf 118209782210711) (lf 140200551833775) (lf 69826438291503) (lf 3285391)) (node (lf 1368227) (lf 15906480269) (lf 8121147495) (lf 139648446742556)) (node (lf 4228243495) (lf 69825498701911) (lf 141304358887647) (lf 105565196386356))) (node (node (node (lf 9887797121270329483268) (lf 126458870415456) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 35738222026805) (lf 13282160193960349040712) (lf 3277119)) (node (lf 1286173) (lf 581699) (lf 13577312605488510992432) (lf 3449251)) (node (lf 56628540137479) (lf 62128917192781) (lf 16577781975) (lf 139648580960286)) (node (lf 11216124826914795126800) (lf 123710025097375) (lf 141304358904001) (lf 13087719478))) (node (node (node (lf 7674638256168252833928) (lf 139653412798566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 139101174472877) (lf 1941739) (lf 3342667)) (node (lf 86441664369572614550765582) (lf 56630687899719) (lf 1007715) (lf 3473791)) (node (lf 15637815465) (lf 1998996) (lf 8523833403) (lf 15033172003)) (node (lf 12148170899) (lf 123709957996704) (lf 3227907) (lf 123158187999296))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 131954281152576) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11363464594523139899412) (lf 106993846205060452603936802) (lf 3350935)) (node (node (lf 12013707411) (lf 17046683755) (lf 12013707411) (lf 12013707411)) (lf 7084401006900703232156) (lf 68727060930661) (lf 3178845)) (node (lf 8191210140627843072142) (lf 1035941177349128326) (lf 111830139851395718072385586) (lf 105562780467216)) (node (lf 1532077) (lf 135254830145734) (lf 17114816699) (lf 15436374118))) (node (node (node (lf 78582687194285503361908741) (lf 16107724912) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 12282388647) (lf 61029942616103) (lf 3522847)) (node (lf 1237015) (lf 69823216672815) (lf 139104127590573) (lf 3408231)) (node (lf 123705863954577) (lf 1679437) (lf 16980582645) (lf 100066027552796)) (node (lf 12684992677) (lf 16846119067) (lf 1153060609204256956) (lf 14362673238))) (node (node (node (lf 13355901063) (lf 17046683720) (lf 13355901063) (lf 13355901063)) (lf 136352328237236) (lf 1908841) (lf 3424565)) (node (lf 270359) (lf 1581121) (lf 140203907735759) (lf 3482023)) (node (lf 55528894275589) (lf 7449731143) (lf 8523800631) (lf 100066161770526)) (node (lf 91277957943850287122137102) (lf 69825364418639) (lf 9445881521099733975230) (lf 123157382692916))) (node (node (node (lf 87420906365063) (lf 138553498501216) (lf 87420906365063) (lf 87420906365063)) (lf 35738221977645) (lf 132506789404841) (lf 3522881)) (node (lf 103914386186381) (lf 1859779) (lf 9445818464107209818288) (lf 3375485)) (node (lf 127005875314855) (lf 132506252353743) (lf 17249018103) (lf 12214255651)) (node (lf 132503030833321) (lf 140202699579599) (lf 141304224686305) (lf 126456051843126)))) (node (node (node (node (lf 1597573) (lf 589891) (lf 1597573) (lf 1597573)) (lf 11363716799950764670996) (lf 59930430971941) (lf 3547567)) (node (node (lf 1220629) (lf 138555109113976) (lf 1220629) (lf 1220629)) (lf 1564735) (lf 68727060930605) (lf 3211615)) (node (lf 53328528793629) (lf 4899512329) (lf 2007219) (lf 123154966773776)) (node (lf 1925295) (lf 1108007568553853078) (lf 14020088513050675347548) (lf 16643981347))) (node (node (node (lf 13221666949) (lf 16913031292) (lf 13221666949) (lf 13221666949)) (lf 9076653868811560468630) (lf 108203214782563847118569510) (lf 3211559)) (node (lf 3691175943) (lf 96114251522628260181950494) (lf 1957999) (lf 3178857)) (node (lf 864779649745649808) (lf 7315497029) (lf 16980549861) (lf 117658213859356)) (node (lf 15906349229) (lf 68725987057693) (lf 14093884496544902529086) (lf 1376363))) (node (node (node (lf 4899020807) (lf 14362173526) (lf 4899020807) (lf 4899020807)) (lf 12819341499) (lf 66528037642343) (lf 3359031)) (node (lf 17044376608787) (lf 1441187619047702560) (lf 131407143362735) (lf 3473779)) (node (lf 125905424130181) (lf 14027448463) (lf 17114800375) (lf 117658348077086)) (node (lf 16040583343) (lf 123710025195735) (lf 141304359002361) (lf 15772057652))) (node (node (node (lf 927837191354310790) (lf 136354743648356) (lf 927837191354310790) (lf 927837191354310790)) (lf 68723839311901) (lf 136904835899561) (lf 3227975)) (node (lf 846764701413228692) (lf 15369609413) (lf 1007733) (lf 3473789)) (node (lf 6715398561535624495238) (lf 123709085556881) (lf 17249018089) (lf 1597475)) (node (lf 3691421747) (lf 9371954918371161129118) (lf 141303956250817) (lf 136351656640566)))) (node (node (node (node (lf 1335443) (lf 15033172035) (lf 1335443) (lf 1335443)) (lf 12148056213) (lf 130307766132933) (lf 3293463)) (node (lf 3556941829) (lf 35738356211759) (lf 110016824881924623630434348) (lf 3514795)) (node (lf 53330676293663) (lf 12175328519692063703106) (lf 2056371) (lf 136349106503696)) (node (lf 3288703013) (lf 794697) (lf 14020088509751603462204) (lf 17046683683))) (node (node (node (lf 2617434119) (lf 15033172040) (lf 2617434119) (lf 2617434119)) (lf 12953510057) (lf 127008828350631) (lf 3244331)) (node (lf 118208171532435) (lf 140200686117023) (lf 69826572574799) (lf 3309933)) (node (lf 417827) (lf 15906513101) (lf 16443547829) (lf 131951865233436)) (node (lf 3288719399) (lf 12839492374438441746460) (lf 141304358985967) (lf 16912810108))) (node (node (node (lf 92918464454791) (lf 138552827412566) (lf 92918464454791) (lf 92918464454791)) (lf 12550824091) (lf 62129454227529) (lf 3506487)) (node (lf 120407060603027) (lf 12953559201) (lf 62129856946281) (lf 3375481)) (node (lf 8412526040113556504708) (lf 16040845519) (lf 17114783975) (lf 131951999451166)) (node (lf 62126769446957) (lf 140202833862871) (lf 141304358969569) (lf 139650057355316))) (node (node (node (lf 7674638247921714299016) (lf 131956831289446) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 139101174472891) (lf 909419) (lf 3195211)) (node (lf 52229017165847) (lf 1026932878448541828) (lf 974947) (lf 3383707)) (node (lf 11879653541) (lf 12470404365078690807826) (lf 8389615707) (lf 1335368)) (node (lf 3691405331) (lf 141302345490593) (lf 9482770506746634698944) (lf 13087801408)))) (node (node (node (node (lf 2483101701) (lf 15435874371) (lf 2483101701) (lf 2483101701)) (lf 11437512784544503578662) (lf 8707908163813707907236) (lf 3522841)) (node (lf 10537312389) (lf 69823350956079) (lf 139104396091597) (lf 3424613)) (node (lf 4362346513) (lf 1695939) (lf 8121131061) (lf 10469269532)) (node (lf 7315365933) (lf 6376104027) (lf 9445872513900345131196) (lf 12886278208))) (node (node (node (lf 10134560903) (lf 1925192) (lf 10134560903) (lf 10134560903)) (lf 16711688373) (lf 8781695141208057757862) (lf 3457327)) (node (lf 118209782145159) (lf 140200551768223) (lf 110620845065368920025317422) (lf 3342703)) (node (lf 1466531) (lf 1695823) (lf 8121147479) (lf 10603487262)) (node (lf 3154436111) (lf 69825498701903) (lf 140204578824415) (lf 12080144436))) (node (node (node (lf 86321394720901) (lf 15033262176) (lf 86321394720901) (lf 86321394720901)) (lf 68723839311931) (lf 132506789404901) (lf 3375425)) (node (lf 51131384569883) (lf 680003) (lf 13577312605488242360368) (lf 3473785)) (node (lf 10846928735012479320070) (lf 62128917192777) (lf 16577781943) (lf 1376291)) (node (lf 97318524493969) (lf 140202833862815) (lf 141304358772929) (lf 12214403126))) (node (node (node (lf 1543675923) (lf 16108052592) (lf 1543675923) (lf 1543675923)) (lf 139101174472861) (lf 1958123) (lf 3227987)) (node (lf 105014166282391) (lf 98530627489893313900199942) (lf 1007699) (lf 3539327)) (node (lf 8560081976655523119240) (lf 16376168596) (lf 17114833147) (lf 15033720928)) (node (lf 12282388627) (lf 140752589668512) (lf 3252619) (lf 125357211287616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22560868299059d 0x16c244bc25b0b49 0x151c15488998aea 0xac415a81949137) (w 0x13e427f85b08563 0x1a76375869c856b 0x142c2d1489d8d86 0xf9c1c345a38b4e)) (q (w 0x140c11145a78ab2 0x1bdc327489f885a 0x228e37586e89143 0x107e20f850d0845) (w 0x17e42fd86290291 0x12c42d74423800e 0x126401782f68bf3 0x16042ce837906fa))) (q (q (w 0x21406d45fb8a62 0x140411040db81ca 0xc92452c5b101cb 0x6a453c3dd07a6) (w 0xde41be802f0136 0x22ae298837c9153 0x2cc456c1ef0441 0x22c62bf859c915f)) (q (w 0x15641c548b38a62 0xe2c2ae8306916b 0x1bdc37a48b78712 0x1b0a45dc6e71173) (w 0x136c2c788bd9146 0x230604a820a917f 0x22c629385cf1161 0x230e2968533111d)))) (q (q (q (w 0x23162f285e30ff9 0x231443385f11015 0x2326288859c918f 0x1b5a465c4050851) (w 0x2022466c6f50dee 0x233e43287590252 0x19da468c6eb0cc1 0x15fc2d048d38dca)) (q (w 0x1844365850691ab 0x235e29385708d97 0xffa46cc52b0ae1 0x236e09483df0bbe) (w 0x191a46ec5cf0ae1 0xfac45a48df8dba 0x23863e287450fae 0x1712471c8a10c85))) (q (q (w 0x184432148e58982 0x23a6468864491cf 0x3461d1824d01a1 0xe2a126c5750b59) (w 0xa6c2d843a387b2 0x23b637b865e91d7 0x197a477c5d111a9 0x6fc10f48f19142)) (q (w 0x7bc10641bf8386 0x83c27982068387 0x153c2a98858840f 0x23ce37b86c0841f) (w 0x149c3ea48f58d4a 0x12642d148f78a5a 0x180e301861691f3 0x1682306c60d0c45))))) (q (q (q (q (w 0x1a4c33d46178a62 0x188e0c083170c76 0x18f60c086070c79 0x23ee32286eb0db1) (w 0x6a47ec6eb0c89 0x652415c7911056 0x23b437a42b98572 0x23fe36e86da91db)) (q (w 0x240e2b289018cc6 0x1bdc352490585a2 0x241e2c083a88d4b 0x23ba31dc63b0301) (w 0x23cc37a48ef8a62 0x1672484c5af11e7 0x35c1d4450f8a1e 0x150c47685f881af))) (q (q (w 0x243618088349217 0xdf2487c8f1059d 0xbc1bc49118a56 0x22dc48880830036) (w 0x1bb2489c52b027a 0x164c10588df91be 0x148c04a83af04e6 0x1d3414c821e922b)) (q (w 0x17641f5864f0ff2 0x15d432188470c22 0x7bc48a820b09ea 0x1b74376461184e6) (w 0x245646f85928c9f 0x8ec3d24917840e 0x184448dc7df1233 0x652308c52102b2)))) (q (q (q (w 0x5940b981710366 0x21142c1859b0f4a 0xce419d88390c22 0x14641d2832505de) (w 0x6c04e80870f86 0xdf41bc808f005e 0x15c448988a90e5a 0xb9441f83050a56)) (q (w 0x10cc024813d0aa2 0xebc2c9459b886e 0x244e016837a8c23 0x166e1cb890d0b35) (w 0x6341d285b90b15 0xa6c10f45b9831e 0xa6c487821e923b 0x2344374491f8a8e))) (q (q (w 0x1a12490c2cf11a3 0x248e32c83850c1e 0x1bca492c5890a31 0xe442cd49278c1e) (w 0xc5c46986ba8b37 0x4f417288a88d77 0x249c2c848a98092 0x15fc2e149278cb2)) (q (w 0x1bec36e86529253 0x24ae2d8821f0ca7 0x1c31b86d50bf9 0x9e41408194925b) (w 0xa060f7820884f3 0xea2497c6e90b21 0x7bc10f493181aa 0x65249ac5471267)))))) (q (q (q (q (q (w 0xb0a142c27b050a 0x406083810104a6 0x232129c6070c09 0x1a5c34142c383fa) (w 0x181e2ba858e8c0b 0x1462341c29b1269 0x15d42c949358b02 0x24e62948570926f)) (q (w 0x1fb249dc2430f4d 0xb3a49ec7e5090e 0x2506105893f91d2 0x13941a584a30649) (w 0x22ba4a1c2e509d2 0x5cc0b748af8a9a 0x23442c841738392 0x9ac29182d30393))) (q (q (w 0x251e2478590928b 0x1642497c609125d 0x183c30f494989b2 0x17fc2fe80068c3f) (w 0x17fe294841a8bfb 0x252e41c84871081 0x19624a6c32f0b1d 0x5940ca46598c1e)) (q (w 0x183e307864c929f 0x1e6a496c92d0301 0x18dc0c049518486 0x254e281821e8c6f) (w 0x25563d281670fbd 0xc5a4abc4fd0821 0x23442cb46798cf2 0x1b1636386c491a3)))) (q (q (q (w 0x25662c283e51261 0x24724adc2410f6d 0x22c101491d8a8e 0xd7c1b2870a8117) (w 0x2576253841c86bf 0x257e2a380ab0449 0x257a4b0c5010b61 0x1b7430d495f8552)) (q (w 0x258e2bf85c48c37 0x8720b9c13d02e5 0x1d1a10ec22509f6 0x23c1be40ad815a) (w 0x259617a8420844b 0x22a24b3c0d301dd 0x14042c949698a56 0x1914374896b8416))) (q (q (w 0xa3c4a046098c12 0x161428c85cd03da 0x25b617a837a8dd3 0x17324b7c1ff0a31) (w 0x192c4b542bb8576 0x3ba325c5230de2 0xa6449940ef81aa 0x25ae49f82088de3)) (q (w 0x14624b8c4870b1d 0x164212cc25904ae 0x1a3a4b9c48f04e2 0xaea347c31711a6) (w 0x61c14642bb8b0e 0x238c105428b8516 0x154421988d8851b 0x25d62a888d891a7))))) (q (q (q (q (w 0x21ca4bbc3d907f9 0x25e62428487083a 0x1cf24bdc39310b1 0x148c105809512d2) (w 0x224c2f8880d04d6 0x234c2cd88690bc6 0x1ee40b387f303de 0x229c18088b692fb)) (q (w 0x29c058875d10b2 0x164427a82230de2 0x1bac36e86510dda 0x25e44be86450c8e) (w 0x124172815902e2 0x223444484370866 0x203413585230bda 0x21a42f188930be2))) (q (q (w 0x1fcc0f788d30b36 0x1d72453c7b902ce 0x88c37880a70746 0x1944376859109ea) (w 0xc144bc86eb0dba 0xc640b886450c8e 0x7bc29588a712fa 0x5643dc81670fe6)) (q (w 0x10cc02482e50aa2 0x148c2f6888d086e 0x224c2f8880d04d6 0x234c2cd88690bc6) (w 0x108419c841c8747 0x1bc6174837a8867 0x1ee2453c34b07f9 0xe8c3eb88b78482)))) (q (q (q (w 0x2544b487308747 0x46416949698b36 0xa34111497984de 0x148c13581ef12d2) (w 0x1ff42e7886702b2 0x1ea40b387e30bb2 0x234c1d185d70b36 0x25f412087c692fb)) (q (w 0x59c3f1854d0162 0xe8c2eb859b0f52 0xe4c41b497d91a6 0x175c4be884892ff) (w 0x25f62cd88d30746 0xe8c2eb82410f51 0x6ca4c0c59b11a6 0x15cc0318591090a))) (q (q (w 0xaec2e68325032a 0x7641f5870f0dd2 0xb3c1698751051e 0x1cc41458119112a) (w 0x1bb40b981711152 0x191c37586dd0cc2 0x7bc4b4820b0c8a 0x26043e3852304d6)) (q (w 0x1241728551027a 0x17544318439086e 0x1ff42e7886710c2 0x59c3f181650bb2) (w 0x175c4be83010f52 0x18e2cd88d30746 0xb3a0b9c4f70821 0x15ac03141b38212))))))) (q (q (q (q (q (q (w 0xa842d8406391a6 0x140c20942bb8792 0x1b74326869f041a 0xe8e37986ed0cd2) (w 0x16b21e4c90909b9 0x23cc26f44378962 0x191636e86fa89ef 0xb160c181870589)) (q (w 0x154423084090881 0x1936327869e8c8f 0xe32374c3d5070d 0x20aa454c5610172) (w 0xf5c2e348d38172 0x2242484c5610566 0xf7c2e349698aea 0x26061a984d292fb))) (q (q (w 0x260e25d84bd0c45 0x13724c2c4090879 0x13f42144987913a 0x1a7e36e869e9313) (w 0x1aa237ac8e70de9 0x1b1c35546458c8a 0x239e1ec84008d57 0x262e1b383d50801)) (q (w 0x16424c6c3cf07fd 0x12bc2e1498f890e 0x1a8636386a09323 0x164c327c64f0db5) (w 0x24262ef89088db7 0xe22129c253000d 0x151415d499387ae 0xae615e82b88577)))) (q (q (q (w 0x137215ec3d71169 0x19a433348b58962 0x26561b184e08ccf 0x152417e84050859) (w 0x265e1c9884285fb 0xffa354c6dd0d51 0x9dc0ca46dd8772 0x102421d427784fa)) (q (w 0x189e33486269333 0x1cd2334c4170b39 0x1cb243dc87b04de 0x171a4cdc84504de) (w 0x14042b98221051e 0x172428885ca933b 0x80e09f82028b93 0x13422c5c4830b15))) (q (q (w 0xb9418344d188fe 0xc161728304860f 0x5ba17bc2e305ed 0xb94184416f827a) (w 0x134e23f84d28613 0x12b2255c47d0955 0x4ec0aa44ad88fa 0x55e09d815682ab)) (q (w 0x22a2e5c55311b1 0x11fc4c0408b84ae 0x125e23a849684af 0x57a24ac4750929) (w 0x4d40b0415f826a 0xdde16f837682c3 0xbb217fc2dd05fd 0x11dc25f42ed85b6))))) (q (q (q (q (w 0x101e23c8406897f 0x70a0a4c1330291 0x14bc4ae41c38a3e 0x259629a896492bb) (w 0x17e217ec44d05f9 0x14ec2d849818a86 0x23ae2a388ea933f 0xe8a0c4c1891285)) (q (w 0xc8c2fd43a38a4a 0x225e29888968bf7 0x260a495c5471255 0x13d44ce494388ee) (w 0x108e09984229307 0x9a003c601000d 0x185404040278c16 0x180631981808103))) (q (q (w 0x602305c6350301 0x18fc0e341818c72 0x185633a8316838f 0xc5a319c677062d) (w 0x19f418b46358cf6 0x18e633f8376862f 0x101a1bbc68106ed 0x1a64203463f8d36)) (q (w 0x19d63668506880f 0x141a33bc6d30a0d 0x1b3c283467b8da2 0x20637b80808a0f) (w 0x9a33ac6eb0ce9 0x1b1c0e340278d8e 0x187634b861c838f 0x18b2312c6970c49)))) (q (q (q (w 0x1b8c300462d8dc6 0x185637186148c03 0x18ca305c6e50c15 0x1b9420346338dca) (w 0x18ae36a862a880f 0x19ba318c6d50c61 0x1b5431c466f8daa 0x19f635e86b28c73)) (q (w 0x184a0c0c6bd0301 0x1a4c31046138d26 0x19ae349866a8c43 0x1a2a338c6930ce1) (w 0x1a4c003467f8d26 0x18d63498634800f 0x6a18fc31f0035 0x1dbc00d42e385c6))) (q (q (w 0xb6616c801a8d03 0x6a172c2e50035 0xc6c00d42e785ce 0xc8e191801a8637) (w 0x6a345c7a30035 0x204400d4693903a 0x1a663fb801a8d2f 0x6a34dc82f0035)) (q (w 0x209c00d46b39066 0x1b1e40a801a8d7b 0x6a366c7dd0035 0x206400d46cf9042) (w 0x1b4e3e0801a8da3 0xc9200dc72b0035 0x1dcc19240198032 0x3e00783248dab)))))) (q (q (q (q (q (w 0x1b5200ac0150649 0x4fc04543258f12 0x4c609886808117 0xb9a16cc77105b1) (w 0x4e431f42e78282 0x101e09c84068c7f 0x1a4a340c7610d15 0x1ddc34b468b8f06)) (q (w 0x1a5e3b686988d27 0x1aca34cc7950d35 0x1e3435e469b8f32 0x1af63bd86c68d67) (w 0x1b3a363c7690d99 0x1dfc36846cd8f0e 0x1b463b286d28d9f 0x17ea00dc7210035))) (q (q (w 0x240c16945fb863a 0x1b5615089048da7 0x1b8e134826b0e75 0x1b960f981f11259) (w 0x3c00a80191055 0x14844c746eb9106 0x1c862af84408def 0x1964110472b82ce)) (q (w 0x12ac0d785a08edf 0x1dce15488ae8957 0x7bc2b288fb0415 0x1e8e48082ce8f13) (w 0x15923e0c2690da5 0x1f7615087a38f46 0x1fde0ec84871329 0x24a42e381cf0581)))) (q (q (q (w 0x12c43e548118afe 0xa643f948158fa2 0x76448248198542 0x115422d8838903b) (w 0x9ac13787249043 0x12ae255859c904f 0xf6c417c36707f5 0x1d3414c87de9067)) (q (w 0xde419c84aa91f7 0x14c4459857f1203 0x7cc06780809167 0x33e2bf85c68103) (w 0x2292481c0a90bf9 0x24c2452c2a90156 0x232482c58107c6 0x26406981fd016e))) (q (q (w 0x2a40fb8220811b 0x15641f580ce8133 0x24b603382e283ef 0x16d24c7c0bd0715) (w 0xdf21e0c2a90782 0x14ce29989958142 0x1baa4cec0a306f9 0x1a6a4d0c3e907c6)) (q (w 0x268e444800f002a 0x10a24d2c48509b5 0x26a620289a78962 0x4cc09c84130f01) (w 0x2be05789029357 0x1042481c0ab0441 0x206c41689ad890e 0x1bda4d7c2db05c2))))) (q (q (q (q (w 0xac17b49b18aea 0x15e42c9402b8676 0x2dc05d882a9367 0x234e05f88d2936b) (w 0x26de0dc81bb0b5d 0x10b223cc4790825 0x1a8436f40398072 0xe601b80389373)) (q (w 0x11e24ddc4050821 0xa54167447988ea 0x26fe29c8994937b 0xb8a4abc9570b21) (w 0xe224e0c13b0062 0x16ba4e1c2f90772 0x2ac111457d8afa 0x18d435b8494938b))) (q (q (w 0x271e35f84be8d6f 0x10f24dec25f1379 0x1af24e4c4c502d6 0x214400c800f002a) (w 0xabe32e82ae9397 0x19762b088d30715 0x16ca469c0bf0719 0x23b42d9c5b509ea)) (q (w 0x26841c445b585a2 0x22e42d849a1936a 0x19363268410939b 0x24da4e7c09d06f9) (w 0x274614d89219242 0xe2c1c380470181 0x275600782f693a7 0x275e10f86590d59)))) (q (q (q (w 0x19e24ecc1c9059d 0x268a1ddc3bf0776 0x16ba4d1c8890032 0xfac3a649db8a8e) (w 0x17542e549dd908e 0x278645c889893bf 0x22224f1c61b0195 0x279623f84830b86)) (q (w 0x6e05080a30035 0x21fc00c80150d65 0x197c450822093cf 0x27ae04e82e493d3) (w 0x9b424788d105a5 0x6e04e801a91a3 0x110421d81cd02dd 0x27b60e784d082df))) (q (q (w 0x242e2ba890b05a1 0x27be2a785d50ae1 0x10424f8c0ab0e9d 0xbae29082eb0922) (w 0x27ce1cc83971085 0x27d605582990441 0xbfa4fbc33905ed 0xa6407e49f98076)) (q (w 0x56c10f40fd8156 0x88a4fdc54b052e 0x18dc00380af02ba 0xf841c349fd8c76) (w 0x2ac14c821c93ff 0x27f62a589fc9403 0x16a421d80630879 0x9ac2c840638a9e)))))))) (q (q (q (q (q (q (q (w 0x28161a983069407 0x15d445f4a078862 0x19d437c4a098962 0x1be445186f69417) (w 0x283e295837e941b 0xf2624385750791 0x16724cfc3b9133d 0x12642ce4a118bce)) (q (w 0x121c32685969427 0xc1a326c52504d6 0x28561c6838b06a2 0xbec2144a178aa6) (w 0x12c42d942fb8966 0x12740a8841c8967 0x286e22d87b29433 0x166e21d859b0879))) (q (q (w 0x287623084090bfd 0x287e051809d0d01 0x166a510c16d0c8d 0x288e2a884610812) (w 0x26b221bc543086d 0x136a4d6c4050a42 0x12c421b88f391e6 0x289e2a780ce944b)) (q (w 0x1e92514c3970f49 0xe4c3d34a2b8726 0x10142248412945b 0x4d409b821e945f) (w 0x28c62048518843f 0xa6c4184a338a52 0x28de2f883fe946b 0xbe1bc802f06f9)))) (q (q (q (w 0x90c3d04a398a56 0x9043d04a3b8fea 0x11a41834a3d8f7e 0x175c51a87f4947f) (w 0xb4251ac3ff146e 0x25242d74a378532 0x198437c86e7059a 0x7bc13586750d96)) (q (w 0xa6c2ba82e105be 0x29061cd880e9293 0x26e62b289b90821 0x290e2ab84c10b85) (w 0x1722453c3d5114d 0x291e2638a4587b6 0xb6600c800f05b1 0xd3c0834a4986ce))) (q (q (w 0x292e2ae838c869f 0x168a526c6d90ac9 0x9fc2d04a4f84fe 0x29261b68a4894a3) (w 0xfb626383ed0b91 0x14bc2bf827d0b3d 0x1dbc34244c7894e 0x1a161b484008b3f)) (q (w 0xe323b7c60f0d45 0xe2a529c38b06a2 0x149c1be4a558aa6 0x29660f7890294af) (w 0x15c2513c5cf144d 0xe5c4074a5b8aa2 0x297e18085a694bb 0xb3a530c3e714a9))))) (q (q (q (q (w 0x12bc2144a6393d2 0x29264118a4894cb 0x248a533c57511d5 0xa6405988af0a9a) (w 0xf7c1eb874b1026 0x22be1dc82df05ba 0x151c2ba8a0b14cd 0xb7c1dc88af1062)) (q (w 0x282e29181ef05c2 0x12c44c086450851 0x15c2534c2e105ba 0x296a535c55108ca) (w 0xd641fe4a6d88c2 0x1b0c16884e10212 0x26bc351869d0cce 0x20b440d8521090e))) (q (q (w 0xb74058838494df 0xaa452c438585be 0x204c1ec874b14e3 0x19dc3028659070a) (w 0xb7c0f785230cf6 0xee42ba854705c2 0x175c2a788d88c0b 0x10a42b989908cf7)) (q (w 0xb7c16e86a50d96 0x23c48846cb85c2 0x29ce09384009323 0x29d61c380470715) (w 0x29d253bc5530ae1 0x1b2c4184a798aa6 0x29ee31286568d97 0x29a253ec2410f7d)))) (q (q (q (w 0x2ec1c74a698536 0x154c2f6857094ff 0x2a0e022838c9503 0xffa542c4990839) (w 0x227426d4a87824a 0x148c4a4489d8822 0x26be35089ae9513 0x1fd42ba845114d1)) (q (w 0x17c4418882d104a 0x29a62eb85e30bda 0xbda109c2130839 0x204a545c499093e) (w 0x27b42e34a8d8726 0x2a3e2a789ed8b86 0x82a548ca8d101d 0x82a549c1ef0a46))) (q (q (w 0x14bc5094a9584d2 0x2a5e2888a749427 0x29ee07d8a7b0441 0xa6c4c084ef0ac9) (w 0x4641674a998a82 0x2a760f7820a9537 0xa6454fc113059d 0x292600a8a489543)) (q (w 0x292216cc01505b1 0xb62524c3671046 0x6c425642d99046 0x241e1e789068363) (w 0x2a8e1e783d505b1 0xea2552c29b0599 0xb92553c3d10b0a 0x248c3b94aa994ea)))))) (q (q (q (q (q (w 0xcd41bc47738166 0xbbc1bc49238a62 0x2a262a38a889557 0x20c441688250fea) (w 0x175c2f185ed0be2 0x195435589a8955b 0x296440f881b104a 0x111c234846f08e2)) (q (w 0x154c1ec85710e96 0xa6c2a38aad05ba 0x167a557c8af1062 0xe160f783850162) (w 0xe144098aaf0489 0x22bc41885470536 0x29044148205058e 0x28ec1c2c3b90fb6))) (q (q (w 0x20a4556852707f6 0x2a422cfc7db1482 0x1f6c302883107ae 0x2ab42cf83fb105a) (w 0x167e3ed8a411052 0x28f2302c26d128d 0x167e52088290b3e 0x882365c9a90d95)) (q (w 0x29ca457c1ef0536 0x1dcc3a5494787be 0xb741e883d31062 0x9043df83b905be) (w 0x1d2e55188130a9a 0x20a42f6847111b1 0x12ac41647739482 0xc8454788311292)))) (q (q (q (w 0x149440f854b104a 0x26bc28344ab9036 0x149425585730b02 0x11bc40f881b0a96) (w 0x14ac2b8844708d2 0x90c3df87f503de 0x209417082df0482 0x2904414874b0ee6)) (q (w 0x29f216fc7a10fb6 0x1f6c16f84ab955a 0xb7e3d08a411052 0xc4433986a50d95) (w 0x1efc0f7852500aa 0x111c16d82dd0482 0x207c2a5846f1036 0x12ac16dc8d908d2))) (q (q (w 0xda4412880f0e12 0xb7c16c8a49069a 0xd6452088290fb6 0x2a3216cc7a10b3e) (w 0xb6440782df8aa6 0x20b216cca411052 0x1fd450583850a4e 0x1f6c12082430f7e)) (q (w 0xc463d08a411052 0x1e8441282df05b5 0x290441487db0622 0x1c241b6880f06b2) (w 0xb6e2cf82d906de 0x287440d845714dd 0x151c0ec8a69103e 0xfd441887f5146a))))) (q (q (q (q (w 0x175c2f185f107f2 0x203c412870905b6 0xcd41b6833706de 0x20a43ed859f05b2) (w 0x9ac10442d99482 0xb7e47e820885b7 0xb6616c8a5d102d 0xb3a188c4c909c9)) (q (w 0xc1c1c34337823a 0xfe62b0822e870b 0xfba255c53106f1 0xb744d343ef863a) (w 0x9ac16742dd85c2 0x13962ae838a8993 0xc12283c5570875 0x167e21e843f0aba))) (q (q (w 0x19ce198839f062d 0x69c365c03102a9 0x167428a841d0bfe 0x69e2f0849911f2) (w 0x10a421681c102bd 0x17fe204872a885b 0x88217dc45105f5 0xb0a384c4f309da)) (q (w 0x116c43b474b813a 0x93c0ca477388a6 0x1e862d0859d035e 0x1f6e43f800f13cd) (w 0x1fd604382110405 0x27fa372c6e50415 0x9cc30848178ab2 0x118c2ff46118aea)))) (q (q (q (w 0x60c0c682888bff 0x207e120875e9037 0xb6e099813705b5 0x1d8c291826b127e) (w 0xb6e29182da905b 0x13bc32f88b90575 0x21de1c8877c8577 0x3a603d80e900ed)) (q (w 0x1e3a49fc39b0ee9 0x4341674949872a 0x26160b58984934f 0x207e49f881f0f1d) (w 0x1df24d7c0b10445 0xa3c0fb49e7872e 0x4d44e2821f0e7e 0x1e5c0588779026e))) (q (q (w 0x4dc09a891d0446 0x146421a838e83ef 0x10d632985ae843f 0xef62ba83bd0b59) (w 0xc1239fc93f0f1d 0x1e2a49fc43d06a6 0x11c43c089ab090e 0x1d8c291844708de)) (q (w 0xb6c3b149ab903e 0x90c4a442db903e 0x23f416d876b0ebe 0x27fe47e82da938b) (w 0x1e3e3c7823b0ebd 0x26bc3b34a0b872a 0x194409b81351416 0x4d44d749c5938a))))))) (q (q (q (q (q (q (w 0x130403149af826e 0x190c45089ae9417 0x1d9c12d808f040e 0x14442aa85a106fa) (w 0x1d8c09985e311b2 0x27143c98531103e 0x28d612d85a0935f 0x21da51dc08f0de1)) (q (w 0x13bc1064877935e 0xa6c328892b11fa 0x4cc09b8135123a 0xe0248ec81f0ec6) (w 0x83420a808f05d2 0x1ab4353860f0d3a 0x1e043c2852505fa 0x4d423784690eea))) (q (q (w 0x1d8c09c8133026e 0x27143c98531103e 0xbf63af8877088e 0x100a43bc5311469) (w 0x157c4c2434d869a 0xbf617e89489257 0x153429f878f0ecd 0x119450542fd85fa)) (q (w 0x48440f882c8a7f 0x1df43cb829b0f26 0x2a044f787670bc2 0x1d7c238823b0b96) (w 0x1e3e17e87790a56 0x1e3e3c782430ed5 0x20b6174808f141d 0x279a3c7c78f0ebd)))) (q (q (q (w 0x111c3ba85cb0bae 0x279a4a4c2fd0ef2 0x19444ff87930bc6 0x1dd44a487970d06) (w 0x8ec12187670ed6 0x1d8c09a84470b96 0x1d7c17e8779103e 0x4c41dc8a789293)) (q (w 0xbc047809b123a 0x247c134871f06fa 0x1e4c2f1877d0242 0x4d4341865113fe) (w 0x172c40f8763026e 0x1dac295823b0ece 0x1d7c17e87790486 0x1df41cb87748263))) (q (q (w 0x172c09887970bae 0x26aa098c2fd0ef2 0x1dac16dc2db0ede 0xbf62e785d90f26) (w 0x15fc328887705bd 0x152c16d879303ee 0x90c11d876b0ece 0x1e14099813705fa)) (q (w 0x11bc3c0852508d2 0x207c3b1875f0262 0x1e4c17484aa826f 0x1a9c34e89ab082a) (w 0x1e5c25885430856 0x1e043c28525026e 0x2524098846f08d2 0x4e409981350ebe))))) (q (q (q (q (w 0x1e3c3c5881f0ec6 0x127c1b684ea8263 0x4d604788aa8267 0x3cc1bd85350055) (w 0x4c439f402b86fa 0x4de12d802a8263 0x101a09cc2e10c7d 0xcf40d841f785c2)) (q (w 0xb6e2e984c68363 0x166a16fc5db1065 0x154451942e18aa2 0xcf62b088d285fb) (w 0xb72203c5391339 0x11d433942dd8a86 0x2060498080898f 0x26a2049c5470781))) (q (q (w 0x115c3fb43c18892 0x174e29c89ce8b37 0x285a07ec11301f9 0x148c308463f8022) (w 0x19ce2a087888c23 0x69a38fc44f1531 0x147c3e041a78a52 0x1d7e29d87dc8e7f)) (q (w 0x255a36ac53b0da9 0x75c46847638a42 0x87e2ae821e8ecf 0x10fe21f85130885) (w 0x23521e0c5430781 0x15141de44438b9e 0x19ce28f8672877b 0x8320d3c46b034d)))) (q (q (q (w 0x1744494476b828e 0x1dd6120879e8edf 0x10aa3bcc3390b45 0x6ec0dc877d92a6) (w 0x1e1605189ea8f03 0x1164420478986fa 0x14623c5c82110da 0x21022ddc5bb0b6e)) (q (w 0xffa1b0c36506c2 0xe841bb434d869a 0x7bc4f482cc86cb 0xe221d0c29b0a8e) (w 0xe223c7c0450092 0x15923c9c03f0082 0x2dc2724797919a 0x13dc2d947c187b2))) (q (q (w 0xcbc245862289ef 0xcbe09884150826 0xf0e2bd83c30b59 0x10561b78369001d) (w 0x1f762a985e111ad 0x94a3fbc1311285 0x4c42fe42538262 0x1e09880068bfb)) (q (w 0x18f231dc1310c75 0x4c431b463d8262 0x180609886008c6f 0x602305c1310c15) (w 0x4c431141818262 0x2be09880ae8c47 0x1b9240fc13113f9 0xa8454f41318262)))))) (q (q (q (q (q (w 0x20861cd87a48dcb 0x2582419c09b0d01 0x8ec3f0487789f6 0xb3a468c7a7119b) (w 0x57a469c6ff0cce 0x1b3a0afc6370c62 0x218400c800f002a 0xa9c21a893291ab)) (q (w 0xe2a46bc15b097a 0x143a48ec5610172 0x4f44a7450f8a2e 0x185434383b28a2f) (w 0x139418383888c2b 0x82c01184228d0f 0xd0c26d44238412 0x1b5c45c84b70b5a))) (q (q (w 0xa1a48fc6df0d8a 0x11024a1c183031a 0x25262ae81690606 0x22524a7c1bb097d) (w 0xa64110895391e2 0x1534058822092af 0x23c0e1496183de 0x10f4024843a930b)) (q (w 0x26a61818a7e933b 0xf222fcc5750bf1 0xf143fb43c98962 0x15923fbc5af1132) (w 0xe1236dc5750db6 0x188a4d5c55314f2 0x153c2e249af891e 0x1b2c20d49c59112)))) (q (q (q (w 0x44c36a46cb883a 0x279e298802e939f 0x27a60cd819f0825 0x23762a7852711b9) (w 0xf22474c8e90599 0x14742b243c98892 0x27f60248a8293d7 0x1ec24ffc23b0f61)) (q (w 0x29dc4284a0b8486 0x2214293859c942f 0x2582519c47d0906 0xa6c4e2490f921e) (w 0x271623f8483051e 0x7bc51ac2250415 0x1f3c13585230fd6 0x28cc50588050482))) (q (q (w 0x258450b4a3393fe 0x1f3c51986431142 0x282c40289c50482 0x170a4e2c9ff0fd6) (w 0x11fc241854f07be 0x27164e287b0942f 0x2712519c5750b21 0x1fc21149c58a56)) (q (w 0x5740f7820b0442 0x9ac34186050dee 0x183c32c85750a46 0x17e437c88a30dfe) (w 0x1fd41be407f8536 0x120c28c89ff0326 0x2714240856b0ace 0x21fc23887b08903))))) (q (q (q (q (w 0xb244c0456b8902 0x1b0437e86f709ba 0x1a9c35286ab1146 0xb262ba84b1090e) (w 0x188a355c5770c45 0x285a244c48b0912 0xd6c27046fd8bae 0xe441f5885086b7)) (q (w 0x64c0c7823b0582 0x15a444485c513ca 0x11fc24184810ade 0xb02428c7b11416) (w 0x214443086fd13fe 0x22242e28193031e 0x120c240856f0ad2 0x16720c7ca0b08fe))) (q (q (w 0x15bc2b6848308fa 0x150c03f41938902 0x21d43f587cf00ff 0x208c234823b0482) (w 0x20142b5818f0902 0x63e0c988851416 0x1ec2021c043060d 0xa3c4b0418f831e)) (q (w 0x11f6048881e8327 0xefe1df84bb0b59 0x63e0c7839b1105 0x20fa23fc6010d69) (w 0xa542be418f831e 0x15dc1cf858e8903 0x15e413185908907 0x15ae0cc86228ad3)))) (q (q (q (w 0x22622b6c575086d 0x15be28d853b0f2e 0x132235ac09f0055 0x182c31744c98242) (w 0x163c19484da8dfb 0x1b1436c88a3091a 0x1bf40b043298dbe 0xa7c14a863a8b1f)) (q (w 0x1bf64c48980852b 0x27c4b647b18962 0x1fae27e842a8f9f 0xd0e1a4834309bd) (w 0x1642402c11f1039 0x15cc2d6481d8926 0x15e42c848238b4a 0x48c0968750907f))) (q (q (w 0x21460a986808247 0x21861338145040d 0x110240ec26d1039 0x12e42d9487582da) (w 0x220e2ad822e90ff 0x2216149829d0c6d 0x106a444c1f304a5 0x63c15849898a2a)) (q (w 0x6560c781948563 0xae2142c18f0509 0x63c13b42b9831e 0x9e60c7827884ef) (w 0x52007c18f001d 0x63c00c4015831e 0x27160c789d48033 0x10523d0c18f0f41))))))))) (q (q (q (q (q (q (q (q (w 0x63c28b4415831e 0x145e00786d0831f 0x1a624eac2970c75 0x5436649e58032) (w 0x1c724ffc00f0032 0x48e09187310252 0x145e00c80150a2d 0x11b40a5849d0839)) (q (w 0x3c00c8680893b 0x285e13585969417 0x279251ec5010411 0xb324f2c00f002a) (w 0x108e1048423032e 0x290612e82670c75 0x652524c26f0e45 0x282a52ec1e103ce))) (q (q (w 0x6f40b04a0b802a 0x29a604186d082c3 0xb32537c4b90b5d 0x1372166c5af129e) (w 0x14bc4c4494f8972 0x2626509846d0932 0x10f249fc93f0881 0x52c4ae4a7384ae)) (q (w 0x22f645e86f692bb 0x1baa262c4c50879 0x284a53bc36906de 0x11b420e4a7d8bce) (w 0x129c0ca4a7f8932 0x2a0e0e58106894f 0x1c2a546c6670d91 0x26dc4a74a91823e)))) (q (q (q (w 0x2a7e32882209533 0x16ba551c19709b9 0x56c2154aad8a02 0x12344d744b5896a) (w 0x2abe0e085ae935f 0x2ac62a785d70ae1 0x1312066c0cd01f5 0x160c07dc195031e)) (q (w 0x7544a74ab38a2a 0x199c3078422929f 0x2ad6234883a8847 0x1252211c4230dfd) (w 0xdb4201447f88fe 0x15242a687e6892b 0x2a1e1ef8a86956f 0x12ca55cc0d501d9))) (q (q (w 0x99c0a44abb8c8a 0x65255ec20b041a 0x16d20f2c1e503be 0xa444ea41d383a6) (w 0x2afe15084b293ab 0x29fe09d8a7f0f19 0x33a158c2db0561 0x33e2bf85c506ae)) (q (w 0x1ef216dc1290e85 0x115c44547758eea 0x1142204ac190de 0x2a162978a84808b) (w 0x1102266c4cd0879 0x543494a7394e6 0x1332561c019001e 0x63e2ab8195031e))))) (q (q (q (q (w 0x21da250c4a10329 0x46439844cd91da 0x13462688962958b 0x29024b1c987145d) (w 0x160c2534987800e 0x28be252859c894f 0xa3c14c897d0e89 0x168425385a2958f)) (q (w 0x33c2684285850a 0x13460ea8a40894f 0x82a266c4cd1281 0x23a60f7829b11d2) (w 0x29b2221c5270885 0x15141e14a418a52 0x4ce2f381328787 0x181a536c53b0499))) (q (q (w 0x4944bb46078a36 0x22be2a388ae9593 0x2a7253fc14114fd 0x157c4e44a9d8a3e) (w 0x28be2978a2e9393 0x22d23b5c5250ed5 0x150c1e448b5889e 0xb2622482c88793)) (q (w 0x25ca2fcc5430bf1 0x150c1df49738a46 0x280e2918a02877f 0x25c250bc523142d) (w 0x152c25a49718a42 0xa162978284896b 0x235a565c5390f11 0x11d44d748d78a8e)))) (q (q (q (w 0x122623a8488935f 0x258a3c0c15b0f01 0x11e419749638892 0x11e62978a7e865f) (w 0x1b72297c54b0f01 0x160c25046dd8212 0x1372250c5a10b46 0x1334167419f833e)) (q (w 0x129c12782c0899b 0x12e42da42c19286 0x40654181008b6b 0x22ba3c0c5e114d5) (w 0x11643d54a7f8cb2 0x286c3d24a838f4a 0x29740c4818e9437 0x1164225883a8313))) (q (q (w 0x20e4229886a831f 0x29c457418f831e 0x2104227883a88a7 0x2b3e46c8842959b) (w 0x99c14a85b50c75 0x51c09845b584ba 0x51e2928861040e 0x23622dac4d10b69)) (q (w 0x178c5674ad18bc6 0x26c4554acf906e 0xbd4489896495a7 0xb3c26882d095ab) (w 0x17c04f80f289a3 0xabe0c082ae81e7 0x21920e5c1cb0329 0x2b5e51583910476)))))) (q (q (q (q (q (w 0x2b5e56b83910fc5 0xa8437282bb0999 0x2b6611d89968577 0x1fbc2a8846915a1) (w 0x2b5e5158ad715b2 0x53e204814f12c9 0x1cae17382e50e55 0x2b5a56cc33505ed)) (q (w 0xa842664ad7872a 0x2b6e0f8820a899b 0xb4a4b3c09b12cd 0x2b761338207032e) (w 0x16c632c86ff0b61 0x2b5e56b821b048d 0x2b7e14c8113121d 0x2b5c2a88469159d))) (q (q (w 0x2b3e1c98391072a 0xe4c56782431085 0xe543da4acf872a 0x2b3e5678a2a95af) (w 0x265a570c39112fd 0x641714997872a 0xbbc571c325002a 0x35c00c4ae585ea)) (q (w 0x27d60f789f495cf 0x12aa056c0b10159 0x18f44e34ae985c6 0x2bae17b84aa938f) (w 0x210a010c0210291 0x1462576c71700aa 0xe02577c13f0282 0x2b9400c800f014a)))) (q (q (q (w 0x1e82578c531094a 0x27dc1bc42bf857e 0x2bce298859d1472 0x2bca528c53114a1) (w 0x16045724af58a22 0x1e1a4c4ca131312 0x128257bc1410a7e 0xadc1f644a184ee)) (q (w 0x29741888194856f 0x126428a858312ba 0x25454e431188da 0x14c40178aea94bb) (w 0x2be6188898895d7 0x2923b9c7731599 0xa344b04acd8106 0x69c28a8212851b))) (q (q (w 0x11ac24c8a1311f2 0x1de416b8402834f 0x14c457583791246 0x168c4fb84aa8427) (w 0x23e610a80a30933 0x2b424b0c92315d5 0x19a42554afb8a22 0x12aa334c5310b02)) (q (w 0xde257ec5a3082e 0x2c062988aff95ca 0x14c42d08afd15f5 0x1e9422887ac95f7) (w 0xf742004b038f66 0x75c4ea4b0586ce 0x12fa4eac2d3059e 0x13fc15a85ad038a))))) (q (q (q (q (w 0x960128410856b 0x12fe40384550ffd 0x22ba16dc2db0f3d 0x9a44d345ad8162) (w 0x209616e8824934f 0x135423c8af914f9 0x18043204a7d8bce 0x2bd42b841dd83ba)) (q (w 0x2c1e47c88aa95f3 0x1eba584c26b13b1 0x8ac2e347af8476 0x20f2585c56107ae) (w 0x1ebc4404b0d8736 0x15923d7c7e9161a 0x130c4cc464f8c9e 0x44c1508b089333))) (q (q (w 0x16bc26c8a029613 0x190c30788b90de6 0x148c0f7820b11d2 0xff2474c5470aea) (w 0x24b21a7c3dd069e 0x41c1be8375010a 0x2b941e983fd0206 0x21617a82ef069e)) (q (w 0x29c202ec33300b9 0x17ec1ba41038a8e 0x49c1fd831d0642 0x29d418342f587fe) (w 0xcce116843c863b 0x1fea1a7c2690ebd 0x94406d43dd872a 0x16842c088ab0752)))) (q (q (q (w 0xbd41ff85810a62 0x47c089870081b7 0x1d24088870684a3 0x9f42d1411184a2) (w 0x9f61e780da84a3 0x8dc3d342f58bd6 0x8dc3da42f585ea 0xbd4383c3950472)) (q (w 0x279c05288aa85eb 0x1de41a683248ebf 0x12ac3af827f025a 0x84a496c5eb002e) (w 0x24745544a718bd6 0x279c58083d5070e 0xbd43d38aa98ac2 0xbd4118892d14e2))) (q (q (w 0xe6c41a42f58e0e 0xbd611b82f48e0f 0xc1a496c2ab14dd 0x2ba2586c34b002a) (w 0x105400a8019064a 0xf54342432586de 0x232628488c88d0b 0xe32574c509070d)) (q (w 0x23241c64b0f8a22 0x2c4e00480c09623 0x16562ca84ef0b2d 0x165e05f80b905c5) (w 0x1c2252ec27314b9 0xa6c49082cf11e2 0x2c5629a8afe91e3 0x14442b9899f0715))))))) (q (q (q (q (q (q (w 0x2ace2338ab2933f 0xe1a3c4c5370f11 0x90c3404b1785ca 0x1a7c0b985649633) (w 0x29320b9c51d11fe 0x1d8c2c8869d09ea 0x5ce0b986ed0a3a 0x13bc47fc9cd0cbd)) (q (w 0x118421049cd859e 0x15e42bb89ae949b 0xa360f7828c9637 0x1a0258ec5ed14d5) (w 0x11bc3404b1f88d2 0x1aae41f86aa9643 0x15d429d87970b5d 0x4c49f483f8a36))) (q (q (w 0x185249fc141027a 0x1a3c1e64b238662 0x2502592c4bb0d1f 0xd2c1834b278532) (w 0x50409d84329653 0x1a02219c41d095a 0x4c00680170482 0x4ec0c284329657)) (q (w 0x862219cb210282 0x162a00dc7650036 0x154c4d58aef0642 0xa8c2be4b218322) (w 0x10ce2948432965b 0x1dda597c52b06f1 0x8ec3404b31872e 0x10ac4fc84289667)))) (q (q (q (w 0x3400b8b1893f3 0xf3c2c54b198026 0x154c57781911642 0x2ca409488e69643) (w 0x239e1c583870182 0x191c21e8ab104ad 0x2cd62a8852908c2 0x110412b85d711b1)) (q (w 0x50409e84d5087a 0x2cc43bf85510316 0x1de40758402827b 0x5c58f813c8283) (w 0x137209ec013001a 0x11242588575117a 0x8ec363418b890e 0x4f4366877100fe))) (q (q (w 0x5c58c86970ec2 0x1dea3b8c013001a 0x153c57748bd8726 0x26ea3b8c7710f32) (w 0x183c34f820b1476 0x15cc37b86f30dda 0x8ec36381ef0ee2 0x121c09e86cd0892)) (q (w 0x1a5c3b0826b0a42 0x4c00680171632 0x1e5459586d10a56 0x1dc6009800d002e) (w 0x96c135826f0035 0x6e09d8013027e 0x13543b884330f05 0x4ee009800d002e))))) (q (q (q (q (w 0x2c0414380eb0699 0x11cc57e866914ae 0x178c2aa823515a2 0x295c10a8afa827f) (w 0x22f2219c5e3160e 0x4ec2f1846f0b96 0x12623b8cb310efe 0x2584052840301d6)) (q (w 0x4fc12244999156 0x135421984990ee2 0x6440068017030a 0x4ec2f1813d1632) (w 0x4ee3bb8b310efe 0x3409ec39b0d25 0x4ec4158013002e 0x4ee0098017001a))) (q (q (w 0xe1209ec13d1055 0x47c169413f879e 0xacc2e4418583b2 0x156418388e706a6) (w 0xe1a0c8c5df07ae 0x12c441f42b38aa6 0x9ac5314433889e 0xc2c208477183de)) (q (w 0xe1c1ec88d48f07 0x154c1c680c1072e 0xb941918b331586 0x4f409d831b063e) (w 0x239e1cd882a917b 0x134a1bfc53506fd 0x736220843b039a 0xaca51dc66f13f1)))) (q (q (q (w 0x51451e4aef87ae 0x28f6292897304e2 0xc7c45e83951395 0x20ac09d83230636) (w 0x4ec17183790a56 0x9d454c8622863f 0x9961d883ab04ca 0x29d213ac3d514e9)) (q (w 0x6242834a99879e 0x119c28a85850b0e 0x6262ed8a430982 0xc0428c83a70031) (w 0x174406d43a78812 0x247c13286f68a0f 0x228c24385750c0e 0x1b1436b88b90db2))) (q (q (w 0x175c54342658dbe 0x1f6c007831e8b0f 0xda41b789a28ba3 0x224412087d68fb7) (w 0x266618089989347 0x244a4d1c9a30f71 0xf8c1c549138062 0x148c135896a9487)) (q (w 0x83c1c98846950f 0x83c0bd88d8841f 0x2bf61cb8846841f 0x1ee4583c2431019) (w 0x25dc4bd4b199122 0x216258fc869108e 0x19c54c81050326 0x3541be809b0d36)))))) (q (q (q (q (q (w 0x159c58f83f50fb6 0x1fcc14086431142 0x224c291826b0476 0x1cf438d85e31226) (w 0x48408c811f10d2 0x41629581430212 0x1a6c1c98a9910b1 0xde41be80850106)) (q (w 0x17b429587990fb6 0x211c58f8869024e 0x216434812702ae 0x15cc34d80d90751) (w 0x1bdc03383f50fb6 0x6a4439807300fa 0x1c6c09380850296 0xa3c33086f3030a))) (q (q (w 0xa044b588fd0c1e 0x5dc2b387f303de 0x8140a1823b02f2 0x148c2f6888d020a) (w 0x21a42f1889304d6 0x283a042c913041e 0x212016c031005a 0x268c3dc8b1915fa)) (q (w 0x2bf443440319122 0x172a06cc5e3010b 0x14442b8410582f6 0x2064487825b0b42) (w 0x21640bd823b0fe6 0x14ac08980d9020a 0x1d743dc8891160e 0x20640f78a8681b3)))) (q (q (q (w 0x2034089823b0fe6 0x50c06c88930486 0xc43ae87b91122 0xe6c42340319346) (w 0x10ec1ab838681b3 0xd5c1c441058aba 0x1140b7415786a6 0x157418086e8808b)) (q (w 0xc606c803082df 0x5de04a8273040d 0x46e137811b05a5 0x9f41a68b010425) (w 0x279c56685eb025a 0x18fc24c41799156 0x9142f185cb08d2 0x16a0bdc9e7048e))) (q (q (w 0x1bc03b822f02ea 0x4bc0d182c50022 0x3ac143875f1286 0x168c28784030b06) (w 0x27dc45585310b3a 0xcec19a831913ce 0xe2c1ec84ab15d6 0x16e538817b0ac2)) (q (w 0xfea0bdc3cf0715 0x29320c9c3670bda 0x2b920d4c5290812 0x65c103420f87c6) (w 0x2544a042138332 0xa6c143c1ef0232 0x264a162c26f0a46 0x171c2e1822b0862))))) (q (q (q (q (w 0x8ac2e4450f87ae 0x2a5c15e8aef140e 0xf5c2eb85550a1e 0x142c58582bc8a1f) (w 0xe9457246e99562 0x20c0438a5305fa 0x1b44597837d0aa2 0x53c204852b1292)) (q (w 0x1c6e1c987c48da3 0x1f243cd87cb0da2 0x1f0c223845708a2 0x1f6e237879a8da3) (w 0x20661b783690a2d 0x9bc490c2a11241 0x27642808a6292d7 0x264e2908487104e))) (q (q (w 0x15d453388271419 0x283616483c09347 0x172a526c3930f85 0x2a1e3ea85cf0fb6) (w 0x1f542e7857f15e5 0x29343e24a87950e 0x652543ca8715e7 0x2a3426e4b07839e)) (q (w 0xeec2bd8436951b 0x18ce336866f0c66 0x1f0a51dca3b0c6d 0x2dc58b4b0b872e) (w 0x29205bc4e50176 0x2b341be4b198012 0x1964354877c963f 0x126404d8acc8efb)))) (q (q (q (w 0x178c4f3805b1156 0x2c2c3e387d500b7 0x1f0c38d840b150e 0x294c0bc82448e37) (w 0x5e613e8aa91602 0x9d41598b290801 0x15c2543c55307aa 0x154c47b87db8fb6)) (q (w 0x178c38d87c915e6 0x1c6e3ea8b0b0f8e 0x206247bc12b0805 0x4ac1ff8403079e) (w 0x209c0e489789553 0xba459741c98e4a 0x1b0c34e89bb15e7 0x1c6c24385210b36))) (q (q (w 0x240c05388e08b37 0x22841eb8ac71306 0x14042b9865f0fae 0xe0c0e489790316) (w 0x1c942a584870a42 0x1aac37b41c9904e 0x1a7445182fb05d6 0x148432f86610d4a)) (q (w 0x2062175c405090e 0x1f5c4a3897d0b0a 0x2254147829b0e8a 0x75c0ea82eb059e) (w 0x1c9441381190392 0x152c2cd87031552 0x8ec23487bb0f96 0x154c3e687bf0f36)))))))) (q (q (q (q (q (q (q (w 0x172c3e487bd0e36 0x72429487da8393 0x11c42e541c98aa6 0x7260e487d10f36) (w 0xbae535850d0a7d 0xf5c54b8a0715dd 0x13a40d78b068a7f 0x263a274c24f09d6)) (q (w 0x1e0c46544eb8ac2 0x1b9c37686a50d3e 0xc0c19e459b880a 0x1c964a887d28d57) (w 0x16bc37f877d0df5 0x18cc4fc477d8a8e 0x1e0e35288b90c67 0x21c1c583a50a31))) (q (q (w 0x157429a837d0106 0x15744cc43a58812 0xdf40178a688f7f 0x5bc58a817b1532) (w 0x205a3e6c55d0a6a 0x193c30347db863a 0x14c02785fc8c0f 0x20661cd87c2902f)) (q (w 0x169a465c4470391 0xa6c4ed48e18696 0xc841e789aa92a3 0x266622887c2931f) (w 0x1bf23e9c8190fa5 0x1bf625886a51172 0x1b6e28d853b0db5 0x10a2067c2b1019d)))) (q (q (q (w 0x3944a842b185f2 0xee01d815e81cb 0x1efa1f7c31907dd 0x118c4a447bf88be) (w 0xc0c52548198812 0x292e154856e93b7 0x284247ac8f509b5 0x7243e14a1193ee)) (q (w 0x172c22385630e4a 0x1f1e58587c68393 0x189c06641c98392 0x2ac12d86ff01e2) (w 0x1eec4ec8a671346 0x44c19d879b0476 0x145c3a283790542 0xee41e783d907ee))) (q (q (w 0x5bc3de85750a56 0x1f343e484870a42 0x7242b187250bee 0x1c6c3e885a90b1a) (w 0xbdc041831a819b 0x29541bc8a391222 0x1d943e680cd14f2 0x158c39285f70a56)) (q (w 0x16a438d858d0392 0x140c4cc8428819b 0x1bec32c86a90442 0x1eec14d89510dfe) (w 0x1e6c17c80a70476 0x1ef42ba82b314aa 0x1c6c2b187250fa2 0x3343e58543102a))))) (q (q (q (q (w 0xba434e89ac81e3 0xde437c86d10f92 0xf3c1ea856d162a 0x3343e580f10772) (w 0x14ac2d487d10bee 0x1c6c2c685630e4a 0x17b43e340cd8392 0xb92066c1c9019a)) (q (w 0xacc53c8a550106 0x33606687d281e3 0x2c620e4c5f30929 0x146c519431b8022) (w 0x189e2c289ec8a2f 0x171c3d081cf1251 0x3c448846d18afe 0x4ac1fe47a19472))) (q (q (w 0x2ac42eb88ca8f9b 0x1a744518762902b 0x26660e784d29197 0x2572168c29b05a1) (w 0xf024d1c40908c6 0x18d2322cabf0c8a 0x164c1e382950662 0xf0c12685af0b22)) (q (w 0x190c30788b90de6 0x72a1e1c5750a8a 0x18020d1c24f0346 0x1eda0e5c29d0526) (w 0xed2149c80b0486 0xb0a14ec3b70626 0x73c11742c3845a 0x73e2af816b1256)))) (q (q (q (w 0x8bc1a980b90609 0x9540088721087a 0x157c20481f90a32 0x27416143138a6e) (w 0x10242af82590626 0x27410c42598a6e 0x54420e81af0433 0x7e4204816b032a)) (q (w 0x54612c80170a6e 0x5c0a88acb0e41 0x28620a8c4090022 0x95428c416b8a6e) (w 0x10e41828047045e 0x5ac0ca853703f2 0x157c49f84091392 0x259417141af8986))) (q (q (w 0x17fc34042558842 0x11040b6825502a6 0x102429b8151035e 0x9520d7c55f127e) (w 0x10ec0b682e502a6 0x54429b8409087a 0x1aca12cc55f127e 0x9540a982c3863e)) (q (w 0x170428c41538a6e 0x11c0e7822f04ae 0x10240a9816d0e42 0x24fc0a8853703f2) (w 0x9640d782590abe 0x9540a68850835f 0x73e29b840902a2 0x73c00682330d01)))))) (q (q (q (q (q (w 0xc0c43a415182a2 0x6bc0a881cf8abe 0x4ec3c641518812 0x118c2308ad6835f) (w 0x54423187a702a2 0xe9c177838084ab 0x25b417280b90e96 0x157c12a83030f0a)) (q (w 0x117c0d7853703f2 0xb96454825982a2 0x2662189c8bd0d65 0x11141fc83570b7e) (w 0x157c05f816d071e 0xe06051896c86af 0xd5c1c082e50625 0x7e4204855f0a32))) (q (q (w 0x9640a8845f0a6e 0x7e61ca870682a3 0x21520a8c15104a9 0x134a12ac99703f2) (w 0x1da12cc58b0642 0x106a036c06d06d2 0x942172c53515ca 0xcc435d42518952)) (q (w 0x146c36d8591059a 0x164c1cf85750a76 0x228c37086670aea 0x159436b88b90db2) (w 0x15bc1a4851b0a76 0x14e43b242cd907e 0x28c200dc01b04d6 0x30c16743138a6a)))) (q (q (q (w 0x8840b0822286af 0xe9e183838c8703 0x15cc27e8a650b99 0x4ee09d8478876b) (w 0x1e021dbcaf7035d 0x177415b43c78a4e 0x53e231814e856f 0xbaa02ec1a100b9)) (q (w 0xf6427542eb8baa 0x106e1e8850687f3 0x15a221cc5e315f5 0x151c59644418a46) (w 0x1fe544807e888b 0x128209dc13b0621 0x14a40d343118bd2 0xc961b48324834f))) (q (q (w 0x41223cc5111565 0x157405b41058602 0x68e0d184e8816f 0x2bd2250c477138d) (w 0x102459a44a98ace 0x13ae2a186fc89d3 0x2c8215ac4f90569 0x11342cd44f98a56)) (q (w 0x15162918b088a0f 0xa2a132c45504c9 0x644184428b8582 0x35406985d08323) (w 0x1e2c0f48a8281a7 0x15dc1cf859281ab 0xc262ba89708583 0x159e29182731181))))) (q (q (q (q (w 0x15a61b4836f1585 0x166e2ac83d714e9 0x25422d1c5e70b45 0x16fe08c829b11a6) (w 0x2a022eec09b06f9 0xf641ff45e988d6 0x1f6450687e48bff 0x27fa31ac7f10fe6)) (q (w 0x19a458046b386de 0x9142aa88d90932 0x149c2ee809f069a 0xc9224cc12b0bc6) (w 0x1aee0958403131a 0x1aca37ec39b1075 0xf541fe46b386d2 0x1bf443c470786d2))) (q (q (w 0x1aee35d85e30dfb 0x79402b816302fd 0x167413d84990832 0x10e4142866914a2) (w 0x27c2c084ab0646 0x177445586b312c2 0x21e42f184030a66 0x14c435d884d072a)) (q (w 0xaea0f2c7870256 0x200412d8115011e 0x168443e875514ae 0x160420d83d314a2) (w 0xd341ff89ff0772 0x1f2c29881e50e26 0xe5443c85e30a66 0x3ac21c4115909a)))) (q (q (q (w 0x248c08a89611156 0x456426839510f2 0x12ac21c877905ed 0x454201809f01d6) (w 0x21341ca88790bc6 0x50208ac53106fa 0x24441ea89ff1246 0x9f43c384ab0f42)) (q (w 0xe1208ac1150bc6 0x5062888319152e 0x29b208ac1150df9 0x10ba0f2c345068e) (w 0xffa0dec1bd038a 0xf643d0427b87a6 0x215c1ec875a8577 0x2112191c5ad0206))) (q (q (w 0x4ac03a43478726 0x15410587190dc6 0x21c406585250096 0xcec19a808f108a) (w 0x14ac1bc837d05de 0x187431280fd00ca 0x195c08980ab11fa 0xc8c3ad89e50ca2)) (q (w 0xee41ec83cf07aa 0xbdc507405583de 0x3fc060800b0106 0x28fc2e48319150e) (w 0xaf41598a75140e 0xf5c2eb854f0436 0x14ac558846908de 0xb1c102821b048a))))))) (q (q (q (q (q (q (w 0x238420040658526 0x1944ad871a80eb 0x175c37440658fe2 0x171c29f85c881fb) (w 0x154c07e822b01ff 0x295403283d70bae 0xc74574406587ae 0x8ae0f7894081fb)) (q (w 0x1f5402a87950f41 0x202c03288930482 0x1edc11d87f10486 0x1962388a8080ab) (w 0xa4e08f81d905a1 0x15602a834710ad 0x1b5c32c86a5113d 0xf942e3431d8dc2))) (q (q (w 0x96c3d143238b0a 0x112c20289b8868f 0xaa448143e58a3a 0x124c4f485168803) (w 0x46a20dc8a30d3a 0x7d4531411b83b2 0xbc41bd442f84be 0x1f14295806485e3)) (q (w 0x14a42f44499949a 0x126624c879a8a67 0x264c0ec8aa90e05 0x1f243eb85431216) (w 0xa6405588150f96 0x15c43dd846908de 0x154c38d852b0476 0x12643e88a4d0f8a)))) (q (q (q (w 0x158c39287bd0226 0x62c3eb453f8f86 0x11bc40a87cb0f92 0x1f0c295857108d2) (w 0x49c413870303b2 0x1d141ec83ff024a 0x1c943de871b0a7e 0x29343e285530ac6)) (q (w 0x62e3cd84990fa2 0x62c2eb80cd0fad 0x302066ca4d0f8a 0x3343e3418b8016) (w 0x3c6078837c819b 0x3ea066c0cd0fa5 0x10242858589093a 0x14fe19086268933))) (q (q (w 0x10a2021c3550085 0xcb44a64355868a 0xf441ed89ca865b 0x2a6413a801487b7) (w 0x102422f816a8bd3 0x155c2c285c682d7 0x18962f383fa88bf 0x105656489590829)) (q (w 0xd243118a6f0d6d 0x8ba313c8990b5e 0x206439581ff0172 0xb0a117c4630abe) (w 0x26c161455f93b6 0x2bc1dd4657813e 0x19a62e587a68777 0x2612359c2430f49))))) (q (q (q (q (w 0xf4c49846bb8286 0x56c29781c687a7 0x6fe15381bf097a 0x226a0e3c12d07fd) (w 0xb0a297c1030ca6 0x145a05cc0bf0172 0x147c13986e38c9e 0x1bf6285802e8dd3)) (q (w 0x81a118c2310199 0x9c428b8703833a 0xa9415586228a2f 0x1c4e1ca8848854b) (w 0x212a38cc3951099 0x196c156471b872a 0x1e8418242ad8c16 0x1b403e81cd07ea))) (q (q (w 0x199c0c28705024e 0x1d1c0b481750de6 0x15d42a284e91406 0x1da42a887f30bee) (w 0x6c43f681831482 0x10740d28485093a 0x1fc413585290296 0x334230840912ba)) (q (w 0x1b612187d90482 0x1f8c0a5c3970fbd 0x14a403681759562 0xbbc256406d88c2) (w 0x102429481a9083a 0x14a40ba41a588c2 0xf0c3f0417588c2 0x16e437987a10c0a)))) (q (q (q (w 0x1fd410383130c1e 0xb64294837d011e 0x50c3f687e90ed2 0x10f412b818d095e) (w 0x191c204855108c2 0x9ac2918a4102e2 0x90c3ec8241019a 0x5d43f987f10aea)) (q (w 0x2b4c57882e482eb 0x1f844a4831f074a 0x10f41a98175159e 0x10242a881710c8e) (w 0x53c3f6824108c2 0xc7c043851882eb 0x2b3c3f089491222 0x5d420e81a50b32))) (q (q (w 0x10242948551029e 0x1b41208a4108c2 0xef43f040878fda 0x1b1c32183031172) (w 0x14640f682010412 0x50c0b884990c8e 0x130c20e82e5029e 0x9ac17084af09c6)) (q (w 0x1fcc3f887e30a46 0x17542f085ed01f6 0x3343ec806d010e 0x14a42a882410486) (w 0x29043b484610812 0xc0c02289da80db 0x1b6036879c808b 0x1184043c40915a9)))))) (q (q (q (q (q (w 0x50e11d8a2881f7 0x15444b780fb0585 0x1b2a0b8c4090a52 0x50c0364175895a) (w 0x27040ff82fc8287 0x6c62308409039e 0x28740d5802d02a9 0x9f2016c1a902a2)) (q (w 0x60c0ba41558bc6 0x3c2dd893504ae 0x8a411686470602 0x102429485511482) (w 0xccc05c815108c2 0x10242a880b905e6 0x17da0d4c02d08c2 0x89c572893502f6))) (q (q (w 0xb411c85291482 0xc04031843d0352 0x102423085510876 0x2c3c2db82568357) (w 0x107436581b10306 0x54423084090a52 0x60c12b41b19482 0x178c5588175039a)) (q (w 0x55c0d883390f52 0xb40d481ab1482 0x118420485290aa2 0x55e036814302a2) (w 0x95c12c8a2102e1 0x5d40d4c183030e 0x118420485290bc6 0x17da0d5ca4102a2)))) (q (q (q (w 0x6aa0d8c849159e 0x6a436541ab8672 0x14a40d885e30356 0x8e42308a410812) (w 0x140450141a982a2 0x6a42eb87a88357 0x178c42441a99482 0x162c0b841b1959e)) (q (w 0xc641908175030e 0x10ec031816d060a 0x6c401681a9087a 0x102429485511482) (w 0x162a016c15108c2 0x219a031c2fd030e 0xf4422f415180aa 0x50c0ab802c82db))) (q (q (w 0x15d42a2402d80da 0x5c646f8a0282af 0x14a40168b1d0f51 0xb6036823b0286) (w 0x1f7c11d83970fc5 0xba41bc406d8476 0x1a7c51a85030822 0x280c37986ed0c1e)) (q (w 0x1fc42ba848704d6 0x296c55885e30fe6 0x90406685250a56 0x1f6403687df08ae) (w 0x8ec3f287ed0486 0x100a036c02d08d2 0x2ec4ed414386de 0x61e036879c82eb))))) (q (q (q (q (w 0x141427f81710415 0x82a0b8c26b0a46 0x1b943dc41a98356 0xfe43d0874307ae) (w 0x7b651587a68357 0x6bc37986670356 0x143c0f641ab84d6 0x6ac4d887b91562)) (q (w 0x6ae3d5852b04d6 0x61c0d582390f3d 0x3320d5c02d00da 0x6ae0c381ab046a) (w 0x1544568850f00b5 0x15451587a7046a 0x1b40c3802d0356 0x157a016c06d0f66))) (q (q (w 0x1b451441878172 0xb6036802d0f52 0x1b63d4823b0fc5 0x25d20d5c1130999) (w 0xb4232806d0bda 0x11942f688d8805b 0xb61cb802c8413 0x2b3c41a42278fbe)) (q (w 0x24641134229908a 0x178c52d402d805a 0x7f410c42278a4e 0x1d7415d897a83fb) (w 0x82c47e86611542 0x2b44449852304d6 0x154404787b908d2 0x7bc04288470f32)))) (q (q (q (w 0xb440688b7019a 0x90c3dc40859222 0x17bc5354085810a 0x8b6178800e8433) (w 0x23aa11ac291085d 0x2da12bc3b909de 0x904066425987d6 0xbce14c8a628577)) (q (w 0x22ba18fc29b11d1 0xee405385b30ca6 0xcce14d8387071a 0x8062c1820105f9) (w 0x91217eca410f55 0x178c4558a4111f2 0x29121dec02d0436 0x258420143c38996))) (q (q (w 0xc041f482b287eb 0x121c37888ca8603 0x117e2e786d0885f 0x27c2232c2410f4d) (w 0x29243db44998162 0x12b651487a8893b 0x85c0d244c38482 0x124274818306fa)) (q (w 0x6bc2e9840902a6 0x1184113852d163a 0x84403181a48093 0x18e296837d042e) (w 0x18a0a9c3930ff1 0x2ac402481cd0642 0x15442048461044e 0x12629684c3163a)))))))))) (q (q (q (q (q (w 0x10fa031c52d1329 0x1bdc3d941838606 0xb3c33087ab1146 0x46414d857504de) (w 0xfc41de8151010a 0x1e7c3918b1d005a 0x8fc024852d00c6 0x12606684c30482)) (q (w 0x3c2031c2411455 0x2c740d7846507ae 0x101c031852d0986 0x1e7a024c0cd0092) (w 0x9bc3974063893a 0x542e841a58ff6 0x4ac0a142118032 0x263434282108287))) (q (q (w 0x1f3210bc12b0286 0x2a34168422786de 0x3b402f8374877b 0x1a3a069c00901a6) (w 0x194c4a840ed8af6 0xd861b08714887f 0xb8417381690305 0x12dc4d7418388d2)) (q (w 0xa1e134828685c3 0x272a232c5810625 0x80c23282e5094a 0x5d41f782f68407) (w 0x1e84597802f05c6 0x11961e381af0a4e 0x119424ec3971069 0x1241028acf0b9e)))) (q (q (q (w 0x129656983f10816 0x86c52d84690489 0x149c0248205005a 0x27da252c4a50987) (w 0x22ac52784ab013e 0x9744a044cb8bca 0x102c26584a4899b 0x132e1218a28894b)) (q (w 0xa6c14383970e59 0x132c26185cf010a 0xb40248525094a 0x138e1cb87f8894b) (w 0x1ea2252c4cb094a 0x13a6205824314e2 0x13fe37f86590205 0xa1c3988ad308c9))) (q (q (w 0x173c0d880850536 0x13a426185e3118e 0xb42058525094a 0x11962c68049040a) (w 0x1b3c252c3a515c9 0x91440c814f165e 0x216c2048461020a 0x86c26185e30362)) (q (w 0x6c60248205005a 0x17945208a7110b5 0x179417e41b18362 0xe5c0d842fd8486) (w 0x4410144e99072 0x7342698305031a 0x80435e418d8812 0x133c539819502d2))))) (q (q (q (q (w 0xb410d8551031a 0x6bc0248205159e 0x268c2308409078e 0x12945974169829e) (w 0x5a408288190586 0x11845118245029e 0x130c2e784e90812 0xb410d81b105fa)) (q (w 0x11941e38049040a 0x15d421f88ae820b 0x636112828c82d3 0x14ac58e81af0f41) (w 0xbbc4d887528363 0x21408183790eae 0xf641e783d70422 0x124016816f0362))) (q (q (w 0x1e9a0e6c52b163a 0x1fea100cab108d2 0x212c52085f1058a 0x1bcc0e688531362) (w 0x159c32188a10c1e 0x124139802d03de 0x212101c52b163a 0x14ac0e682030402)) (q (w 0x1bcc32188a104e6 0x1240f785670c1e 0x2bcc3b141cd805a 0x1a84139848708ae) (w 0x159c30786f30c92 0x1240f7810502a2 0x1ff2100c837005a 0x9642ec8751112a)))) (q (q (w 0x80442d80fb1482 0x198413982eb10c6 0x4140a8856711fa 0x1dfc016804903de) (w 0x2dc1f182e48407 0x102423080fb090a 0x148c100885b0b22 0x1dfc30786f304e6)) (w 0x40c3a883010aea 0x190c4508203010a 0x7bc08281510ace 0x7dc049005a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1823994134176776196),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,89618586804285),(16,1315106069726666765),(18,881448370804924729788666781701),(19,128450877253388956818538501),(21,103364831715476),(22,16711999542),(23,1998981),(24,17047003262),(28,108203214755541699262603271),(29,32039153918684608174850087),(33,15436669071),(34,609136625549358437521815830663),(36,16711999540),(42,138555177050236),(45,76776124719551916269035700),(46,1207024624592855044),(49,1135012670489198653),(50,9187577559522687508649),(54,136904230830134),(58,77380661308245835431665824),(63,38388006967746290789048373),(64,124824616379946375282081811),(66,139654688727166),(67,127558852845701),(69,100067639189659),(70,968373436358566035),(73,14093884489946423025695),(76,1396180759832092691),(86,100066162040855),(87,1787965339640979460),(91,8523395679379462021252),(92,1080982120351064196),(102,1474612),(103,633902378470275646071579877538),(104,1270082716897075218),(105,4868295826080028893101086227988613),(106,1026926829791813737),(107,1126021967331434643),(108,17046683769),(109,1153060607929073883),(114,7748648029807043737515856499236886),(116,62870636581021727692275848),(118,21103989431939094691250178431488901150),(119,8080520668986331078804),(120,9187577549076655521924),(121,846764701413154949),(125,75264155675697241553371165),(126,9076901592632542290126),(127,5192928283219572291028049242808510),(128,5152281742740121750094793346826382),(129,1396185707164639263),(130,16980582631),(136,105563720646689),(138,1139537164662710374),(141,11806479219254303629329),(145,869283245211238428),(152,419247152002633912475140212974032112369668),(153,9335137996365679403184),(154,2072597),(155,87971467526205),(156,224307217989731),(157,77380587638373577205080233),(158,136349240836228),(159,74357424422003927749869702),(160,1130529965207118029),(161,1153045213423575185),(163,51177428023221085793878941840464576518),(164,1315106069726666756),(165,12214607926),(167,127008962322565),(168,138555176222816),(169,12885614656),(170,1139547610023682263),(171,4686036004053637832735),(175,32038674285319895036256262),(176,1324114369768120326),(180,38388006954214600514904086),(181,1085494519158710445),(182,9445881510652964200638),(183,127008694264015),(184,4612172452821238980628),(185,37783396461468940560269372),(186,127008022716551),(187,1387177408263913501),(188,5192923330552093559463174244466850),(189,1108009218089869462),(192,1806001728584532012),(193,616566079173750576227887906913),(194,1441214007528095761),(195,8855477605104289464452),(196,77077913371531361771659426),(197,819742003734560901),(198,73748755032964736741728309),(199,126459139006569),(200,77077507516125846799794310),(201,1121528813467713743),(202,102266259734690),(207,111225344864159680141066285),(209,77380144830929270763659426),(210,7896071240446439505981),(211,9445872513350387933352),(212,7708078258235046549356053585633300),(213,314471832295536066892524675092),(215,1966243),(216,1121523315909574871),(217,1441240395807178812),(222,108203214755541697383882799),(223,70622499146272975151635090492348579887),(225,11363739315200122454036),(227,1153045214564720797),(228,1085491219013312672),(229,14352044306644888551455),(230,9187519003924726726685),(231,8560329705974398378119),(233,314470018906806646047871598609),(238,33853833920188962826453008),(242,14093884498194371043399),(246,1753256),(251,216060880781411),(252,1753209),(254,1098981675319459987),(257,77078208519435990898311197),(259,1387141674136010772),(260,1121531563320598753),(263,8449613206687204286623),(264,131956026753228),(265,1387137825576951828),(267,9445813953359347163281),(268,1121530463808970945),(270,1396149973036613654),(271,619043772936270750636527992982),(274,1998869),(275,1013431975707648145),(276,1040449173747368008),(277,287221736446443472858439221268),(278,119860593066117),(279,4685803659968301963383698298781828),(280,12953509940),(282,37783285587324972227100694),(294,14093884498194169970782),(296,1153060606586658989),(297,1842008532686258180),(298,2031830),(299,14094316844857841688631),(300,9408879927314166833284),(306,62642445476905408454064726708182335517),(314,1108009217821368455),(315,1139516821281816738),(316,1139514621721690274),(317,1153045214363123871),(318,1153060607929049303),(320,11363716799950899028004),(322,9445872502350774812829),(323,4279937393164946939933),(325,348491517859473674017431342529031705968796),(326,35062058781549237465686036),(329,11806488226453558583313),(330,14905541226988472623148),(334,1567320846489067548),(338,2576128490155799620174094440693791),(342,262462633466165444101101944862),(343,311992928758686608703401328670),(344,108206203191135883687157858),(345,136904097587398),(346,945896811412502722554310058062),(347,1148550410023739551),(348,1148522920622260386),(349,16711491636),(350,140202833797270),(351,633902378470293668715352572063),(352,14020088509750731038780),(353,131951194325124),(354,4686035980413466746909),(356,108505778346419773397311553),(358,172884214037719771400932070998304895778876),(360,11806488200064608370720),(364,1491011),(365,1013402285940146206),(366,13208440776058102145091),(367,140203907621071),(368,2576175538829833561149505236582446),(369,887298196832829572),(371,124804368744580),(373,140204444623079),(374,1459208065542299652),(376,13758529669),(377,292173496529775496914872295446),(378,139103321989303),(379,125358017388676),(381,108203214796074095909396553),(383,12027664488512367419398),(387,126457663250566),(388,14020097521898996146268),(392,9335151512110216102050),(393,1126035162276864178),(395,15053020595190753755202),(397,98966516703367),(398,933442456770242035414397665302),(399,314474553079606474609265123348),(401,9445881518898898518175),(402,1139534415414304913),(404,933444573054567718107344601165),(406,14020088513050675093573),(407,3969690555134157295794631275832246199942234148),(409,609131486396694052387670122549),(411,11806353092076257116189),(414,118210789040263),(417,13577312602189103489072),(419,467977909209871162575600205856),(422,140752589545632),(423,2576165636215955190222519139557405),(426,886400735498763035597200941135),(427,11806208975238779297813),(429,111225344855152481960271920),(431,79172421296209),(432,1080943082923106385),(434,1801492083522560018),(443,1801489334743490578),(447,15369535636),(448,767611684758568444479169282054),(450,9076834034239615385734),(464,38385793119740276307787798),(465,115154169283443240294711316),(466,1040457422702567571),(467,9076834030390720249990),(474,59488125434957518210115935308151054406),(475,140204443983974),(477,2576128492272046993798201084141572),(478,2576145827362085644315750748782624),(479,14093884496543895789647),(480,13208440776058035019846),(481,9445881510652964102334),(484,38388006967746293205024816),(489,1126023616598892701),(493,9408852910117939150934),(494,117660630065216),(498,4464643549974282149956),(502,9445881516149314142367),(503,1144037465621373086),(506,1153060608130424992),(508,123709488029855),(512,11437553347727475490847),(515,1482885),(522,77077323003627120782090373),(525,8458079279276121550873565743300653),(527,1062977070777794724),(529,521331861957220995403731951626836907278342),(534,7261830582517546880698291272990726),(535,126035977494082992298827836),(537,4686036011203685048382),(538,11474446838078146199614),(539,14093884496544566927454),(540,1139547610292166844),(544,1711436585125765173),(545,140204713124028),(546,1720444884026351671),(553,11437661439067005837365),(559,77078356174465470442487970),(572,76473819441644812828483746),(574,3456759802610970293228846919682433648594952196),(575,277331515939669825596911108140),(576,14093884494345342033979),(577,14020088509751603486811),(580,279807395833728110513388732462),(586,1153054010859167904),(587,13429788193594314162220),(588,117658347823127),(590,14362091606),(592,33854018585804027250196524),(595,633902378470275652120437309614),(596,139104933044452),(597,2072772),(598,1835176),(601,14093884491596093440062),(602,108203030288100962167349295),(607,8855464081656862548032),(610,74357830281905344559308966),(611,15053034108739421585474),(612,11806479210458210877493),(613,16711688289),(614,287221736446438968159098896404),(616,1000352269977598010409617891360),(625,12885696576),(626,127008492937366),(629,124826276857169123924820030),(635,314470926191642825358326612016),(636,76776087826064868361560227),(639,1724948479962685471),(643,7727890247903465320234632484626505),(651,940927521831035346569444827156),(663,4686035996356385349663),(665,1121528813736173783),(671,77380661402831324217852123),(691,1387177408264028189),(692,1013429776952729672),(693,2150158270771006118243477641109550),(694,14093884498193834369118),(695,4686036011203080994878),(702,14093884494345342009403),(707,1148554809277931677),(711,32040297616812779986280454),(714,1711436585126035516),(715,7932987261437885997188),(717,140202833797255),(719,71939646596776409689276550),(721,1139543212715417788),(723,140202162643142),(726,11437553330685716389941),(728,11474446838078146068542),(729,1720444884026638398),(730,8194407950801318875095517702299680),(735,38387896273750158593155101),(740,1153061708313116862),(741,140754200363223),(745,1482899),(750,16375849107),(756,1108009217821343879),(764,14093884498193834369086),(765,140754468872411),(766,1787965337157812228),(767,1153045214094688415),(768,1751958533056086060),(769,3318039),(771,314474553374993101358751350876),(772,126035128903311657187844116),(773,1769972931565568044),(774,3514653),(775,3547445),(776,14020097521897922011165),(777,3318029),(778,262472305979671133941301526556),(779,140754468946108),(781,3449113),(782,3514649),(783,3547417),(784,3318043),(785,262470492037476332793191841836),(786,1139543211977195728),(787,285857938298936282707408083334315654616395251412582444),(789,3252517),(790,3186983),(792,3252519),(793,19185017531999678667649133965369652763422021286116640177061954),(794,5152356030023180206816579912515638),(795,1783483730447679532),(796,1787978535861379090),(797,1819512527466643500),(798,1842030525603495980),(799,1121522765482082451),(802,314470925933374897526839713823),(805,15790975927630359339028),(806,2535581006341135292622127065735221),(807,1715937986401435752),(811,131951932645510),(812,3547447),(814,9150584977886995841144),(819,3547457),(820,1153058409375137878),(821,3318085),(823,3252551),(824,3318087),(825,4464580473187998277652),(826,126035018231867610875183154),(827,130568490055422470280331314),(828,14610298737421724516418),(829,140204444549345),(830,3285353),(831,3318109),(832,92368775725188),(833,11437553318590417379366),(835,999917328601890950),(837,1026900988382969956),(839,2150173131189928875084353894891550),(841,80273342496840),(843,864771401797632064),(844,1134987379439861884),(845,1143994578694602878),(846,3416421),(847,3449189),(850,3383655),(852,3449191),(853,127008022913159),(857,16711688264),(858,103364831715461),(859,2271899778577775274351287710793772),(861,11363937525265336819765),(862,963850593599782998),(866,3481969),(867,819735405523927094),(870,1035908187637710950),(871,1008886589873487968),(873,299617157098853693286259228704),(874,314473344264642967556124311583),(877,4686036011203080978492),(878,140752588628001),(881,314474553374993101358751350844),(882,1441221704109490207),(884,314474553374993096960435986461),(885,1117012568181407864),(890,3137845),(891,14020088513050473963580),(894,2056325),(897,11363685274753373151252),(899,1013428127551193233),(900,1396180210076278806),(905,123159664599136),(908,126458199482470),(909,125358687854692),(911,945899833727092297571810943031),(927,299617156655956188533887336477),(943,139100301787282),(947,37783212016539602115731488),(949,11363649242107861958661),(951,9408979023553500029150),(952,309520675531379683284700364822),(953,131956831363177),(954,136902083084340),(956,1153060606586691772),(958,314473646274736963220564008998),(961,2531777676972748915800324392997263833619170441431098130498),(962,896315842521899142),(964,1031433728222838918),(965,131956697145449),(967,122060220457095),(969,122060220211335),(971,1724945185656176744),(976,136904097587362),(977,299617157098853693286393544736),(983,876598),(984,7748766872050815147554488925601854),(991,1085494519158989007),(992,1040455223410417811),(998,1013431975908974737),(999,15369216133),(1005,77078097834466849771413710),(1006,1139547611097530583),(1013,108203399286036679835312166),(1019,4259615217133407037068699517697311712884391967),(1026,299617157098894247123717963793),(1032,5192928284428498061084938158391454),(1035,1787969188669833225),(1037,1135012671898681519),(1038,114852565098911131977130029),(1039,421967749342159459622661963987299036446724),(1040,1376377),(1041,7748506940007999210808676367319134),(1042,13208949690512576405571),(1045,1116972980930379896),(1046,16710672405),(1047,1153054010859307215),(1049,756691059061342340),(1055,4686036011203483729982),(1072,11363649248705133256724),(1083,1720444882952634419),(1085,9298194926832661831741),(1087,14093884491595489198127),(1089,9408695262138332397718),(1090,14610298723676822274079),(1092,15089733919010300411908),(1099,139105000063037),(1100,14093884498194169839678),(1102,2353039321721917269672125079879748),(1104,3383607),(1105,3416445),(1106,115463853326544816277217311),(1107,1013428127551512736),(1109,2072724),(1110,11437512784544503603222),(1111,11437553318590417379350),(1112,140204713124076),(1113,1153061709319897316),(1114,111225861422538290866479152),(1116,3383679),(1117,3137917),(1119,2535603292889062664220725840937040),(1121,134702322122872),(1122,1157564209166024768),(1124,140754468921580),(1126,1121513966301528118),(1127,9150310206077084893214),(1128,136903559659574),(1130,1008926177124515936),(1131,4686022490505305563183),(1132,140754200477928),(1133,140202833617055),(1134,140204713124072),(1135,3121461),(1136,140202162659535),(1137,2548021),(1138,77380661420849022000488638),(1139,1116972980930379849),(1140,2576175538828136249009048058765332),(1141,14093884496543291547703),(1142,3137857),(1143,140204712927420),(1144,314474552304843223513463783446),(1145,14130714927699797540944),(1146,13245271212161739063376),(1147,1153045213624901777),(1149,819741998432395327),(1150,3416373),(1151,11843381719552337100862),(1152,77380587633871627583594724),(1153,11437512784544503578655),(1154,1139531116677685405),(1155,1139534415481462938),(1156,9408965501208202059959),(1158,1040445326731427912),(1159,26296534932603932728795168),(1160,2039956),(1161,1351813),(1162,11400650854583918886972),(1163,309521886338902304169849552916),(1165,16710697014),(1166,122060220588179),(1167,933445177517486532621052477519),(1168,314474553190408538990575878175),(1169,16980254925),(1170,9076897086833690108082),(1171,11474437830878757224508),(1172,9445881522749001547998),(1174,115457101795695841719476255),(1175,15385147574505182167100),(1176,1126021967331451037),(1177,11437512784544503603238),(1178,9335160520960953245874),(1179,14020097521899197399100),(1180,1153058410315186405),(1181,136903560536150),(1182,8855464076159572877366),(1184,287221736446443471758726266900),(1185,864795044384989340),(1186,37783433354935644281241632),(1187,9445881507353287975057),(1189,1080989263283986504),(1191,111225861386506744799698991),(1192,14093884496544365289527),(1193,11474167580812160262173),(1194,127004800778294),(1195,292173496529775496914805170198),(1196,140202430685341),(1199,1396185707164516383),(1200,16980410577),(1201,287236245327382478658266857508),(1203,846764701547470995),(1204,1144050653183565944),(1205,314474553190408538988696821789),(1206,15369142405),(1208,14020088513050473963612),(1209,14020088513050473570349),(1211,1013428127618302111),(1212,1441220604597764125),(1214,77380661420849020926410911),(1215,15033172055),(1216,14093884496544566927422),(1217,767600205018338591858888204310),(1219,2150098845719558045365482201071620),(1220,9445872508951535927465),(1221,9445818456958974943392),(1222,1153045214363574432),(1223,1121522766153736407),(1224,2039829),(1227,2031703),(1229,1134992872836702269),(1230,9076870068535266394247),(1231,115461677007078480159907902),(1232,74961333834901890245099640),(1234,13577871053491706593360),(1235,11806208975238309601309),(1236,9076838537839242371207),(1237,1121522765952377038),(1238,107599010140684363347304516),(1240,14020097521898996146236),(1241,14020088509750529458235),(1242,9150553421901131186296),(1243,14093884496544902029359),(1245,107598678076773038438522948),(1246,11806488233050628382752),(1247,1482909),(1248,108312969494662),(1249,118207567093831),(1250,1026940575633998021),(1254,314472437607126708736328433696),(1255,38387859407305049750503455),(1256,314474553190408538990576066592),(1257,9076798001592090738834),(1258,1000352269977598010409483690016),(1259,13245293703768039637030),(1260,309521886338974364513270726688),(1261,127008022642823),(1262,1004420922859913246),(1263,1148554810352271575),(1264,15237582630764162039870),(1265,1896033036785582088),(1267,2072709),(1269,1693419988264484965),(1271,1148554810553671912),(1273,2031713),(1274,11437512786193771044895),(1275,130307430326404),(1276,59489565169092874325779411905010057288),(1277,11437445232199360462895),(1278,135254359990407),(1280,1396151622304055327),(1281,14020088513050138124341),(1282,131407076188294),(1283,131407277514886),(1284,2576175539736601708340871393149008),(1285,119860593524904),(1286,38388006967746293205090369),(1287,16711712916),(1288,626473226745224934262260146308),(1289,1153060609606951141),(1290,1108011966599970950),(1291,14020088505352482988085),(1293,131952670613609),(1294,1121526065091354820),(1295,99517077823622),(1297,1121527164602982497),(1298,314473646385435442613838397520),(1299,1148557009912316094),(1300,1376353),(1302,14362673225),(1303,1153060609606852813),(1307,11806208971389683367967),(1308,2039941),(1309,32702415028987521927355516848328005818250493804588),(1310,114859316620751259287593005),(1312,140754200355045),(1313,1108005919286091926),(1315,9445881516150522241214),(1317,38388007003775639509983263),(1321,135254360318102),(1322,136904097587350),(1323,16980582548),(1324,11437512784544503603231),(1326,11363757365882650009629),(1327,140203236450511),(1328,1148554808607236246),(1329,292173496603584993957834391574),(1331,14093884498192558989367),(1334,14093884498194371297374),(1335,115457101795695841719599151),(1336,139103523578049),(1338,135254830145671),(1339,9150598490336890331256),(1340,136904097587335),(1341,2393557084698662332589892580884502),(1342,1139543212245655721),(1343,15975452360722967076886),(1344,9187577559523157352663),(1346,9335137996365948010660),(1349,1139543212782297220),(1351,633902378359608698477062373582),(1352,79169669570593),(1353,11363757332347545362452),(1354,93091568047714663261249556),(1355,138003609215111),(1356,1108009218089869447),(1357,1441187619047702557),(1358,11363739317949035880468),(1359,15348222528170928521238),(1361,111225344864161882049978405),(1362,11806488200064943972400),(1363,140202833830042),(1365,16376438989),(1366,14093884494345342009395),(1367,115457101795695838296924199),(1368,1148554810553598177),(1370,1121524411662123080),(1371,126456051982423),(1372,8080394567646874599564),(1373,13245334264205454065726),(1374,6247705149970195563058398654267396),(1376,9150666049822886010953),(1377,119860593524808),(1378,1008892084880941089),(1380,1013428127618293917),(1381,109413554995334),(1382,810733704968315012),(1383,139103724535895),(1384,1139547611433074913),(1385,16979828883),(1388,125358352932996),(1389,11363716799951167463444),(1390,96725429056282854917668884),(1391,3210026235790281318431),(1392,1835095),(1393,981897982156251268),(1394,125908712800453),(1395,9224371949235441213587),(1396,134705074331846),(1397,16980410572),(1398,136349106503689),(1399,1148554809278390470),(1404,9445872513350589284580),(1406,17046683745),(1407,134155788304590),(1408,139103590629582),(1409,131956831748201),(1410,9445818456958437687455),(1414,1035947775090065607),(1416,9445872506201817268374),(1417,819742003734659205),(1418,15369715918),(1419,74357129229031411410845828),(1421,37783470270965980770877486),(1422,1121530463808970977),(1423,1098977275595120772),(1425,269902968640626434001976442908),(1426,172881887584468717800025651669693069017118),(1427,2352920464364617543399433895665684),(1428,126457864577158),(1431,2040004)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2712254,get4 s2712254 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2712254 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x218c10c82c50ff9 0x2124101808501f6 0x14ac024802d039a 0x127407dc10502a2) (w 0xe9453a89c0839b 0x2904572841d0b7a 0x287420484611446 0xbac2ca84851296)) (q (w 0x1bcc308808514be 0x9cc1d7860f072e 0x1240f785510ace 0x2112100c52b005a) (w 0x4141008203872e 0x60a07dc0fb039a 0x60e295837d0136 0x172a0e6c1050405))) (q (q (w 0x1e7c23481830b7a 0x5d43a4852f010a 0x3c404d83b90d2e 0x1db4016804906fa) (w 0x7343948a390a56 0x8065728b2e8307 0xe5c47d8a3904b1 0x109414d8085076e)) (q (w 0x250210cc02d0436 0x48413582191322 0x148c01681ef0306 0x132c02480fb039a) (w 0x7362f88a408307 0x90c02285dd0d9d 0x11840e687311472 0x86c2a885290812)))) (q (q (q (w 0x90c3d44045805a 0x28e456c8402839b 0x8662f8812d165e 0xf5c38e852f0109) (w 0x8640d883b907b2 0x1240168045039a 0x29fa022c10502a2 0x7364ec86f30186)) (q (w 0x1d243ab826b063d 0xf5c04780850a5e 0x2c7448883b907b2 0xb4024852b0362) (w 0x6c6022810502a2 0x23c47586f51525 0x28e4078837d0772 0x124135802d0a56))) (q (q (w 0x1ff43bf80850aea 0x2c9a10cc10502a2 0x96404787510226 0x8642958a3906fa) (w 0x6c43bf87fd04d6 0x544291802d03de 0x60c0228049020a 0x60e49d804581f6)) (q (w 0xa6c4d881cd11d1 0x11a455880850aea 0x148c01684870f4e 0x2c74429804904d6) (w 0x1fec08288570a56 0x108a0d8c0450306 0x12bc47485af0122 0x26742a385750536))))) (q (q (q (q (w 0x2ac435e80850066 0x212c20484610f9e 0x177458e88530362 0x60c3fd826b0a56) (w 0x7bc10d82d90aa2 0x148c07d872f005a 0x124082804510ae 0x60e14c877081f7)) (q (w 0x148c2c888df1525 0x12e44798a6e8363 0x21220e6c547054e 0x20d407d8219872e) (w 0x3ee1c98045808a 0x214135829b14c5 0x14ac1218ab10ff2 0x2c42a6804903de))) (q (q (w 0xb96234802d008a 0xb94175c391106d 0x3ec3d280fb008a 0x5a426c892685cb) (w 0x2c413583a10b5a 0x6c20b4c5750a46 0x161c04241b184e6 0xd341e88210810b)) (q (w 0x6c20a1c14307fe 0xe4402241b1812a 0x1d34042872c85fb 0x9ac56f811902d2) (w 0xb940228049005a 0x90c3fc402d81f6 0x3ec3d2802d0093 0xb602280fb05d6)))) (q (q (q (w 0xb4422839702a1 0x82441b402d820a 0x154417e80fb1082 0xe4c420402d805a) (w 0xfd407588ee808b 0x44c3b881511156 0xfc42c388fb0e9a 0x152042c5d70fbe)) (q (w 0x1bcc51389830dee 0x190c30783df1142 0xa34105828f11f6 0x214396809504d2) (w 0x2c4066852503de 0x21042eb854f0482 0x152c237883908e2 0x19ec55a823b0fbe))) (q (q (w 0x175c2a780fe810b 0x161c39640fb87ae 0x11bc41c8525050e 0x3ec147823b0fbe) (w 0x19ec04288350576 0x2044127844281ff 0x2ac089877102a2 0xa3c15d80ff0e9a)) (q (w 0x21441a83d701f6 0xb1c11d87df0a96 0x2ad42eb854f07e2 0x26c2024c0490cf6) (w 0x3fe2b680859176 0x4163a983d91095 0x16b43a683d91069 0x16cc37f86590206)))))) (q (q (q (q (q (w 0x1f7c06687f90536 0x12c411d82410486 0xb441d8841108e 0x25120b4c3b90092) (w 0x29f425442098aea 0x196437f8a6702a2 0x90405880cd115e 0x172c11d88350fbe)) (q (w 0x11c41dc83f111b2 0x1fe402488470bda 0x20d20b4c1690d66 0x148c4208065031a) (w 0xb441d807f04d6 0xa6c12080cd0a56 0x8ec3ef82430ff2 0xa4a0c6c049108e))) (q (q (w 0xd9c45088410cbe 0x20d4561870b0b5a 0xfec3d089230ad2 0x6340a885e301b6) (w 0x90c3ef80cd0ff2 0x5a41f8823b0482 0x12602488470eee 0x36e20284490c99)) (q (w 0xa8437288ed0bf1 0x196437f85f882d3 0x1dc20c6c1030552 0xa6c4a042418536) (w 0x101444e424f83de 0x24f422484b10a42 0xa363f687e70fca 0x22fc373835d0f05)))) (q (q (q (w 0x12c4243844912e2 0xb962ba84050a86 0xeb41f988f50c65 0x150c2b683bf05ca) (w 0x121c2ba8449080a 0x5144b142e58962 0x1ec20a2c1d70916 0xbae37f86ad0a86)) (q (w 0xb41f582b71355 0x3c453c818a856f 0x86c3b0852b14aa 0x132c3d440f1856e) (w 0x1aca15bc3d70317 0x3c43ce42fd945a 0x3c617e82b70472 0x69e2f781a714e1))) (q (q (w 0x2c1450542b78316 0x1d0c16d827b0392 0x724505427b858e 0x1e9c096898d1316) (w 0x23f42b383930e46 0x1edc13d81030ca2 0x1e7406681ef056e 0x1acc2f78239047e)) (q (w 0x3c60c580f10f72 0x17c41c985ff0f4d 0x14fa0c5c7a50252 0x9ee016854f07a2) (w 0x3340bc818d0f6d 0x19a42a9823f08e6 0x1d843dc83930f4e 0x3c43d9802d0f5a))))) (q (q (q (q (w 0x1e740c587430be2 0x2c020bcc7a50472 0xa3c07d40cf819e 0xe4c45087a714b2) (w 0x1eb42a585670c86 0x3ee0f787a5005a 0x1c8c0e383d71459 0x33406787b701f6)) (q (w 0x2ac413d823f08e6 0x1e743d281790a9e 0xb43b0852b0472 0x62c3a185f101e2) (w 0x3c622489ac819f 0x148417288bb0611 0x33e06784ac81f7 0x24a2049c4ff0125))) (q (q (w 0x15641f385a706a6 0x62e2ef81c682f3 0x8e652c88e314b9 0x8fe2458aa30825) (w 0x39215bc09f1065 0x1b8436b86591172 0x332072c5470536 0x28406642db937e)) (q (w 0x1e7c2c6806304d6 0x262c24a8a0a80c7 0xb961b686248143 0x197a17ec5230c11) (w 0xf843ed430193c2 0x17541f643058642 0xc860ce88b4863f 0xd7608c809515b9)))) (q (q (q (w 0x332052c2050149 0x854066409d813a 0x28e05180cc842b 0x3321d0c5390199) (w 0x8f406643b78a6e 0x8ce11980cc847b 0x3320fdc1fb0199 0x814122414d829a)) (q (w 0x91e1028246848b 0x332144c2050511 0x230c06642838506 0x22e102808a877f) (w 0x33213cc2790199 0x174c066408d811a 0xf4650f80cc878f 0x206a1f6c4070199))) (q (q (w 0x2b2c06643f3840a 0x104e3c280cc880f 0xa2a211c2051285 0x814567428b840a) (w 0x11863c480cc887f 0x1d7a232c2051599 0x81458f4469840a 0x16e102805a8917)) (q (w 0x33218dc2050635 0x81411441fd83fa 0x3360b580cc840b 0xa920b5c0b30305) (w 0x1a3a0c1c3cb078a 0x16bc44c82298692 0x149c57c42a58aea 0x12b6222881e894b))))))) (q (q (q (q (q (q (w 0xee40ec836309ed 0x258447b83fb0e1a 0xa1c39783971092 0x12c4228840b0a4a) (w 0xd8e03f88570536 0xee41ac88f30965 0x130e25883ff0806 0x93c39784ef0b7d)) (q (w 0x1214261810901d6 0x91423788d91192 0x295c21c808f04b6 0x215c14d84b10436) (w 0x114412a87fb00fe 0x21243fd83631096 0x215c42482550bc6 0x15aa122c7fb00fe))) (q (q (w 0x13742418249136e 0x1b6445186e3123e 0x93441f86df0d8a 0x159419486d71172) (w 0x9262ba851b0a76 0x1faa126c51f069d 0x29d458b434f89ea 0x15644f388ab0106)) (q (w 0xa1a041c2bd07ae 0x228c0d442878532 0x9520d4c52311fa 0x20440b448387ae) (w 0xaf405388430196 0x75c442899710aa 0xb3c4bc861902e2 0x46404a81a90cc2)))) (q (q (q (w 0x2244414864308f6 0x16541d788650aea 0x9a42b3860f0de6 0x176c47240818a02) (w 0xb3c14780811116 0x46404a81a90cc2 0x16541d788650ae6 0x14042b3860f0de6)) (q (w 0xa1c3f7855b04d2 0x2062ba88910a46 0x15cc2ed84830b8d 0x188c17d884282e3) (w 0x21e40b8888b03ae 0xa1c3f7855b0102 0x6e414786a70a46 0x6a433082cf12f2))) (q (q (w 0x11ec27a8119012a 0xec42bc857709fa 0x21942ba88911052 0x183c3798595075e) (w 0x20628082690ace 0x75c157821b048d 0xb1c4be85db1116 0xb3c4bc81b9051e)) (q (w 0x46404a81a90cc2 0x1d642bc847b0ae6 0x21942ba88910102 0x183c3798595075e) (w 0x20613485010ace 0x2244040855904a9 0x53c05b40818aea 0x286c3b9874d0f16))))) (q (q (q (q (w 0xf5c2e385db035e 0x211c1cd81f90ab2 0x5c61cd88370736 0x1e2c4aa814f045d) (w 0x6bc50d877311f6 0x15641eb85c70bb6 0x211c1cd81f9051e 0x5c407a8287106e)) (q (w 0x148c04085650736 0x464167828f0db2 0x15cc04a81a90cc2 0x16541d7857509ea) (w 0x14042b3860f0de6 0x6ac3ac408184d2 0xbf436c414f9122 0x5c604a82730aca))) (q (q (w 0x1a3a0d7c5750fed 0x2c92117c3b1073e 0x20fc2b782478756 0xec436d42878db6) (w 0x88a143c26f050e 0x2a2c25542af83de 0x1fc2241c5a313ce 0x219c3ad885707f2)) (q (w 0x1d241fc83dc8987 0x1de457143dd85ea 0x9dc2f5827d069a 0x1f6425589e70252) (w 0xf743f087470ed2 0x208c22d879687bb 0xc441bc833910c6 0x290c1c588d50772)))) (q (q (q (w 0x158413b853b14a6 0x2f4118851f0a62 0x1d443f1877f106e 0x130c1ee88490ffa) (w 0xaac15381c5072a 0x2b920dac1b5053e 0x7162558a5302f6 0x2024118c39b0ff1)) (q (w 0x2a41c04277805a 0x1d61eb80748153 0x24b2155c53b14dd 0x9a453143818a76) (w 0x14042df43dd83de 0x132e14d854714c6 0x17e2267c93b0ff5 0x24ec42a4085810a))) (q (q (w 0x13663fd81f909a7 0x32a26ec5010b21 0x12643f040f981f2 0xae42e240ad815a) (w 0xf141e586148573 0x3f628480fc8933 0x2a52274c5db148d 0x119431f44f78a3e)) (q (w 0x279c15b83d10d02 0x20843da802d14ae 0x5e60bc8200856f 0x1ea40aa827515fd) (w 0x1ed42a9852b1452 0x1ea20aac2b71042 0x5542398ad1072e 0x20843da8553005a)))))) (q (q (q (q (q (w 0x3ac23441558f4a 0x120c0508215842a 0x17ec1be8a290f52 0x1ed429581550bc2) (w 0x4615b80111042 0x1d843dc83d70f41 0x20843da8a290f52 0x1ed43b087a082ab)) (q (w 0x6cc05042759042 0x18c37f85ed0cce 0x2bfc1be889908e6 0xf543a182a1079e) (w 0x14ac13a83b907b2 0x1ea43db80cf0f3e 0x5542a180111452 0x20843da802d0f5a))) (q (q (w 0x1eac03180848143 0x1d0c57f837d0542 0x1eb41ec83d5079e 0x1edc067879f005a) (w 0x28454087b302aa 0x14ac0088a290f52 0x1d843d088210f6a 0x460f688210f6a)) (q (w 0x18e14c80b307b9 0x2b6a050c54f08bd 0xa7c43f40b384ba 0x5560cb8280819f) (w 0xe1c1fd81411619 0x11fc1a484808283 0x19b44fc41978d6e 0x15f42d7860b09fa)))) (q (q (q (w 0x6dc1a741b38a86 0x263a0dbc543136e 0xdc45641ed805a 0xa6c19b40379266) (w 0x2e0058b1284bb 0x95213ac23d0021 0xf5415bc2d70872 0xe2219bc5eb069a)) (q (w 0xd2c15b89e708ca 0xd34096833707f6 0xdf418c8aeb0bd6 0x90c00842b78a62) (w 0xd2e02487a4866f 0x3563c580d50265 0x20d413e8b151586 0xf4622385eb072a))) (q (q (w 0xb402481a71605 0x69e15b83d11086 0xf46483808b1269 0xe5438d8a7d10a5) (w 0x2c0406a89c488bf 0x4422f84ab04fa 0xadc2f5845908b6 0x4206ac1a7088e)) (q (w 0x1674445887908f2 0x27dc1288457089a 0x1e4458086eb10de 0x12ac4f385cb04fa) (w 0x35422385eb0a62 0x2c0a128c2b7034e 0x21e2226c02d0486 0x222c42a8451087e))))) (q (q (q (q (w 0x35412881a7089a 0x90c2fd86ea834f 0x111c2f581e90266 0x4415b80d5034e) (w 0x9541c9804881ab 0x1baa024c4d30022 0x281c58841a7879e 0x248c24f813309ce)) (q (w 0x78c375831b08ca 0xc4413e88ab04fe 0x1e4429889e70906 0x78e02482b70bd6) (w 0x78c29380650021 0x6405240498092 0x263445581c904fe 0xb5c2f589e70906))) (q (q (w 0xadc02481f90906 0x1de412d86728093 0x22ac13e808f0422 0x35415b85eb0956) (w 0x134a024c1f90092 0x12619b8049132e 0x12413e8b0114e1 0x8f4024c2b70bd6)) (q (w 0x2c1d340658022 0x1de457540a58012 0xf7c14540d58956 0x3ac1fd836310b2) (w 0x22ac1fa896110a6 0x213406a84a908e2 0xb42f182bb094a 0x212c3fd821b10aa)))) (q (q (q (w 0x441c9839b00ca 0x153408680628393 0x129c21185a080c7 0x2abc49941e38afe) (w 0xa9c2a388a11172 0x16402b882a83d3 0x1ce0e880730022 0x2602119c2330021)) (q (w 0x12c435288b9069e 0x8de11b8010847b 0x42128c46d0021 0x624008416782ce) (w 0xe7c1e6418987ae 0x7bc04a84f684ff 0xa9e0e488348517 0x4215bc23b0021))) (q (q (w 0x4ec4c442d78576 0x284c252413b9426 0x4423885e10a22 0x1784188c5270ae2) (w 0x8621b1c01108e2 0x153c2bf883512fa 0xa6446642198b9e 0x8643a7893b0ff6)) (q (w 0x298a1d3c011051e 0x44c1d3844304b6 0x21342a580ad0e9e 0x8ec3f081ef005a) (w 0x1dec15f40ad8022 0x149c05682190b9e 0x4415d84cf0afe 0x86647985ae815b)))))))) (q (q (q (q (q (q (q (w 0x20d424e82451199 0x2b442c82d71276 0x21341b188530022 0xa9c3f040ad805a) (w 0x91409d8010848b 0x29f4008413b8bce 0xafe2338010848b 0x421b1c46f0021)) (q (w 0xd7c1b0414d829a 0x5960b2801086bf 0x19842798501125d 0x16721b0c2cf14c6) (w 0x89454943a79202 0x183c0e1422591fa 0x108e1a484a08387 0x10fe280887712a2))) (q (q (w 0x3b20dac1b514dd 0x16c445640ed8656 0x116c43c432b8a8e 0x44c3a8444388a2) (w 0x45c38e444d8242 0x4845624117823a 0x116e090870e823b 0x1ce222fc1130eb1)) (q (w 0x3c443e44678232 0x11b6449888d10e6 0xf861f083e70421 0x2bba218c4310b99) (w 0xbdc27c8319060e 0x4f2237c02d0a66 0x239a09ec2c30a66 0x1a4c171858d08de)))) (q (q (q (w 0x85424a446f8586 0x1e542f380d51156 0xb0c09e82f708de 0xe4c349413d85c6) (w 0x4210ac13d0d7a 0xe64367417f82fe 0x23c127446f842a 0x1db4135837d0242)) (q (w 0x27bc2f782bb0d36 0x8ec23886c70b96 0x14ac10a86cf0586 0x1484008847385c6) (w 0x1af423787910d16 0x11c4008447985c6 0x1e5423fc7dd08e3 0x11bc3c882c308f2))) (q (q (w 0x1b3c1c886bd05c6 0x148c4ec4479842a 0x4842ba829b0576 0x8ee11d87688577) (w 0x1754191831f15c9 0x1e643a0828f0a9e 0x121415d816b121e 0x1b3c0908529083a)) (q (w 0x90c3b6801b042a 0x148c23986bd0a92 0x11ac542869905c6 0xb0c17389c108f2) (w 0xb8c11d802d0d9a 0x20aa00dc2d70022 0x7f200dc01b08de 0xf5c1ed416b8742))))) (q (q (q (q (w 0x8562eb827a83fb 0x26aa11dc11f08b5 0x15044564243805a 0x8b604f822c84f7) (w 0x28215dc5590609 0x150415740a18a4e 0xb8e0168a8e855f 0xf92173c5211039)) (q (w 0x150401b43058a7a 0xae62ad82b8806f 0x106a18fc113146d 0x152c18e43238a3a) (w 0xf6e29d8606863b 0x1b8a1f2c53b0dd1 0x4ac0a1441b8a76 0x8e62a082388287))) (q (q (w 0x9320a2c5250289 0x6ec0db410d821a 0x6ee25c82e0836f 0x9920d4c26b0351) (w 0x13d41da424d8a76 0xb862a388a484cb 0x6fa1d3c531074d 0x14440a041bf8a86)) (q (w 0x79e0f380108283 0x421dac4630021 0x78400841eb83d6 0x77e0ef801083c3) (w 0x420bec17d0021 0x15c008405980b2 0x460b1801080af 0x189a0b1c543035d)))) (q (q (q (w 0x53421041af88ea 0x20aa22dc251076e 0x6c349839b165e 0x6e00d8b2e88c7) (w 0x15641eb8191070d 0x7764db81dc8323 0x8740fa81c1087d 0xa6c4a882e70442)) (q (w 0xe6c422443f8aea 0x11be1358a9288d7 0x51c02780390195 0x251430c86a70372) (w 0x13ec20281a913b2 0x1494135820b0a02 0x223c135814e8373 0x69e1ea81a6829f))) (q (q (w 0x11ce14d85470441 0x11c423cc52b1501 0x126c177841e893f 0x126e29a8aaa883f) (w 0xf603e803d00f1 0xecc0ed848d06b5 0x18f4300868d0c82 0x1f61d2846280f3)) (q (w 0x20020edc2b10711 0x7cc10642b184ee 0xe6c41b435b8122 0x129614c827a874b) (w 0x9ac115c2990455 0xadc3fe87e3089a 0x1ff214cc751066e 0x149414c44a7866e)))))) (q (q (q (q (q (w 0x23c1bc8ae510b6 0x14ac1f583e706fa 0xb415d877f0f42 0x27da14cc86505ae) (w 0x22c404f8379082e 0xa640a888dd1156 0xe961d288650a56 0xe94254c97f1091)) (q (w 0x134e0e8817e874b 0x27ac047842f0db1 0xed404344f38ce6 0xfac052848a810f) (w 0x15641c682b30b4e 0xc1a052c02d0a56 0xace18c837d0636 0xacc46a83e70f41))) (q (q (w 0xb415d852b0efe 0xacc15b80a48567 0x20dc1cd886505ae 0xbc23240a5874a) (w 0x29605284a88567 0x219218cc2d710c9 0x2ab448143a5894e 0x1b8436b86591172)) (q (w 0x10d438443e78552 0x2ac1f3856509de 0x104c1be43e78552 0x20dc1cd83a48827) (w 0xe240218106874b 0x12cc4e184ea820f 0x4241a344359172 0x228c45c843e868f)))) (q (q (q (w 0x1b8436c86d70cb2 0x20dc1cd8318887f 0xee455d83c08633 0x154c1c68a5505f2) (w 0x295412b89408783 0x197c05380c51172 0xa6c2a382cf14c6 0x7bc1d280a510d2)) (q (w 0x2f43a840c58632 0x129e15b886484af 0x31432880c7115d 0x11fc433826b044a) (w 0xe9418c80a510d2 0x219429583931092 0x129a063c8370736 0x129e3f188370736))) (q (q (w 0x27c23140c7818e 0x32a254ca5715a6 0x198c275861b061a 0x1d4415086e50cbe) (w 0x9a406287e3017a 0x21a4398811d012a 0x2941c988490632 0x31c4318451074a)) (q (w 0xe6c432802d10ba 0x1f8a062c0a7106e 0x9ac03f816904ae 0x285406284a910ce) (w 0xe9418c80a510d2 0x21741c988490aa6 0x20dc1cd8865005a 0x1f8a062c0c710c6))))) (q (q (q (q (w 0x2fc023c0470666 0xe4c42485530632 0x31c43184b1074a 0xb442e80a510d2) (w 0x31441b839b10ca 0x27d45218750817f 0xbac42d86590402 0x150c18c829b0782)) (q (w 0x11441d280a510d2 0xb442e80c710c6 0x2fc1c682f914a6 0x21241cd88650aa6) (w 0x2fe25388370726 0xfe01f80410719 0x1312020c26315b5 0x20ba062c2bf02ca))) (q (q (w 0xbd43ef40c787aa 0xe120b2c065023b 0x95e2ac83d70b36 0x842186cad906f5) (w 0x2e20b6c3c302da 0xc6615e89090dfa 0x6400a800f08c5 0xdb425184e6801f)) (q (w 0x6654c813e802b 0x17fa09fc495001d 0x263409f41298252 0x28141c3413f9316) (w 0x15642e385c9152e 0x1840358210870b 0x1c02030c03d00f6 0x1f9a035c12b024a)))) (q (q (q (w 0x3a03dc53d0a82 0x79c00a43a586da 0x14542e182b903fa 0x13042ab8167087a) (w 0x275200ac5db057e 0x5bc00741e7800e 0x7ec49241fd8b0a 0x171c2c2800e83f7)) (q (w 0xf5c2ac85db09d2 0xf0e13189b28573 0x15e02b80590585 0x1663f884a50eb5) (w 0xb0e0a6825102fd 0x5c006801308c5 0x1f3c2178710801b 0x79a009c7cd013e))) (q (q (w 0x25c04880c902ba 0x183c135846f063a 0x20f442287df0cce 0xe6c37088411076) (w 0xbe41c580a70aca 0xd4c3b7851f0ee6 0x15641c38a75060e 0x1d200bc07b05b2)) (q (w 0x8c42ef838505aa 0xe1c53a8307002e 0x5e1cc80a50ab2 0x1cb437b814902ed) (w 0x72c00982650c52 0xa3c30788a30d4a 0x1b6436b81d703b2 0x159436987a30dc2))))))) (q (q (q (q (q (q (w 0x1d3429e826b0226 0xe6c420883b108a 0x1ebc0c8801d0462 0x86c48e80b9017a) (w 0xe64052876f002e 0x1dcc17c838b0a3e 0x29d418383531652 0x2fa009c559070e)) (q (w 0x4c20340178732 0x342ac838714ea 0xdfc35d84208027 0xc4a00ec3b515ca) (w 0x742c283a90116 0x7620485350ab2 0x1f7a03ac00d0105 0x2564116407b8736))) (q (q (w 0x3402c873b04b2 0xdd420a800a80b3 0xdec1fe833515b2 0x5c0b782bd003a) (w 0x1594370860f0026 0x7628f807b0a82 0x96427980870e65 0x342a0871d0e6e)) (q (w 0x4940c287568107 0x23c041801d00d6 0x27d402c846f04d6 0xaf405382770516) (w 0x5c009816f00ea 0x1b8430786590cce 0x147c03d85410aca 0xde419a83fa803b)))) (q (q (q (w 0x177c2e3816d0a16 0x196413d828f003a 0x1ec2a085650dc2 0x29c00985590a3e) (w 0x84200ec017057a 0x1e2c24d808700fa 0x5c2cd816f003a 0x7fc231401d8026)) (q (w 0x2e41c788830606 0x5fa02cc1670ab2 0x269c0e8828f0862 0x6a4396866112f2) (w 0xdec047809f0052 0xbc0b9850b05d2 0x1d344a5883904d6 0x21c489839b108a))) (q (q (w 0xfe405c827700ea 0x5c15e8387046e 0x7400981670ab2 0x17040ff821e8053) (w 0x1640e7843d08c6 0x21c29a84090172 0x59c01484470f16 0x4e0098559003a)) (q (w 0x15642cd8413070d 0x4c00b800d0742 0x7605782ae8027 0x95a014c00d0311) (w 0x5c014c02905be 0xf5c00b40138026 0x43c3a440138026 0x84202cc1170e52))))) (q (q (q (q (w 0x5241ad406b920a 0x11dc4a887ae80fb 0x7c4266408388f6 0xe601c80b48117) (w 0x27ca052c3b90655 0xe5c42040bd88fe 0xce44588afc8193 0x43c1f08afc821f)) (q (w 0x43e00687a1165e 0x20e41e0829b1235 0xfbc05d83971076 0x16a401683f105de) (w 0x1d341a8806a822f 0x1f7c25880930666 0x45c15b83971076 0x3240878553005a))) (q (q (w 0x2f43d08b2f0952 0x211a035c00d13e6 0x255a05ec87d08a2 0x7bc11580ab09da) (w 0x210a064c09504d2 0x13bc127410f8886 0x285208bc2690b7e 0x244451c84650636)) (q (w 0x27cc0b6c02d0aa6 0x2ac179406b80d6 0x5de18084c882e7 0x9040bb80970775) (w 0x9ac14d8547049e 0x52a0bbc1210a46 0xe5c3a64189856e 0x1134291826b0456)))) (q (q (q (w 0x2444047818907e2 0x6461cb89dc8313 0x8ec0c8824f0519 0x5f415b80e906be) (w 0xe342e58ad90086 0xf8c05d85f715ca 0x62407a83eb07d2 0xb41f88657007e)) (q (w 0x28e43d082c70aa6 0x24440478b2f05d2 0x10e006852304d6 0x1c7411582b70e4d) (w 0x1cca02cc2c700b2 0xf8c39e8ae501fe 0x1cdc02c83eb07d2 0x2cbc01680430e6a))) (q (q (w 0x244404787a10772 0xebc006852304d6 0x8c23e40438406 0xa04237829103ae) (w 0x183c26482d313f6 0x148c13586670cb2 0x152c0b9402383de 0x10c4f9405983de)) (q (w 0x134c169404380d6 0x6c330803f13fa 0x11bc04d812111fa 0xadc39e80310fe6) (w 0x244451c89df011e 0x10c13584710aa6 0x52a00dc3af13e6 0xadc0478121049e)))))) (q (q (q (q (q (w 0x23ac11286f88063 0x9ac01889108087 0x80c4f9801b0a46 0xfa4107401b80d6) (w 0x173c51783e08063 0xe9c006857f0142 0x2172035c57f0b9e 0x16c42d409b822a)) (q (w 0x16d402c87e28143 0x21a442f8863056e 0xc4568844d0ea2 0x3a61dc855306c6) (w 0xa541e080b9008d 0x217c43184b1028a 0x3a402d80a110d2 0x244451c865700d6))) (q (q (w 0x26c2a987a1165e 0x19fc23f800d005a 0x37400d858d053a 0x6ac0188750808f) (w 0xee4291826b10b6 0x26e0d581048063 0x10a050c1ed0749 0xadc43487e30aea)) (q (w 0x14ac4ef83b91502 0x34238826b0f42 0x21a407f80308087 0xb442e88630532) (w 0xc61dc815104d6 0xee4291826b0135 0x3a60d587568137 0x3a407f81ab0ea9)))) (q (q (q (w 0xee4291826b0136 0x1a8c30781b88137 0x1d7423684870226 0x21cc4438831108e) (w 0x26c43e888d017a 0xf3c1eb83d915ca 0xba4047803107aa 0xe0c3d08b2f1222)) (q (w 0xc60068151005a 0xfec470814105c5 0x26e2eb821507ae 0x11c0a880430061) (w 0x114c21a40318036 0xb3a021c29b1142 0xdbc007404791fe 0x5a43a340bd86d2))) (q (q (w 0xb404d40e9856e 0xfec0c980a08137 0x26e2eb83d70136 0x4fa018c03102d9) (w 0x22ac24185e701d6 0x11c19884988143 0x1d6422f82a102ae 0x15d413588291102)) (q (w 0x151c2da8a6281ff 0x29c1dc81ef0536 0x276c53a87ef08be 0x222c0c3867f02ea) (w 0x2b4c050829d08c6 0x374440858d13ce 0x157400d803110ca 0xbe4322886e820b))))) (q (q (q (q (w 0xcf43ac81c50772 0x15841fc80b90cba 0x222c03a889113ce 0x25dc48283248173) (w 0x134408ac10908be 0xa6c32f82930e2e 0x21e405c87ef0086 0x222c33f81050886)) (q (w 0x28414e8891027a 0x1d44f384ab15a6 0x210c06e88810b1a 0x416018801b10ca) (w 0x1bac00c85111261 0xf64564836d06ce 0x374212854301fe 0x414447801b10ca))) (q (q (w 0x12642d940198062 0xdf4286859f095e 0x197c4a088b9011e 0x55c37284fb0662) (w 0x1d6422f80ff0542 0x220435583f902ce 0x5bc291826b1052 0x4f600d803110ca)) (q (w 0xbc116850b1261 0x151c07f83d9016e 0xafc0b7813d0fde 0x219406e801910f2) (w 0xc4082888f0036 0x15842f44019801a 0x89423182ef0fde 0x14d43e785dd06f2)))) (q (q (q (w 0x824330848710de 0x1c5c08f81d9030a 0x6444585f5042e 0x6c43282c70b52) (w 0xc4082888f04d6 0x1be03780728033 0x35c270805f07e6 0xd6456c802b12b2)) (q (w 0x1f34095870714ee 0x198436181850e2e 0x21bc5608487085e 0xdf41bd850b0a6a) (w 0x166c01486571116 0x9ac00c889107ae 0xb1c4218105111e 0x66018801b10ca))) (q (q (w 0x17e0bd851107a5 0x1ce4478523029d 0xa840d584ed1399 0xf5c1ec88910eb2) (w 0x25423382690772 0xfe43f740d78e72 0x1ce400d8865058a 0x3a07fc0310032)) (q (w 0x179c172827d018e 0x198c05389e2820b 0x1d642b086e50716 0x9a416280ff0fde) (w 0x219406b809508ce 0xc400c87390036 0x25044448316823f 0x1d6403982a10796))))))))) (q (q (q (q (q (q (q (q (w 0x47c07f8053009e 0xec401488431122 0x41444785230756 0x119c13488291102) (w 0x6406b8739012a 0x1ce018801b10ca 0x45a09ec2b306f9 0x1f043f788790962)) (q (w 0x254233846907f2 0x247423441178e72 0x45c3ac80c90fde 0x6406b873908ce) (w 0x1cc445801b10ca 0x7cc40b40c98062 0xa8442186791282 0x3fc0a787590796))) (q (q (w 0x148c1d583b1023e 0x20a444080c9111e 0x1ce404a846704d2 0x32601885a90032) (w 0x183c00f804f0261 0xe8c0eb81d50196 0x16444a286190de6 0x2b0424380810352)) (q (w 0x29c09e853510de 0x223c29182bd1086 0x222c064889100ea 0x2194233809500e6) (w 0x9a441488810036 0x6601880190e72 0x6419b84e30ff9 0x150c25882188037)))) (q (q (q (w 0x1ce19b84e28063 0x32632b896d08c5 0x82a07fc9f310c9 0x194453d88fd01be) (w 0x151c08180ab0552 0x3fa06fc09503de 0x8dc3f7401b8036 0x26a40438462823f)) (q (w 0xbd43f741318aba 0x634467414180ca 0x1fbc3438879114e 0x197418d84e50712) (w 0xfc4017837d027a 0x644048141111e 0xf5458a41458036 0x37c08f414b879e))) (q (q (w 0xee41ec87590216 0x20240a0888f0a46 0xc3c06540df8032 0x1d64281810b0822) (w 0x183c34f83f90ace 0x1bcc37687ef0c3e 0x29c24386f70362 0x142429a838b10de)) (q (w 0x15d429180df028a 0x1ce44218273012a 0x644048141111e 0x122c1c540df8036) (w 0x157404385350296 0x210c06f810f1582 0x2c32043c88b0036 0x6343ac89a107a6))))) (q (q (q (q (w 0x29d454b855d10f2 0x197432b82ef0fde 0x14d43e7837d06f2 0x11040c040df9116) (w 0x1b0c30788a3147a 0x12dc34484db0d92 0x43e24386150766 0x21e40b7822d016d)) (q (w 0x341ce839f144a 0x34c4538ae8828b 0x27e1fe809f005e 0x26d44d0805f1619) (w 0x43c193809f016e 0xfe43f781cd028a 0x15d4414888107e2 0x4b41fe835901ba))) (q (q (w 0x20240a0888f090e 0x17e006888b0032 0x28f4220807100f1 0x228c362832706ea) (w 0x1954087816f11fa 0x40c1cf88790ca2 0x1fbc0e6852f031a 0x121c02f8759046e)) (q (w 0xd6406f886f1582 0x20a444083f107fa 0x504447888b0aea 0x64404812d01ba) (w 0x14bc08f405f9086 0x1c61dc83d90eb2 0x20240a0888f00be 0x6c44880870032)))) (q (q (q (w 0x14d4232830c80bf 0x236c1fd813d0016 0x177c1eb82bd0632 0x71c00d80191012) (w 0x202402f83d70bbe 0x1972005c01b0032 0xf2c311405f8f9e 0x21e06f83fc80f3)) (q (w 0xdf409e831b0d0d 0x22411b80c081a7 0x142c1c58a750752 0xdb437580d30a12) (w 0x17cc09483fb018e 0x2c00c88090036 0x306096813e8113 0x202400d85f30112))) (q (q (w 0x2244038800b0032 0x644048141111e 0x2c00d80290036 0x16a038c3370017) (w 0x544044cad106c6 0x2c04d855307e2 0xadc3ec40d38036 0x43e00687a081bf)) (q (w 0xf643a4818d01bd 0x200440380d3021e 0xb400c8071101a 0x127c00d800b0136) (w 0x28ea005c01b0016 0x47a00cc54b096a 0x6e379860f1526 0x1c629189151525)))))) (q (q (q (q (q (w 0x34e13182710c6d 0x37e135852313a1 0x22442ba8071023d 0x223c13980950016) (w 0xaf20a2c0ff0282 0x1ce429a8145027a 0x6c2ca413d81fe 0x2c09e886f090e)) (q (w 0x1ce413980951116 0x6e07f8141111e 0x582043c14b010d 0x22b41118a090066) (w 0x18c405783590cae 0x96c06989770056 0x1c40f4876b0eb2 0x22040f785470206))) (q (q (w 0x2b042ba85231052 0x196437384871086 0x21bc18486f30c1e 0x2c44580ff010e) (w 0x2b6419a809e8067 0x23c1ec897706f6 0x1fbc08180330eb2 0xc243798659046e)) (q (w 0x223c005808710de 0x3fc096888b0282 0xf5c0c540338036 0x6c07f80331122) (w 0x340ca401b9012 0x21e00682788067 0x118204fc00d0509 0x342cb40d3801a)))) (q (q (q (w 0x2de00680b6825b 0x5209ec00d0345 0xa4448400d801a 0x9cc0388575002b) (w 0x223c0058739012a 0x6c07f88090282 0x6c07f85f30182 0x6e404811f1012)) (q (w 0x151c0b981170eb1 0x1ce4134846701fe 0x224208bc1ef0036 0x3fc08b811f80ea) (w 0x279c23281c4828b 0x5143f785611156 0x3420a2c88b01fe 0x174001805301f2))) (q (q (w 0x18ac01089170102 0x18ec31b86130c42 0x25e416781d50496 0x198407080e30236) (w 0xbf43b3861d0c1a 0x51444785230c96 0x210c440800b0816 0x9a404a84671116)) (q (w 0xe2a010c01b0e72 0x14c44f3848b01ae 0x1584029c01b01fe 0x3fc08f81170fde) (w 0x1d6402780f880bb 0x1fbc30783f9028e 0x276437981d501c2 0x251430e860d00e2))))) (q (q (q (q (w 0x121c3258081142e 0x21bc292805d111e 0x119c04a82690042 0x20a4440800b0e72) (w 0x222c421801b01fe 0xd644d288968043 0x1c5c08a87cd059e 0x10c32f86c10526)) (q (w 0xa6c43c84430962 0x29d454b87ef0aba 0x52c448865700be 0x222c00d80751156) (w 0x13e421802101fe 0x225c2b980a5152d 0x22ac047824f0156 0x21e202ec01b0542))) (q (q (w 0x1743f781870172 0x2b64564875908be 0x12ac569865713ee 0x149407f88ab13ce) (w 0x13c010801b10de 0x1c2027c0ff023e 0x195c3f7859b12d2 0x52c1be805f011e)) (q (w 0x6c135800b0a6a 0x39c037405d81fe 0xf4c55384e107e6 0x3c1ac802b15ce) (w 0x89c3e6865703fa 0x17d41eb82570b36 0x1c5c09582170e0e 0x1bbc33386c5030a)))) (q (q (q (w 0x2b042438a170de6 0x223c135805d10de 0x2c4458021009e 0x210c00d82c701fe) (w 0xae0a581048043 0x1d62027c02101fe 0xb1449087ef07f2 0x9a423380ff0016)) (q (w 0x54291801b0e72 0x13c00ac88f01fe 0x1444508404f8042 0x14c402989e70956) (w 0x84027801501fe 0x1fbc2ba8070802b 0xa432e808f1122 0x14d43e7814b06fa))) (q (q (w 0x6c13580ff0016 0x8407f80a1111e 0x28407f404f802a 0x22bc06180de80a7) (w 0x1d641fc87ef08de 0x199c32c860f0dca 0xa444889370de6 0x6c13580ff0016)) (q (w 0x21bc2928053111e 0x560108015009e 0x6e5298a4315fd 0x9a4021865f04b9) (w 0x12a405d801a8043 0x10e1b189388053 0xa629385530051 0x13e228845710d5))))))) (q (q (q (q (q (q (w 0x802029c5cf02f1 0x17601682bb14c2 0xcdc39680210ff1 0x54016883b0052) (w 0x2ec1e0405f9082 0x1cb402f84a91072 0x24c14d80210e9a 0x2104016883b0962)) (q (w 0x8600a83370ff2 0xa405383dd0e59 0x1d3422488390036 0x1f7c049829b0042) (w 0xcdc3fc8121056e 0x20ec2a184b10aa6 0x542938841005a 0xcdc2fb4021872e))) (q (q (w 0x211407d88390086 0x2c1c188470042 0x20f440783f10aa6 0x210400a802d1076) (w 0xcfc58d4021872e 0xa5c50b85930486 0x16453186f313ba 0x1f7c0f7854b0046)) (q (w 0x203c02e82b7014e 0x16a4016883b107a 0x1fe413581210a46 0x8c48d4029866e) (w 0xa44a585950de6 0xcdc3fc812104d6 0xb441d883d101e 0x8403588451082)))) (q (q (q (w 0x861cb80150016 0x27d4053801b0ea1 0xbe41758659115e 0xa6c22884b10666) (w 0x1f8c42e88690a96 0x10c15b8ad1118a 0x149c2a9802d06c6 0x6c02d80be8037)) (q (w 0x8e2a980888037 0x6e011801b10c5 0xaec2e780531165 0x54010802d0036) (w 0x8e1ec810e8037 0xac4406818d0e92 0x8940618a9e8053 0x151c06f829b00e2))) (q (q (w 0x14e13581ef0aea 0x27ec17d8b1b142d 0x13f432886a70de6 0x11bc03882fd0c1e) (w 0x16e2a5826b03de 0xa4029887d1322 0x3a2014c52b005a 0x1fcc3ec826b0046)) (q (w 0x17dc16c80290fce 0xb40218337056e 0x141c50440238aa6 0x121c18484b10a86) (w 0x13c3ff880d1002 0x16c41680da8053 0xa4029887d10e6 0xb410d82d9066e))))) (q (q (q (q (w 0x1d5202dc52b0a46 0x1f9c24383f902ae 0x17642e887d10d6 0x18d450683f90ea5) (w 0x15b41dc838705f2 0x24dc0b486e71172 0x183c04781b880bf 0x1d743798a0f0226)) (q (w 0x36c1fc8a1705d2 0x20c443987f3090e 0x9ac02e806d00be 0x16c3d783370052) (w 0x154c0168023009e 0x1d5a011c1510a46 0x1bcc1fc86670dca 0x9ac02989370fda))) (q (q (w 0x218c4468337100e 0x14ac0a885230046 0x8c04d80be8047 0x5400580210036) (w 0x6c1a588368037 0x5200dc021002a 0x11e43fe402180e6 0x6c0108471066e)) (q (w 0x11c44ef4021802a 0x211402987de8047 0x14c3f14029908e 0xa2027c86902a2) (w 0x14ac23f82b7072e 0x2a0415b804e8053 0xa4238852b08fe 0x1f9c1fc87548053)))) (q (q (q (w 0x2c014404f90ba 0x8c010801b002a 0x26c2005c0150036 0x56139856711be) (w 0xa2200dc00b04a9 0x2ae40778589035a 0x2c8c2c840219262 0x74a011c575126e)) (q (w 0x1c31b8295097a 0x1e02680510bfa 0xa644781411011 0x2fc00583910939) (w 0x14615b801a809b 0x14e00d800b099d 0x6c029833702a5 0x1c3405e894680b7))) (q (q (w 0x175c10a874f030a 0x23f442c822b0cc2 0x544549807f0a46 0x2c056884d0fc2) (w 0x9a41f8801b005a 0x78a02ec119012a 0xa3c14d88470a9e 0xe4c3ef80b107ba)) (q (w 0xfc40a885270bc6 0x17455b8119058e 0x6c016804d00b6 0x1ae1c9883a80bf) (w 0x260c50180431295 0x1bcc2a785d707be 0x183c423874d1142 0x2a4c03f80630c86)))))) (q (q (q (q (q (w 0x1ac1c987df0162 0x6c016805d00be 0x16c04a8269009a 0x116022885280bb) (w 0x146028800b00ba 0x2c39683930e5d 0x2b442b405180a2 0x27c0ef817e80bb)) (q (w 0xe4402e405f86c6 0x18e05f801b0016 0x1ae06a80eb07e9 0xdd420c805700bd) (w 0xd342018a2f165e 0x3ac00885111192 0x1ac21c809f0086 0x22ac32b8ad30bc6))) (q (q (w 0x18c00d805500a2 0x1d3c08880588023 0x21642eb85870286 0xb4005884d00fe) (w 0x9ac028804d0036 0x161c42340438022 0xe4c41d874d00fe 0xcdc016804315be)) (q (w 0x9ac00d8051009a 0x2342008c01100b6 0x246a021c01b0016 0x6c00880430726) (w 0x4400580448023 0x5dc1d680de8023 0x213c40988d10242 0x2c029801b00ba)))) (q (q (q (w 0xb3c36e8a668087 0xa6c11286610df2 0x17b446c85550fc2 0x11c429580431092) (w 0x6c02e826b0022 0x2162021c00b00a6 0x44238804313de 0x2e00d800b0a56)) (q (w 0x1942021c31100a9 0x11613585ad044a 0x6c00884710085 0x1144234043809a) (w 0x44238852b13de 0x2c1c9801b00b6 0xe4c3ef40438086 0x6c15b80430016))) (q (q (w 0x10c2f68ae08087 0x2e00580110036 0x72008c371001d 0xb6400586370b1e) (w 0xdc2c7401b8436 0x147c1ab820a803b 0x6640cf40438016 0x1c9c1fc871c808b)) (q (w 0x26dc1a1868e809b 0xa940dd82ad14da 0x5c4020848d0756 0x14ec28f809507ca) (w 0x81a028c5750016 0x14e00582130642 0xee214803b0855 0x116258804500a5))))) (q (q (q (q (w 0xab2029c39b0015 0x1042198517037a 0x82a02ac00b0a3e 0x166005851f09ba) (w 0x16e4f38ad3030d 0x1761ec86b5016d 0x12ac4f3812d0389 0x6d401d405f8ac2)) (q (w 0x12c429e85010a06 0xf643e0813080c7 0xd9418a82b480d7 0x48c09f406d8c72) (w 0x1be1f882b10be6 0x147c2208b230785 0x4c43440738016 0x17cc060407f9092))) (q (q (w 0x13405084c28103 0xdc4c38042809b 0x7bc0df829b08e6 0xde04880970016) (w 0x10e4278013110d 0x166138870300b1 0x19cc370819b0385 0x226005851f0aca)) (q (w 0x24e005851f0165 0x2c28f81551549 0x984105409b84ce 0x27e005851f03e2) (w 0x2c14d801d0d05 0x1cb402d87de803b 0xaac1cc80ec80b7 0xa7c4e784df0686)))) (q (q (q (w 0x147c4a784b9019e 0x472052c1d50016 0x14c15888450092 0x1260058399017e) (w 0x14c23487c10e99 0x158c06e8255015b 0x2c60058399017e 0x2c402dc05b04a9)) (q (w 0x2c26a80530ac6 0x43426a805a8163 0x2c02985630162 0x1964049801d00b7) (w 0x14ec2b286e10c1e 0x29409a800b0a3e 0x1b5c36f88b90d8a 0x2c28f853b0aca))) (q (q (w 0x3640098254803b 0x12441d8845003a 0x76029800b0ac6 0x2963fc82370fbd) (w 0x2c642980131119 0x28412d86e50159 0x2fc02988410906 0x199c12a800b0732)) (q (w 0x158c29d85650dc2 0x4ea056c00b0a3e 0x3640588013001a 0x12441d8845015a) (w 0x2c00e8399017e 0x2544024400d80a6 0x15042b286d71172 0x11ec23b87af0086)))))))) (q (q (q (q (q (q (w 0x36005851f001a 0x157420483d115c9 0x4ba00ec5310956 0x4fc09983d903d6) (w 0x2bac2f381050142 0x72021c4470f16 0x2c0b7804300be 0x20ec42282c7003b)) (q (w 0x2c1cc80bf0092 0x36029880f001a 0x20d202fc3990015 0x2c1ca8053001a) (w 0x740478088801b 0xe6405f80651156 0x14c00988470a76 0x16c05640898016))) (q (q (w 0x2fc02482f5003a 0x211c04487df0732 0x3441d800b0026 0x36029884500a6) (w 0x3438c80530409 0x59441b400d8016 0xe4065401d8ff2 0xec30185ab000e)) (q (w 0x18c0db829503ba 0xb3c280850303e6 0x13dc086809f0e7e 0x9a408c828b06ba) (w 0x183c30f8667012a 0x22e404186a50dc2 0x14f428f85650dae 0x13f41aa40078016)))) (q (q (q (w 0x20c4a881b30b66 0x179c30b40398536 0x2fc024c99f1082 0x29c12d80390962) (w 0x26c01b8a9d037e 0x1b7c0f7829b115e 0x1b8430786590cce 0x22e41c180830d4a)) (q (w 0x14f428f85650dae 0xbfa01bc00b003a 0xe601d842d0976 0x2d4150823d0091) (w 0x7c12d80cb014e 0x183c30f820d0416 0x159436b88b90dc2 0xe0c005853d0a3e))) (q (q (w 0xe200fc0010006 0x182c317863b0ce2 0x12602688408073 0x7c08982cb047a) (w 0x57c01c85030416 0x18ec30186a50002 0x20c370860f0126 0x159436b88b90706)) (q (w 0x2c00e853d0a3e 0x210412d8482803f 0x2af40a48063040e 0x1a943008629003e) (w 0x24c36b88b90106 0x1594370860f003a 0x7e005853d0a3e 0x84c02289cf0091))))) (q (q (q (q (w 0x1b8430780bf003e 0x147c2b286df0d8a 0x1c01b800b0a7a 0x1e09a801d0706) (w 0xc9c17684970609 0x179c13e80c7001e 0x12c400080bf1082 0xec01c866b0d72)) (q (w 0x24c430863b0c7a 0x20c35286e10c1e 0x159436b88b90706 0x2c00e853d0a3e) (w 0xdc0038135080a 0x6029800d00be 0x27e41e6866f0d21 0x13f42bd8429068a))) (q (q (w 0xa7c2d785b3139e 0x22e435284bd036e 0x14f428f85650dae 0x741c180010016) (w 0x6006805300be 0x2c003c3951069 0x10a000c0530002 0xb1c05f88410056)) (q (w 0x113c029805f003a 0x7e006800b0002 0x1c6c1ca824510a5 0x112c227801f0e26) (w 0x3402f800b0002 0x211a000c053101e 0x2c003800d8026 0x2112000c0530002)))) (q (q (q (w 0x20d2000c00100a6 0x183c02c400d801a 0x7e36c88a30dc2 0xde0058a5d00a1) (w 0xe600180050035 0x18dc09c86770c72 0x22e40f484450c7a 0x123c26b83ab1142)) (q (w 0x19cc03886430c1e 0x9cc52e81b1002a 0x15d4005853b0a3e 0x1ac41c401583de) (w 0x32a01dc8350e9a 0x6c05782af006a 0x12e432c861f0c6e 0x1dac4f582490dc2))) (q (q (w 0x9c401d848708aa 0x203c28f8041153a 0x2c41d81ef0a76 0x20ec22a803a8037) (w 0x14c005805f017e 0x1cb402e874c806b 0x183c00d8109106a 0x159433986e104b6)) (q (w 0x147c00a883b006a 0x2c000853b00a6 0x213200ac05f017e 0x1a5413f401b809e) (w 0x22e4156863d1132 0x1b5c00f84b904c6 0xf6c124891f0836 0xec243845513d6)))))) (w 0x203c28f80150036 0x14c00685750a76 0x17c05f800b0002 0x2b))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1015861),(3,14362288200),(5,983093),(6,69277353427016),(7,14631420108),(8,1085487370991157393),(9,17114521721),(10,279806489176238865592963285012),(11,1835129),(12,32702359277124525600797663009032324197346728927276),(14,139094663954496),(15,1697925782552551444),(16,5111716931693436549965376409206837),(17,517250301749847984589461162467229849583644),(18,881448370804924729788666781701),(19,128450877253388956818538501),(20,1117016410968490048),(21,1139543212245655767),(22,2040039),(23,1998981),(24,314473646385435442613838282814),(25,12483674284),(26,4169437094700097380382),(27,19185078967262415266412456747500881941978547822220770910912541),(28,6287809451250094802254640426876947),(29,8523409126951324549150),(30,7674638256168252833927),(31,135254359744647),(33,76472970819351033399943273),(35,314473646569839811512922243104),(41,598069),(42,19084584039674593738643556593301972979410235882771879041417236),(43,131951194415241),(47,794677),(48,4868318109604165922084120947654791),(50,139103321989175),(54,66469452851755254770851382626550964242),(55,72846082634944576347160604),(56,37783433282875301598502932),(57,63140865363456266290670448475032166428),(58,140204712927447),(60,21103644603739337658778825546034151455),(61,12214804534),(62,762659320064721131470978179076),(63,1008875593884500054),(64,1085491219684401309),(66,38388006967746293205024828),(67,139100905914420),(69,35061247124809444355211284),(70,968361341596360756),(76,1396180759832092691),(78,10000425012),(81,10000310324),(82,4832362550),(84,767611684758568444479169257478),(91,1040453574142976132),(94,123709689569425),(95,1835104),(98,1108018014988288175),(100,1080989815187587206),(102,1085494519158644788),(105,125907437142068),(106,140754468765884),(108,17046683769),(114,13909417049207180025878),(120,13134644792563942072388),(121,846764701413154949),(126,1103508367442895054),(127,16644833400),(128,5152281742740121750094793346826382),(129,1396185707164639263),(130,1139543211977195735),(131,69521425950588288814538902),(134,38387859353240412939870237),(145,869283245211238428),(148,1153045214094958751),(155,87971467526205),(156,224307217989731),(157,9335137992516650319958),(158,9445818460806795747517),(159,1153054010859249824),(165,125909182701783),(166,15369281588),(168,138555176222816),(171,4686036004053637832735),(177,63473212974265539158703144723340951583),(181,103365100068916),(191,1044931881714614408),(192,1806001728584532012),(193,314468810017930061362114166815),(199,126459139006569),(203,285857938220870061722431707456769164950692345787301932),(210,7896071240446439505981),(211,9150598493086072537208),(213,314471832295536066892524675092),(215,34894767858756870447681648983888226573354873077804),(216,4612235516959246426141),(228,9335079445721493610551),(237,7261652348470038079608838326902882),(240,16174686383),(242,14093884498194371043399),(244,15237582629110666403887),(245,16174686353),(251,216060880781411),(252,1753209),(253,9076897086833690107956),(259,1387141674136010772),(270,1396149973036613654),(276,2251609938311388875172779078991902),(279,20771337607270500553677534112361201693),(281,1499188),(282,37783285587324972227100694),(284,37783396254276416444817437),(287,7464808182514804135206361469042733),(291,11602063193991935350354824634216382410221104119837),(292,2576175541247758991868556340953154),(294,7646782895130054720405976321114141),(295,314471831225602389870454767636),(296,16175145189),(297,1842008532686258180),(298,2031830),(314,1581108),(321,139100905775156),(323,11602063207603230047492104238926142863872901759005),(329,11806488226453558583313),(338,4259615217133325877717608864581077478777798686),(339,9335079445721493717047),(344,12885737536),(348,9408924968811555815614),(350,140202833797270),(352,14020088509750731038780),(353,8892362064610836152372),(356,108505778346419773397311553),(358,172884214037719771400932070998304895778876),(360,11806488200064608370720),(363,2039860),(364,1491011),(365,1286196),(366,13208440776058102145091),(368,14094708658023879335967),(371,14020088513049668362285),(376,13758529669),(379,125358017388676),(381,108203214796074095909396553),(399,1441187618577842207),(401,1032480380771010924905849700397),(404,933444573054567718107344601165),(406,14020088513050675093573),(407,3969690555134157295794631275832246199942234148),(419,467989998578756787108546355262),(423,13208422760010325221414),(432,2535593386949125638319018499899414),(443,1801489334743490578),(448,115457101795697490986917919),(464,2007092),(474,15638257893),(475,16443547700),(478,2576145827362085644315750748782624),(479,134698496884788),(483,1204276),(484,38388006967746293205024816),(499,38387859416315550157430815),(502,1089588),(508,123709488029855),(512,11437553347727475490847),(525,38388007003782237519675452),(527,1085495068914720932),(529,33854018585813373099032620),(537,4686036011203685048382),(538,1022603457747123634779745738814),(539,14093884496544566927454),(543,62642445476904501538289544504690532374),(545,1117019159009239113),(557,1085493419445878836),(559,1116979577060073505),(561,9798992004),(563,1116978477548445729),(565,16912449657),(576,14093884494345342033979),(577,139104395993276),(580,279807395833728110513388732462),(591,136905372737751),(592,33854018585804027250196524),(597,2072772),(598,34896808379662800849669149034555489482536300724228),(607,8855464081656862548032),(611,15053034108739421585474),(613,314470017836872967925283397654),(620,14362001472),(626,127008492937366),(651,940927521831035346569444827156),(663,4686035996356385349663),(695,4686036011203080994878),(714,1711436585126035516),(717,140202833797255),(735,38387896273750158593155101),(756,1108009217821343879),(764,14093884498193834369086),(765,140754468872411),(775,3547445),(785,262470492037476332793191841836),(789,3252517),(790,3186983),(795,1783483730447679532),(796,1787978535861379090),(798,1842030525603495980),(807,1715937986401435752),(812,3547447),(819,3547457),(825,4464580473187998277652),(826,126035018231867610875183154),(827,130568490055422470280331314),(830,3285353),(839,2150173131189928875084353894891550),(846,3416421),(850,3383655),(852,3449191),(866,3481969),(874,314473344264642967556124311583),(882,1441221704109490207),(911,945899833727092297571810943031),(953,131956831363177),(954,136902083084340),(958,314473646274736963220564008998),(967,122060220457095),(969,122060220211335),(977,299617157098853693286393544736),(991,1085494519158989007),(1026,299617157098894247123717963793),(1039,421967749342159459622661963987299036446724),(1042,13208949690512576405571),(1045,1116972980930379896),(1055,4686036011203483729982),(1085,9298194926832661831741),(1104,3383607),(1105,3416445),(1109,2072724),(1116,3383679),(1124,140754468921580),(1131,4686022490505305563183),(1144,314474552304843223513463783446),(1150,3416373),(1154,1139531116677685405),(1158,1040445326731427912),(1168,314474553190408538990575878175),(1189,1080989263283986504),(1193,11474167580812160262173),(1199,1396185707164516383),(1203,846764701547470995),(1205,314474553190408538988696821789),(1206,15369142405),(1209,14020088513050473570349),(1216,14093884496544566927422),(1227,2031703),(1229,1134992872836702269),(1230,9076870068535266394247),(1240,14020097521898996146236),(1242,9150553421901131186296),(1243,14093884496544902029359),(1245,107598678076773038438522948),(1246,11806488233050628382752),(1256,314474553190408538990576066592),(1257,9076798001592090738834),(1259,13245293703768039637030),(1260,309521886338974364513270726688),(1267,2072709),(1269,1693419988264484965),(1273,2031713),(1275,130307430326404),(1280,1396151622304055327),(1286,38388006967746293205090369),(1317,38388007003775639509983263),(1326,11363757365882650009629),(1331,14093884498192558989367),(1338,135254830145671),(1352,79169669570593),(1355,138003609215111),(1357,1441187619047702557),(1358,11363739317949035880468),(1380,1013428127618293917),(1388,125358352932996),(1394,125908712800453),(1397,16980410572),(1398,136349106503689),(1428,126457864577158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2712254 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x19dc1bb80050151 0x1abc33e81f70c5a 0x1b2002c45d0d62 0x60433b86bf0072) (w 0x124c206863d0c6e 0x7a415282a3000a 0xcc41d588a11172 0x19cc03886430c1e)) (q (w 0x147c1398a5d0362 0x15d4005853b101e 0x1bc41a400583de 0x6e02f80bf00a6) (w 0x210400d80050149 0x17c0068001002a 0x26c2002c00b00a6 0x20dc01d8123026e))) (q (q (w 0x3441d87f90e5a 0xd4327800b00a6 0x23c04a801b1082 0x147c006853b000a) (w 0x17c000800b00a6 0x32405d8106800b 0x1d344a5812312ce 0x96c41a87f90e5a)) (q (w 0x13542128a9d002b 0x10cc14786e10c1e 0x22e42ba84370772 0x1a9416e84b10492) (w 0x14f428f85650dae 0xb0200dc00b089e 0x1540f2868f002a 0xca414783b90036)))) (q (q (q (w 0x10dc16e80370492 0x10942ba84b10866 0x1b84307801f09aa 0x22e435286d91146) (w 0x159436f86c50dae 0x2c29e851f089e 0x1cb200ac00b001a 0x4a200dc7f90102)) (q (w 0x7e3fc874d0be6 0xd642080bf106a 0x235c2564015802a 0x22e4370865903de) (w 0xb744b980a50dae 0x24404b85750962 0x14c000805f002a 0x1b5c35286d91146))) (q (q (w 0x14f428f844f0aca 0x3401a800b000a 0x1602f80530016 0x5619684911375) (w 0x20f400583950009 0xc03e400580a6 0x4e431586750c72 0x1cc22a863d0c6e)) (q (w 0x1bfc4b985650702 0xf2c47e88a30dae 0x19444508659078a 0xaa4081852f0472) (w 0x2c29d851f03de 0x17c00080a50aea 0xe029880f000a 0x8e405f801b1069))))) (q (q (q (q (w 0x2104052800b0552 0x402980030037 0x10da001c00500be 0x22e44b988250306) (w 0x1b5c19488a30d4a 0x113c21985650db2 0x14ec28f84d50962 0xc00d85750016)) (q (w 0x1402f800100a6 0x136400980d88007 0x14c41e800b0006 0x2a001c00b072a) (w 0xf2c0114005872a 0x11d402388a3078a 0x1b940ab82a10cc2 0x254135851f0226))) (q (q (w 0x4e2ba800b0a76 0x84178890d001d 0x2dc2ae8387024a 0x20ec3a6872d07b2) (w 0x3e0478053106a 0x203c00780130019 0x42c680530016 0x1400182c700be)) (q (w 0xd9c07e400f812a 0x4941ff837d0bea 0x1d3439683d91592 0x158c2d48013106a) (w 0x17c000858d0016 0x2540478003058e 0x14407800f084a 0x2c029800d00a6)))) (q (q (q (w 0x3e02f80bf000a 0xf2c451880f0045 0x6ac3308475078a 0x2c28f86e502ae) (w 0xdcc548401384d6 0xffc3ef85f5049e 0x2b2409283d907f2 0x4c41a874d0e5a)) (q (w 0x1634005851f0ac6 0x4e2d4826b058e 0x81c28b840f035d 0xf1445c88fd1146) (w 0x197c33083310116 0xa840d5810d1242 0x9ac28f86e502ae 0x4642ba800b0a76))) (q (q (w 0x1d341fc87de8037 0x464127801b106a 0x2c28f880f0026 0x3c135805f00a6) (w 0x2fc0008003000a 0x14c002800d00be 0x29c27240018016 0xcc00081fa8007)) (q (w 0x1efc062845b15ca 0xedc2ae8409019a 0x413a40058002 0x3e05384348017) (w 0x12c414d86d701ca 0x11ac01580168027 0x2ec35481da8037 0x1c7c3a684f10df6)))))) (q (q (q (q (q (w 0x12c400983e70aca 0x17a42ae883b0ee6 0x274177814b08c6 0x22ac255801d13ce) (w 0x342a08399002e 0x4420846b072a 0x8ca00dc39b0036 0x8e03d80218002)) (q (w 0x1e1cd80070036 0x223c00dc00105ad 0x28c4b64033800e 0xde00d89f2806b) (w 0x105c0bf81d10779 0xe6000814d090a 0xb3c265800f0cbd 0x12c401c85a504b6))) (q (q (w 0xa6c2ae88790886 0x22442f48a970232 0x1e3c177888b1012 0x20ac0a587390f26) (w 0xac0328075013a 0x22ac4f382db0956 0x210c3f7803710ca 0x1c1db80210036)) (q (w 0x6c12a80010066 0x1a3c450895e800f 0xeac1d884270cbe 0x1e8c54d80470976) (w 0x266c08c85bf13a2 0x15d414d883b0e5a 0x3441e800505b6 0x86c16c858d106a)))) (q (q (q (w 0xfc42a080070a36 0x2c3fc400f8002 0xd2007c841001e 0xe6c007402b8002) (w 0x1e8a007c395002e 0x4644ec85bf09ae 0x146c2c6829b1336 0x5e39685750a82)) (q (w 0xb6c00b82750ff1 0xe6c0008007001a 0x2802007c00f072a 0x7ac161401792a6) (w 0xce000804b15da 0x165201ac00f01fd 0x144c20e8485045e 0xedc05380ab0716))) (q (q (w 0xfc410d82d9000e 0x68401340378002 0xcc174808f033a 0xde41be819704a6) (w 0xec4263815902ba 0x23c41b0821d0756 0x22e44518099006e 0x197c33086651142)) (q (w 0xb3c02384bb097a 0x102c2ba829b0b7e 0x69c44082d9076e 0x119c0a68251083e) (w 0x86c005880904de 0xd416d8739000e 0x222c00288790a96 0x9e000800f10aa))))) (q (q (q (q (w 0x20ac594813d02d5 0xae42ac859b070e 0x69c01388910bb6 0x222c128841f000a) (w 0x215401a802b029a 0x10ea002c001001e 0xed42ae899d01a6 0x12bc25888790812)) (q (w 0x1c13785750b7e 0x1e00082db0e72 0xf5c2cd80d3070d 0xd400388910ab2) (w 0x4002800f10aa 0x1413a8808800b 0x164cb8001001e 0xe6c003c2db0e59))) (q (q (w 0x4003400f8002 0x84002807a800f 0xae01087ee804f 0xb6a002c027000a) (w 0xb5c00240278002 0x404e40058002 0xd600080a28067 0xa0a01bc0010741)) (q (w 0x41df40398002 0x10600080868077 0xf1a022c0010119 0x41f640498002) (w 0x600087748097 0x20fc12f826d0845 0x2022026c2cd0ade 0x6c445404f8016)))) (q (q (q (w 0x14e2a3840080a3 0x223a02ac0670201 0x275c1a7405982a2 0x16e2a3877d0a02) (w 0x219200ec01d1089 0x154030405d80fe 0x2f407984630176 0x11402b89050072)) (q (w 0x4201cc12707b2 0x1fba008c07706d6 0x2fa022c53b0a8e 0xd4231405593e6) (w 0xcec01e40338066 0x1400482f715b2 0xd600d80548013 0xf6002839b1071))) (q (q (w 0xb8202ac01b10dd 0x127c43740578772 0x212c4368035007a 0x1402a8395000a) (w 0x4fc021834680bf 0xb1c2f3813b0906 0x147400a4043800a 0x18631180158896)) (q (w 0x26dc1a483c5009a 0xa8436a883f0ade 0x26f436b88b90d3a 0x228c17386e10cce) (w 0x14ec28e85650db2 0x58a026c05f0aea 0x10fc110801503ea 0x1b8432c804d01ee))))))) (q (q (q (q (q (q (w 0x1b6445182e70d3a 0x22e4533829b0aea 0x17c28e85650dae 0x1244e940158a76) (w 0xd4021846a8093 0xa6c02f851d0a76 0xa1c00740438436 0x20fc23b801507e2)) (q (w 0xd414d821b05b2 0x10fc001887a801f 0xee4013800f059a 0x159441f856f08ee) (w 0xa6c02f851d0a76 0xe2c6821b05b2 0xee41be8a750065 0x266c08c855d008e))) (q (q (w 0xdc0138007031e 0x16342ba800308b2 0x14ec02f829b0086 0x72001c023000a) (w 0xd4003c3f10736 0x184250400f8006 0x70428181f50646 0x14c23b83cb078a)) (q (w 0xb641f38a4b12be 0x1a7437086590436 0x14742b286d91146 0x562ba853b00be) (w 0x7a00ec0270e51 0xc01a80150736 0x2c158400f801e 0xc02f800f0896)))) (q (q (q (w 0xc1cd80a4801f 0x2102001c1f9001e 0x2da001c0030736 0x42007c3d90096) (w 0x78403488c9007e 0x27dc19d8033025e 0x4fc57585fb0082 0x120c4f384ab1156)) (q (w 0x3d400285e7004e 0x461f8805900ca 0x443ac83d90209 0xc1f880590036) (w 0x44044011806a 0x4400d802a8003 0x6c42a40118006 0x7e0078758802b))) (q (q (w 0x4600180110029 0xeac24981c100f1 0x5c2df80470762 0x9bc4e8801793b2) (w 0x2ac11a80270e72 0x14842ba875908be 0x86c16c854700be 0xa6c00880031102)) (q (w 0x21e41d882468047 0x3c4e885bf008e 0x9c39c846704de 0xd41f8802301ea) (w 0xb642a385210aea 0x17c00188810436 0xc027829b0022 0xc0158035093e))))) (q (q (q (q (w 0x5a008c035093e 0x15d4137896b046a 0xaa4055810b0a42 0xec41d58228802f) (w 0xa6c4e885bf008e 0xd41f8846704de 0x1ce441488810aea 0x52011c7ef008a)) (q (w 0x142008c0030022 0x210a001c0110006 0xa008c7ef0392 0xa9a001c01b132e) (w 0x4c41d4015800a 0x1d32009c0030736 0x3c1cd804900ae 0x1964009855d006a))) (q (q (w 0x27ac36b88b90dc2 0xc022803d08aa 0xfdc54b401380f6 0x27dc06a80090b4a) (w 0x22ac4f384ab0066 0x260e8825b000a 0x16401d831f0dca 0xa4c38b803507e2)) (q (w 0xb42015c0030fde 0x1ce42338a9b0012 0x1c5c01587590072 0xb1c26a85a90526) (w 0xd41f880590076 0x263f780030536 0xcbc2448025103d 0x1404277857b047e)))) (q (q (q (w 0x26417d89810902 0x1a9445c869d0d8a 0x197c33086651142 0x101402d815b0012) (w 0x11416c80030962 0x1fbc14d888110de 0x7a004c0051086 0x2443c80350056)) (q (w 0x15c3ac401f8026 0x1fbc01a800f0092 0x197c45088b90aba 0x4c0048879003e) (w 0x2422b88428013 0x14009886f0006 0x1ce400b80228013 0x1fbc440804505b2))) (q (q (w 0x9c002886f0a42 0x6c01080090026 0xd400a88568013 0x4ac1ff400f8012) (w 0x106c1dc870d034a 0x17d422a856f100a 0x135401a85a910aa 0x163414d8547058e)) (q (w 0xc00784870a42 0x4e00280091096 0x1a7400c830b01e1 0x75c37c825f0682) (w 0xf242fc80850062 0x11242028a0d0592 0x4c016884d0962 0xc0078575090e)))))) (q (q (q (w 0xa6c004884f1096 0x8400487e1000a 0xa401a80070013 0x1e00d80350012) (w 0x12fc2b2824d0039 0x2426a87ff1006 0x146c29d82d90006 0x1e0058005000e)) (q (w 0x1c00580090001 0x1e1ca80018042 0x42004c00500aa 0x1c00083830036) (w 0x2762000c005006a 0x9c39c846704de 0x15d400d87ef0536 0x402c84870a42))) (q (q (w 0xc01a83f1000e 0x1c02740018012 0x6010801b0002 0xe000839b0019) (w 0xaf4024802f1369 0x1741eb8559006e 0xc448885513e6 0x6c01089970002)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h44 h64 h76 h92 h100 h105 h106 h110
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2712254 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4072,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u121 Z1280 121),(R Z2486 u108 108),Z3325⟩,⟨⟨Z429,Z4156,Z429,Z429⟩,Z1544,(R u101 (R u85 Z2745 85) 101),Z3703⟩,⟨Z772,Z1808,(R u57 Z2925 57),Z3897⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R u106 (R Z2168 u105 105) 106) u110 110),(R u121 Z3137 121),Z4001⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4090,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1364 u28 28),Z2591,Z3447⟩,⟨(R u106 Z504 106),Z1563,Z2794,Z3780⟩,⟨(R u12 Z796 12),(R u101 Z1895 101),(R u57 Z2951 57),Z3942⟩,⟨(R u21 Z1086 21),(R u37 Z2287 37),(R Z3207 u110 110),(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4110 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u92 Z1435 92),Z2644,Z3545⟩,⟨(R Z559 u76 76),Z1600,Z2837,Z3826⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1959 37),(R u57 Z3003 57),Z3962⟩,⟨(R u21 Z1142 21),Z2392,Z3252,Z4037⟩⟩,⟨⟨⟨Z288,Z4136,Z288,Z288⟩,Z1506,Z2675,Z3615⟩,⟨Z694,(R u37 (R u1 Z1678 1) 37),(R Z2885 u64 64),Z3864⟩,⟨(R Z959 u20 20),Z2029,(R u121 Z3041 121),(R Z3982 u20 20)⟩,⟨Z1215,Z2420,Z3301,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4076,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1310 u28 28),(R u121 Z2516 121),Z3331⟩,⟨⟨(R u65 Z443 65),Z4161,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1548,Z2765,Z3746⟩,⟨Z777,(R Z1815 u100 100),(R u121 Z2930 121),Z3904⟩,⟨(R u85 Z1064 85),(R (R Z2218 u105 105) u108 108),(R u121 Z3150 121),Z4008⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4097,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u92 Z1370 92),Z2615,Z3488⟩,⟨(R u12 Z515 12),Z1572,Z2799,Z3787⟩,⟨Z813,(R u37 Z1907 37),(R u121 Z2974 121),Z3946⟩,⟨(R u85 Z1108 85),(R (R Z2325 u105 105) u110 110),Z3211,(R Z4025 u20 20)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4124,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1449 21),Z2648,Z3568⟩,⟨(R u44 (R u12 Z578 12) 44),Z1608,Z2842,Z3832⟩,⟨(R Z906 u20 20),(R u37 Z1972 37),(R u57 Z3013 57),Z3966⟩,⟨(R u85 Z1156 85),Z2401,Z3261,Z4042⟩⟩,⟨⟨⟨Z332,Z4140,Z332,Z332⟩,Z1512,Z2682,Z3620⟩,⟨Z708,Z1712,Z2910,Z3874⟩,⟨Z972,Z2046,(R u92 Z3087 92),Z3986⟩,⟨Z1226,Z2426,Z3305,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4080 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u92 Z1317 92),Z2562,Z3341⟩,⟨⟨(R u12 Z462 12),Z4166,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1554,Z2770,Z3753⟩,⟨(R u12 Z782 12),Z1841,(R u121 Z2935 121),Z3910⟩,⟨(R u85 Z1069 85),(R u44 (R u12 Z2230 12) 44),(R Z3180 u64 64),Z4012⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4101,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u92 Z1421 92),Z2626,Z3501⟩,⟨(R u12 Z522 12),Z1583,Z2811,Z3794⟩,⟨Z830,(R u37 Z1913 37),(R u121 (R u106 Z2978 106) 121),Z3952⟩,⟨(R u85 Z1112 85),Z2349,(R Z3234 u64 64),(R Z4029 u20 20)⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4128,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1481 85),Z2653,Z3574⟩,⟨(R Z644 u5 5),(R (R Z1631 u28 28) u64 64),Z2855,Z3840⟩,⟨Z927,(R u101 Z1995 101),(R u121 Z3027 121),Z3972⟩,⟨Z1182,Z2411,Z3293,Z4046⟩⟩,⟨⟨⟨Z353,Z4146,Z353,Z353⟩,Z1518,Z2691,Z3649⟩,⟨(R Z721 u110 110),(R u106 Z1756 106),(R u57 Z2916 57),Z3878⟩,⟨(R u92 Z1017 92),Z2053,(R Z3099 u108 108),Z3991⟩,⟨(R u57 Z1242 57),Z2435,Z3309,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4086,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1339,Z2586,Z3433⟩,⟨Z491,Z1559,Z2790,Z3767⟩,⟨(R u12 Z789 12),(R u101 Z1889 101),(R u121 (R Z2945 u105 105) 121),Z3916⟩,⟨(R u21 Z1078 21),(R u44 (R u12 Z2242 12) 44),Z3186,Z4016⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4106 u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u92 Z1427 92),Z2639,Z3522⟩,⟨Z554,Z1592,Z2815,Z3817⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1937 101),(R u121 (R u106 Z2982 106) 121),Z3958⟩,⟨(R u21 Z1131 21),Z2382,Z3240,(R Z4033 u20 20)⟩⟩,⟨⟨⟨Z179,Z4132,Z179,Z179⟩,(R u85 Z1493 85),Z2661,Z3579⟩,⟨Z657,Z1659,Z2863,Z3859⟩,⟨Z936,Z2011,(R u121 Z3037 121),Z3978⟩,⟨Z1202,Z2415,Z3297,Z4050⟩⟩,⟨⟨⟨Z403,Z4151,Z403,Z403⟩,Z1533,(R u37 (R u21 Z2719 21) 37),Z3665⟩,⟨Z736,Z1765,(R u57 Z2921 57),Z3882⟩,⟨(R u92 Z1029 92),(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u110 110),(R u57 Z3112 57),Z3997⟩,⟨(R u121 Z1265 121),Z2481,Z3317,(R Z4067 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4073,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1282,(R (R Z2487 u108 108) u110 110),Z3326⟩,⟨⟨(R u65 Z434 65),Z4157,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1545,(R u101 (R u85 Z2746 85) 101),Z3722⟩,⟨Z773,Z1811,(R u57 Z2927 57),Z3901⟩,⟨(R u85 Z1060 85),Z2170,(R u121 Z3138 121),Z4002⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4092,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1365 u28 28),Z2593,Z3456⟩,⟨(R u106 Z505 106),Z1566,Z2795,Z3783⟩,⟨Z806,(R u101 Z1898 101),(R u57 Z2953 57),(R Z3943 u20 20)⟩,⟨(R u85 Z1104 85),(R u37 Z2296 37),(R Z3208 u110 110),(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4111 u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u92 Z1438 92),Z2645,Z3563⟩,⟨(R u12 Z566 12),Z1601,Z2838,Z3827⟩,⟨Z883,(R u37 Z1960 37),(R u57 Z3010 57),(R Z3963 u20 20)⟩,⟨(R u21 Z1143 21),Z2394,Z3258,(R Z4038 u100 100)⟩⟩,⟨⟨⟨Z289,Z4137,Z289,Z289⟩,Z1507,Z2677,Z3616⟩,⟨Z697,(R u101 (R u65 Z1692 65) 101),Z2887,Z3866⟩,⟨Z968,Z2030,Z3052,Z3983⟩,⟨Z1217,Z2421,Z3302,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4077,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1311 u28 28),Z2541,Z3334⟩,⟨⟨(R u65 Z449 65),Z4162,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1549,Z2766,Z3747⟩,⟨(R u12 Z778 12),Z1819,(R u121 Z2931 121),(R Z3906 u100 100)⟩,⟨(R u85 Z1065 85),(R (R Z2219 u105 105) u108 108),Z3155,Z4009⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4098,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u92 Z1373 92),Z2616,Z3491⟩,⟨(R u12 Z518 12),Z1573,Z2802,Z3789⟩,⟨Z818,(R u37 Z1908 37),(R u121 (R u106 Z2975 106) 121),Z3948⟩,⟨(R u85 Z1109 85),Z2339,Z3231,(R Z4026 u20 20)⟩⟩,⟨⟨⟨Z141,Z4125,Z141,Z141⟩,(R u21 Z1461 21),Z2649,Z3569⟩,⟨(R (R u12 Z586 12) u28 28),Z1609,Z2849,Z3833⟩,⟨Z922,(R u101 Z1985 101),(R u57 Z3014 57),Z3967⟩,⟨(R u85 Z1157 85),Z2402,Z3262,Z4043⟩⟩,⟨⟨⟨Z333,Z4141,Z333,Z333⟩,Z1513,Z2684,Z3639⟩,⟨Z709,Z1724,Z2911,Z3875⟩,⟨Z980,Z2047,(R u92 Z3091 92),Z3987⟩,⟨Z1227,Z2427,Z3306,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4083,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u92 Z1325 92),Z2563,Z3378⟩,⟨⟨Z465,Z4167,Z465,Z465⟩,Z1556,Z2771,Z3756⟩,⟨(R u12 Z783 12),(R u37 Z1875 37),(R u121 Z2936 121),Z3911⟩,⟨(R u85 Z1073 85),(R u44 (R u12 Z2232 12) 44),(R Z3181 u64 64),Z4013⟩⟩,⟨⟨⟨Z88,Z4102,Z88,Z88⟩,(R u92 Z1422 92),Z2630,Z3517⟩,⟨Z531,Z1586,Z2812,Z3797⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1915 37),(R u121 Z2979 121),Z3953⟩,⟨Z1128,(R Z2351 u42 42),(R Z3235 u64 64),(R Z4030 u20 20)⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4129,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u85 Z1487 85),Z2655,Z3575⟩,⟨Z645,(R (R Z1632 u28 28) u64 64),Z2856,Z3841⟩,⟨Z929,(R u101 Z1996 101),(R u121 Z3028 121),Z3973⟩,⟨Z1190,Z2412,Z3294,Z4047⟩⟩,⟨⟨⟨Z400,Z4147,Z400,Z400⟩,Z1519,(R Z2696 u100 100),Z3652⟩,⟨(R Z723 u110 110),Z1757,(R u57 Z2918 57),Z3879⟩,⟨(R u92 Z1020 92),Z2057,Z3105,Z3992⟩,⟨(R u57 Z1245 57),Z2437,Z3310,Z4064⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4087,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1341,Z2588,Z3434⟩,⟨(R u106 Z492 106),Z1560,Z2791,Z3774⟩,⟨Z791,(R u101 Z1890 101),(R u57 Z2947 57),Z3917⟩,⟨(R u21 Z1081 21),(R u44 (R u12 Z2243 12) 44),Z3188,(R Z4017 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4107 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u92 Z1429 92),Z2641,Z3524⟩,⟨Z556,Z1595,Z2823,Z3820⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1938 101),(R u57 Z3000 57),Z3959⟩,⟨(R u21 Z1133 21),Z2385,Z3242,Z4034⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4133,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,Z1500,Z2664,Z3608⟩,⟨(R Z665 u69 69),(R u37 (R u1 Z1666 1) 37),(R Z2880 u64 64),Z3860⟩,⟨Z954,Z2023,(R u121 Z3038 121),Z3979⟩,⟨(R Z1203 u20 20),Z2416,Z3298,Z4051⟩⟩,⟨⟨⟨Z404,Z4152,Z404,Z404⟩,Z1536,(R u37 (R u21 Z2720 21) 37),Z3668⟩,⟨Z747,Z1771,(R u57 Z2922 57),Z3883⟩,⟨(R u92 Z1030 92),(R (R (R u106 (R Z2165 u105 105) 106) u108 108) u110 110),(R u57 Z3117 57),Z3998⟩,⟨(R u121 Z1268 121),(R (R Z2482 u108 108) u110 110),Z3318,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4074,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1288,(R u57 Z2490 57),Z3327⟩,⟨⟨(R u65 Z437 65),Z4159,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1546,Z2753,Z3724⟩,⟨Z774,(R Z1813 u100 100),(R u57 Z2928 57),Z3902⟩,⟨(R u85 Z1061 85),Z2196,(R u121 Z3143 121),Z4003⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4095,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1366 u28 28),Z2594,Z3465⟩,⟨(R Z506 u76 76),Z1569,Z2796,Z3784⟩,⟨Z807,(R u101 (R Z1904 u69 69) 101),(R u57 Z2955 57),Z3944⟩,⟨(R u85 Z1106 85),(R u101 Z2316 101),(R Z3209 u110 110),(R (R Z4022 u20 20) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4112 u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u92 (R Z1441 u76 76) 92),Z2646,Z3564⟩,⟨(R u44 (R u12 Z569 12) 44),Z1603,Z2839,Z3829⟩,⟨Z901,(R u37 Z1969 37),(R u57 Z3011 57),Z3964⟩,⟨(R u21 Z1144 21),Z2398,Z3259,Z4040⟩⟩,⟨⟨⟨Z300,Z4138,Z300,Z300⟩,Z1510,Z2678,Z3617⟩,⟨Z698,(R u101 (R u65 Z1698 65) 101),Z2907,Z3868⟩,⟨Z969,Z2031,(R (R Z3074 u28 28) u64 64),Z3984⟩,⟨Z1220,Z2424,Z3303,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4078,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1312 u28 28),Z2542,Z3337⟩,⟨⟨(R Z455 u105 105),Z4164,(R Z455 u105 105),(R Z455 u105 105)⟩,Z1552,Z2767,Z3749⟩,⟨Z780,(R u44 Z1827 44),(R u121 Z2932 121),Z3908⟩,⟨(R u85 Z1066 85),(R (R Z2220 u105 105) u108 108),Z3158,Z4010⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4099,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u92 Z1375 92),Z2618,Z3498⟩,⟨(R u12 Z519 12),Z1574,Z2803,Z3792⟩,⟨Z819,(R u37 Z1910 37),(R u121 Z2976 121),(R Z3949 u100 100)⟩,⟨(R u85 Z1110 85),Z2343,(R Z3232 u64 64),(R Z4027 u20 20)⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4126,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u21 Z1467 21),Z2650,Z3570⟩,⟨Z618,(R (R Z1628 u28 28) u64 64),Z2850,Z3835⟩,⟨Z924,(R u101 Z1986 101),(R u57 Z3015 57),(R Z3969 u100 100)⟩,⟨(R u85 Z1168 85),Z2404,Z3263,Z4044⟩⟩,⟨⟨⟨Z335,Z4144,Z335,Z335⟩,Z1515,Z2686,Z3644⟩,⟨(R Z719 u110 110),(R Z1734 u42 42),(R u57 Z2914 57),Z3876⟩,⟨Z982,Z2051,(R u92 Z3093 92),Z3988⟩,⟨Z1235,Z2428,Z3307,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4084,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u92 Z1326 92),Z2565,Z3401⟩,⟨(R u12 Z471 12),Z1557,Z2776,Z3757⟩,⟨Z785,(R u37 Z1879 37),(R u121 Z2939 121),Z3914⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u44 (R u12 Z2233 12) 44),(R Z3182 u64 64),Z4014⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4104 u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u92 Z1424 92),Z2632,Z3519⟩,⟨Z538,Z1588,Z2813,Z3810⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1932 101),(R u121 (R u106 Z2980 106) 121),Z3954⟩,⟨Z1129,(R Z2352 u42 42),(R Z3236 u64 64),(R Z4031 u20 20)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4130,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u85 Z1488 85),Z2658,Z3577⟩,⟨Z648,(R u92 Z1638 92),Z2859,Z3854⟩,⟨Z930,(R u101 Z1997 101),(R u121 Z3029 121),Z3974⟩,⟨Z1191,Z2413,Z3295,Z4048⟩⟩,⟨⟨⟨Z401,Z4149,Z401,Z401⟩,Z1520,(R u37 (R u21 Z2710 21) 37),Z3661⟩,⟨Z724,(R u106 Z1758 106),(R u57 Z2919 57),Z3880⟩,⟨(R u92 Z1023 92),(R Z2060 u100 100),(R u57 Z3106 57),(R Z3993 u100 100)⟩,⟨(R u57 Z1248 57),Z2469,Z3312,Z4065⟩⟩⟩,⟨⟨⟨⟨Z35,Z4088,Z35,Z35⟩,(R Z1362 u28 28),Z2589,Z3437⟩,⟨(R u106 Z495 106),Z1561,Z2792,Z3776⟩,⟨Z793,(R u101 Z1891 101),(R u57 Z2948 57),Z3940⟩,⟨(R u21 Z1083 21),Z2276,(R Z3205 u110 110),(R Z4018 u20 20)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4108 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u92 Z1431 92),Z2642,Z3525⟩,⟨Z557,Z1597,Z2824,Z3823⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1941 101),(R u57 Z3001 57),Z3960⟩,⟨(R u21 Z1140 21),Z2388,Z3245,Z4035⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4134,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1501,(R Z2670 u20 20),Z3610⟩,⟨Z671,(R u37 (R u1 Z1672 1) 37),(R Z2881 u64 64),Z3861⟩,⟨Z956,Z2025,(R u121 Z3039 121),Z3980⟩,⟨(R Z1205 u20 20),Z2417,Z3299,Z4052⟩⟩,⟨⟨⟨Z405,Z4153,Z405,Z405⟩,Z1541,(R u101 (R u85 Z2736 85) 101),Z3670⟩,⟨Z749,Z1773,(R u57 Z2923 57),Z3884⟩,⟨(R u92 Z1033 92),(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u110 110),(R u57 Z3118 57),Z3999⟩,⟨(R u121 Z1271 121),(R (R Z2483 u108 108) u110 110),Z3321,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4075,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1309 u28 28),Z2511,Z3328⟩,⟨⟨(R u65 Z440 65),Z4160,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1547,Z2764,Z3742⟩,⟨Z775,(R Z1814 u100 100),(R u57 Z2929 57),Z3903⟩,⟨(R u85 Z1062 85),(R (R Z2217 u105 105) u108 108),(R u121 Z3144 121),Z4004⟩⟩,⟨⟨⟨Z61,Z4096,Z61,Z61⟩,(R u92 Z1369 92),Z2601,Z3467⟩,⟨Z512,Z1571,Z2797,Z3786⟩,⟨Z812,Z1905,(R u121 Z2973 121),Z3945⟩,⟨(R u85 Z1107 85),(R u101 Z2322 101),(R Z3210 u110 110),(R Z4024 u20 20)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4113 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u92 (R Z1443 u76 76) 92),Z2647,Z3566⟩,⟨(R u44 (R u12 Z572 12) 44),Z1606,Z2840,Z3830⟩,⟨Z903,(R u37 Z1970 37),(R u57 Z3012 57),Z3965⟩,⟨Z1154,Z2399,Z3260,Z4041⟩⟩,⟨⟨⟨Z331,Z4139,Z331,Z331⟩,Z1511,Z2680,Z3619⟩,⟨Z705,(R u101 (R u65 Z1704 65) 101),Z2909,Z3873⟩,⟨Z971,Z2045,(R u92 Z3085 92),Z3985⟩,⟨Z1221,Z2425,Z3304,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4079 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1314 u28 28),Z2554,Z3339⟩,⟨⟨Z459,Z4165,Z459,Z459⟩,Z1553,Z2768,Z3752⟩,⟨Z781,(R u44 Z1833 44),(R u121 Z2934 121),Z3909⟩,⟨(R u85 Z1068 85),(R Z2222 u105 105),(R Z3179 u64 64),Z4011⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4100,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1393,Z2619,Z3500⟩,⟨(R u12 Z520 12),Z1579,Z2806,Z3793⟩,⟨(R Z824 u76 76),(R u37 Z1911 37),(R u121 Z2977 121),Z3951⟩,⟨(R u85 Z1111 85),Z2345,(R Z3233 u64 64),(R Z4028 u20 20)⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4127,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u85 Z1475 85),Z2652,Z3572⟩,⟨Z619,(R (R Z1629 u28 28) u64 64),Z2851,Z3839⟩,⟨Z925,(R u101 Z1988 101),(R u121 Z3026 121),Z3971⟩,⟨(R u85 Z1170 85),Z2409,Z3291,Z4045⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4145,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1516,Z2688,Z3645⟩,⟨(R Z720 u110 110),(R u106 Z1755 106),(R u57 Z2915 57),Z3877⟩,⟨Z983,Z2052,(R u92 Z3096 92),Z3990⟩,⟨(R u57 Z1239 57),Z2432,Z3308,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4085,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u92 Z1328 92),Z2579,Z3428⟩,⟨(R u12 Z473 12),Z1558,Z2777,Z3763⟩,⟨Z787,(R u37 (R Z1888 u5 5) 37),(R u121 Z2941 121),Z3915⟩,⟨(R u21 Z1077 21),(R u44 (R u12 Z2241 12) 44),(R Z3184 u64 64),Z4015⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4105 u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u92 Z1425 92),Z2636,Z3521⟩,⟨Z551,Z1589,Z2814,Z3816⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1934 101),(R u121 Z2981 121),Z3957⟩,⟨(R u21 Z1130 21),(R Z2355 u42 42),Z3239,(R Z4032 u20 20)⟩⟩,⟨⟨⟨Z173,Z4131,Z173,Z173⟩,(R u85 Z1490 85),Z2659,Z3578⟩,⟨Z651,(R u92 Z1644 92),Z2860,Z3858⟩,⟨Z934,(R u101 Z1998 101),(R u121 Z3036 121),Z3977⟩,⟨Z1197,Z2414,Z3296,Z4049⟩⟩,⟨⟨⟨Z402,Z4150,Z402,Z402⟩,Z1530,(R u37 (R u21 Z2716 21) 37),Z3663⟩,⟨Z731,(R Z1761 u100 100),(R u57 Z2920 57),Z3881⟩,⟨(R u92 Z1026 92),(R Z2086 u42 42),(R u57 Z3111 57),(R Z3994 u100 100)⟩,⟨(R u57 Z1251 57),Z2471,Z3314,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4089,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1363 u28 28),Z2590,Z3439⟩,⟨(R u106 Z503 106),Z1562,Z2793,Z3778⟩,⟨(R u12 Z794 12),(R u101 Z1894 101),(R u57 Z2950 57),Z3941⟩,⟨(R u21 Z1085 21),(R u37 Z2278 37),Z3206,(R Z4019 u20 20)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4109 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u92 Z1433 92),Z2643,Z3540⟩,⟨Z558,Z1599,Z2829,Z3825⟩,⟨(R u85 (R u65 Z873 65) 85),Z1958,(R u57 Z3002 57),Z3961⟩,⟨(R u21 Z1141 21),Z2390,Z3251,Z4036⟩⟩,⟨⟨⟨Z284,Z4135,Z284,Z284⟩,Z1504,Z2674,Z3614⟩,⟨Z681,(R u37 (R u1 Z1677 1) 37),(R Z2884 u64 64),Z3862⟩,⟨(R Z957 u20 20),Z2028,(R u121 Z3040 121),(R Z3981 u20 20)⟩,⟨Z1214,Z2418,Z3300,(R Z4053 u100 100)⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4155,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1542,(R u101 (R u85 Z2742 85) 101),Z3701⟩,⟨Z756,Z1787,(R u57 Z2924 57),Z3886⟩,⟨Z1038,(R (R u106 (R Z2167 u105 105) 106) u108 108),(R u121 Z3132 121),Z4000⟩,⟨(R u121 Z1277 121),(R (R Z2484 u108 108) u110 110),Z3322,Z4071⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
