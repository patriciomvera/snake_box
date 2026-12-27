import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2569932 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 109964048269376) (lf 155655) (lf 155655)) (lf 57728186064937) (lf 1679555) (lf 3490073)) (node (lf 92918464454789) (lf 62125695672361) (lf 103367511432038939215052822) (lf 3391829)) (node (lf 118208171548823) (lf 104466222637210) (lf 108203214782563847118798886) (lf 10939924496)) (node (lf 106113677910173) (lf 141300197728433) (lf 974947) (lf 139648580960286))) (node (node (node (lf 2483200005) (lf 876611) (lf 2483200005) (lf 2483200005)) (lf 1044931881915941000) (lf 5302181903) (lf 3522857)) (node (lf 918828891648401540) (lf 3691421747) (lf 69825364418639) (lf 3391845)) (node (lf 48929945346069) (lf 69823350956091) (lf 62129454243913) (lf 10200834072)) (node (lf 123708011454609) (lf 4899512325) (lf 2105577) (lf 1835171))) (node (node (node (lf 2617434119) (lf 126458199326806) (lf 2617434119) (lf 2617434119)) (lf 3288703013) (lf 1513254010252492816) (lf 3408183)) (node (lf 3556941843) (lf 11363464594523139899412) (lf 122610245099679) (lf 3441009)) (node (lf 87421711769747) (lf 106115691405495) (lf 1007723) (lf 10604478494)) (node (lf 3557072901) (lf 113812943986823) (lf 115457101795695841518534718) (lf 117659019165736))) (node (node (node (lf 40134925950983) (lf 17046683755) (lf 40134925950983) (lf 40134925950983)) (lf 7449468967) (lf 679957) (lf 3342663)) (node (lf 30238247673863) (lf 104465886920854) (lf 7047241765) (lf 3416479)) (node (lf 105014166282395) (lf 9371810785588751483038) (lf 110621361574202983892762670) (lf 17046929534)) (node (lf 127005338443943) (lf 99135754527527676485877828) (lf 3227907) (lf 1925172)))) (node (node (node (node (lf 1335429) (lf 12885778496) (lf 1335429) (lf 1335429)) (lf 89464347826474012186542088) (lf 1794255) (lf 3211553)) (node (lf 110512261111941) (lf 62126769446953) (lf 122060220711062) (lf 3539285)) (node (lf 100615985488019) (lf 4094124085) (lf 131407277777063) (lf 105562780467216)) (node (lf 106113677910161) (lf 1153027620231053472) (lf 1007699) (lf 1335348))) (node (node (node (lf 10000343173) (lf 917571) (lf 10000343173) (lf 10000343173)) (lf 10994736881380318609442) (lf 14027448519) (lf 3260715)) (node (lf 7674566190327676371080) (lf 3691405331) (lf 1576312102153994270) (lf 3539301)) (node (lf 84628054252200188107210772) (lf 35738356146207) (lf 7584161833) (lf 100065759117336)) (node (lf 417827) (lf 1630279) (lf 8523833403) (lf 1335403))) (node (node (node (lf 11208302727) (lf 139652339056726) (lf 11208302727) (lf 11208302727)) (lf 7315234853) (lf 123709085573265) (lf 3522871)) (node (lf 3556941829) (lf 34638307680295) (lf 140202699579551) (lf 3539313)) (node (lf 837756402579759250) (lf 106115691372703) (lf 7584194605) (lf 1278004)) (node (lf 30239724216359) (lf 127008023109831) (lf 140203773386943) (lf 15771959336))) (node (node (lf 22541666230281) (lf 12819226791) (lf 1531272257321074708) (lf 3457353)) (node (lf 47830836371475) (lf 35737953558569) (lf 7046996005) (lf 3539325)) (node (lf 8191075032088930599054) (lf 35738356228145) (lf 1076488969238724782) (lf 10603626526)) (node (lf 127005875364007) (lf 99135754527527676485877768) (lf 3350935) (lf 12214362166)))) (node (node (node (node (lf 1597575) (lf 13422362691) (lf 1597575) (lf 1597575)) (lf 97318121824393) (lf 1053962173398220994) (lf 3227943)) (node (lf 110512261243017) (lf 106114751783081) (lf 5973401673) (lf 3473751)) (node (lf 118208171532423) (lf 4094074925) (lf 130857454854310) (lf 117657408552976)) (node (lf 106113677893785) (lf 581699) (lf 679987) (lf 12886237248))) (node (node (node (lf 13221601413) (lf 117661166649416) (lf 13221601413) (lf 13221601413)) (lf 1925293) (lf 16040714439) (lf 3244337)) (node (lf 82814444134824463330082835) (lf 29140480991253) (lf 123710025195679) (lf 3457383)) (node (lf 720660063086346376) (lf 69823216705591) (lf 15638257833) (lf 109961363914776)) (node (lf 1351717) (lf 47833655336967) (lf 892989) (lf 17046683683))) (node (node (node (lf 11208417415) (lf 1835120) (lf 11208417415) (lf 11208417415)) (lf 11879686285) (lf 123709085524113) (lf 3375425)) (node (lf 85771907383428) (lf 93696104703966975552176150) (lf 140752589668560) (lf 3506547)) (node (lf 846764701413228692) (lf 140200686117023) (lf 62129856897103) (lf 1597596)) (node (lf 56628540153895) (lf 8486466157489704943750) (lf 1153061708313116862) (lf 12885426228))) (node (node (lf 79791760605864921497911300) (lf 16040583343) (lf 52232775720983) (lf 3195211)) (node (lf 47832447049751) (lf 35737953542169) (lf 1603338648525766692) (lf 3441023)) (node (lf 18144022437905) (lf 11806208975238779568160) (lf 62129856913457) (lf 13087522846)) (node (lf 8486322024707295297670) (lf 128107132035209) (lf 3383707) (lf 15033876534)))) (node (node (node (node (lf 1089541) (lf 1835075) (lf 1089541) (lf 1089541)) (lf 792726454291169416) (lf 6376005711) (lf 3408169)) (node (lf 95118293082253) (lf 106114751733905) (lf 1549287205854838808) (lf 3211615)) (node (lf 7895918115861830975622) (lf 103916332482716) (lf 1908841) (lf 9664593936)) (node (lf 123708011454621) (lf 1630403) (lf 8523800631) (lf 13423108168))) (node (node (node (lf 1105927) (lf 15772221512) (lf 1105927) (lf 1105927)) (lf 1532067) (lf 1712209) (lf 3473717)) (node (lf 84672462880915) (lf 33538661720085) (lf 140202833862863) (lf 3285391)) (node (lf 87971199107208) (lf 69823216672799) (lf 1925227) (lf 10201423896)) (node (lf 3557105701) (lf 98530627489893313900199942) (lf 14093884496544902529086) (lf 105564391079976))) (node (node (node (lf 13745036271623) (lf 15435956326) (lf 13745036271623) (lf 13745036271623)) (lf 3288719399) (lf 679955) (lf 3522881)) (node (lf 47830433718291) (lf 104465886920854) (lf 1153045214564843680) (lf 3187075)) (node (lf 18144022454295) (lf 140200551833775) (lf 62129856700463) (lf 15436316774)) (node (lf 88858040197222780681601030) (lf 40136939708425) (lf 141304358772929) (lf 14362001460))) (node (node (lf 92919001325703) (lf 62125695688745) (lf 103367511432038939215151174) (lf 3342667)) (node (lf 100615582834835) (lf 94905178124558541550665754) (lf 61029942616135) (lf 83572547584016)) (node (lf 1297054836638023696) (lf 106115691421873) (lf 111225344864161882050265136) (lf 126454441230366)) (node (lf 22542605918217) (lf 1044949476249747592) (lf 3375385) (lf 12214730806))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117660629778496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 89462576903014139050622984) (lf 1794253) (lf 3522841)) (node (lf 110510650499205) (lf 35737416605713) (lf 103367511432038389123694614) (lf 3424597)) (node (lf 100615582834823) (lf 1548349) (lf 108203214755541699262988326) (lf 92368640737296)) (node (lf 123705863954589) (lf 869299194305052832) (lf 974931) (lf 11274616867))) (node (node (node (lf 4630683653) (lf 1925187) (lf 4630683653) (lf 4630683653)) (lf 385069) (lf 7449862223) (lf 3162411)) (node (lf 87420906365063) (lf 3959857203) (lf 52232641437727) (lf 3424613)) (node (lf 48930482233367) (lf 35738356211759) (lf 62129454243881) (lf 10939990040)) (node (lf 1335331) (lf 565253) (lf 2097384) (lf 15435874339))) (node (node (node (lf 4764917767) (lf 14362173526) (lf 4764917767) (lf 4764917767)) (lf 4094042157) (lf 1513271052884099088) (lf 3424567)) (node (lf 29138736029701) (lf 11363464596172608667668) (lf 140202699612319) (lf 3457393)) (node (lf 102815008792731) (lf 106115691405471) (lf 1958123) (lf 1277987)) (node (lf 95119098552453) (lf 127008023060679) (lf 141304358887647) (lf 15033761832))) (node (node (node (lf 40133315338245) (lf 17047576702) (lf 40133315338245) (lf 40133315338245)) (lf 7449600047) (lf 729157) (lf 3375433)) (node (lf 47830433718279) (lf 35737953558581) (lf 7315677221) (lf 3441021)) (node (lf 105014166282391) (lf 9371806279240076607646) (lf 140203773452495) (lf 10603487262)) (node (lf 100616656707719) (lf 99135164195684672269221896) (lf 3252619) (lf 917556)))) (node (node (node (node (lf 1597573) (lf 15772155968) (lf 1597573) (lf 1597573)) (lf 89464347826477860678582280) (lf 1925327) (lf 3277089)) (node (lf 92919001391241) (lf 62125695639569) (lf 14899929238) (lf 3359063)) (node (lf 118208171532435) (lf 35738221977645) (lf 128108608413863) (lf 9664225296)) (node (lf 123705863954577) (lf 1153027620096835744) (lf 1007667) (lf 12214255651))) (node (node (node (lf 11074084997) (lf 1597552) (lf 11074084997) (lf 11074084997)) (lf 1433773) (lf 14966989007) (lf 3309867)) (node (lf 7674638256168252850312) (lf 33538930286643) (lf 1576329145188204574) (lf 3359079)) (node (lf 84628054252196339615170568) (lf 69823350956079) (lf 7047028777) (lf 105563317338136)) (node (lf 811043) (lf 47834058006599) (lf 1007725) (lf 1925283))) (node (node (node (lf 13355786375) (lf 15436873830) (lf 13355786375) (lf 13355786375)) (lf 7315365933) (lf 123709085556937) (lf 3522875)) (node (lf 86321931657363) (lf 93694038668630720082395158) (lf 9371950412022486253726) (lf 3359091)) (node (lf 981871590655615122) (lf 140200686117047) (lf 892973) (lf 12215091254)) (node (lf 25841275035655) (lf 127008023044231) (lf 140754603065566) (lf 11275206696))) (node (node (lf 40133852274697) (lf 11745419407) (lf 1761367) (lf 3490121)) (node (lf 47832446984211) (lf 35737953558553) (lf 7315431461) (lf 3359103)) (node (lf 8191210140627843104918) (lf 35738356162593) (lf 1144045712696787118) (lf 100066161770526)) (node (lf 127005875298439) (lf 99135754527527676485861384) (lf 3449251) (lf 13087719478)))) (node (node (node (node (lf 1335443) (lf 13423370312) (lf 1335443) (lf 1335443)) (lf 128104984289447) (lf 14027432133) (lf 3309863)) (node (lf 7379454313395251101828) (lf 106114751783057) (lf 5973401625) (lf 3490135)) (node (lf 118209782210711) (lf 106115557187741) (lf 1071984270166769830) (lf 15033565200)) (node (lf 123705863938201) (lf 680003) (lf 13651140118577370775602) (lf 548899))) (node (node (node (lf 11074183301) (lf 15034024008) (lf 11074183301) (lf 11074183301)) (lf 1433763) (lf 13893165199) (lf 3375413)) (node (lf 10134659219) (lf 33538930286629) (lf 123710025162959) (lf 3506535)) (node (lf 720660063086346376) (lf 69823216705567) (lf 128108608430249) (lf 117657945423896)) (node (lf 29140078370853) (lf 56630687948871) (lf 208915397443644) (lf 17046986878))) (node (node (node (lf 13355901063) (lf 17047486590) (lf 13355901063) (lf 13355901063)) (lf 12684992677) (lf 941365585509941392) (lf 3408193)) (node (lf 1237015) (lf 93696104730989123407757334) (lf 123709957996704) (lf 3539315)) (node (lf 846764701413228684) (lf 105015911309471) (lf 62129856897071) (lf 13423050824)) (node (lf 56627600613383) (lf 1646665) (lf 140203706269886) (lf 548916))) (node (node (lf 84122371432583) (lf 16040452239) (lf 48934106488855) (lf 3244363)) (node (lf 47832446984199) (lf 31339638497305) (lf 1603340847549022244) (lf 3473791)) (node (lf 35736342749209) (lf 11806208975238779502624) (lf 62129722499121) (lf 109961766567966)) (node (lf 1384489) (lf 1044949476249747652) (lf 3227913) (lf 126456051843126)))) (node (node (node (node (lf 1409359877) (lf 1835203) (lf 1409359877) (lf 1409359877)) (lf 1044931881915957412) (lf 7449747535) (lf 3424553)) (node (lf 112710479126669) (lf 864788446912544936) (lf 14967070875) (lf 3318163)) (node (lf 7896026202252887867526) (lf 1564735) (lf 7584161895) (lf 139647641436176)) (node (lf 106113677861009) (lf 1613893) (lf 7986798679) (lf 14362001443))) (node (node (node (lf 1543577607) (lf 13422690376) (lf 1543577607) (lf 1543577607)) (lf 1925307) (lf 62127843434569) (lf 3506485)) (node (lf 1220629) (lf 11363464596172608782372) (lf 123710025097375) (lf 3309935)) (node (lf 87971199090824) (lf 69823216607263) (lf 893035) (lf 15771828248)) (node (lf 2751766533) (lf 98531217785703672605851654) (lf 14093884496544902398014) (lf 11274838056))) (node (node (node (lf 40133315338247) (lf 139653412798566) (lf 40133315338247) (lf 40133315338247)) (lf 4228259887) (lf 5839151123) (lf 3547567)) (node (lf 17044108140551) (lf 12752183462) (lf 140752589553824) (lf 3219847)) (node (lf 34636831121435) (lf 140200551833759) (lf 69826438291535) (lf 1278059)) (node (lf 88859811084653856798556166) (lf 48933703852103) (lf 17248821441) (lf 1835060))) (node (node (lf 110511187370119) (lf 62126769446959) (lf 103366625961301253300994070) (lf 3359055)) (node (lf 118207768879251) (lf 12819341499) (lf 57731273252903) (lf 10470162448)) (node (lf 1297071879269629968) (lf 106115691323553) (lf 13577312605488242360368) (lf 10604077086)) (node (lf 31339370061863) (lf 1044949476249731208) (lf 3408153) (lf 139650191573046))))) (node (node (node (node (node (lf 1106053) (lf 15033958464) (lf 1106053) (lf 1106053)) (lf 89464347826477860678582308) (lf 1925325) (lf 3277083)) (node (lf 92919001325701) (lf 62126769446957) (lf 122609976533143) (lf 3473749)) (node (lf 118207768879239) (lf 35738222026805) (lf 108203214782563847118569510) (lf 9664102416)) (node (lf 106113677910169) (lf 1153027620231151792) (lf 974899) (lf 11275624488))) (node (node (node (lf 4630814725) (lf 1597547) (lf 4630814725) (lf 4630814725)) (lf 483375) (lf 7449731087) (lf 3195179)) (node (lf 113810124972175) (lf 3557187603) (lf 69825364418591) (lf 3457381)) (node (lf 48930482233365) (lf 35738356211743) (lf 57731273269289) (lf 92369177608216)) (node (lf 303139) (lf 112713432342661) (lf 1040507) (lf 15436374118))) (node (node (node (lf 4765048839) (lf 15772336214) (lf 4765048839) (lf 4765048839)) (lf 7315267629) (lf 123709085573321) (lf 3473719)) (node (lf 1677893637) (lf 1499191) (lf 140202699579599) (lf 3482023)) (node (lf 120407194837147) (lf 140200686117051) (lf 925805) (lf 1335452)) (node (lf 94569074278532) (lf 118210990497927) (lf 141304358887615) (lf 126455112319016))) (node (node (node (lf 22541666164741) (lf 17046683760) (lf 22541666164741) (lf 22541666164741)) (lf 11879702695) (lf 729109) (lf 3408201)) (node (lf 47832447000599) (lf 31339772813353) (lf 6644342821) (lf 3473789)) (node (lf 105014032031895) (lf 1581121) (lf 140203773452463) (lf 10940039198)) (node (lf 127005875314855) (lf 99135754491495030974873608) (lf 3293443) (lf 17046683700)))) (node (node (node (node (lf 1204359) (lf 12885819456) (lf 1204359) (lf 1204359)) (lf 89464347826477860678565896) (lf 1794243) (lf 3326241)) (node (lf 110511187435657) (lf 62126769446929) (lf 14430027926) (lf 3408215)) (node (lf 118209782145171) (lf 4362575925) (lf 131407143297191) (lf 13087408144)) (node (lf 123708011454623) (lf 1597507) (lf 811091) (lf 12215148598))) (node (node (node (lf 13221568645) (lf 17046683715) (lf 13221568645) (lf 13221568645)) (lf 1417379) (lf 16040730831) (lf 3326251)) (node (lf 7674638256168252833928) (lf 31339638579237) (lf 123710025195735) (lf 3408231)) (node (lf 84628054252200188107210760) (lf 69823350956063) (lf 62129453998121) (lf 10201096216)) (node (lf 1351843) (lf 56630151028807) (lf 8255283261) (lf 917539))) (node (node (node (lf 11208351879) (lf 1835115) (lf 11208351879) (lf 11208351879)) (lf 11879686309) (lf 114912724066449) (lf 3277119)) (node (lf 86321931657349) (lf 93696104730989123407855654) (lf 141302345490641) (lf 3391859)) (node (lf 981886983952621714) (lf 106115691307167) (lf 1957999) (lf 12886179904)) (node (lf 56628003282983) (lf 7896134315035445444742) (lf 140754603065534) (lf 139649252048936))) (node (node (lf 40134926016521) (lf 16040452263) (lf 52232775721043) (lf 3539273)) (node (lf 30238650327047) (lf 31339772715033) (lf 1603340847951921220) (lf 3383707)) (node (lf 8191210140627843072142) (lf 35738221944865) (lf 62129856946257) (lf 105563719991326)) (node (lf 6715398561535624495238) (lf 128107132035271) (lf 3514795) (lf 109963377180726)))) (node (node (node (node (lf 1597587) (lf 14362001475) (lf 1597587) (lf 1597587)) (lf 128104447402121) (lf 1695823) (lf 3326247)) (node (lf 86321394720901) (lf 106114751766697) (lf 48934106505241) (lf 3539287)) (node (lf 118209782145159) (lf 106115557073053) (lf 127558852591782) (lf 126453501706256)) (node (lf 106113677893777) (lf 811075) (lf 8523800679) (lf 1335363))) (node (node (node (lf 13221666949) (lf 126457259802696) (lf 13221666949) (lf 13221666949)) (lf 1532079) (lf 16040845519) (lf 3391797)) (node (lf 10403094675) (lf 33538930286613) (lf 140202833862871) (lf 3539303)) (node (lf 87971199107220) (lf 34638307647519) (lf 15638012073) (lf 15033630744)) (node (lf 3020234789) (lf 47834057990151) (lf 2089087) (lf 11274715176))) (node (node (node (lf 13356032135) (lf 15435915366) (lf 13356032135) (lf 13356032135)) (lf 12684992653) (lf 1008921229322190992) (lf 3440961)) (node (lf 17044108140563) (lf 93696104730988573316399126) (lf 140752589668512) (lf 3252619)) (node (lf 846764701413179532) (lf 140200551866551) (lf 69826572574799) (lf 14362574934)) (node (lf 56628540203047) (lf 44535120453701) (lf 17249067233) (lf 1597492))) (node (node (lf 92918464454791) (lf 1450033) (lf 65427317907527) (lf 3260747)) (node (lf 84022336846697872777953286) (lf 35737953443865) (lf 1603340847951675428) (lf 3506559)) (node (lf 35736342749201) (lf 11806208975238511067168) (lf 13577312605488510992464) (lf 117658348077086)) (node (lf 26940786663461) (lf 8560226109437932765320) (lf 3522835) (lf 12214689846)))) (node (node (node (node (lf 2483101701) (lf 15435874371) (lf 2483101701) (lf 2483101701)) (lf 1044928033423917192) (lf 6375989319) (lf 3457321)) (node (lf 95118293049477) (lf 797232803100295312) (lf 14899962010) (lf 3514795)) (node (lf 7896026205551422750854) (lf 35738356244535) (lf 7047274569) (lf 10470227992)) (node (lf 123705863905425) (lf 598085) (lf 7986798647) (lf 14362632278))) (node (node (node (lf 2617319431) (lf 139651399532616) (lf 2617319431) (lf 2617319431)) (lf 1053944579064430754) (lf 62127843434513) (lf 3522869)) (node (lf 29138736029715) (lf 11363464596172608782356) (lf 140202833862815) (lf 3375473)) (node (lf 1269787) (lf 96111964126363120197550110) (lf 909419) (lf 10201464856)) (node (lf 29140078338053) (lf 118211393167559) (lf 14093884496544365527102) (lf 13087604776))) (node (node (node (lf 22541666164743) (lf 917611) (lf 22541666164743) (lf 22541666164743)) (lf 7449485359) (lf 5973368901) (lf 3162439)) (node (lf 30238650343447) (lf 12752183446) (lf 843875) (lf 3375485)) (node (lf 52231030448159) (lf 7084410014100092207262) (lf 69826438291503) (lf 1925276)) (node (lf 88859811120685952352403462) (lf 57729259986953) (lf 141304291655872) (lf 15435874356))) (node (node (lf 110512261111943) (lf 62125695688721) (lf 103367511432038939215151126) (lf 3178833)) (node (lf 87421443301511) (lf 12685107355) (lf 61029808136231) (lf 86871082516496)) (node (lf 88521357631641) (lf 141300197744817) (lf 13577312604388730732592) (lf 15771877406)) (node (lf 31339370061861) (lf 181426532761666) (lf 3424537) (lf 12885450816))))) (node (node (node (node (node (lf 1204357) (lf 126456722931776) (lf 1204357) (lf 1204357)) (lf 89464347790445215167578120) (lf 1695939) (lf 3522847)) (node (lf 110511187370117) (lf 35737416572945) (lf 14899929286) (lf 3490133)) (node (lf 118209782161559) (lf 4362575931) (lf 131407277777095) (lf 100065222246416)) (node (lf 123705863954585) (lf 1153027620231151776) (lf 1007715) (lf 426019))) (node (node (node (lf 9463472261) (lf 1925315) (lf 9463472261) (lf 9463472261)) (lf 876591) (lf 100949364644900102929432590) (lf 3244331)) (node (lf 927837191354310790) (lf 3959873587) (lf 69825364353055) (lf 3506533)) (node (lf 84626873552489231146975240) (lf 69823350956087) (lf 7584161865) (lf 10200973336)) (node (lf 319523) (lf 112163408068740) (lf 1007675) (lf 1925155))) (node (node (node (lf 10134560903) (lf 14362214486) (lf 10134560903) (lf 10134560903)) (lf 4094009381) (lf 114912858284177) (lf 3506487)) (node (lf 3556974613) (lf 31339772698647) (lf 122609976598687) (lf 3506545)) (node (lf 102814874558611) (lf 106115691372719) (lf 7584194605) (lf 11275567144)) (node (lf 1368103) (lf 127007083520135) (lf 141304358756543) (lf 11275165736))) (node (node (lf 40133852209157) (lf 16040468655) (lf 565269) (lf 3424585)) (node (lf 30238650327059) (lf 31339772813337) (lf 7315726373) (lf 3506557)) (node (lf 122606218076311) (lf 35738356260913) (lf 1144045712696983758) (lf 92369580261406)) (node (lf 127004935774343) (lf 99135754527523827993837576) (lf 3326211) (lf 105565330604086)))) (node (node (node (node (lf 1335431) (lf 139650862661696) (lf 1335431) (lf 1335431)) (lf 97318121824421) (lf 1925339) (lf 3211559)) (node (lf 110512261177481) (lf 91882494582086001678942224) (lf 122060220711062) (lf 3424599)) (node (lf 100615985488007) (lf 4362575917) (lf 130857454854342) (lf 109960827043856)) (node (lf 88521223381137) (lf 565315) (lf 811059) (lf 12885426211))) (node (node (node (lf 10000375941) (lf 17047249022) (lf 10000375941) (lf 10000375941)) (lf 1532077) (lf 14966972615) (lf 3178801)) (node (lf 1543675923) (lf 33538661834789) (lf 140202833862875) (lf 3424615)) (node (lf 84628054252200188107194376) (lf 34638576148511) (lf 15638257865) (lf 13087473688)) (node (lf 1368227) (lf 56630687899719) (lf 1007677) (lf 1335408))) (node (node (node (lf 13355835527) (lf 1925344) (lf 13355835527) (lf 13355835527)) (lf 12685025453) (lf 123709085556881) (lf 3350935)) (node (lf 83572884127876) (lf 93696104730989123407855638) (lf 141302345490593) (lf 3473779)) (node (lf 720662262378037388) (lf 140200686117039) (lf 69826572574823) (lf 1278019)) (node (lf 30239321546759) (lf 8486430125394151096454) (lf 140754602934462) (lf 12214255668))) (node (node (lf 40134926082057) (lf 12819226767) (lf 52232775721031) (lf 3162443)) (node (lf 47830836371463) (lf 35737953542185) (lf 1603340847951921188) (lf 3408255)) (node (lf 1318945) (lf 11806208975238779568176) (lf 62129856946225) (lf 10603749406)) (node (lf 8486285992611741450374) (lf 128106595147913) (lf 3547567) (lf 117659958689846)))) (node (node (node (node (lf 873787397950718084) (lf 14362894422) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104984289417) (lf 5436465223) (lf 3375401)) (node (lf 95117487743109) (lf 106114751766673) (lf 5973286937) (lf 3227993)) (node (lf 6715326495144419672198) (lf 105565801365676) (lf 130857387475110) (lf 15771762704)) (node (lf 123705863938193) (lf 1614019) (lf 8523800663) (lf 13422362659))) (node (node (node (lf 13221798021) (lf 13422649416) (lf 13221798021) (lf 13221798021)) (lf 1925295) (lf 16040714383) (lf 3424565)) (node (lf 10403111059) (lf 31339638464533) (lf 123710025162911) (lf 3211631)) (node (lf 84122707067016) (lf 69823216672815) (lf 128108541313192) (lf 126454038577176)) (node (lf 29139809902597) (lf 56630687883271) (lf 14093884496544902529118) (lf 100066832859176))) (node (node (node (lf 1122313) (lf 15772467302) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 712787) (lf 3506497)) (node (lf 30238247673875) (lf 105015642742935) (lf 1153045214564843680) (lf 3449251)) (node (lf 1302559) (lf 105015642808479) (lf 69826572574767) (lf 1835164)) (node (lf 56628540137479) (lf 48933166964805) (lf 17249067201) (lf 13422362676))) (node (node (lf 110510650499207) (lf 35737416622121) (lf 52232641372183) (lf 3293515)) (node (lf 87421443301523) (lf 4228358203) (lf 1892455) (lf 3539327)) (node (lf 35736342700049) (lf 11806208974138999439392) (lf 13577312605488510992432) (lf 15033679902)) (node (lf 31338833174565) (lf 1044945627757707400) (lf 3211543) (lf 15772074038)))) (node (node (node (node (lf 4630585349) (lf 15436636262) (lf 4630585349) (lf 4630585349)) (lf 1044931881915957384) (lf 7449731143) (lf 3506473)) (node (lf 112710479093893) (lf 864788446912544912) (lf 1826911) (lf 3375461)) (node (lf 1253401) (lf 35738356244511) (lf 7047274537) (lf 86871619387416)) (node (lf 123708011454617) (lf 4899512325) (lf 7986667575) (lf 1835043))) (node (node (node (lf 4764803079) (lf 15034138710) (lf 4764803079) (lf 4764803079)) (lf 1417261) (lf 62127843385361) (lf 3359031)) (node (lf 1677893651) (lf 11363446580124630417428) (lf 140202699612375) (lf 3408241)) (node (lf 155033153003538) (lf 96114251527134608856825886) (lf 876643) (lf 139648178307096)) (node (lf 3557138469) (lf 127007486189767) (lf 14093884494345342271550) (lf 109962437656616))) (node (node (node (lf 40133852209159) (lf 1925232) (lf 40133852209159) (lf 40133852209159)) (lf 4228243495) (lf 680005) (lf 3227975)) (node (lf 47830836387863) (lf 12282282134) (lf 7315726435) (lf 3391869)) (node (lf 86441664369572614550798358) (lf 9371810785588751548590) (lf 110620845065368920025317422) (lf 1278064)) (node (lf 100617059377319) (lf 44535120437257) (lf 3195139) (lf 876596))) (node (node (lf 84122371432581) (lf 35737416605737) (lf 103367511405016791359471638) (lf 3375445)) (node (lf 100615985504407) (lf 12819325083) (lf 108203214782563847118798918) (lf 9663963152)) (node (lf 88521357631633) (lf 141300197744801) (lf 1007735) (lf 10604118046)) (node (lf 31338833158153) (lf 1695949) (lf 3473689) (lf 13087801408))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x219e039807f002d 0xce4434c5a50b75 0x115c23e486b8b32 0xd141a7823c90db) (w 0xfd629983f490df 0x21c603d8087002d 0x1a82439c5d909b5 0x21de35f88758dc2)) (q (w 0x11ee240858308f5 0x4b42fc85f10d16 0x21e606382bc8903 0x1314243487b8542) (w 0x21fe376868a90fb 0x1bb431f48818cc6 0xb3c442c5f91107 0x31c443c2a10252))) (q (q (w 0x222e37086de9113 0x223607284930251 0x532447c54f0b71 0x22460a7815505fa) (w 0xb3a449c87f0bf1 0x1bc432385bb0b16 0x1a3c34985eb0bda 0x16142c8847c8bd7)) (q (w 0x12e425784108bdb 0x3c415082ce912b 0x2266080848a912f 0x1b7444dc6ed0dd5) (w 0x3dc07e8016913b 0x1244078847e913f 0x1afa450c4570b3e 0x61c09c48a39116)))) (q (q (q (w 0xd0c1a6823c914b 0x229e0c281388687 0x19fa454c4dd09fd 0x194a455c68b0dda) (w 0x1b6c33848ad8dc2 0x67c0c28776915f 0x11a2459c1391163 0x1b2c2c948ab9156)) (q (w 0x17542d146cb8be2 0x22de36b8636916b 0x1db2459c8b31009 0x4e4459819f030e) (w 0x13241a885ce9167 0x22ee36286909173 0x220c31948bd8d62 0x23061ad82d8917f))) (q (q (w 0x1fb4461c5350b45 0x1dcc4618766918b 0x23261ad82dc918f 0x1452465c6e10d01) (w 0x22b431a48cd83ca 0x203c46487e6919f 0x234e1e1848c91a3 0x122a341c6d70d05)) (q (w 0x16242db48d5896e 0x123a46cc47911af 0x16ea247c4c9078a 0x1bb432848db864e) (w 0x237e37686dc91bb 0x194207ac5f701e9 0x22dc16145f79106 0xa5411e48e18caa))))) (q (q (q (q (w 0x23960be816891c7 0x1af2473c63f0599 0x23ae35588e98dda 0xff4315869b0ced) (w 0x78c16f48ed8452 0x108421288d891df 0x8a42f4862c8843 0x1232316c679084b)) (q (w 0xd440b648d9878a 0x23ce2c784f091e3 0xfe247ac4c91131 0x18d2209c3f70826) (w 0x1a7431d48f78dc2 0xafc47dc68711f3 0xa8417188fd88d2 0x1a94362868491ff))) (q (q (w 0x240e27884691203 0x8f2482c1df05b1 0x2374375435586aa 0xdda483c37511bb) (w 0x1a743434909919e 0x1f6c0cf87d09217 0x20fc0cf8802921b 0x64c0c88804921f)) (q (w 0x64c0be87769223 0x6b40d7821c9227 0x245e25b8488922b 0x1a7c48cc6ed0d55) (w 0x24762c884689237 0x1362315c62b0451 0x1baa48fc187097a 0x24862dc88e991d2)))) (q (q (q (w 0x14cc491c1e7043d 0x173c1388568924b 0x111422588950b96 0x63425e88f0924f) (w 0x165446e888e91e3 0x41407d80169253 0x1d943b880169257 0x40408280fb0ee3)) (q (w 0x205c44f8774925b 0x1e3244fc92d0f3a 0x5a496c1af05be 0x1fec497c10301f2) (w 0x17dc1b84931905e 0x22de45b86e29267 0x4e249ac6d70dc5 0x1afc2be4937811a))) (q (q (w 0x24ee44e85b29273 0xdc249ec3270599 0x32c00b493f8ca2 0x22b436f4941819a) (w 0x250e3708618915b 0xaec10289458c6a 0x251e0dc82890a52 0x21c44a4c0cd0275)) (q (w 0x21c24a5c0f9125e 0x252c09c81350196 0x186c36b86549297 0x120c2f78694929b) (w 0x22bc35b494f8c92 0x1a3a2afc55f07fa 0x254637886b78dae 0xcb41ba495388f2)))))) (q (q (q (q (q (w 0x255e36b866692ab 0x190e37886d70c85 0x1be24acc5bb059a 0x1b542f0495b80da) (w 0x257e001862712bb 0x19ca30dc6d70c35 0x25761fe800312ba 0x19924b0c2a10575)) (q (w 0xb324b1c6810dc2 0x259e17189658542 0x6e427849698b32 0x5a417f835e92d7) (w 0x17a42f3416982da 0x179e2c684ec86bf 0x191c2f4c69d0d25 0x25b60dc82048d27))) (q (q (w 0xc9c4b4496f8a52 0x25c61ce880092d3 0x1fe24b9c59f08f1 0x115c4b949758a8a) (w 0x25de467837092e7 0x167c44b4979857a 0x25ee45685b2912f 0xb424bec30d06ee)) (q (w 0x15242d9497f8d26 0x19ae34e866a9303 0x187e10583e90c3e 0x180a4c1c56f0b65) (w 0xc541a146038bde 0x26160c0838b0712 0x17862f185e10005 0x20f22f1c5f111cd)))) (q (q (q (w 0x6e415f48e7873a 0x250e4a18680930f 0x262613482650709 0x20ea4c5c52b07cd) (w 0x127c245498d8a8a 0x262a4c8c0d3131f 0xe743eb498b80de 0x26561ce87ec9327)) (q (w 0x18824cbc39d0f7d 0x266610586218bde 0x1ed24cdc5ef0c91 0xe7441d499d8a56) (w 0xb9c15082be933f 0x17bc31e49a1818e 0x257e4af82289347 0xb32313c6270451))) (q (q (w 0x7943fd49a58b1e 0x161c27649a78f9a 0x26ae03783e69353 0x1b0a339c67307f9) (w 0x127c2e949ad8d8a 0xe7429383e0935f 0x26ce0a2849c9363 0x1b842fd44c38986)) (q (w 0x21d433249b58c6a 0x26e6144896e936f 0x1b224ddc8750c31 0x17be32c857d0bde) (w 0x26f617882eb0f9d 0x26f43f382e70fa1 0x270606382be937f 0x17fc4e1c6c50cd1))))) (q (q (q (q (w 0x271e0638748938b 0xdd24b1c96308d1 0x1ac38149c98caa 0x162c2dd49cb80de) (w 0x273e46585fa939b 0x18724e8c87f0c65 0x27562ff89d38d8a 0x11fa4ebc89308fd)) (q (w 0xd2c2e649d992fe 0x27764d189c093b7 0x277e0d281a91381 0x19542fec6d70bf9) (w 0xb4a4f1c12913c3 0x1fe24f2c59f064a 0x161416549e781ca 0x37c3b542cb85a6))) (q (q (w 0x27a64da82be85a7 0x11fa4f5c2a105a1 0x278409649ed8b22 0x27c62a285b293df) (w 0x4ba4f9c0d305b9 0x14ac10449f58186 0x18fc16849f78372 0x23e415e45f18be2)) (q (w 0x271409648f98c02 0x2e60a080b893f3 0x27ee3f381e50f71 0x200a4fec6ed0cc5) (w 0x13d24ffc7c105de 0x2a2500c69d0d4e 0x1bb430b4a0380fe 0x2762503c63f140b)))) (q (q (q (w 0x5bc09d49d98b3e 0x25040be81349413 0x28363c087611417 0xaea507c32512cd) (w 0xc442d9497792ee 0x1adc23c4a118a92 0xff445786989427 0x285604a8a02915f)) (q (w 0x4c40a08085002d 0x2866048813a942f 0x6bc4a0894b03da 0xdda50dc0550732) (w 0x1a4c23f4a1d850e 0x285e4a08a16943f 0x1b92510c66307c1 0x162c30e85b30d8a))) (q (q (w 0x151418689471372 0x288e083848a8c3b 0x285a49fc16f127d 0x1f0250bc8e502fa) (w 0x23a42bb4a258372 0x155c13c8a278b6e 0x1c9c24987d89453 0x28b645f82bc9457)) (q (w 0x28be1ba85f70595 0x172a518c4971065 0x142c2d14a33896a 0x71c30e87cc946b) (w 0x214c2ed880f10ca 0x18cc43d4a37946a 0x394168863f0dda 0x71c1e188490b3e))))))) (q (q (q (q (q (q (w 0x214c2ed880f061a 0x7943fd82a1146a 0x16242344a39946e 0x1a7437186870b66) (w 0xe7431b863b0dae 0x1514063849710f6 0x7943fd8a39107a 0x203c1868865146e)) (q (w 0x28de51a88530bb6 0xb4450780d31419 0x190437185b30afe 0x18d431b86e10dae) (w 0x1541cc81af038e 0x2762506c2a1061a 0x24ac424849108ae 0x4d441e808501a6))) (q (q (w 0x1d840c98a1b0276 0xa8450682bd0176 0x1f340f281e10ff6 0x28dc39f861d0a8a) (w 0xea40d781c7061a 0x21942ed880f0732 0x134a495ca3510a6 0x24ac3f24a0d8852)) (q (w 0xb8c17789a69257 0x176c407892b0fca 0x1f6a495ca3510a6 0x20140f287f105c6) (w 0x28d449585d50bae 0x1f0c17787da934f 0x17542eb8805134e 0x1f6a4d3ca351256)))) (q (q (q (w 0x21444d381c70c3a 0x24ac2ea85d7100a 0x278c1bb4a37946a 0x1ddc50b875693c7) (w 0xa844ec80d301e2 0x285e22b81af038e 0x13b251cc4c90915 0x19043518a0f0b02)) (q (w 0x1b7c37186e10dae 0x28f6376869e9477 0x161c4b384ed0c7e 0xc9451d85b30afe) (w 0x20cc3bb8527073a 0xc342a283c311ea 0x20cc49f8a1a9477 0x18fc24887570dda))) (q (q (w 0xc940788a0f13b2 0x167c15083a9038e 0x5f450c493f88ae 0xaf405d87571437) (w 0x282c3ab4a3f8c66 0x1bb431f82d101a6 0xa840d781c7147e 0x10bc2198a168c7f)) (q (w 0x18fc41983cd0922 0x20fc2cf893f0eee 0xe641d481c71476 0x1fc40f089a700aa) (w 0x214451b87c303ca 0x175c40287db061a 0x18fe51a892b0baa 0x3942e984c9107d))))) (q (q (q (q (w 0x259c16887770636 0x1b8c2d9857f141e 0x18dc37086d70c82 0x18fc39a887b0c6a) (w 0x1f6c2a2830d0542 0x28dc3e181e50fe2 0x175c4288805134e 0x71c51a892b0baa)) (q (w 0xcb42dd46358a1a 0x3fc16e4637894a 0x24ae2c784ee8c7f 0x18f4351893f857e) (w 0x1ba4371865b0dae 0x163c23382be8c7b 0x18cc34f84ef09ea 0x269e2a285290372))) (q (q (w 0x1b7c27a82b30b65 0x9ac05346df8d42 0x285e037820a9417 0xbcc3e74a378a5a) (w 0x24842bb4a3b85da 0x1f8c2a785451243 0x147c3f285950b4a 0x1f443ee831b0696)) (q (w 0x28fe1798a3b05b6 0x168c520c1f30a6d 0x13fc2c385c09487 0x4c0078118948b) (w 0x11fc2c684fe948f 0xe2c14b886e9493 0x153c2db4a4b870e 0x293e51e86ea949b)))) (q (q (q (w 0x29462db88e90af5 0x1702529c6d70de1 0x33a52ac86d12a2 0x153452a4a57800a) (w 0xbcc28b8a2b0b4a 0x165c08f846b01a6 0xb6c3e74a55894a 0xbcc52a831b14b3)) (q (w 0xd2c3f24a5585da 0x295452c87d10f9e 0xa7252ac2ed05e6 0xe241c38267049e) (w 0x297633283ea94b7 0x29643e883490f9d 0xbb41798a550ed2 0x297e16f87ce94ab))) (q (q (w 0x295617682f314aa 0x16cc49ac9350d45 0x121a531c4f514c3 0xd1c2b58a658966) (w 0x1f843e887d90696 0x29543e78a590a2e 0x28fe17682f3147e 0xe1c12783130479)) (q (w 0x1d2452ac1990712 0x176c3f081af03d2 0xe240cc831894cf 0x8d4132898914d3) (w 0xb5c53381ef0456 0x1f642ed848d00a2 0xbcc0d781f30fa2 0x12b42434a67947e)))))) (q (q (q (q (q (w 0x29b6086848c94d7 0x29be1a584b50b9d 0x29c603780690e1d 0x8f2539c3150e91) (w 0x1d2453ac313062a 0x29e60d78a778fc2 0x29e253dc4bd0b9d 0x9a45344a7985e6)) (q (w 0x29e4115823504ca 0x9440aa4a798bb6 0x21a2128c1990716 0x21b434786d70de2) (w 0x165c235811f1456 0x1da43f280df094a 0x1a3e18d83490696 0xe1c53ec1990e91))) (q (q (w 0xbcc2ed8a790d1e 0x29fe4b8846894f3 0x1aaa468c8d10ed9 0x151428085b311be) (w 0x22f423f48df89ba 0x37c4684a818a0a 0x29e43e848d181a6 0x28fe51f82f314ce)) (q (w 0x1f3a533c1990715 0x28fe17682f3147e 0x2a0e2ed8a6f0fb1 0xd2c5418a7905b5) (w 0x29e61798a3b0fca 0x19a633488bb08fd 0xb7a45dc6e10d59 0x15aa541c05300aa)))) (q (q (q (w 0x26dc1f34a858862 0x156c2ae88ec950f 0x15dc47584fe9513 0x1f8c26e85450a9e) (w 0x1f742ca85a30a32 0x176c51f8a790752 0x19a41f34a7985e6 0x2a2e21c84d08cd3)) (q (w 0x12143f185450afa 0x296452f868f0fb2 0x28d451f4a8d8bb6 0x2a3251aca790bb6) (w 0xf9c33386d70d82 0x264c037852b092e 0x1a3c3ec83c30fae 0x29e451a83a914b2))) (q (q (w 0x28fc17682f31476 0x28d644083e68d1f 0xf4c22b89710cd1 0x28ee36b86c08cd3) (w 0x1f4251fc6af0aee 0x7ba347c2f30d1e 0xb943e84a7984d2 0xcdc4764a8d8fce)) (q (w 0x10642a48a8f8662 0x15ec2bb85b90b6e 0x1bb436b86bd0de2 0x74428286ab0d5e) (w 0x15262a785950b4a 0x137416f81c70a01 0x28fe51f85009523 0x1232549c0490271))))) (q (q (q (q (w 0x2a0c53c4a95820e 0x41c24682df05ba 0x4dc0c980d094f3 0x3400280490272) (w 0xb7c16e826903de 0x16942a788de952f 0xebc248866891bf 0x252c09d880100ae)) (q (w 0x40c3a681931282 0x200c2cd8a9701a6 0x1f4417287e714f2 0x201c3c887ff03e6) (w 0x19a628c868f0e56 0x13742a78545147d 0x2a66252886a952f 0x19142e0858b05a9))) (q (q (w 0x1ac436b86c50de2 0x21dc2bb45c18d5e 0x151454ec4ef1537 0x148c3e881b909ba) (w 0x1754407880d0a9e 0x19a640386690b46 0x1cfa54fc5db0b45 0x71c2a782db0696)) (q (w 0x1b84356850309fe 0x1cf42a284ef0d42 0x1ca40dc84dd0a32 0x2a862cd872705ca) (w 0x276a27ec4fd0aed 0x2a5c280873f0a9a 0x1b8435686bf09fa 0x1cf42a284ef0d42)))) (q (q (q (w 0x137428c859b1542 0x1c9c17287290372 0x13bc2a2873c89fb 0xd1c53a4aa18a32) (w 0x15da551c3890716 0x1afc39e85450a9e 0x1cfc55086a10dc2 0x1ca427e873314de)) (q (w 0x1c9c26e82e50372 0x13f654f85190bb6 0x196c2c7864905a9 0x2a642e086f70a02) (w 0x170619c80f1094a 0x13b2324c6d70d45 0x7dc54e46a39202 0x153c26e8a970a8a))) (q (q (w 0x294e52986ae83ef 0x1ac2528c5a514a1 0x22ec34046b18d8a 0x264c24884688d03) (w 0x24b245dc3d308ae 0x29be53c892d820e 0x136a53cc4ad09a9 0x28143554a9d8872)) (q (w 0x2a865518752940b 0xb943fc894b0ebd 0x1ebc41587e30a6e 0x7ba552c19f03e6) (w 0xb740d782650206 0x114426d4aa785b6 0x2aae04389489553 0x2ab63fd82e50fc9)))))))) (q (q (q (q (q (q (q (w 0x2ab40fbc59503ed 0x2aa414e82670b9a 0xe241c3824f154e 0x2a9e2ed819f03e6) (w 0x1f84493c92709b5 0x249a557c2e50faa 0x2ab455787eb0fee 0x1d82493c5db03ee)) (q (w 0x7dc41787b31296 0x2a9c0cf89270696 0x146427e8aa50a6e 0x19a434781f3153e) (w 0x1fcc4a5875883ef 0x7cc29b87dd05ca 0x67c2d1881f0f4a 0x19a40fb87370bb6))) (q (q (w 0xea428b41f78d1e 0x19a60e384fd8a9a 0x10fc103857907ca 0x2a742be420780da) (w 0x249e37086bf0af3 0x26544ba84f50d42 0x2a9e17281b90ff2 0x167c1f5888108f9)) (q (w 0x1da422b849101e2 0x127c25a84bd0fb2 0x113c38284d500da 0x146426a889509b6) (w 0x21a244ac7e10faa 0x13541c3849f0636 0x1b9437985b30606 0x16642be86c30d8a)))) (q (q (q (w 0x146444a8aad0b4a 0x12443ec46c38f9e 0x151454e86c2912b 0x2a9c3f187d71326) (w 0x168c2978519033e 0x142416d46c38bb6 0x27c2553c34b0b9a 0x15145314aaf8dba)) (q (w 0x16940dc8a63873a 0x29d43b04ab18606 0x1d7a558cab110c6 0x2ac6558885f14ea) (w 0x2ace41c8a750ea5 0xf7c27a4ab19562 0x15145008686956b 0x280624f84d48d0f))) (q (q (w 0x6bc0f48ab114ed 0x14640cf838705b6 0x168c3618aa70a5e 0xa5c5514a778bb6) (w 0x81c38d87611563 0x1b8430c86650d7e 0x151411e84f50d42 0x1ecc43181b9073a)) (q (w 0x1b7a55bc865107a 0x16941ce8545124e 0x2ac6558823c924f 0xb7a55cc92710bd) (w 0x41c285c48d0a16 0x249c558875e9577 0x2ac43a94abd9572 0x1e62558cabd1072))))) (q (q (q (q (w 0x15e255ec7af124e 0x21a437586ed0d7a 0x1dcc2bcc597094a 0x1bae49385451062) (w 0x2afe0e380d305bd 0xb7c02480290125 0x1d7a560c139026a 0x23a42be46eb8dd6)) (q (w 0xe642b585169587 0x942562c827080e 0x20e2563c23d14ea 0x25045634ab99572) (w 0xb5c5628ab90dd6 0x2af45588ac10206 0xc6c0cf81f3156e 0x14641a383410692))) (q (q (w 0x2aec53b8aa70a5e 0x1bae2ed85a30d86 0x1f943b485450af1 0x2aec37587e30fb2) (w 0x2a9c53b831b0692 0x67c2d185190d86 0x3e443345798bb6 0x2ec0c9813b026a)) (q (w 0x81c234874d0e12 0x186433286bf0d0a 0x1a8435286e10d8a 0x151427a84570922) (w 0x1f440dc839d1006 0x146429788011576 0x81e3c887ff0b46 0x219c400843f0e11)))) (q (q (q (w 0x4ec09a80f910e2 0x1d32361c7910ffe 0x2a0c36186eb9282 0x15f42bb854d0a1e) (w 0x1b0e2a287910ffe 0x1b7c4b8894b0e99 0x1ffc36186bf0dc2 0x1d32361c5450f22)) (q (w 0x169436186df8326 0x81c2d085d5101e 0x1a92103c1f70af2 0xa409a46a58d8a) (w 0x81c3e846c38272 0x7dc2bc880d0a52 0x81e0fb8579151a 0x15f42bcca3b0ccd))) (q (q (w 0x1b16036843f07d6 0x199c27a81ff07d5 0x1b0437086d70d42 0xe220ffc57d0d7e) (w 0xa5c1a1466784ca 0x27ca438c3870716 0x66438e49f38636 0x1cc439f89271477)) (q (w 0x14642978aa70e7a 0x1c9c17287290bb6 0x71c1d48514924f 0x176c49385a294ef) (w 0x2a360f482da924f 0x7dc10389270e55 0xd0411e41f78d1e 0xc060a18300924f)))))) (q (q (q (q (q (w 0xb6a558c95110d9 0xebc41d4ab78696 0x28f43454ab9908e 0xe7423f84f10d17) (w 0x2a6251ec4dd075e 0x167c07884a51562 0x2af602585149563 0x1732560c43f07d5)) (q (w 0x2b16437838904ce 0x2ac21afc35f0005 0xc6c1c34ac78922 0xb6a565c3031593) (w 0x15d2333c3470cce 0x1b842aa843b0d7e 0x151427a86a107fa 0xa2c38d46a1873a))) (q (q (w 0x153c2e04acd90ca 0x1fe4078877e8b83 0x2b461d78504959f 0xd52569c5970c6d) (w 0x9b416d435586b2 0xdcc46e85be95ab 0x15e41f44ad78a9e 0x2b6621f854f0af6)) (q (w 0x122a56dc4dd0a01 0x1408e4add896a 0x17a42414adf800e 0x258c1f34ae18dea) (w 0x12941968ad695c7 0x2b962a685d295af 0x2b9e14482870e31 0xdcc32cc65b0cb1)))) (q (q (q (w 0x9ac0b64ae98dee 0xb62575c35705b2 0x10fc2be4aed84ca 0xebc26e850295df) (w 0x18dc4a8847c95e3 0x2bce2cb85a5094a 0x1cf2578c59b15e1 0x1c5257ac6f90516)) (q (w 0xe2257bc8590516 0x170257cc18d0686 0x27f41f345c18b3e 0x1aae578839d0d56) (w 0x21b2343c68708d1 0xf6423449fd8922 0x1abe36b86ae87b3 0x24b236bc43f0df1))) (q (q (w 0x8d418c4afb858a 0x2bb41c443198456 0xebc23c4aed868e 0x1bc42528a1295fb) (w 0x9b428485689427 0xb6c2e785cd0972 0x1d24177874c8a13 0x203257fc19f0326)) (q (w 0x2c0e3848b018516 0xcb42d28ae90c6d 0x252c3a44ae98b2e 0x168c0f985371297) (w 0x29c5014b058faa 0xd541ac80970972 0x1f9438284d90a12 0x7fc57986c50872))))) (q (q (q (q (w 0x14bc3eb89930922 0x1f8c1448545160a 0x3fc081892f0ed2 0x168c28c8aff01a6) (w 0x25e22b87e10faa 0xb7c02489410e91 0x25c053c1350272 0x25e57f87d10faa)) (q (w 0x4ec1aac0cd0e99 0x124375450980fe 0x24bc09a813905be 0x203414587090a12) (w 0x25c17782070ffe 0x2a8c3a4409795fe 0x166c46f8aa48a13 0x14bc5548af7159a))) (q (q (w 0xc0c0fd85a30a32 0xd9410382750716 0x217c551875e83f7 0x250641c8aa08dd7) (w 0x1d84501c5a514c5 0x2a8c50188629543 0x7ec37589411542 0xd2c0fe85a30a32)) (q (w 0x9d41c583030712 0x2bfc04b8365040e 0x181e32d8606812f 0x252a375c93b10d1) (w 0x2bcc3b449418faa 0x7fa4a5c0d301fe 0x1f5c29689930a8a 0x32c4338705087e)))) (q (q (q (w 0x1d244a581350272 0xa244a087d70922 0x1f443ea87e50fc6 0x25c2ea85db15fe) (w 0xbc49741ff88ae 0x114409c813b015a 0xc24316492f811a 0x20042d28a630d42)) (q (w 0xa2c1408709125e 0x9d40fe820104f2 0x1ff4404880f101a 0xbbc10387ff0f1e) (w 0x17542ed8aff03fe 0x2aec5374097812e 0x29a0ffc2c50b46 0x41c0ff8a23099e))) (q (q (w 0x25c0f987d50fb2 0x18b6065874c814f 0x4e4145870910ce 0x288c267880d026a) (w 0x81c3ff810703fe 0x7cc05382ef13fe 0x24bc41840a7812e 0x1694145871114c6)) (q (w 0xd2c1818849108e 0x80440b83890716 0x81c0ff827503fa 0x29c1b2819f0bb6) (w 0x2aa204bc1f3012e 0xc0c50140a78bb6 0x29cc43741ff8716 0x29c3eb81ff155a))))))) (q (q (q (q (q (q (w 0xe2c1c481fd0fc2 0x1c143e885db04ea 0x243410087e30516 0x25c3e782e9040e) (w 0x121c28385ca83ff 0x219e2d285b88d43 0x2ab443783150e95 0x1c1c05387ed1406)) (q (w 0xe2c18187f90516 0x8040cf85db0712 0x1f9c3fb827503fa 0x7fc17782e5040e) (w 0x29f43e84097812e 0x9d42ed850905ea 0xbb434787d10f9e 0x25c39387e105ea))) (q (q (w 0xbbc51d872a814f 0x7fe04b80a705e6 0x1cec0ff8aa30e39 0xb9439481f704ea) (w 0xbcc177872b0bb6 0x1e6204bc0a7012e 0xc0c3d781fb1406 0x2adc1c5879d0f66)) (q (w 0x9d40fe820115f6 0x1c8c3c6819f0bb6 0xbcc172879103ee 0x25c0d7878905de) (w 0x29e2d28636812f 0x241a0fbc31b0b9d 0x21a20fdc0a7065a 0x13450541fd894a)))) (q (q (q (w 0x8062a1856683ff 0x15a2103c39907a1 0xe641e743d18a86 0xf361cc83cc879f) (w 0x7b21d3c397074d 0x6bc0f841ed835e 0x7be0d781ee83e3 0x712284c5430ad5)) (q (w 0x150c54241c5835a 0x7660d381d88acf 0x76a0eec1a703b9 0xe441dc41db834e) (w 0xeee1c883ba8773 0x21ea2b0c53d0ac1 0x444247456985ce 0x15ae03e8924891f))) (q (q (w 0x285231bc7b31261 0x1474578468f831e 0x241e2ca888e90f7 0x24f246dc59911b5) (w 0xbbc4dc49258b32 0x24c607889e4925f 0x7f2053c597014d 0x16642f541fd8b2e)) (q (w 0x234607288d08bd7 0x2a5a0c4c18910e1 0x146c46f48718a36 0x24f62938a0291bf) (w 0x1082444c2e71111 0xbbc4a344218942 0x251e2cc89589283 0x29124a5c59b1501))))) (q (q (q (q (w 0xa2c36249598b2a 0x26e62938a628d8b 0x7ea4f2c59b15ad 0x14f454441fb8b2e) (w 0x280e2908ad893ff 0x28f2505c2c514dd 0x148c2a44a158b36 0x17962f280028a93)) (q (w 0x2c2001c5df0005 0x188c11440b18bea 0x17d631282288bbf 0xbe2114c6290451) (w 0x19bc1fe42f98c96 0x189633883fc8c47 0xff2314c67507f9 0x19e41fe464b8cee))) (q (q (w 0x109e33d842687fb 0x164a337c6cd0b25 0x1b442c946718da6 0x164e36785928ceb) (w 0x19ba213c6ed084d 0x1a74300466f8dc2 0x2c632d80b08c03 0x197217cc65b05f1)) (q (w 0x1b642ef465b8db2 0x188e36c86228bbf 0x17d2001c6db0005 0x1b6c31245f58db6) (w 0x17ce36a85f28c4b 0x197a308c6d50c21 0x1b5434b465d8daa 0x8a635c82288cbf)))) (q (q (q (w 0x1792314c6b90c51 0x1a6c32545e58d36 0x185632786148c97 0x5a306c64f0c19) (w 0x101c00b464f904e 0xe5e1cb8016880f 0x5a33bc825002d 0xe6400b438d871a)) (q (w 0x100620080168733 0x5a206c40d002d 0x204c00b46798f7a 0x1a5e3ff80168cf7) (w 0x5a34dc82f002d 0x205c00b469d9056 0x1b363f580168d73 0x5a367c81f002d))) (q (q (w 0x206c00b46d18e5e 0x1b563ea80168da7 0x5a36cc70d002d 0x5420840178ea2) (w 0x2e0058410802b 0x193a008c0110821 0x1ea433b44118f56 0xe363ca838c8c9f)) (q (w 0x19ea33bc7850cf1 0x1e4434b46798f32 0x1a5e3d9869a8cf7 0x1ae234dc7af0d39) (w 0x1e34366469d8f3a 0x1b363d286ce8d73 0x1b4a367c7230da1 0x1e2436a46d18f42)))))) (q (q (q (q (q (w 0x1b5638086d88da7 0x187200bc745002d 0x1654438461d85de 0x1b6e2ca88de8db3) (w 0x1b12210c5970841 0xc5412846c58a5a 0x1b8628e8a1484a3 0x19ea376c1b9127d)) (q (w 0x13d2380c10301f2 0x23cc15d470d8372 0xa8c4af472f8372 0x21d43974751854a) (w 0x3e41cb472f91ee 0x24ac15d478d8206 0x1ba437189a30c92 0x6e429485450b66))) (q (q (w 0xc9407882ce8f23 0x1ef64cd82ce8f57 0x12e400847d58dee 0x9340e247eb895e) (w 0x14cc2b5821d0fff 0x1514577456b83ce 0x9144764813851a 0x1f7240bc4ef0a76)) (q (w 0x1f7240dc7d7075e 0xfda40fc7e30a9e 0x3e4081878d0732 0x209618687488f1b) (w 0x209e3b983250fd9 0x20ae1508a2d112d 0x19da417c32505c6 0x21b2438c10301f2)))) (q (q (q (w 0x3e436948df8bd6 0x79428848f38206 0x18e435284ee9257 0x14a43c882bb0b0e) (w 0xe2249fc5450372 0x242415d4a15869e 0xa4c14b89269213 0x24fa493c38b070e)) (q (w 0x25723c8c7910b16 0x247415e4a2d88b2 0x257a48ec8f71196 0x8f20e9c1cd03a6) (w 0x178214bc2970526 0x7442804a3d81ae 0x2b6a522c4dd0a9e 0x127c2e54a6383a2))) (q (q (w 0x6941024a6f8a9a 0x180c3644a73834e 0x2a1615482ce9503 0xd2416e4a8981ae) (w 0x2a86272866e952f 0x2a963fd83510ed5 0x2a941a4834b0f01 0x2fc06a8128954b)) (q (w 0x2b5e2a6857a959b 0x21f2522c5991489 0x15e41f54ad9877a 0x4400a867a95df) (w 0x162c1664af18016 0x1bc1ce83ea95ef 0x2c160e782d095ff 0x218c00580110d2d))))) (q (q (q (q (w 0x13742a784fe960f 0x2c2e19985ba9613 0x2c3602e80db0259 0x13ba587c45f0cdd) (w 0x28f2588c1a50356 0x44c3b64a3d81c2 0x2c5606e82ce9627 0x13b258bc60702bd)) (q (w 0xe3c1ca8b198a8a 0x14ec2a085b29637 0x2c7e2d289f0963b 0xbdc19f82290c99) (w 0x96c12e85b88453 0x96c12c8af7067f 0x177e2ef862e95ef 0x19f2317c02309e9))) (q (q (w 0x14fc2774b218c46 0x2c9612d82cc9647 0x2b6a593c0430a05 0x4ba594c25d04b2) (w 0x13fa595c065018a 0x1045934b2d8846 0x18c62f08630964f 0x18ba597c4dd09d9)) (q (w 0x14f42db462f8376 0xf0c2874b318a82 0x2c8e29d8b229667 0x2cd62a582430b65) (w 0x2cde2d584e30d95 0x8224d4c9a90b65 0x1941064b398042 0x27541064b3b8376)))) (q (q (q (w 0xb8259fc12f167b 0x202c57842e18226 0x14ec29f84ec95e3 0x2d0e2d485b89683) (w 0x1a725a2c0150731 0x211400a800b0022 0xdd44a6820a968f 0x17f432a8370929b)) (q (w 0x27864f0812e9693 0x16f62df857f0b79 0x16f22dfc37511ba 0x162c46d4b4b94a6) (w 0x2d36441889b059e 0x82a5a7c59d14c5 0x270c1f54a05940a 0xe841f34b518bfe))) (q (q (w 0x13c44dd82088743 0x8225a9c4dd03a2 0x24d42764b5583a2 0x298c20f8502926b) (w 0x7442ce84dd0a3e 0x2b3459585e094c7 0x266c35a4acd961a 0x25ee4bd8370961b)) (q (w 0x2cae09688850595 0x2c1a2f1c5e30c2d 0x16e2583c863002a 0x28142814b578b32) (w 0x147c26e859d03a2 0x191c3008126940b 0x2d6e08988c896b3 0x82c4eac9d50259))))))))) (q (q (q (q (q (q (q (q (w 0x2d7e0ca838a96bb 0x2d125b0c87509d9 0x1a6a5a2c3bd078a 0x2d8e42f80150022) (w 0x2d963288883059d 0xfea5a6c5991699 0xfe21d2c44d074a 0xe9c1fb4b6780ee)) (q (w 0xc9c5a644138826 0x143c13681ec969b 0x17f44e44b698a2a 0xe9604183a49393) (w 0x2dae1fc802d07e5 0x2c025b6c3a707e5 0x7445174b01850e 0x25360e8894c96df))) (q (q (w 0xdd25b8c27107a1 0x15da494c5a51252 0x26b42778adb03ea 0x2dd62d285b696e7) (w 0x1dd25bbc3571519 0xeb45964b7981ba 0x37419282ce965b 0x2df602283b896f7)) (q (w 0xb322efc5df051d 0xb362ce832303aa 0x28f45bfc1d705a1 0x2e0631586270bca) (w 0x2e0e20d841709fd 0x20603a80810cf5 0x15c0e38275043d 0xa0e1418376970b)))) (q (q (q (w 0xb2a5c3c4bf090d 0x2e025c4c0dd064a 0x18d42884b818b3a 0x16ca5c5c5b50a1e) (w 0x10c41e74b8d861a 0xf32283c507171f 0x1216029842f090a 0xb625c8c0b70299)) (q (w 0xfc426d4b9381a6 0x32c3a34b958b46 0x4e403d8b978cee 0x1d1a5ccc6c3026a) (w 0x3f433b8b9b9556 0x13625cecb9901ee 0x2e8625d8b9f888a 0x1bba5d1c2e30f6d))) (q (q (w 0x16945134ba58cde 0x1f32513c5950a9e 0x99c2a28a270b9a 0x9d428c87cb053a) (w 0x1f141c38389049e 0x127c2ed85a30a5e 0x2e9e1e885cc849f 0x151451387cd0972)) (q (w 0x1f2c24f824f0526 0x1f141c482750a32 0x13542ed85a30a5e 0x2e6c438424f8bb6) (w 0x222c4f84b9b85ba 0x1eda5d5c6ef1753 0x93c3dc82e31736 0x2e8c3da424f8f6a))))) (q (q (q (q (w 0x2e6e09c8aab10e2 0x1d1a5d1c2e30f69 0x21c45cc4b9b9736 0x2e8c3db8b9b010e) (w 0x1f2455187469733 0x16e25cdc5db0f0a 0x1f342a785a51276 0x1d1c53a834f0a8a)) (q (w 0xc0c18d87850f92 0x2e6c3db859d0716 0x14bc3e287cb04ea 0x24ee3dc85db0b46) (w 0xe2a5cdc42f040d 0x8be11782fb053a 0x4725d1c5db09b5 0xd2c2e587eb096a))) (q (q (w 0x15145134bad8bb6 0x41c3e084a5175f 0x2cc5d687cd06c6 0xfc41e8813b0272) (w 0x8bc5d184450896 0x14643b387cb0f92 0x2aa42d1852f0f8a 0x1694490422f8bb6)) (q (w 0xfc62a783638a8a 0x8bc1a787cd0b2a 0x146429787c51276 0x2e643dc85db0b46) (w 0x1f2c5ce824f0636 0x282c1e18a6c845f 0x24860c98746849f 0x26b42ba422f845e)))) (q (q (q (w 0x142c505493b8d22 0x194a554c1070a17 0xcb414683731752 0x17543e687cb0b4a) (w 0xb7c0248b969733 0x2e5e43881350272 0x2bbe21f8aef1025 0x1464248839d0f96)) (q (w 0x1c0c0ba8b990b46 0x26a25ccc05700fe 0x3343a34b9d8a8a 0x1d9c5cc813b1747) (w 0x1b0c08380ff0f82 0xb8c18687b7172e 0x248411787bf0f6a 0x1604500886c972f))) (q (q (w 0x1a1443f86a509da 0x115c24884690cfe 0x2e8c33b4b99873a 0x34c5cc87c1020a) (w 0x4ec09c80bb0166 0x2e5c3dc89210bb6 0x8bc3df87cb0a8a 0x13d415987b49747)) (q (w 0x2ec628c8a9e975b 0x2e8e5cb87b91746 0x2ece5cb8bb10f71 0x141e24385070b95) (w 0x29d43a34bb5896a 0x270c54e83ea976f 0x12441ce84690d0a 0x280a5dcc5db08ae)))))) (q (q (q (q (q (w 0x15c5dc4bbb875e 0x8bc09a80bb0f7e 0x2e8c5cb87b91242 0xad415b893c9773) (w 0x1ed43e585451732 0x34c11787bf1242 0x2e5c3dc85db1772 0x2ee602583ce856b)) (q (w 0x2ef6245848d0966 0x21d44458bad13e1 0x40446a4bad8a8a 0x2eb4377886a977f) (w 0x169455d87cb0f6e 0x8bc3df839d153e 0x2e5c3dc8bbf0ece 0x8bc29b82b50f82))) (q (q (w 0x127c5cb87b9153e 0x1ee449085db09aa 0x12455e42b5972e 0x1ee45d882b49577) (w 0x21d427a42b5972e 0xfac5cc8665056e 0x1c0c3b3843f01e2 0x1f241c38a4b06a2)) (q (w 0xe7424885d90f0a 0x15945db4abd8a8a 0x17643c287c90b9a 0x2e641a78bb69733) (w 0x14dc55387b7157a 0x1efc3c287c90f96 0x8bc54f87b50bb2 0x1ee45d180571242)))) (q (q (q (w 0xad43e68bb3172e 0x2af625a84d4845f 0x17641178b998f82 0x1ee449082b50f9a) (w 0xb1c281422f972e 0x246423c847b0b1a 0x12409b42b590fe 0xc345ce42c785be)) (q (w 0x40c13681ee972f 0x168c16e82db154e 0x2b1453a4b9d93b6 0x10bc1e74ac5862a) (w 0x2eb62468ba38916 0x13fa5d8c0fd0271 0x16f25d9c551075a 0x11c09d4bb78a9e))) (q (q (w 0x127c2e74bc1826a 0x2f1618a83829787 0x173a5e3c10705b9 0x3c44fe4bc98bae) (w 0x2f3643f89fc9797 0x2f3e06580cd0ced 0x4c25e8c87f08f9 0x21a25e9c0cd00fe)) (q (w 0x8bc3e14bd58b2e 0x2b561388ad4845f 0x1ed25ebc59b10d9 0x10d41e84bd985e2) (w 0x2f7602881ee97b7 0x2adc5efc2dd15aa 0x2f7a5f0c34b13b6 0xd2c4ed8ab7154e))))) (q (q (q (q (w 0x1c943da82e70f6e 0x26125efc5d7045e 0x15da5f1c313052e 0x109a5f2c54d04ea) (w 0x21fc2aa83ab0842 0x22f427f44219136 0x29325f3c47b084f 0xa5c1c54a4d8b2a)) (q (w 0x22f42814297832a 0x2fae1e183f297d3 0x153c52688e90ae9 0x2f8e5f1818891d3) (w 0xe1c2e8826714e9 0x2fb64c2818106a2 0x2b025eccbd90f71 0x24645244bef80d6))) (q (q (w 0x6643a34a4990fe 0x198c1f44bf18f86 0xfac4ab86f097e7 0x1ac21f852710d2) (w 0xc5414b87030f96 0x176c24b839d0e8e 0xd2c3e6831b0f86 0xd1c3e48341047a)) (q (w 0x1c943da82e70f6e 0x2a8a5fac785045e 0x1d1c513819904ea 0x151428c852f0f8a) (w 0x2fd43df87cb0b46 0x1f0c2ed87850f92 0xb9c3db834b0f9a 0x2fd611787250f6a)))) (q (q (q (w 0x13525fbca530b71 0x127c3e185db17e2 0x1a8c2344bf597ea 0x1efc24b839d0d47) (w 0x1f2c28c852f0a8a 0x160c2ca87c50b46 0xd2c3e68bf50b02 0x176c17387b7018e)) (q (w 0x1ed411787250f86 0x7a452a874697eb 0xb6c3c287c90a6e 0xb9c3db85a317ea) (w 0x1c943da87c30bb6 0xc0c4c44a55845e 0x14bc3e281ef0db6 0x168c5ef87cd14aa))) (q (q (w 0xb7416d8051038e 0xb9c3db87c30bb6 0x2fd411787250f6a 0xa342bd49898f96) (w 0x2f7e2f3846894ab 0x8bc392898917b1 0x137428d84ee845f 0x2f66072847e9313)) (q (w 0x1d3a5fac3271059 0x1e425fcc117028a 0x176c26a4bfb861a 0x2dc08f8bf897fb) (w 0x2ff25fcc49b0916 0x1fc2294bff833e 0x64c09d8aab09a6 0x100c204874f019a))))))) (q (q (q (q (q (q (w 0x2fe439688190936 0x126c24580b7071a 0x2526042894888a7 0x2fe629a8531079d) (w 0x1ff2600c6030251 0x13545fe85d517ea 0x300e063846897eb 0x2f6434688cb0fa6)) (q (w 0xe4c1c88811092a 0x301640a859f071e 0x11443fe81770e15 0x301e0b784d317fa) (w 0x194443f849308fd 0x1c2c175828d06ea 0x2ff422887fd1052 0xe4c1c88bf509a6))) (q (q (w 0x126c60380e50b3e 0xc9444487d297eb 0x124c3a781450ede 0x126c60380e50b3e) (w 0x1ff40cc874e980f 0x301440c8bf5180e 0x260c2dc4bf5902a 0x194c37786dd06de)) (q (w 0xb8c186866f0d96 0x16941ca83930542 0x30163e98983864e 0x301e3fe882d1052) (w 0x13542cf8bff0baa 0x1cb440c874f0326 0x205424d87e917ea 0x1294570445388a6)))) (q (q (q (w 0xe4c1c880f1014e 0x61c26a4ae18b3e 0xe442498bd897eb 0xaf2604c59f0726) (w 0x2c5c34a4c0b91f6 0x28362598a0c962f 0x52a04fc09f1121 0x120a448c193030e)) (q (w 0x2c5e1c98391162e 0xe32606c4b90ba1 0x4d2607c0150016 0x12f42e84c11830a) (w 0x2db65b58b6c9827 0x13623dec7bd0d29 0x268c3544c158892 0x122c217848c982f))) (q (q (w 0x30660cf8134885f 0x306e36586330579 0xb3a60eca4f09d9 0xa8406e8c1f85ce) (w 0x308e30c820c9843 0xdc2612c2a10d95 0x64409a4c2796ca 0x30ae58d88289853)) (q (w 0x1352616c2ff0b9d 0x169446d4c2f8326 0x16644c188289863 0x253a61ac7d31867) (w 0xc9407888970b3e 0x12f425a876f102a 0x30de24f83930722 0x16642d28ba51861))))) (q (q (q (q (w 0xe4c24f8c37105a 0xd7261bc2a1072a 0x172c2e7827117ea 0x20641b285d5185a) (w 0x30e652984fe97eb 0xe541c8854f120e 0x30d661a882c9877 0x27c25fac7e917ea)) (q (w 0xb8c61b4c3d861a 0x1fa45fa87d3186f 0x21d46154bf59032 0x3c42cf84830d1a) (w 0x12f425a876f102a 0x30fe1c98391093e 0x2e440a680b51831 0x30fc5e48c2d06a2))) (q (q (w 0x2d654f85190bb6 0x2c6c3e98c250d3d 0x20a45c8c3950726 0x153c61c8a4c984b) (w 0x30e62d283950722 0x20b42cc85a51849 0x1ff454f8519016a 0x206422987e917ea)) (q (w 0x114e150866e816b 0x2fd619c84a5162d 0x134a5c8c5a51721 0x3942414c418872) (w 0x311643a8b1a9887 0x16943f485991849 0xe4c1c88c42984b 0x311e19c8c209887)))) (q (q (q (w 0x310c40a84b70ede 0x19d433885e91336 0x16641ca83930542 0x19d2624c49f0b4a) (w 0x16641ca83930542 0x2a7c3fe4c4b8b4a 0x309428c87d31866 0x45a612c8190fd2)) (q (w 0x12d405b85cf02ca 0x124c4554add95ba 0x31c56e88151812 0x1cb43f4838f0726) (w 0x309441685d5016a 0x136205ac7d31032 0x14c2454add8316 0x21ac3b74c09890e))) (q (q (w 0x226c25a84b7105a 0x20a458d869f1032 0x1fa4604849f0a32 0x14844144c25816a) (w 0x1ff44c1882c9867 0x20642ed85d51052 0x30ea626c5a30fa6 0x31343f44c3b864e)) (q (w 0xf2c28a4c25984a 0x1454028848c989b 0x19921e5c3cb189f 0x12d46044c45988a) (w 0x30942cc882d1032 0x1352612c0b50fd2 0x58426a4c518306 0xd72629c5d50b9e)))))) (q (q (q (q (q (w 0x173c26a85650332 0x30b462981490b96 0xd762ea80b5001a 0x66458b83250ff9) (w 0x2c5e078859f02de 0x57e192817502bd 0x1c2c0af83870ff9 0x181c58b84db089e)) (q (w 0xbf417f84830d2a 0x1dbc0a6814b01e2 0x127c24d84bd0fd6 0x4f41c988230722) (w 0xd742ea859f001a 0x309440a80b50fd2 0x13b443b857482bf 0x57e0af881885fb))) (q (q (w 0x176c4148c050ff9 0xd76416859f1032 0x181e2d185191721 0x14bc1e38abb0825) (w 0x31443b74877800a 0x25cc450874f093e 0x124462588190bd2 0xd7443b88110fa6)) (q (w 0x1fa41c8815f105a 0x57e6128815016a 0xd761c783931805 0x1ff42d285211875) (w 0x17542ed882d1052 0x300e1ae87d29723 0x1c2c175806b0259 0x5bc0c6818b0ffa)))) (q (q (q (w 0x10e461983e0980b 0x270c60284db185b 0x2f6434a86910c06 0xe4c1c880e5092a) (w 0x30e2602c59f071e 0x12f4414882d0a42 0x1cb40c384d5093e 0x2e9a602c59f180a)) (q (w 0x534265823505fe 0x135426d849b0856 0x173c4164235801a 0x5243fe82ff15c2) (w 0x22440c9819f0936 0x2c5c0a541498ede 0x1dbc09e849f0936 0x52c61684d08297))) (q (q (w 0x12545ec86911386 0x301411a81490e5a 0xe3c1c983911722 0x207440c859f001a) (w 0x2dc42e74149902a 0x2fd441642ff8b96 0x52c268844505fe 0x3409e823502de)) (q (w 0x52440888190b3e 0x4f640a876f01e2 0x176c4168ae10ff9 0x20543b7813d0baa) (w 0x176c603413d9032 0x14642d1414b8baa 0x1ac4414854f09fe 0xe4c1c882a10b26))))) (q (q (q (q (w 0x167c3e985a5072a 0x57c40e88190296 0x1fa461288150b3e 0x126e5d082fe846b) (w 0x20b425e8a7b02c2 0x204409e814b046a 0x167c05a88190292 0x57c3f48c25102a)) (q (w 0x4f62d28a4c816b 0x52615082e30579 0xdc20a5c44b09a5 0x586192815f82e6) (w 0x8d64118011181d 0x11a2448c4bb09a5 0x12cc11a4ae19816 0x2441fc4b17895a))) (q (q (w 0x175461a87fc96e3 0x260a5c8c4d117fe 0x20b441487fd0b32 0x1ff24c1c5d50bb6) (w 0x260c26d819f186e 0x300a5c8cb910fa6 0x310c34688cb0926 0x20b425a88150b3e)) (q (w 0x13443f4849f1892 0x1fa45c8872d1306 0x260618789809723 0x1f4a5d3c18309a5) (w 0x64c26d4b919722 0x300e19382ce97eb 0x225a56ec4bd15b9 0x1dbc19c80f1129e)))) (q (q (q (w 0xe4425784b1105a 0x1f4a4a7c49f0726 0x31141f249839306 0x301e2968c0580da) (w 0x112441488110e16 0xe3c1c88235088a 0x2e4405a849d0872 0x167c4a787d29817)) (q (w 0x2c5c2158815046a 0x2e443f480971816 0x167c3038828929f 0x13342578815105a) (w 0x2d424e4b17962e 0x2d63f48b91162e 0x167430385cb1059 0x12762d18531103a))) (q (q (w 0x10ac21688291306 0x2e443f480b5046a 0x20b205ac94f0f76 0x207461f859d0c0e) (w 0x1fa42d185190a62 0x301c3dd42359052 0x10e41c78391046a 0x1c2c414844b1022)) (q (w 0x8d65c880b5089e 0x181e1c783911809 0x168c29882ff0401 0x181a100c829093a) (w 0x8d410087bb0a5a 0x20441ff84390fd2 0x113c38588290896 0x1fa44c18b91016a)))))))) (q (q (q (q (q (q (q (w 0x80618682ba816b 0x2da211ac5291635 0x127629783c3189e 0x2062303c09b0159) (w 0x2d8434640b5816a 0x20843c985de8e17 0x1e4e0f3821c8bbf 0x41c46980911415)) (q (w 0xb7c0f28bbc8fd3 0x872410c0b5020e 0x1ec09c494f83ca 0xb1a58bc1031307) (w 0x10e426b42c78206 0xac43374b91893e 0x1fa441087ba977b 0x1ff441481390c3a))) (q (q (w 0x122c2d18a9f099e 0xb7c0e387d31032 0x142a3f4c0b5020e 0x12cc54187e917f2) (w 0x41c40c848b091a 0x2e5409c450b816a 0x12443a788110326 0x1fa61c7839308d2)) (q (w 0x1d3a410c5191855 0x1fa405d81350326 0x204424883e68fd3 0x64c09d8aab00ae) (w 0x1d3c066838f0722 0x1fa408180f9071a 0x2084353866b1216 0x2d440c85190b42)))) (q (q (q (w 0x20421c6c50b102a 0x1eec07f88a50122 0x2c6c11a876f0a4e 0x1b8c44d8649014e) (w 0xc342d289f10dba 0x17543fe8829105a 0x1f4c1c685a3153e 0x206405a850b102a)) (q (w 0xe360f282de846b 0x142e0168035026d 0x4e23f4c04b1529 0x22410e48218122) (w 0x2e56063888c9637 0x53a5fcc5ed05a1 0x99c2844c058136 0x238e14888e2980f))) (q (q (w 0x21ec1d781f907cd 0x140c13081d89817 0x14845d94c0f89fe 0x304064835e9767) (w 0x4400a86ce984b 0x42615c73b0016 0xb3a616c4450896 0x220c072859f0bda)) (q (w 0xbec11e4c3390fe 0x217c0058b6285f7 0xaf4010895c96c7 0x1d4415e4c358576) (w 0x30de08384888ea3 0x9ce139843707a1 0x176421bcac5070d 0x6a41004c398696))))) (q (q (q (q (w 0x17a44fe4201834a 0x167c44b80f10c8e 0x30fe2ed879e9877 0x24429880791759) (w 0x311637489f09887 0x1e7c09a81930e85 0x8043c34c498176 0x167c168864111ee)) (q (w 0x3fc080878b0f36 0x30fc3c781a9034e 0x23dc1004c4b81a6 0x69c19282cb0c82) (w 0x1ec42ea879e989f 0x804319889b014e 0x313c3c581070f36 0x1e3c0698c4b0ec6))) (q (q (w 0x31266248787187e 0xb6a370c4570dc1 0x2d240944c4b83ca 0x313e36d87a29693) (w 0x69c2cd83af0a05 0x15142774c538356 0x315e18d863e98ab 0x13c262cc54f0a01)) (q (w 0x40c16f4c5b873a 0xa2c5394c5d83c6 0x235e46b847c98bf 0x4e2630c069025d) (w 0x22943b14c638fd2 0xe1a632c0d301e2 0x2d2c2804c67830a 0x31a632185b89697)))) (q (q (q (w 0x2932539c61914e5 0x1a345ec4c6b893e 0x115c3374c6d8cde 0x3162637c1ab0352) (w 0x2c4262cc1ab034e 0xa2c3d64c718a8a 0x1bfc32289d30406 0x34c02b808d05a2)) (q (w 0x6a40d381350276 0x10c41e64203834a 0x1e40984c738a22 0x15143d64c758206) (w 0x80263bc5191622 0x80263cc78705e2 0xb7263dc78705de 0x2a7c3cf4c7d8696))) (q (q (w 0x32062ea8a7a98ff 0x1d8c3d8831b0f3e 0x69c507896912ce 0x31fc3c747638f0e) (w 0x31c23b1c7631907 0x32163d6851910ea 0x824168805718c9 0x1e8c298878305ca)) (q (w 0x321430c86ad18a6 0x1e1c0d281a9034e 0x80a632c7630a32 0xafc3c780bb033e) (w 0x1aa4172861d1346 0x1e5c29a8c710f06 0x6940d481a718ca 0x1e1c3b187ad0a32)))))) (q (q (q (q (q (w 0x16b458842038f3e 0x1e1c0d281a90576 0x1d8e320887511ee 0x1e3c588cc7718fd) (w 0x21d43c3876305c6 0x1d8e101864118de 0x14643c382e31905 0x8046414c658ec6)) (q (w 0x190447b878718ca 0x80e3b185190406 0x1e5a3b1c19f0f3d 0x14d43d887ad127a) (w 0x68c3cf8a9f1872 0x80c3c581a50f4e 0x31da61cc7430ec6 0x1e7c3658a9f0d3e))) (q (q (w 0x30e40d581a90b5e 0x24646294c3988ae 0x14c434f87970f46 0x314e28c8c770a6a) (w 0x16943d8834b086d 0x29ca21bc7a70346 0x2a8c21b82750cde 0x1d0c3cf85db012e)) (q (w 0x1e9c0d181a90ec6 0x80c3c584570356 0x31fc28c8c390f06 0x1eb44a087828407) (w 0x6a40d385a318a6 0x1e3c21bc787061a 0x1b2c55747638406 0x17543d887ad0b4a)))) (q (q (q (w 0x1e7c4a0c1ab0352 0x1e3c3c3830d08ae 0x1eb2101c7630406 0x18cc36585af127e) (w 0x6ac0d482f313be 0xc343c747638f0e 0x168c3c385db1282 0x1e0c629879f8f3e)) (q (w 0x80c39084570ec6 0xea421c83f28407 0x312439047638736 0x6940d489df057e) (w 0x10ac26d493f8f0e 0x175c55385a28857 0x165c3d8859f0f16 0x2506101859b0f46))) (q (q (w 0x2e2c16d85c5086d 0x18743c18c5303ca 0x167c3c58787034e 0x1ec43d689410f1e) (w 0x80c2cd87a30b2e 0x1e1c17989de8407 0x117c2bf879e886f 0x151418684f30b66)) (q (w 0x1e1c3d681ab034a 0x268c37486390d4a 0x13ce31c86a518ee 0x7941868c4f0f61) (w 0xb7424582df0b8e 0x18e43528b108c3b 0xb02279c4f30f1e 0x310c09b80bb061a))))) (q (q (q (q (w 0x1e2c3908783020e 0x1e3c17182f105de 0x6940d4893f187e 0x13cc3c382030f36) (w 0x25062798c788f3f 0x2ec0838c43026d 0xb8c16087830f16 0x1c84100830d18f6)) (q (w 0x1e6c0d281a91282 0x80627987870406 0x4ec56282170715 0xb0449e80bb0f62) (w 0x6443d381a30352 0x1e7c29a87970e86 0x1e1c0d284f30f5a 0x1ec2539c2010f1e))) (q (q (w 0x9d447186d9068a 0x29cc181838b070e 0x14c43d187430322 0x1e7c3d381a3034e) (w 0x68e100878f0f5a 0x9d437f819b0715 0xaec1028c5f0606 0x1e0c554878b05ca)) (q (w 0x31c435486210346 0x1e6c0d281a9034e 0x13cc3c387ad0406 0x8043c7879f0a32) (w 0x15344ed87b08347 0x11a42c1850118b2 0x24644858497073a 0x1a7c35387970f46)))) (q (q (q (w 0x1e2c63b85350a62 0x277c21b82e70f06 0x1e3c0d18721018e 0x69c28c879f0402) (w 0x13cc3c387ad0356 0x18720d2cc7f0347 0xbbc3c58783020e 0x1e1c0d3893f05c6)) (q (w 0x250439084f30f5a 0x80c3cd81a50f1e 0x234a0d1c1a30b46 0x1fa420041a581f6) (w 0x6a65298a4c834f 0xd740d5c2350e59 0x80e1758b888403 0xff211ac1971809))) (q (q (w 0x148c522435d8a76 0x13ce28d8b08886f 0x204a30ec59f0f55 0xbac5bd46ff8a4e) (w 0x1cb60068bac8e43 0x5823a1c59f17b1 0xb9c5ca416185d6 0x1b8624886e08f07)) (q (w 0x2bfa2b5c0050ad5 0x166457b47878a56 0x1e3e2cd8a488f17 0x2bba3cbc51f16a5) (w 0x167415a479b8a4e 0x10862508420856b 0x235a3cfc59f17f1 0x147c5a747a38b2e))))))) (q (q (q (q (q (q (w 0x13ce2ca84f28f4f 0x1e1a2b5c07d0ad5 0x10ec2104787892e 0xfdc01a84128843) (w 0x1eb62ca8b4a8f57 0x1cc23d8c4dd12d5 0x1f9a409ca7112b6 0x2ef423448d79626)) (q (w 0x13fc5378478927f 0x2506356868d075e 0x256e2b184b90b95 0xbdc0578b2712bd) (w 0x81415f82bb04b6 0x18844d1896505a2 0x7442ce82a11336 0x90c15d425b8346))) (q (q (w 0x18844d1825b040a 0x81212dc1d10542 0x147c59482630bc6 0x178e3d381d10b3a) (w 0x8c59380af0bc9 0x220c15f84f105a2 0x186430b88f710ea 0x137416280b50542)) (q (w 0x74428f81b90b3a 0x6c15f40238346 0x2d415089a304b6 0x1aa440b425b858a) (w 0x8c104820504b6 0x298c16280b50c56 0x178c26e81d10a3e 0x1e9c29e81b90542)))) (q (q (q (w 0x28b433840238346 0x91401181a30b4e 0x2d412d86a909de 0x1e9c29e8a63058a) (w 0x140c104803f040a 0x13742ce81d10a3e 0x96e0e082be848b 0x21ea2f1c8fb0585)) (q (w 0x21fc3cf46818d02 0x36423f479f9106 0xebc24a845b88b6 0x305c27848178b36) (w 0xd6c2e7495f857e 0x4a4449886c92d7 0xa3c2ef863093bf 0x2694280428f8346))) (q (q (w 0x18c61d784fe8bbf 0x39409549a589ba 0x292601e81d8948b 0x298e03c81e30439) (w 0x29be08280fb0d2d 0x36006800501a1 0x11e406c83b312b9 0x12aa4aec1a317ae)) (q (w 0x11fa255c6250d32 0xb4234cc59b075e 0x1582154c0eb0552 0x3dc368456184c2) (w 0x5436a4a7181fa 0x29ce38b80110016 0xb62215c42b09a9 0x9842bd4aaf8692))))) (q (q (q (q (w 0xd4453d4ac584b2 0x2bde43a86ec95df 0xdba141c1770505 0xc9c2cc82a116ca) (w 0x9bc12a82fa95ff 0x5ac472814f02a2 0x956085848a82d7 0xf0c535426f896e)) (q (w 0x198633083ba85f7 0x23960d184a111d9 0x2c26374865906dd 0x4b243cc2a310f1) (w 0x1522588c0df02e6 0x68c4ff45498346 0x74e0d181d293ff 0x28b2001c1a30005))) (q (q (w 0x68c1af4a2d8346 0x17860d185e086bf 0x18aa2f2c1a30bc9 0x68c212462b8346) (w 0x189e0d18626884b 0x23b22fac1a30be9 0x68c56648ed8346 0x8a60d18228959b)) (q (w 0x2e0251ec1a31479 0x68c5474b138346 0x1d460d18750951f 0x30925a5c1a31869) (w 0xcb40af41a38346 0x2d3e08988d482bf 0x76a4e6c5851399 0x8ba5a9c5e50c26)))) (q (q (q (w 0x17943154b6585de 0x2e0608382de96f7 0x2e2617880c712f1 0x2e5629a80910441) (w 0xff25d6c08b0431 0x146c3d64bd98346 0x4e23d6c4dd0a9e 0x18440ec4bf98116)) (q (w 0x12842de4c058c4e 0x30d603c8138984b 0x30e62cf80e513bd 0x5400580110da1) (w 0xd7c1fe4c3f909e 0x31261d583e09887 0x2592533ca7514cd 0x7542ae833718d2))) (q (q (w 0x314e086848a989f 0xae10f802b0435 0x1b5e39e86d70e61 0x136a62cc4970f7d) (w 0x2a1c2764c5f833e 0x3196249886c950f 0x3d2634c4190ae9 0x79c62640f58006)) (q (w 0xb9c07282ce989b 0x11f2637c2a10b3e 0x31c62cb84a501be 0x104263bc39d08d1) (w 0x4e406680cb00a6 0x1bc28b873b0276 0x8343ae81c700ae 0x1aa404b862112de)))))) (q (q (q (q (q (w 0xe740dc870d109e 0x217c41c87c90a8a 0x168c28c852f0a62 0xdec2a182750fc2) (w 0xd2c431496f86fa 0x12c1e64c798fee 0x31ee0dc820c879b 0xeee339865d0775)) (q (w 0x31fe09c80b30275 0x7444b28a070415 0x15c10b87c905ca 0x281e2ce851904ea) (w 0x8c414c80a102a5 0x2861bc837b080a 0x6e416788bf057d 0x34405087c905ca))) (q (q (w 0x2ec20880fd029a 0x4e409d8c7f01a6 0x8ec150859d140e 0x215c1bd831b081e) (w 0xdf42d187e112de 0x3e408184108143 0x12410b81ee81a3 0x1fdc068813905be)) (q (w 0xdec11b85a30142 0x217a050c96f06fa 0x3462d18519175e 0x3420a6c9490eb9) (w 0x218c3be8845094a 0x9d41a58349020e 0x1b0c4b7885706fa 0x532068c37b0142)))) (q (q (q (w 0x25b20a6c0a106f6 0x274c0e882750a32 0xa8417282cf0c8a 0x168c36180d30b3a) (w 0x3443fb814d0f92 0xdf41bd831b0142 0x2863f0896f10ae 0xb2a068c1d112c9)) (q (w 0x223a0a6c1d101ba 0xa643e442178b4a 0x21d40b886ed0e2e 0x1904063888911ee) (w 0x37418d82e71842 0x102c20780a11856 0xd2c3fb87e1080a 0xdee43183510efa))) (q (q (w 0x124c5a384b5109d 0x103c0508c2b06f6 0x25bc43182ff080a 0x9d41f8840b06fa) (w 0x15144b788570636 0x16742ca8c788143 0xdf64ff85b886f7 0x215c1bd80a110bd)) (q (w 0x146c42f40a192de 0x2864b788570142 0x4aa38bc1710259 0x180c0954889818e) (w 0x25be2eb85cc911f 0x8a503c0a10a86 0x34415d83310496 0x220c47b85950542))))) (q (q (q (w 0x21d427786171232 0x147c26e81b90c32 0xb6c5ee82dc975f 0x2f7627b80a1046e) (w 0xb94610cbaf0409 0x6e45ee87f703a2 0x1f2428f82750fc2 0x10925eeca0710c6)) (q (w 0x2ecc1fe824705ee 0x222c48c84ef13e2 0x1afc35e825f10ea 0x137436c83f10a8a) (w 0x20e428c843f0af6 0x208c29c88c30b46 0x31e62d2854f0b2a 0x31e217bc2f711d9))) (q (q (w 0x102c14c8a7304ea 0x2f7442f8405081e 0x30fa503ca0710c6 0x1014207840b0bb6) (w 0x168a503ca0714e7 0x281c42b8bdd8a5e 0x186447b89a098f3 0x9d43f081b9041a)) (q (w 0x1f24037851905da 0x20e450388570a62 0x82c0e382da9907 0x176c0d084da990b) (w 0x1b242be8439109e 0xa7428c82750c42 0x151411b82310a62 0x321e503885710be)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769950938648330244),(5,1053962173398220933),(6,10470203527),(8,1053962173398220935),(10,1053962173398220947),(11,85771705958532),(17,886396200108261897898589257769),(21,1044931881915957381),(64,7084310912915574169664),(75,15099961385),(79,539803820480350808250998997125),(80,129205569839281),(83,1720444882482896927),(88,130869245464505973024653331),(90,1491011),(92,716158662482231443),(104,767558491468922935149192454185),(122,163424406791147737239764647940),(158,1720444884228038750),(164,11363487116369903132692),(165,1013431975708008608),(166,767553956484439344097144332313),(175,96718751334932021088870425),(176,11806208974138932191257),(180,5152281742740121736583994464714894),(181,38884421972781735581290032291088875668),(196,77379886400860856299806865),(209,1842008535035191302),(210,1040449724912705683),(211,532376181093206766191595561092),(212,13245334269153927553118),(213,548888),(226,11544076420),(233,2150190453584585897409895756611588),(236,10846928735012546469894),(237,10847144907794660253702),(238,10847144912193109417990),(246,819750800968704134),(247,1035923583082487942),(248,1035927981531652230),(251,140754602934335),(253,38386604798998067085049887),(254,1720444882482872351),(255,113260906135695),(256,186922882850869),(257,11437274089914821238809),(259,1035945575865442438),(267,14093884494345543671870),(276,311992928795602618697247981598),(279,11274756136),(282,8301958157414907936913),(290,59488956659650241290534362150435323908),(295,7933005275836798148755),(296,9445746381769931989140),(298,122060220391571),(301,11363446580124630286341),(311,123709487833235),(313,16040902799),(321,96716463916146683206115345),(327,18610368442077862137924355328336510980),(331,633896029395852148002358796433),(340,93696104843579114092019731),(346,8376892688969619483514553105850423),(355,100615582810247),(357,11437260579666835849238),(358,93695551342177711003418671),(361,6715326459403781218327),(368,968378385771577503),(379,32039412209135385936511020),(380,130870721258093759498174490),(381,1040455223679312073),(382,34156213174255431224787012),(383,1153061707776245966),(384,855787295844065437),(396,12685009052),(415,14093884496544902029359),(417,8633945526239057166495),(426,864775251094970432),(430,224307687571522),(431,1842008532686258180),(433,38387748713333109763326000),(445,1058452028122914919),(446,7748194942241507982292309315633196),(454,127005875314838),(459,887298196832829572),(460,896305396087570564),(464,99135754527523827993346053),(466,1044947826981871749),(467,13691822212),(476,12027664488512367419398),(477,32040297706899067997011974),(485,127558852731015),(486,963883583378350217),(487,1035941177416278150),(488,131407076245678),(492,102761941663535759114797065),(504,38387748713329811161333808),(506,69823140833611887920095368),(510,224307486244930),(512,923326993851793540),(515,932334193106534532),(518,986377388634980484),(520,129202415255684),(521,1044945627757215876),(528,124826276857160326758129737),(530,1842030525603495980),(531,103669742959008987713650758),(533,140752589545632),(535,14430101654),(539,13208440776058034642985),(553,126035018231857714196570165),(557,103367511405016790553796627),(573,12617996333166656798742),(576,1906764406486890619787100750528520),(578,122608969900183),(583,1148536115969646727),(589,633902377621630839240072102047),(590,1040449724912943272),(597,4649056940367345631262),(609,140202430685341),(633,1612358493171146822),(638,127004733988935),(643,77380661344274632450572422),(644,139654017433774),(645,108312164221061),(676,2576145826152975204138546903777321),(687,33854018603831621241552942),(688,13503584176538181550119),(691,139654017376430),(692,1387141674270367769),(693,127007083274375),(700,3023177),(713,15643388478538002350130),(734,1720444884026638398),(735,314470018906806646048475709472),(736,314470925970277389024216006687),(751,59489240650539215899052608955766726694),(752,1787965337157812228),(753,12580949705037439074324),(754,1823994134176776196),(755,1603340847951798340),(756,3514711),(757,103670074928321627548999702),(758,12617996333166656643094),(759,11843318661460032880688),(760,124825944559043676800860182),(761,3252489),(762,1769972931565568044),(763,2629943),(766,3449113),(768,3514649),(769,3547417),(771,62871706577752443885592712),(774,3350817),(776,3252519),(778,3350823),(781,3449129),(782,93694961046367352297766943),(783,17281748995341499459412008397556727816),(784,3547433),(785,213862125781058),(786,216061149036610),(787,1783483730447679532),(788,220459195547714),(789,1819512527466643500),(790,864775251095085120),(791,13134568226418313043973),(792,886400735498763035597200875593),(794,127006949040254),(795,9371635123209427206198),(798,115154169283418501283086356),(799,104465886863513),(801,3137847),(804,3449189),(805,222658218803266),(807,80273342496875),(812,3547457),(813,3187015),(814,3252551),(815,3252569),(816,15053002574194771812358),(819,1153027619761283232),(820,127001042673703),(821,3514697),(823,15385134061506068627506),(824,15938536383717355175986),(825,217710416478274),(826,15790962431127678763058),(827,756685010740740136),(828,900800198816596040),(829,864771401797632064),(832,1535784103621238822),(833,3449173),(835,34155991723242457521225748),(837,2924887),(839,7674552683927042113669),(841,2810167),(843,1143994578694602878),(844,103366958002694580072947734),(845,80273342496880),(846,963850593599782998),(848,9445881511752878506199),(849,32644834493763466801217556),(850,3481957),(853,257522661258232984157601185800),(855,3449191),(856,3481959),(859,3449175),(860,819735405523927094),(865,87971199107205),(866,34156139297190099395354641),(869,15237560108916392214578),(870,1035908187637710950),(871,684627416702812184),(872,123155101302916),(873,80273342496820),(874,657604719426961424),(875,900803498022150168),(876,572019281995628582),(877,572019281995726886),(879,1013415480080408640),(880,463918595274211350),(885,38387896309802597393875004),(886,881506399244266207247021187092),(895,1657386790178791441),(896,7084373967159050666048),(901,1544794052796104772),(902,13134568226420125245481),(907,693273020434019437374643249160),(912,93696104744499372198453273),(918,1035946125218201747),(919,126034353923870186818412585),(929,103366404595866019574505497),(936,419245489656327940694835022079388746301444),(945,1044945619904946245),(952,711649014467035166),(961,10330568524685056933913),(963,1477224663141916697),(965,115463853326510728799461423),(966,574464933503090080909326614660),(967,1022571721747150195846537592854),(968,508939747000229929),(969,8560329674634894049415),(971,31132348864502544201973768),(973,34155401359870407622139912),(975,1022566885453503851782761398294),(977,945889557857576023181557948438),(979,1612349146650828841),(981,1044945627757322376),(982,4685981958111276548134),(984,13134550211471859949609),(990,103669742742809814099181590),(1002,115759000938956105846243350),(1012,968374535467376775),(1013,9408893443614701092999),(1023,11879620740),(1033,900803498021822473),(1035,12618036865012607426579),(1037,1035937871297044532),(1039,126452360929332),(1040,905316444572688534),(1042,10469515325),(1043,7379517371482253041727),(1045,215420307399721715249061290004),(1047,26296534923593984560586772),(1075,1720444884563640382),(1076,1720444884563509310),(1077,1720444882952577055),(1078,12618104422856315822102),(1079,9408893426020367302818),(1080,6752265019837868179496),(1081,1148541613997826208),(1082,3416421),(1083,15503794311),(1084,11363464597822077575193),(1085,1612345297286537254),(1086,140202162643142),(1087,3383639),(1088,2810185),(1089,3383607),(1090,2547993),(1091,19607897943394122334570776875350802452),(1092,84628054252211732979302408),(1093,3416445),(1094,84628017358724685541613588),(1095,130869466852455905547681800),(1096,1013424279260496031),(1097,2810137),(1098,117653717458996),(1099,93694961032856553415680031),(1100,122060220391577),(1101,3383679),(1102,3137917),(1103,689133764974657566),(1104,12617964799721787023391),(1105,3121521),(1106,1013397337601654920),(1107,869282149525799048),(1108,13208400242012188368966),(1109,1544783056203186196),(1110,3121473),(1111,192971404853314),(1112,106113677860894),(1113,689133215487098910),(1114,17114661089),(1115,3121461),(1116,1153061706769375391),(1117,1531271706961149972),(1118,2941271),(1119,2548021),(1120,1148518521434792086),(1121,17181515945),(1122,1153021571506962486),(1123,1153008370857607198),(1124,140200014766230),(1125,3416405),(1126,1044962120432017577),(1127,2629941),(1128,7084117225690567483415),(1129,127008023060630),(1130,123709487833238),(1131,7932964725840985636894),(1132,118210990096519),(1133,14093884496543291547703),(1134,3137857),(1135,2576158201926037273334191793561622),(1136,11843079942089057009684),(1137,8633945523490613698722),(1138,314468810017979600957679714348),(1139,139651399532613),(1140,314473646385435442613838397520),(1141,3023207),(1142,3911061060685136248876),(1143,100616656568455),(1144,9408852893621573304462),(1145,824242854582845492),(1146,140202162249881),(1147,3416373),(1148,10367340416192292995092),(1149,2793781),(1150,217902232402538453024372981780),(1151,217902232402578986520732270612),(1152,2924885),(1153,31435687268180657363517460),(1154,855784546259771542),(1155,14093884496544566927422),(1156,160950341060667709701239373856),(1157,3514709),(1158,88520954216500),(1159,963858841211682880),(1160,88521223381056),(1161,88521223381022),(1162,127554691555464),(1163,1013428126947205270),(1164,3383655),(1165,2941285),(1166,126033763628059828112760852),(1167,9445881507353287975065),(1168,1013402285940875304),(1169,8560329678483520290951),(1170,93696436785893249061896230),(1171,633896029395852146353091379345),(1172,314470925933212750347128668192),(1173,1071984270166646953),(1174,968374536138596406),(1175,10920981434131632431142),(1176,93694961046367352297668639),(1177,11474167581912007639072),(1178,1715930838636183620),(1179,905311496300576913),(1180,15348200035464847687728),(1181,12654975401803033411664),(1182,572019279982460964),(1183,69292905601647017956324704017411645477),(1184,566272399024613354727307357104507089207369),(1185,2793769),(1186,2531625),(1187,314473645684251975838515740710),(1188,761196308493181061),(1189,2231322579062941979623303044972566),(1190,17282053194344027993389681465626984456),(1191,8560329682331811217544),(1192,3137879),(1193,115759001083088888255889478),(1194,96718751334929821528752159),(1195,3449161),(1196,7748766872050519959116362566647870),(1197,1153061707843379407),(1198,3813588059840283505256000939252501531062222852),(1199,257521149362949080337843781652),(1200,11363464596172743024676),(1201,1481732661419999252),(1202,93696104730989123407880230),(1203,93696104744503220824875046),(1204,11437553318590417379366),(1205,1153061707239055519),(1206,89464347826480609927438374),(1207,140203706032318),(1208,109964048244800),(1209,12617996333166656798775),(1210,12214706230),(1211,160950945671164982053786910752),(1212,160950945671164982053786877972),(1213,36876222287734175758221344),(1214,36876222287730876753510432),(1215,103669742715787666243502102),(1216,1711434936193916973),(1217,905311496300576903),(1218,77379886400854259230040221),(1219,11363446580124630458388),(1220,1603343596999467044),(1221,99135164164157825475747865),(1222,13422665800),(1223,14429634655),(1224,14429184023),(1225,13422338100),(1226,109963377156150),(1227,109962437632040),(1228,130870057148278909912268808),(1229,3547447),(1230,92366023761972),(1231,13422690373),(1232,1387138925356941337),(1233,3547445),(1234,108203214782563847118708809),(1235,1855545172642144297),(1236,14021128836867210903612),(1237,812120101089475198925517692953),(1238,3481969),(1239,140203706007647),(1240,12101573067495239655494),(1241,122060488827037),(1242,2531609),(1243,2924873),(1244,549501281845608484),(1245,2924841),(1246,100059920670745),(1247,105565330546713),(1248,11363446580124630417433),(1249,3481929),(1250,2695449),(1251,10469187605),(1252,10367362937489166041120),(1253,756683907134595081),(1254,1720444882952634419),(1255,2793753),(1256,2810165),(1257,3481897),(1258,89765988985562362099712008),(1259,84931392655893696445202454),(1260,1785067471473744751977227037753366),(1261,1153061708312879287),(1262,15975132598552018321433),(1263,2393557092557860778727296989315092),(1264,97019543903250137147932680),(1265,1785012995462407642489164067422228),(1266,2576145825245690521095919175467039),(1267,819716710671261719),(1268,10367322400144314630164),(1269,93696104703966975753502742),(1270,103367511405016790554009622),(1271,97019543903250137147949064),(1272,208915397484604),(1273,12281438231),(1274,693273020434118520414937350149),(1275,89463204128348039465451528),(1276,99437395542479395497361416),(1277,8523260544995784310824),(1278,12618104422856248598550),(1279,4685972950910142726188),(1280,140752589160543),(1281,2576145825245727450618361171550216),(1282,31132422651478839509983240),(1283,129205569724519),(1284,84122572750881),(1285,1035946124077498521),(1286,1013428127551512736),(1287,93696104744499372399837215),(1288,1711434936193818669),(1289,948300457841202021045948170271),(1290,9445881489758954578080),(1291,732891938021731965830582026265),(1292,905316444572688532),(1293,7416352313389977116820),(1294,96716463916146682937737233),(1295,93998336303003415255498774),(1296,124523196739434889154707524),(1297,122060220588185),(1298,963862685005815845),(1299,38387564223371075929227312),(1300,2576168112700828905866535981408297),(1301,117657945448500),(1302,3911083585280879411204),(1303,160950945523586523114898718742),(1304,123158724812825),(1305,1153061708313141463),(1306,103669226351078687398985736),(1307,732894658104826098746225115161),(1308,140202162249878),(1309,1013416029836214296),(1310,14647012062339038109700),(1311,2393604140929220610521119093817382),(1312,128108541313065),(1313,140752925032489),(1314,693273021577830176428195479560),(1315,963859941059395735),(1316,10846928735012546469897),(1317,633902377769060657947357741201),(1318,14093884496544566927454),(1319,3137893),(1320,314472437459624835183314337840),(1321,3137895),(1322,111225344864159681416273937),(1323,83572884127879),(1324,104464745152564),(1325,77380070868302693309612176),(1326,125732122559049518329397256),(1327,91269531877428),(1328,196271013724220),(1329,8560113501852780404871),(1330,123709488226502),(1331,633896030576466281221154160797),(1332,633893309312767023936848658604),(1333,123709756727494),(1334,118210789040275),(1335,9371914347487110922366),(1336,1008893737974292612),(1337,17248903361),(1338,8633945525139679756445),(1339,127558851551271),(1340,1153045214363574432),(1341,1153061707440439455),(1342,123708011454516),(1343,102766074229612476140879892),(1344,3023129),(1345,13356163207),(1346,93696104730989123407626259),(1347,267426484172910315087906504712),(1348,93696104730989123407650835),(1349,140752589668433),(1350,127006345191599),(1351,38387305833825161768788012),(1352,108205613039445111506534503),(1353,752189108969980039),(1354,118210789040281),(1355,106115154305174),(1356,1720444882482815007),(1357,13171484235866900856880),(1358,140752589160529),(1359,15571099841),(1360,126035018231848917231091749),(1361,633896029395829624506663829661),(1362,869299739899117598),(1363,9445881511752878268599),(1364,1049456922959610009),(1365,905311496569036933),(1366,1144014369366417449),(1367,869295344537821334),(1368,572005537026596895),(1369,7379566928127430246472),(1370,107598382910840814178697225),(1371,140200686051494),(1372,963880278937100359),(1373,127558852092039),(1374,1153061707440644256),(1375,12281241623),(1376,812122821762932697843544236040),(1377,14130714926600017281072),(1378,13577312602188096593959),(1379,572004986331258911),(1380,1153027620096704575),(1381,1153027618216861757),(1382,8052809885670516225224695043317785),(1383,819742001116930071),(1384,886400735498763035596462563366),(1385,14093884496542821785631),(1386,16040517807),(1387,13577880060690558484528),(1388,140202162643145),(1389,13208400242012188368934),(1390,9445881507353287975057),(1391,963870386419851397),(1392,217902232402556469072351346708),(1393,257518127564985448369496424456),(1394,140202632265839),(1395,79169199677481),(1396,38386604799000266108305439),(1397,8191178623676855869590),(1398,9445602261084432236694),(1399,1153061707440464031),(1400,981897982156210240),(1401,38386641791579701098307606),(1402,684626311486185496),(1403,1032535084037082600784714342420),(1404,633896030576466281221019943071),(1405,118209782243481),(1406,846786653983331405525146026057),(1407,314456417236916848212872396822),(1408,105556404936721),(1409,864770297587703849),(1410,767558489734897463723628347399),(1411,1144034165945630846),(1412,14056711752231344865328),(1413,115457101795695840444506143),(1414,2941239),(1415,15385134061506068521010),(1416,693273021577870709375000322056),(1417,28317776302989068642133190450579977017154502541316),(1418,767558489956262898957153460249),(1419,905324141154082951),(1420,1603343596730990660),(1421,8560194566646207381637),(1422,25502244924),(1423,208915733028924),(1424,185274823458882),(1425,195720251244580),(1426,767558489734897463724165423142),(1427,108203214755541699262603271),(1428,13208400238713585934383),(1429,1785005566613209172068741805162504),(1430,886400735277397600364078424137),(1431,1603340847951962180),(1432,1720444884563615838),(1433,1071984270166909129),(1434,208915396960301),(1435,15237542089569006403621),(1436,732891937394475107831146151941),(1437,89464347826477860678475781),(1438,84930876002923001273417736),(1439,17281748935912820717339926705188536328),(1440,195720251244612),(1441,14093884494345342009403),(1442,579421832775745762476176982148),(1443,981902380337037398),(1444,1785012996067018162277865350152212),(1445,51177427966275843802265994059768283142),(1446,124826276771579287373799446),(1447,123709488029855),(1448,84930876147055783683063816),(1449,252559716987521837668862312452),(1450,732891939128536614101445804040),(1451,14093884496544365264951),(1452,93996048654502607250948104),(1453,140202162446495),(1454,17281748935912820717348933904443293704),(1455,9445602263833278390417),(1456,1878060425221521476),(1457,119860593524848),(1458,92363339276341),(1459,8560226109437932347527),(1460,8560329690579020873862),(1461,1044949476249747589),(1462,1044949476451098822),(1463,2089249140121645640189681982504982),(1464,8560226109437932544153),(1465,578539513939236769778528472925482716512297),(1466,1720444884563640414),(1467,127005875363999),(1468,7895918079571503816727),(1469,262463237744553761983627837444),(1470,12027664488512367419431),(1471,767558491468895913001336619015),(1472,118209782268057),(1473,108203214755541699263078479),(1474,1044928025571155977),(1475,140202431144134),(1476,19647332235247982129446937),(1477,140203706351847),(1478,1711434935858372661),(1479,1076486768202145926),(1480,1153045210403168337),(1481,104465886920727),(1482,905320293467455641),(1483,114861087454134189859282997),(1484,77380661308216144925737000),(1485,1035950524204638342),(1486,77380661164113053021962393),(1487,9445746397715132653728),(1488,9445746389468392456351),(1489,8486470657790797070470),(1490,14130755464493819117618),(1491,1013431975908991133),(1492,229256362598460),(1493,210564664926268),(1494,6494015113553259995281),(1495,89767428043282490084204585),(1496,720663361822457991),(1497,108203214796074095909396553),(1498,77380661344276281718014086),(1499,14093884491596093440062),(1500,1035941177416278153),(1501,2576145825245727513670405222178824),(1502,1032478869355378394698168442901),(1503,123709487833241),(1504,87971199090823),(1505,140754602672223),(1506,7121298993149721706653),(1507,118210252169369),(1508,140202632290494),(1509,103367511432038388519591967),(1510,15237542081323004928022),(1511,6198813158030546354216),(1512,124825944730198607066185750),(1513,5903665252851260727429),(1514,1720444882952839230),(1515,12618036868861905264662),(1516,3911061060684800499718),(1517,131407076384942),(1518,17181761737),(1519,107606942218118059310743572),(1520,9445881510101060608168),(1521,77379886400846562447302801),(1522,13577880095875534782568),(1523,19608344260406572436277187413438677014),(1524,103669742931986839857840166),(1525,8560329699926614810820),(1526,633902377769191265085330546845),(1527,812122821762932697843544301585),(1528,106114147688488),(1529,124523196739434889154707464),(1530,1153045213624901785),(1531,13245334269154263154750),(1532,761196308224721041),(1533,508942495779299369),(1534,123709957873824),(1535,123709957873817),(1536,130869466852459754039722004),(1537,767561212105432901075004178454),(1538,262460819745340580137078677510),(1539,139654017433777),(1540,14899929223),(1541,59489605699247644318577404803434225701),(1542,9445881514501254799550),(1543,59488916131983744046680402108340305926),(1544,869282149525799060),(1545,9445881514501254660255),(1546,9445746397715132317841),(1547,2924853),(1548,1013416029299327124),(1549,2474746155116483258299711521964052),(1550,1724938037890924612),(1551,767558489956258394258014412822),(1552,21103604058716894339715534313081847844),(1553,125732122414916735919751176),(1554,14093884489945752133694),(1555,2393485284176568275008928950255638),(1556,869281050014171284),(1557,981897982155882520),(1558,8634089656273023344775),(1559,1153045214564425881),(1560,1720444882952658999),(1561,1022566885453503855081363529753),(1562,761196308224721031),(1563,999917328065290393),(1564,232759326963668714166191071252),(1565,232759024215731998594093719583),(1566,1711434936193916981),(1567,123159933731020),(1568,123709957603409),(1569,3911061060682451566596),(1570,237502699806780),(1571,93696437024583479422345241),(1572,812120101089538254818597478468),(1573,127006345191593),(1574,1044962121572753543),(1575,314473646569880338961296433199),(1576,1153045214564442269),(1577,122060220588179),(1578,1603343596730990628),(1579,100615985504319),(1580,900812290423848985),(1581,1603338648525807652),(1582,100616656593031),(1583,1153045213625196697),(1584,693273020434064477219409002513),(1585,7932924198398115102855),(1586,12618104422856248205334),(1587,9445602264933595340953),(1588,111225344864161882050388047),(1589,14094316844858177626215),(1590,20273120502716045236961941648503619609),(1591,11437373172956055117849),(1592,103367843446410118131081241),(1593,70126220897290830721892486),(1594,6752269527285920596103),(1595,1531272257321115668),(1596,1153050710713573553),(1597,89464347826480609927438344),(1598,140200686051478),(1599,87971199082632),(1600,140202833592479),(1601,71032988985923852889939993),(1602,732917933985353553754569646088),(1603,1337698297583247537)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569932,get4 s2569932 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569932 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x321c64282f30fc1 0x28413a8c830fee 0x14c43e4806f0a32 0x320e41c8a0710ae) (w 0xa8410689450575 0x2a7c4274c858372 0x31e2641cc83190f 0x31e6641884f0bb6)) (q (w 0x1982641c0e50f3d 0x16443a1466186be 0x31e46154c8985a2 0x31e6207840b080a) (w 0x1f82645ca9f187d 0x25c1c383030f22 0x1f240cd8c3f0bb6 0x322c298885f053a))) (q (q (w 0x31e405082370462 0x215c202840b081e 0x174c43140a1940e 0x103e04b822e880b) (w 0x1902028c0511525 0xb8c4b2830d1752 0x5a2503c5a50fc2 0xa6a0b4c053009e)) (q (w 0x2a4e05082370462 0x150c4954ba98a62 0xc6c193840498f3 0x281c42f44058a86) (w 0x144443181c70b32 0x150c20285311716 0x101654980a11016 0x281e3fb853118f1)))) (q (q (q (w 0x251a202ca93080a 0x1f842d282e30542 0x14440e38635064e 0x28440585431752) (w 0x2a4c5038405093e 0x150c5d48512880b 0x281c109850e940f 0x10162028a930a86)) (q (w 0x244503c0ff1149 0x322e04783fa9753 0x13ba2e9c4c90ba5 0x28ca123c2470496) (w 0x22d4427424b8a86 0x54c0178150991b 0x58c0b284110eba 0xc5c1b08109021e))) (q (q (w 0x8dc11882db05be 0x233c1b743178476 0x1f8418685690823 0x28440582eb04ea) (w 0xfc628d83f0919f 0xc5c3fb8327119d 0x28464688631016 0x156c0d1835c862f)) (q (w 0x16e415e85b303ae 0x226c47b888b12ce 0xdbc32886531106 0x165419382e30542) (w 0xd82467c30d0b4a 0x8dc16d82df01fe 0x233c3f04c8f8476 0x28440582751046))))) (q (q (q (q (w 0x323c3fb840510ae 0x218c05083170e76 0x9d41f84317991a 0xb6c3fb4c8d8b2a) (w 0x3082647c31b064e 0x308628f81d10372 0x324615182a503a5 0xb6a649c39d0f61)) (q (w 0x17544274c958636 0x32661ad8a7a992f 0x13b44d8856d1349 0x1a4443a89c30d62) (w 0x124422b84790d1a 0x217c26e83af073a 0x166c28c85351072 0x127c14d840510ae))) (q (q (w 0x325c12588450b96 0x8dc2a18231109e 0x1f8264bc3170142 0x323442f4c9b96ca) (w 0x101442b8c9710c6 0x1df417087f6991b 0xb8618d832d064e 0x218c050880b191a)) (q (w 0x15142bb477d992e 0x9d431889190d7a 0x14d441c85950a32 0x2a4c42f854f09ba) (w 0x215c64b8863062e 0x1df44224317880a 0xc6c5c94317862e 0x2a4e02a83ce8efb)))) (q (q (q (w 0x168a5c9c55311d9 0x217a109c3170426 0x213c2ea88630db2 0x101442b82750426) (w 0x8c414d8317038e 0x285a050c2370142 0x246c011421385ea 0xc4418481b91312)) (q (w 0x13b2011c5450f22 0xa1447642378d3e 0xc5e2e3848a8537 0x222c202c5a51879) (w 0x171e19382170dde 0x14443fb81c712d1 0x323a48dc54318f2 0x165436d8217038e))) (q (q (w 0x1ba44cd891b10ae 0x16944f886dd1136 0x1f8418685d510c6 0x213c42f8c871016) (w 0x2d943c8491b8b46 0xc3442f891b0f92 0x246e643880b0fc2 0x303c309c5e50c25)) (q (w 0x24643248b72942f 0x137436e86e30dca 0xa844ed87f696e7 0xc0c49e82bb10c6) (w 0x268c3ae81990716 0xe742a284f50d52 0x1f2441c885f0372 0x2842a185310a5e)))))) (q (q (q (q (q (w 0x213c2ed891b0a32 0x13cc431475d8fc2 0x115c24883af1282 0x85c4314c7989ba) (w 0x31e4422824b190f 0x246443a831b06f6 0xe74276869f1136 0xe1263cc4dd0a8a)) (q (w 0x28411d823114d2 0x1fdc1a58c868463 0x1a7c4cd889b01a2 0x1f240dc89890d52) (w 0xdec63c88390a6a 0x217c2a282310636 0x176c3f0875d10ae 0x8c648d8519109e))) (q (q (w 0x14c411dc40f109d 0x31e21bdc2311236 0x217c1bd88570a32 0xe2448d85351072) (w 0x286050884f033e 0x12541ce82b5046d 0xd2c42287f7075e 0xbfc4b7824b093e)) (q (w 0x8c428c840b0a86 0x215c26e85351072 0x28439d884f06f6 0x28642f891b0a8a) (w 0x27c412f8b3505ed 0x2b6c5d982170aee 0x246444d86bf0dca 0x13b434f88750d4a)))) (q (q (q (w 0x16542a785a5073a 0x13742a280a110c6 0x208c29c85351072 0xdec42b891b0a32) (w 0x29cc118823b10be 0x115c24889408143 0x213c12588450b36 0x14641ce84ed10ea)) (q (w 0x215c26e85351072 0x246c42f85450a62 0x15dc1b389068463 0x222c35e86f313e2) (w 0x151435689190d62 0x247211bc5a50a9e 0x8ee24b82f1018e 0xb8410b839d1839))) (q (q (w 0x269456d8845038e 0x218c2ca854f046e 0x202c28c85450462 0x217c29a88390142) (w 0x246c298885709ba 0x13b44db83e08463 0x1f242d082308497 0x2fec3f042319236)) (q (w 0x7cc050880b1936 0x23b2050c85f0462 0x17b43ea42318a8e 0xc9c0728c310bd6) (w 0x254c52642b58b2e 0x1abc31842e18b2a 0x293417086f10b1a 0xbde1d7854f0b2a))))) (q (q (q (q (w 0x25321b3c1b90575 0x16542e3437b864e 0x14e658489f08817 0x165410b88dd06dd) (w 0x13e02783ce8a87 0x168626e81b918a9 0x189a2f5c31b18dd 0x35c094473b947a)) (q (w 0x1d7615182ba81af 0x1f26063839d1239 0x1f5601080af16f5 0x9fe0da827f0419) (w 0x13c2221cb210885 0xff23f0c1bb0746 0x1bc1f547f78942 0x208e22884d29017))) (q (q (w 0x20e631381cf0bc1 0x211606c80e306bd 0x16ca427c0650bc1 0x23b442bc5a70612) (w 0xc3c142836e90bf 0x241e13d88ec90c7 0x246e5478a3d059d 0x39401f803d1911)) (q (w 0x76c2fa860e929b 0xcac190862a936f 0x29ce2c3850094d3 0x1402590c0f30bc1) (w 0xaea131c25f04c6 0x268c1b7896503ea 0x178259ac6591336 0x38c0954c1d8192)))) (q (q (q (w 0xedc23f4c5580ba 0x7ba63cc84506be 0xd6c0b6804d04d6 0x9ae25e81831182) (w 0x128423c841f16e9 0x32262a585b2990f 0x824106825903b9 0x3236034820c83bb)) (q (w 0x1452647c0450411 0x169c2d94c97838e 0x6040cc87769937 0xc2c0df82c2993b) (w 0x32261878c88993f 0x2d8a0fac1f515b5 0xc1c64d4ca18896 0xe7c1d58c429947))) (q (q (w 0x7ae0f58514994b 0xd041a381af0479 0x329e05082dd05be 0x1b2a59cc01b1671) (w 0x15d2654c5410a7e 0xb0a655c417083e 0x2c2a656c1b30616 0xd241c34b0b8b52)) (q (w 0xa0413c8626995f 0x1d76184875c9963 0xc7e18f83290c4d 0x3292026c04d03dd) (w 0x3bc0d14ca58762 0x115c65283fd08fe 0x61c3a04cb38182 0x323e01f8c8e996b))))))) (q (q (q (q (q (q (w 0x11fc020803b0411 0x74c2804c8f991e 0x74e2c782a50546 0x173a65bc1af05b5) (w 0x1841f34cb98696 0x7442824cbb8762 0x2a160758a84997b 0x8f2437c0a110dd)) (q (w 0x2841a1423d8142 0x261605089848687 0x2a8a53ac0a114e9 0x2840c44aa38142) (w 0x2be60508af88313 0x249a005c0a10015 0x28452549278142 0x4605080109497))) (q (q (w 0x1faa00ac0a10029 0x2845a247eb8142 0x2f8e0508be2968b 0xa5a5f6c0a117d9) (w 0x28447142978142 0x30b60508c2c91c7 0x299a0b5c0a102d5 0x2bc07a40a18142)) (q (w 0x9d410240f58356 0x1cd40c6871e94cf 0x67c3ab4cbf9162 0x2c3694cc18322) (w 0x3316144857c9987 0x18aa663c41d0955 0x2adc35c4cc98646 0x23b419784aa9997)))) (q (q (q (w 0x5435c4ccd951e 0x2344524ccf8016 0x112c2228b0699a3 0x5400886cc99a7) (w 0x71c56d4cd58016 0x107420c83e099af 0x1d5c0c6874099b3 0x446614c9d993a)) (q (w 0xa544374cdb802a 0x332a66ec3870716 0x4c004800f035e 0x2cb659684aa9997) (w 0x238c1c14cdf8b0e 0x5433b4ce18686 0x238c1c44ce38016 0xd044714ce590de))) (q (q (w 0x13ba673c38b070e 0x31c3944ce989ba 0x31c3b44ceb8f9e 0x2c9c6074ced8e3e) (w 0x33c62c582ba99df 0x33ce39a80c70fb5 0x286267ac3b108fd 0x33de3a08753030e)) (q (w 0x5b267cc4dd09e1 0x1f8a67dc5d104e6 0x1c7267ec73d018e 0x3cc67a4cff938e) (w 0x244c65a87569a03 0x340e045813a996b 0x144c21c827515ad 0x79429983f50056))))) (q (q (q (q (w 0x144e2a284f487eb 0x291e0d78a4705bd 0x339256bc091026d 0x176466e8313062a) (w 0xe8c01f8070862b 0x11fc0958171073a 0x12ac2f980df0252 0x339622b84690ce6)) (q (w 0x341606580cd0da1 0x341e0c181990ed9 0x33d236fc19f0dbd 0x2cdc4d44cf581de) (w 0xd5c1a9823c9a13 0xd5e26e8c0e86a7 0x252404886370271 0xa545e24c0f907a))) (q (q (w 0x3d606480f4978b 0xd5e001860f06ad 0x4d2685c4310b95 0x4400b4d0d8196) (w 0x13ba687c00b002a 0x5040b54d118362 0x5ae21c83ea8283 0xc2e18581bf0575)) (q (w 0x1b2a52ac43f14a9 0x2a9416e4d1389ca 0x234606f80d311a2 0x34560c9819d0df5) (w 0x333a671c01119c5 0xd0411e4ccf8022 0x345e410883c8683 0x338268cc25f03b5)))) (q (q (q (w 0xa540a881438286 0x3f40984ce18706 0x3dc0a04d1b80f2 0x347614a83428283) (w 0xd02633cc670716 0xe7c6214341868e 0x42408786d0873f 0x2fc062835e9a3f)) (q (w 0x348e2ab85b89a43 0x502692ca190fd9 0xf9a0a0c6790026 0x2444524d278076) (w 0x34ae33c86d11a53 0x34b665a88210ea5 0x3fc09880850281 0x31d450c8cf70ee6))) (q (q (w 0x2ec65a81308283 0x31d619f836e8263 0xfd267bc5570aed 0x11fc36783a90112) (w 0x11a21fac0d30212 0x3245bd4bd997b2 0x28d423c4b7b8182 0x32ac3304d2f875e)) (q (w 0xac0e2821a8cc3 0x34ce1488a749a63 0x644673cce71546 0x3fc0c381349a6b) (w 0x34e63ed87691a6f 0xd4c0b2809d029d 0x43c08486d305b6 0x1a6445e887a813b)))))) (q (q (q (q (q (w 0x2b6a69ec7d71a77 0x34fe3f1881f046e 0x71c0f28d418fba 0x60c2cb8789013a) (w 0x1f740e38d3e9a87 0x165c6a1838d05be 0x31cc28a4d3f8176 0x19941f34c738a62)) (q (w 0x1da469f8cfe9a8b 0x1f6c05d84a51a72 0x1f942ea896a9a73 0x64c4a488f292d7) (w 0x22a445e86989a7f 0xf4c3ee881b0b36 0x31cc5418514917b 0xf4c45e85311a8f))) (q (q (w 0xb5c2a68d4988d6 0x352e06985cf0b96 0x151426e870b0d31 0x1f5c22b8d4a8e17) (w 0x4d26a5c5d51186 0x71c69d4d4d8326 0x37c1c682df0fba 0x352c6a7cd4d0e4e)) (q (w 0x1da42ea88c30fae 0x25ae22b896b0fca 0x354e24f8d518fb6 0x4dc2d1821514bd) (w 0x2ec16285d51a96 0x354c3f287db19fe 0x34e605d849f1a72 0x34c5798d430ed1)))) (q (q (q (w 0x1eb43f14d5588ae 0xb740e387dd0636 0x35541628a5f071a 0x23323d6cd390176) (w 0x14c43ee4a5f8a62 0x1d243d687da9aab 0x17c3098a488f5b 0x166c69d8d2f04c2)) (q (w 0x297c3e987dd117a 0x121439380bf018a 0x7cc22b80d31a7e 0x115c6a787d7058a) (w 0x1da44c987d70176 0x25ac2ea84bd1186 0x1eb43ed87e50176 0x339a242c7491a72))) (q (q (w 0x1f6c309c1990bb6 0x1eb63c487490fa2 0x37c5794485890a 0xe74035879a917b) (w 0x297e24f8ae492d7 0x230a282ca530a09 0x34e63ed8ae58baa 0x1f6a04ec1630139)) (q (w 0x58e57987691a86 0x1da269ec5351a79 0x115c52c8af3013a 0x2760698789058a) (w 0x264a58dc5351635 0x1f6c23485d51186 0x115c5eb868d1196 0x14442e48d5097af))))) (q (q (q (q (w 0x29645eb87dd0a62 0x2746a987e5058a 0x58a04ec0d3090a 0x1f920b1c0d308ae) (w 0x1f740b18d5317ae 0x34c242809d03ca 0x31cc40f8d48813b 0x33c0e18b1b0fae)) (q (w 0x1da407f810f06a6 0xb142358a5915e6 0x115c05980d30f12 0x352c3ed40cf813a) (w 0x33408c4163893e 0x14c44668a830732 0xd6c0b18bd70fba 0x1e24162846b14b2))) (q (q (w 0x33c3f280b301a6 0x1f8a067c09d090a 0x4663ee82750db2 0x1f74069816317ad) (w 0x34f411081190fca 0x1b4c3ee80290066 0x33c0e381e303ca 0x115c069809d0166)) (q (w 0x284c0534029890a 0xa601482de813b 0x3502067c6811175 0x7940e387dd0b36) (w 0x34e43eb41198052 0x1f7408c87e5019e 0x121401481c703ca 0x4e2014c7ad0e92)))) (q (q (q (w 0x2443a481931a7e 0x124451587db0fae 0x27c2014c46b0052 0x340469040cf9146) (w 0x232c3fb85e908d2 0x46622b86410c8e 0x58e10b8a5315b5 0x19ac4368cd90955)) (q (w 0x144c34f86a710fe 0x51c11e41c3873a 0x11a44e7888c828f 0x24ec3a1423d88ae) (w 0x12ac20e84190846 0x2c445c28930890b 0x19442fc899b06ea 0x3944368c330d2a))) (q (q (w 0x17260b9832505d6 0x237a340cbe90e85 0x2fca3d6c0f1094a 0x120a451c4210756) (w 0x6541c149318752 0x273e07b86b89277 0x284e03c80fd1149 0x159629885651715)) (q (w 0xffc21483a707f5 0x2ac43bc4a598826 0x2c6e32c86c89623 0x31b24f2c28d13c9) (w 0x2e162cb873d0b4a 0x13cc35685a50cdd 0x2e1626e8597170a 0x15c5ebc1c70439)))))))) (q (q (q (q (q (q (q (w 0xc9c072812b0596 0x266c406873d05d6 0xcfc67b4be98c06 0x140416485b898db) (w 0x1a7c48c889b0d96 0xb2626e854f1312 0x1a5269cc4670a25 0x9042bb488f911e)) (q (w 0x16942a282c88483 0x154c0ea85008593 0x4ec0ce87049a7b 0x92c02b80bb087e) (w 0x206c26e8a870d46 0x264c3eb84570fba 0x350e07b86d29a7f 0x346e4a48d4d1a36))) (q (q (w 0x1b4c0d880790f25 0x346c05d80cb0d0e 0x1da43a48cb51292 0x168c2ea87e5158e) (w 0x1f8c2a28d3f0a62 0x264c3eb84570fb6 0x1e4e01487cf0e4e 0x14c43f1870b0fb9)) (q (w 0xad408c82ca8e17 0x3942cf82eb064e 0xe1c18987489a37 0x63414a88e30686) (w 0x71c68d87d10bb6 0x1da43c4821d0442 0x99c0b44d3f9562 0x31cc28a8511043e)))) (q (q (q (w 0x1d240e3849f0306 0xd941758d1b056a 0x1da43eb80b508d6 0x5a63e787e51562) (w 0x63457c82530715 0x31cc00281c484a7 0x94c107824d849a 0x1f740b487d10bb6)) (q (w 0x11ac69f81b10dc2 0x264c3eb8789016a 0x1f94558876901ca 0x152c47241698f9e) (w 0x1f7440d81d5150e 0x2aec639420f8fae 0xb3c2c782a7041e 0x346c15a81c70232))) (q (q (w 0x2d423582eb064e 0x1f3c072870b0b3e 0x15c22b87d70052 0x206c51a86988233) (w 0x2612107c7d70fba 0x1d2455d8c730422 0x4643e885db041e 0x2ac43b4816900ae)) (q (w 0x1c2c3c4846b0fca 0xa43e7879301ca 0x46622b87d71326 0x34ec0b4c1b117ad) (w 0x1212129c4570dc2 0x1af44cd879f0406 0x151407284570d92 0x55c0e1448585d6))))) (q (q (q (q (w 0x88405581b103fe 0x15dc2ba82750872 0x3942cf81c7090a 0x93410f40ab8a8a) (w 0x65c05541c3843a 0x2d44b587490e0a 0xa43e780e50e16 0x2b02055c7db08ae)) (q (w 0x1c14360806b12ae 0x7fe13a82990aee 0x2840d889c70d0d 0x2ac3e881ff0442) (w 0x1f8c2a685450386 0x1f742b28b8b12b6 0x1c2c3c4846b04a6 0xa43e7879301ca))) (q (q (w 0x16d422b87d71326 0x2ae3ed81190baa 0x127c25e85c90ed1 0x15d40cb843909ae) (w 0x25ac24287490e0a 0x394385859f016a 0x16d422b80290f9e 0x70e2a287db0baa)) (q (w 0x70c3e880a10e91 0x153463981c70422 0x15945c58abb0fc6 0x17540558057041e) (w 0x1c2c3c4846b0232 0xa43e7879301ca 0x1f6c22b87d71326 0x1b4c06687488157)))) (q (q (q (w 0x34a450c8c7f01fa 0x1f945588769030e 0x1f3c3ed809115ca 0xdd208cc0ab0052) (w 0x5dc146857d1636 0x70e21c84510e0a 0x15140e18ba70e91 0xc9c15a8769093e)) (q (w 0x1f8c3e889bf1562 0x2b9446185db0fca 0x1f3c08c87270156 0x1c12055c7db0052) (w 0x5a4164411997c6 0x5a63f187dd1a82 0x64c5558c7f0da5 0x5a42b587490387))) (q (q (w 0x1f44048859f08ae 0x2b943f28535153e 0x124451587db0fae 0xa423587cf0156) (w 0x2ae4e4812c8053 0x1da20b4cb510259 0xc9c19287e51902 0x1ac437a895883ff)) (q (w 0x156c23c86910bd2 0x351a107c3b30942 0x232c49f421183ca 0x115c34c86e10d1a) (w 0x93626e839d0922 0x19bc23482b109e1 0x23fa129c8cb10ea 0xff42f081a30382)))))) (q (q (q (q (q (w 0x25444b942c98ce6 0x121625083ab1862 0xa942508c7906b9 0x19fc0e08b3718ca) (w 0x11a448186a30d1a 0x13742d2845704a6 0x13ac5c644f1818e 0x1a344d1888b0586)) (q (w 0xeea2e4c30d0d2a 0x319423f84a1007e 0x115c2fd868d0256 0xeac4a98c308dc3) (w 0x3ac07982c90942 0x1c2e1ce849108ae 0x1d443c9c32b18e9 0x268c1618c9f0382))) (q (q (w 0x247432986ef0d12 0x119415e479f88d2 0x11c461848ff91ee 0x19043778471859e) (w 0x23fe150832711fe 0x32ac1d880c11885 0x1a0c4d6847f08d2 0x1b7437186e510fe)) (q (w 0xe744dc89f10382 0x310a49fc4570a8a 0x1afc23f8cab0762 0x32434f887510fe) (w 0x161c35184ed0182 0x151422b839d127e 0x21b46558ce4927f 0x26b4300890b08fe)))) (q (q (q (w 0x18cc31c863b10fe 0x10e42be4953857a 0x304064866092b3 0xaf423f84dd008a) (w 0x21fc36589ad05a2 0x1b74372899b1346 0x151422b89f10dd2 0x32ac66646618542)) (q (w 0xc2c23f886d0646 0x268c43f86bf059e 0x1aa434f88751336 0xa842a2845709da) (w 0xc3449f86610b0e 0x12ae65584aa8647 0x21fc4d6847f10da 0x20bc15e86330c72))) (q (q (w 0xc3422b832308ce 0x26c2191c2a10a8a 0x1a9c21d83ab0cd6 0x115c1ce84ed0592) (w 0x5cc25549c98a8a 0x26b4094847f10da 0x1b74372860310fe 0x254a255c4570dd2)) (q (w 0x115c2558b8d0b16 0xa4063830d03e6 0xff42ac857692a7 0x6fc3a8884504f6) (w 0x18f44d189ad0382 0x156607186e90dca 0x2bca51acbe50a21 0x1d7c3bf8d4d01a6))))) (q (q (q (q (w 0x2be622b80bb1a6e 0x4e406580790d35 0x64c4a480ff1a6e 0x20844cf84689637) (w 0x2bcc37780d31196 0x64c58d877f15a6 0x267e22b8af90ebe 0x35345e080f70d35)) (q (w 0x1a6c03c8bb095f3 0x1d7c4a48af90196 0x2be6558877f196a 0x267e432899f0ff2) (w 0x2c6e3b08193181d 0x1b8c32482b71a71 0x4fa59bc30d13e2 0xeec15182f90002))) (q (q (w 0x9ec1b4854f11ca 0x10e42be8575050a 0x127c31484d30c0a 0x115c23f886d1956) (w 0x1e40658d2a827f 0x1b0c09a8d2d0ee6 0x4fc06988210272 0x6ac18680a7196a)) (q (w 0xe7458d8029023e 0x15141718b3708d2 0x226c43f86e908ae 0x26b437186830dba) (w 0xa418689f10dca 0x349424f8140827f 0x34c49f886d0cc2 0x6ac0148cb5026a)))) (q (q (q (w 0x27c436e887f023e 0x34c49f883c8283 0x1d840c98d4d1432 0x47c0d5814115a6) (w 0xc344f886dd1136 0x33da0a0c13f0052 0xed423c42f984f6 0xbe43a888e511da)) (q (w 0x2c6c1b4c2bd0546 0x327c15081c1073a 0x2ec15e863d08d2 0x1a0c4d6813f0282) (w 0x1b8c37289a310fe 0x15144f886e90dba 0xa41868457133e 0x1a8a09fc11f0356))) (q (q (w 0x18dc1ce81350176 0x345a0a0c949181e 0x34c07580f31392 0x64c0a082e30646) (w 0x169443285450ec2 0x47c0d5813f0b0e 0x4aa09fc02908ae 0x1e7c2fd80e300be)) (q (w 0xbc422b839d0f92 0x247427886e08283 0x180402b812a876b 0xb0c1d4863b07ee) (w 0xe6c2e484eb08fe 0x5041788457076a 0xd72302c30d0b4a 0x216418d8c79041e))))))) (q (q (q (q (q (q (w 0x20a422b838d05ba 0x17244f385d510ca 0x364071879f0746 0x115c178860501a6) (w 0x16940a0883b0a6a 0xc3441485d510ca 0x31e43fb420f8052 0x181622b86e118ca)) (q (w 0x216418d855d1849 0xe3416e875107fa 0x181406980e3108a 0x2fa415e87f9054a) (w 0x6fc4d1887f1136 0x1b7444581b10382 0x83c2d9863d0dd2 0xbc40a0883b0a6a))) (q (q (w 0x20a4432873d0b4a 0xc342ea836519fa 0x15ac1fa420f8052 0x1cc41cd8737071a) (w 0x115c4dc85131312 0x192436e887f0a8a 0x27c437289ad0dc6 0x11a21fac73f0b4a)) (q (w 0xfd415b82ad1a26 0x226c34180a70e3e 0x16944f886dd0dc6 0xbc4171873f0e52) (w 0x349a15bc30d08ae 0x24fc38580f50762 0x1a0c1008957073a 0x226c05380c70dc6)))) (q (q (q (w 0x181618689f10dba 0x1b2c46684dd0e6d 0x1ca41d483f50562 0x21fc22b866108fe) (w 0x1b8c34182010dba 0x31c398853513e2 0x10c27987368563 0x1cfc39480f5071a)) (q (w 0x2d4a1fac0d3018e 0x1e7e49285c701e6 0x181415883f50542 0x1cfc05382f90e3e) (w 0x7cc06380c10192 0x1ba44cd82b70a8a 0x26b436e889b1232 0x1b8c34182010dca))) (q (q (w 0xac6014830d13e2 0xda439f85590955 0xac42348c9f0746 0x21fc34189ad0402) (w 0x1b7437186e51346 0xc3422b89f10dd2 0x80601482b70a8a 0x183c42d8cab19dd)) (q (w 0x24644d6838d0ce6 0xe8c3fd85e10006 0x36407186330c72 0xaf435180d301ca) (w 0x20b439f80c712a6 0x8042c585870b4a 0x4fc1078545056e 0xc342ea81f308ae))))) (q (q (q (q (w 0x28d410d420f8052 0x19244d684ef0362 0x14c40f286e30dca 0x216c3fd854513e2) (w 0x165c2cd859f10ca 0x1754107857f0b02 0x31ba107c029061a 0x1fe41938569117e)) (q (w 0x1982158c8650e7a 0x33ac30282a10f3e 0x2d40f980c10192 0xbe4374899b0b2e) (w 0x16944f886e5135a 0xade2a28029061a 0x18f464f81c106d1 0x268c43f89ad056e))) (q (q (w 0x27c437486dd0dca 0xc3422b85970b4a 0xade2a280b50052 0x14221fac0ff0719) (w 0x23345bb8511077e 0x10a410344ab83ca 0xe6c302c3f707f6 0x1fde1d784f28f3f)) (q (w 0x165c25083b317cd 0x267e2b78b8c917f 0x252458b8c7f0d35 0x20ec048875f0326) (w 0x11bc52649b98e7a 0x279e2cb854f1152 0xfd63b983f51069 0xefc2888c07043d)))) (q (q (q (w 0x1de446681e5146b 0xfd429a8ba90122 0x1cdc29a84aa87eb 0x279c1fa87310e3e) (w 0x1b7448c889b014e 0x124c2d289b913e2 0x64c3b043f58922 0x2b4e05d8a191373)) (q (w 0x6c41cd8a630c09 0x1374048898909da 0xfd458d873e94c7 0x124424985d5058a) (w 0x226c2384b1b861a 0xc9c37486dd1336 0x1fb44f882e30542 0x16942cb830d1076))) (q (q (w 0xc3417188fe88e3 0x9d42be48ff8b2e 0xcc1fd8b950872 0x286463f86b9006a) (w 0x1ca429a8091030e 0x279c3b587f30ad6 0x246444d89ad014e 0x25d44f886dd0dca)) (q (w 0x169423888ff0ff2 0x11c618684910926 0x1a9437484631351 0x2b4c15e86391346) (w 0x20f42a282e30542 0x11c443287fb0e7e 0x124c2ea830d1636 0x83e014820f0922)))))) (q (q (q (q (q (w 0x15b45ec803d1295 0x119c1f083e70876 0x222c46583af171a 0x1a6434889c30d1a) (w 0x331c436447188ae 0x794639456d88fe 0x24742fd812a91ff 0xb7200ec025003a)) (q (w 0x171c41a402586a6 0x273a2e3c7ed1076 0x3dc34b494b81fa 0xc6c52f49cf81fa) (w 0x1afc1b9886d0aee 0x1a7c43a865910fe 0x298c4254a5f8d52 0x2e2c2e282da9637))) (q (q (w 0xa3452f8b1b03ca 0x28640b7818f0e26 0x11ac49f88330a6a 0x1d5c08f81ab061a) (w 0x344252fc0290a8a 0x1b8c298894f0c92 0x16042cd89f11096 0x1d5c0668a5f0afe)) (q (w 0x1b4442880850a8a 0x20d252fc029061a 0x297a59bc5310a6a 0x297e069810301f2) (w 0x21442cf82e30645 0x16d452f8b518fe2 0x83c1b280d30bba 0x297e08f81ab0052)))) (q (q (q (w 0x216a5bbccb50271 0x2e562cb859b071a 0x24409b88ef1a09 0x138c2d948ef9066) (w 0x23dc445866f0576 0x2443858832974f 0xb3c13a81c7043e 0x194c320836f124a)) (q (w 0xa842d28327174e 0x1fc4429859f05c6 0x47c0d5830d08ae 0x83c1b285dc924b) (w 0x10ec4858bd897af 0x13b4125803b0d4e 0x212c26e83af150e 0xa422b839d071a))) (q (q (w 0x21442a2811f0356 0xe342cd884a8077 0x1d5c477803b127e 0x6ac014830d10a2) (w 0xea43d5403b823e 0xeac33289b091df 0x161c1648ba70876 0xc3422b89c9073a)) (q (w 0xb2615082e30b3e 0x32d416488211065 0x2d4407580f301e2 0x6ac01487f110a2) (w 0x16d401d82c9823e 0xee1078a5f17ae 0x254a4e4c9b50251 0x2f5c2da88510a8a))))) (q (q (q (q (w 0xa4178820f1032 0x27c44284a5f81a6 0x15fc15e89a30dd2 0x2fdc56d4b518b0a) (w 0xd4c11f89ff17af 0xb7c16e81c70636 0x1ddc26e8c1b0546 0xe342d288bd1096)) (q (w 0x1e8440c830d10a6 0x11dc1ab423f85e2 0xe8c43f891912ba 0xaf4351884b0c66) (w 0x23042c5858703ca 0x37c2ac877713e2 0x15144a980d901c6 0x297c11f85b510a2))) (q (q (w 0x20640f98457058a 0x83c18682f116a2 0x1074672423f8052 0x31943a1832706a7) (w 0x21fc300890b18de 0x15a4319863b1106 0x2d4411f87f101ca 0x33cc40c873505e2)) (q (w 0xc3410781f308ae 0x1ad201dc03b0052 0xf4281423f9802 0x270c358858707ce) (w 0x33d4077869108e2 0xf821abc3af08ae 0x128c21d84791102 0x119c1ab835f07fa)))) (q (q (q (w 0x32406083af08ae 0x7c613281f086af 0x1422238c221043a 0xb6c2188ad50b8a) (w 0x22060f288cd0a22 0x2b6c281841f1725 0x6c40df821d038e 0x27c464d858b0582)) (q (w 0x1a944d189190dca 0x119458d86a90d3e 0x166c26e88510a8a 0x6ac23588811096) (w 0x1cd40488029061a 0x124441985350926 0x1d5c65a8948883f 0xc94499861c917b))) (q (q (w 0x286c09d877702de 0x14c5bb48c18122 0x2ec3d58d05105e 0xb8c15087571182) (w 0x14d4048841f0fe2 0x124439a8833061a 0xa4107803b0926 0x83e4a4874c8077)) (q (w 0x107e2ed87010dbe 0x7f4425831b1895 0x21b42f486f5149a 0x21442cb85a5094a) (w 0x20143bb85d710a6 0x107e06980ff083e 0x1e4316c62d0cf5 0x61c4528d370d86))))))))) (q (q (q (q (q (q (q (q (w 0x2443d58ad69183 0x2004499c3a90a6a 0x1db425282f705c2 0x203c40385a51182) (w 0x176c2ea880d071a 0x24cc419495d88ae 0x1ddc25282f705c2 0x21442d2884b152e)) (q (w 0x20142eb8853071a 0x107e22b841f12ba 0x596670816502a1 0x3f407b820f0cf5) (w 0x203c558876d030e 0x83e2ed85d50fce 0xa449f830302c9 0x22f4368493381a6))) (q (q (w 0x22f63bb80fd01ee 0x20142eb88531562 0xec20f820f0fe2 0x1e43168134841f) (w 0x1db44598187010a 0x17543f3880f1562 0x1e4682462d8bb6 0x1ddc3ab88a71822)) (q (w 0x20142eb88531562 0x107c107862d0fe2 0x1e3c5f9420f8076 0x46a20fc54f075e) (w 0x23b2059c0b314ae 0x2c2c19d862d8aaa 0x1bd450881fd0b6e 0x319434685e91116)))) (q (q (q (w 0x54a4aec5a5094a 0x50e14a83810286 0x9320a9c2e70cc1 0x6c434346618b2e) (w 0x1984403894f12e2 0x19861e985a508ae 0x295e298824d100d 0x31ca52fc5450d45)) (q (w 0x10fc20f880713f6 0x198402b80810e12 0x11ac162810f0212 0x169452b83d303e6) (w 0x31ba040c0d30b2e 0x19fc4cd8421151e 0x29fc210c3110d12 0x31c3fe8457127e))) (q (q (w 0x1f9c330c3d30b2e 0x25743b680c70102 0x20342ea880f0b2e 0xa406987fd0e56) (w 0x81a040c5db0076 0xe6c1fd83f7088a 0x224255880709e2 0x11ac08781090cf6)) (q (w 0x203c2cb87fd01a6 0x22fc47641098a6a 0x46a255c54f09ba 0x2dc0a284d3185a) (w 0x1d34683815102ce 0x2cc3f381530606 0x1db404088010212 0x203c2cb85a512ba))))) (q (q (q (q (w 0x17543fe880d0e56 0xec014846b0bb6 0x11a2040c0d3041e 0x115c1ce893f0842) (w 0x313c2554109818e 0x23fc425411b8b4a 0x43c1e9846b049a 0x2cc499410f81a6)) (q (w 0x11ac3ab8c9d021e 0x25743bb85a50f42 0x34c40c87350b2e 0x77c015410f8052) (w 0x50a0b3c38114ea 0x59c0b28383005e 0xd243d08757193a 0x5920a1c7771a3e))) (q (q (w 0x54c1818757193a 0x14d40a180b30fe2 0x25743bb810f1066 0x214c42885970b4a) (w 0x1e8440287350bae 0x11ac06980811032 0x206107803b0052 0x11a2059c0df12b9)) (q (w 0x232c33789a109ca 0x115c08d86e111ee 0xc2415082e7018e 0x169407281530622) (w 0xc6c0e38162821f 0x203c2a782dd05be 0x201c2ed880d0baa 0x17544078597071a)))) (q (q (q (w 0x1984407411b8bb6 0xec2ed880d0baa 0x1ff408780e50052 0x17544078597101a) (w 0x1f9c01485db0076 0xec2ed872b0236 0xd245e280248237 0x165c40c8108804b)) (q (w 0x1fc4087873501ca 0x1d5c3bb8c9d004a 0x214c42885970166 0x1e8440287350bae) (w 0x83c040811b1032 0xb72012c03b0052 0x161c213408186fe 0x4f45278a628167))) (q (q (w 0x12944408545100e 0x14d42358ba90eda 0x46e2ea880f101a 0x3dc50c83550cf5) (w 0x28620a1c18701fa 0x1b7c0a9c48311de 0x2a6425286f10d6e 0x115c06981430eda)) (q (w 0x1f9c2cb80910a6a 0x50c36f81388287 0x1754048880f0236 0x46e402872b1002) (w 0x212c58d8a4f0279 0x3fc3bb8881094a 0x4e20a1c54508d6 0x175c42981430102)))))) (q (q (q (q (q (w 0x24429a85db10a2 0x1adc66081528103 0x22f454c84a50de2 0x24429a845701a6) (w 0x4e20a1c7f10b2e 0x24404081431982 0x175c39a883310a6 0x124c248811b0bb6)) (q (w 0x1902012c03b004a 0xc3422b82cf174e 0xa8417185a50b2e 0x165c385403b864e) (w 0x9342d584ec8103 0x1a3443a84dd073a 0x2f6208dc4570d32 0x232c2f48cb319ea))) (q (q (w 0x30ec32086470946 0x115c4178325112e 0x13520a1c2e3061a 0x6fc1b44153897a) (w 0x18f42e489a3135a 0x27c41da86e90dca 0x31c18684570a8a 0x18f400e85a505e2)) (q (w 0xc342a289f10ab2 0x762d282f1018e 0x1cda01dc0e50075 0xe745704163871a) (w 0x31920b3c2a102cb 0x1804485874306a6 0x83e319863b10fe 0x1de4126c1730251)))) (q (q (q (w 0x31c3e4811b0bf6 0x21ea1a9c2f1061a 0x1de40e387c90d5a 0xd5606980df05be) (w 0xd541a9858502c9 0xbc418680c708ae 0xe8c1528c7882cb 0x247443f83fd057a)) (q (w 0x17ec2fc84a311ee 0x5cc2cd812913be 0x20443b9883501be 0x115c18682f102ca) (w 0x1cfa0b2c029018e 0xd4e2cb8b9501fe 0x1cf439f85a50401 0x3fc4604355827e))) (q (q (w 0xd4e1a983550e56 0x216c1b4c5310b45 0x201a1bfc5970b36 0x12942d182f70a62) (w 0x1db440688010b4a 0xd4c1bf8355101e 0x58a1a9c0251186 0x1c7c49f835701a6)) (q (w 0xc340d5873d0e62 0x46c36641638052 0x4ec06980f9010a 0xd5c3ac4355826a) (w 0xd540c98cb50ebe 0x19e21aac0290176 0x35340c9894901f2 0x14c416383550ea6))))) (q (q (q (q (w 0x6ac05d81630b46 0x58e0128c991186 0x2e5c42c84dd1281 0x232c48586a50dce) (w 0x115c1ce84690d0a 0xe062d1853106ab 0xe0e07c81030cf1 0xed609c821505bd)) (q (w 0x1d4c0c989490706 0x230c2d183810843 0x1a943738d088703 0x19fc342890b0b1e) (w 0xe7423486870d46 0xe0439e87310a8a 0xc34461845702c6 0x1b320b1c0250052))) (q (q (w 0x64c4a48d4d01f2 0x168c29882c70eb2 0xe7449a89f0858f 0xb1c39e87310a8a) (w 0xb1e18688c30176 0x2cdc42c839d14bd 0xb1c2d183818a62 0x58c2bf85810b36)) (q (w 0x58e012802908ae 0x166c26e8b611281 0x15142d18531100e 0x58c406880112e2) (w 0x9422b88c306a6 0x1ca417182b682c7 0x4fa163c73d0e7e 0xa4163802506fe)))) (q (q (q (w 0x46c0698d4c827f 0xb1e05d88590ebe 0x4d402b879b1a29 0xb1c49f80d3026e) (w 0xb1e05d830d073a 0xb8c6a680d30645 0xb1c3f6883b0ea6 0x1fca163c0290176)) (q (w 0x54a1a9c59b0b3e 0x1fb441788c7196a 0xd4c1638355061a 0x7cc46185a30a62) (w 0xb1e2da8029004a 0x1c7c1bfc4bd18a1 0x16d40d5832301e2 0x9438e82e30b3e))) (q (q (w 0xb1c39480290e7a 0x4c209fc1ab027e 0xb1e3518a8700ae 0x46c26e80d301e2) (w 0x201c4b88545075e 0x167c40085a30a62 0x1cac40687e71186 0xa422b8163027e)) (q (w 0x1a4c30e413f804a 0x16940a041639142 0xc34063882910ca 0x8042c386a28283) (w 0x50422b8545073a 0x80601480c7023e 0x216446480d30235 0x2332191c02902ca))))))) (q (q (q (q (q (q (w 0x14c44ad894f079a 0x163c48181b10646 0x115c235839d15c2 0xc3401288c3018e) (w 0x2b82191c02905e2 0x15141ce86a30b1e 0x115c1008323079b 0x4fc178830d018e)) (q (w 0x23243b942018052 0x254c41e80d301be 0x204441d898d003a 0xbc401288c30402) (w 0x59200ec029027e 0xe0447382111932 0x16042cb859b15c2 0xc34178801d0b0a))) (q (q (w 0x4fc063845708d6 0x7601288c30052 0x201c0b2c5310421 0x25c42a286a309ba) (w 0x11ac461801d101a 0x4fc063802508ae 0x17ac53d401d8052 0x20bc319877f1106)) (q (w 0x47c15887f90ad2 0xdfc3b54201818e 0x39406f87fb0e96 0x80415b854512a6) (w 0xc3405a811f004a 0x268c62242018052 0x15fc2cf82bd0ff2 0x31c18682010b0a)))) (q (q (q (w 0x198408742018052 0x1d0a108c0e50b3e 0x266c43f82d114ee 0x201c344867f0a62) (w 0x115c1e9811b14fe 0x394150859f018e 0x167c22b820e8563 0x12f424d420f81ca)) (q (w 0x57443642b78306 0x266c346878318de 0x1b2c338866f0bf2 0x137415b876d0b5e) (w 0xa842cf8457100e 0x2bc20aec74d01ca 0x135426d84af0896 0x8f455085fa8647))) (q (q (w 0x16bc191816f0f06 0x15a44d0815d12b6 0x203c1588801041e 0x940f984570422) (w 0x167c40680b5018e 0x26fc10087e70542 0x76014801d027e 0x8dc2cb854f1349)) (q (w 0x4fe429884b10a2 0x1ddc2a283570d45 0x13741ce845710a2 0xa408d80d31192) (w 0x4fc425859b0356 0x230c23581651066 0x4fe00e8805004a 0x2b842c283550281))))) (q (q (q (q (w 0xf4c1ce83cd02ca 0x31c012845708d6 0x50601482f1061a 0x5040aec8c31065) (w 0x7409f8805004a 0x94c48c8cde827f 0xf9c69786650cc6 0x204570813100ae)) (q (w 0xa840a184dd01a6 0xe7408d83af05c6 0x1cd441987f11096 0xa418680b508ae) (w 0x20601288c306a6 0x214449f80d30591 0x1fc42cf89250b6a 0xc3405a87351066))) (q (q (w 0x20446185310052 0x83c2b44081804a 0x31c4df87f10076 0xa40f9830d0102) (w 0x201409f80b5003a 0x184c3ac401d803a 0x206425803b8f4a 0x4c654f819f0769)) (q (w 0x4c439186130e39 0x1d5a09fc11b01a6 0x1cd43d08cc119ce 0x25243a9413f827e) (w 0x1cc40cf81310706 0x202098c8c31066 0x4c41e9813f02ca 0xda4040413188d6)))) (q (q (q (w 0x2612040c1310b36 0x4fe63381319a66 0x5063d28b110eb2 0x50442d83150eb1) (w 0x1cdc3d287f3033e 0xc020a0c0811096 0xa5447183430626 0x66418a4143930a)) (q (w 0x83e2988a9e8403 0x1d5c3bb88b1027d 0x337209fc7a1158e 0x8461b2891114ea) (w 0x4fc42985650eae 0x83c3d087350fe2 0x168a09fc1410102 0x2b8a09fc13f166e))) (q (q (w 0x306409c80bb00ae 0x80467f4141833e 0x2e142a2873f0d46 0xe7426e84570e7a) (w 0x1ca41508723075e 0xe7404084570282 0x166c08d80d3075e 0xe741634141827e)) (q (w 0x8f42a28850847b 0x50439a87f101e2 0x115c1d7811b01a6 0x4fc26e859b0102) (w 0x319c18189f08283 0x2ac436588c70dba 0x20ec0f984570b4a 0x94e1008752847b)))))) (q (q (q (q (q (w 0x166c11e82b1907a 0x230c0cf82a109ba 0x1e64014801d004a 0x230c46288330e62) (w 0xa4040813f0282 0xe2a040c01d004a 0xe2209fc19114ea 0x506108834f0522)) (q (w 0x32e44ed81df17b5 0x2f6c5e44211956e 0xa54148886f12de 0xee0b2803a847b) (w 0x216a0b2cc9705a1 0x1fcc10080e50212 0x20742c0803b0eb2 0x212c42c83810f4a))) (q (q (w 0xf4c063845708d6 0x14c4014801d0102 0x25d4557877e8077 0x34c06f81c70a8a) (w 0x46c43d86a30e86 0x21fc2cd84dd075e 0xe74234867f1232 0x712084c0c708ae)) (q (w 0xec2d1411b8056 0x20400e80250212 0x184c3a9403b8052 0x204408741098f32) (w 0x1fb42cf82b11076 0xa441987990212 0x230c01d8081003a 0x6440a0401d804a)))) (q (q (q (w 0x16d41fa85c68077 0x206248830d1066 0x43e1db83b31885 0x124c2d184210e61) (w 0x124401288c31066 0x10b417f4141803a 0x231c25e891f0b96 0x20f40a088c5105e)) (q (w 0xc342cd84650102 0x20cc3988531166e 0x7cc46185a31002 0x124424980250052) (w 0x230c0844081803a 0x1ab437789e68213 0x166c41d85a50cde 0x231415082b109ba))) (q (q (w 0x20cc3cc8b370212 0x115c46185a30102 0x7424880250052 0x962f7836e803b) (w 0x2762040c7bd10d9 0x300a084c1d7076e 0x33220a0c2a105c6 0xcb45db41c5863a)) (q (w 0xac6181815483af 0xb1e07b80fd0cf5 0xebc17080b308f1 0x932059c5970a9e) (w 0x34741c3424d81be 0xc060c089850593 0xb260c682c90715 0xe8c189c9190489))))) (q (q (q (q (w 0x2ebc15f895f0c66 0xb9415081b909ba 0xc8e4bf847c862b 0x2762084c0f30211) (w 0x27621a9c1cf0762 0x144428781c70752 0xd5e0368ac086ab 0x1aa434f86210625)) (q (w 0xa8426e81b909de 0xe06480870c8627 0xe0e2cb83390f59 0x8ba1dac06d0e11) (w 0x223c43643cd85e6 0x8343088cb087eb 0x2cf409541dd83ba 0xe7e1c7839e8843))) (q (q (w 0x20625283390101 0x1a144d186a50dd9 0x166c31844278d12 0x12ae13683d08937) (w 0x32ba040c0f10101 0xa8404044e5830a 0x1566048891489e3 0x9122b2c7230f32)) (q (w 0x21d44e986b10fc2 0x6e426e86410c8a 0x99c1e845c78542 0x2c00886788b93) (w 0x114c3ef45eb802a 0x13a627482c28bdf 0x1a5434689a3123a 0x18c62e380d08c3b)))) (q (q (q (w 0x33a2330c3270a3e 0x23744e646878a3e 0x16dc19089fe8d47 0x226c46d45b78b76) (w 0xc5628f83148dc3 0x2622376c6bf0aed 0x18dc686470b9536 0x1fec5558b170d2e)) (q (w 0x2cc45278b228c6f 0x18643468c8e8f5b 0x1ec05c86968f7b 0x2e60be8133010e) (w 0x2e4a099c59b15f9 0x6cc15d47e18aa2 0x220620882c2905f 0xaf2351c6a312f1))) (q (q (w 0x223e15083270822 0x252a1a9c0f306a5 0x147c3d848b181fe 0x22f62ec8aee8f63) (w 0x2a12154c59f0551 0xbbc65648bf8b3e 0x23160ce88229183 0x28b20a0c5990281)) (q (w 0x166c4d243938726 0xfc62ca83f0918f 0x85a11bc51b046d 0x14ac64942178b2a) (w 0x536176814c9193 0x3082068c59d01a1 0x167465e48db85ca 0x168628d85a091c7)))))))) (q (q (q (q (q (q (w 0x3d2477c59f1a01 0x167469e40f5818e 0xd5e296835691ff 0x30e248ac2e315fd) (w 0xb94011491f8926 0x24961728bae8047 0xeea499c599189d 0x125c3e449358722)) (q (w 0x24fe1c88ca48f93 0x8c24a0c49712d5 0xe4408742318a76 0x2062cf8080821f) (w 0x171a1c8c59709e1 0x14f43f044f185ca 0x1f8624989de8b8f 0x253215ac2eb0569))) (q (q (w 0x148417b494b8b3e 0x234616288d085ef 0x2ca189c51f0625 0x10ec45140b38a42) (w 0xc8e2cf83229147 0x223a385c51b0e15 0x1474605488f85c6 0x9160dc8244929b)) (q (w 0xdea4a7c52316e5 0x166c63c437b85d2 0x237e2cb88de92a7 0x231a2dbc5950b6d) (w 0xbbc5fd48c78a3a 0x34617280d092b7 0x2342278c51f09e1 0x175415b48d18b6a)))) (q (q (q (w 0x9161728244856f 0x21624aec06f1489 0x724b5c52d0a4a 0x149c00e497f8a36) (w 0x5dc035812e934b 0x2c5c6828134939b 0x244e3bb891301fe 0x277e48c89d30489)) (q (w 0x1ab4168847311c5 0x140a4f3c1d10c82 0x3f468249fb821e 0x286e0be8a1b1042) (w 0x28b637783a31239 0x140a522ca6906e9 0x1a8c1b84a57961a 0x1a042c789d88d47))) (q (q (w 0x1cd2340c0e50b3e 0x5dc0554a5f8926 0x1cbc30c40ab80d2 0x29ee248883294c7) (w 0x12bc3f580151985 0x14fc5d285b88fd7 0x109253fc5410a7a 0x2242542c28504f6)) (q (w 0x13a42344891888a 0x13e627c847889d3 0x2d8a543c0fd1a85 0x24441d4a8f895e) (w 0x272415f4a9b8e7a 0x1d424e4c2a501b2 0x1d4664f82c30382 0x1bb4550c8f715ed))))) (q (q (q (q (w 0x6bc16f46ed8a52 0x2b5e1cc88cc955f 0x1a8a570c2a50579 0xa8c15e4ae3865a) (w 0x11ec27e87a295df 0x13f6069887f1136 0x20ea3d1c1c70425 0xb4a57bc52b0a52)) (q (w 0xb405442d381ca 0x7244b2402d8062 0xa343814031866e 0x28c0544afd8512) (w 0x2a60798b048147 0x251610689450585 0xd9a208c41106cd 0x23e40944aff8542))) (q (q (w 0x21fc2f682bc91f3 0x4a42fd85f911ee 0x2c16172822e8bdb 0x2c2e07880e50e3d) (w 0x18844d18b39130d 0x6e418986870d52 0xc4e0e882a10a3e 0x2c463fd82e70e7d)) (q (w 0x295a4fcc9f907d1 0x295e4ec82d10b1a 0x1e9a340c6810b22 0x305c1614b0d961a) (w 0x11ec55f887a9637 0x21ee1d7887f1232 0x2dc22f6c0df0bd9 0x3943404abf8a66)))) (q (q (q (w 0x2572340c1d1075e 0x148c41a49e993d2 0x201a4b5c96b1076 0x2cde40688010a42) (w 0xa2c59cc0691845 0x12542cf8680967b 0x9dc1ba46818a4a 0x16240594b518656)) (q (w 0x19442240b385ee 0x15441d988a885ef 0x2cc6598886096e7 0x11e423e80431269) (w 0x6bc5d686d48087 0x4c004800f035a 0x3ae0758b2096ef 0x5961d4847702c9))) (q (q (w 0x11de06180bd06bd 0x26aa590c2af1311 0x19c1d049ab875e 0xebc40b8a168743) (w 0x2e160cb8822942f 0x2e4e07183b70f1d 0x3232547c4b9151d 0x246450b4b958516)) (q (w 0xc9c3db4a1790fe 0xcc42dd4b978f9a 0xc1415d45a98b52 0x2d4c30781c10bea) (w 0xb3c079830b03b6 0x266c4d18967117e 0x135a2fac2e30542 0x14cc28a44d7832e)))))) (q (q (q (q (q (w 0xc344bd45338786 0x256c63e8808974b 0xe361c687c710ba 0xe744af85911205) (w 0x1fd25d3c1b90a56 0x168a1c6c861071a 0x21342ea84b50a0e 0x2ccc2e184868a0f)) (q (w 0x141c1e1852f0b46 0x21843fa838d022a 0x45642a88430fbe 0xf4218bc31705b9) (w 0x173c2e583590862 0x2cba1c6c5d5090e 0x141e1ce8c771202 0x21341c6c4b50719))) (q (q (w 0x13dc43088430fea 0x2e344044115822a 0x1fa43274ba98fbe 0x4d436181390196) (w 0x14ec5c6875b0dbe 0x1f7c42681070a82 0x14f42de86ef1116 0x41c4c78bc70636)) (q (w 0xe745a0498f8fea 0x222c5c687de9683 0x13cc42e4bad8dde 0x2ebe1d483c310aa) (w 0x19245a0852710b9 0x2f1e0cc8bfc978b 0x20da5ecc30d0fbd 0x1b8c48c8bc5175e)))) (q (q (q (w 0x20245ec8b1d0dba 0x454243875b178e 0x125c5d34baf9086 0x14c429787c7106e) (w 0x1d6a5e2c0c70a7e 0x6e43e38bd98c26 0x2f1442a85950f5a 0x1eb63d485a30fbe)) (q (w 0x2e960b9832d1749 0x20242d185190f59 0x150429d87df174a 0xcb45d685bc8f5b) (w 0x150429d85db1012 0x1eb639c87ad0a7a 0x1ea41788bd91011 0x1ce43d687df081e))) (q (q (w 0x2ebc24f84b70ef6 0x1fd44218115131e 0x1eb643a8b22822b 0x21324c7c113152d) (w 0x14bc2874115822a 0x20e60e488389647 0x226c374899f0b71 0xaf444786331346)) (q (w 0x267e2cc85a50542 0x122c24684c7079d 0x2eb644e8b1e898f 0x2ebe2a285290aed) (w 0x166419b81d517ad 0x2f5e2cc8c46978b 0x2f2e2cc84a51795 0x115c5ecc90b18ed))))) (q (q (q (q (w 0x12f45f64bdb8922 0x2f9e29484f497cb 0x2f7a5f4cc09079d 0x21d45974bdf9326) (w 0x2fde1ce8b2e97e7 0x1c5a5cfc4b3173d 0x12cc60a471780d2 0x4b400d812897f7)) (q (w 0xc3c18388e49803 0x2a24600835e9807 0x194432a88830bfa 0x2fdc34581328bfb) (w 0x13ba345c4570922 0x1bc443a86af03ea 0x4f42a78a270dde 0x1f5a0fac54509ba))) (q (q (w 0x20ba605c705011a 0xfc281482f8622 0x303e1cc84868a07 0x14e619385a50a71) (w 0x17540fb8a8b0049 0x151429c8697096a 0x2a2e29181f483ef 0x3262608c2890a85)) (q (w 0x29d41c34c158baa 0x2872611c1991843 0x19ac1d04a1d82ee 0x202a1d0ccef0d66) (w 0x264c3eb87b5133a 0x2e9c2c68c768d67 0x26764ad87ae9017 0x14d4048853308e1)))) (q (q (w 0x1ebc369895b0f0a 0x19ec0d781ad15f6 0x14ce00780090026 0x86c238808b053d) (w 0x6bc0d6800f045a 0x7dc3d0429f8466 0x24009828d03ef 0x149c18682e3001e)) (q (w 0x5bc44f8138984b 0x19641b78377064a 0x22c13a85770d92 0x151461286d516ee) (w 0x1ae4171846b0a4e 0x4c007800915f6 0xc25861a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1769950938648330244),(5,119860593524869),(6,10470203527),(8,119860593524871),(10,119860593524883),(11,85771705958532),(14,92915846938711),(17,508963386433118249),(18,2292179711696147481845634343305264),(20,761166618121920564),(21,1044931881915957381),(22,7674732831760427630725),(24,767561212105392368128467787817),(29,77380661164101506740494489),(33,56826890406612503869032819384069505096),(38,1035923583082487951),(39,1035941177416278159),(40,91819959591047),(64,38386641791565406776213535),(75,15099961385),(78,314472436537184036610168594463),(79,539803820480350808250998997125),(80,77379554359460933263442077),(81,62870046294216368882516103),(83,1720444882482896927),(84,767558490878600102642631122951),(85,1785012996066870552301426457100305),(88,130869245464505973024653331),(89,38387564200847579227545673),(90,1491011),(92,628934294346180579468625739902),(103,202868083531836),(104,11437445230550093045801),(107,693273020434127527614192189459),(117,14647106643980540108804),(122,1992487067235100303366),(132,255042247670922653255986462727),(135,3911173662221564788740),(138,7181353014),(140,77378373628219280413065232),(141,8560081978304991903909),(152,77378373749821968246628509),(153,103366958029716727928602697),(158,1720444884228038750),(159,77378373691277921869865113),(160,11437553318590417379350),(161,9445602253386978418845),(163,6420241645857810899091),(164,11363487116369903132692),(165,1013431975708008608),(166,93695551328666361425813529),(169,1153061707440193695),(174,140752522125384),(175,96718751334932021088870425),(176,11806208974138932191257),(177,215423632314701069900019286047),(178,51512290927657502229358424121028304946),(179,217902232587023909809581105172),(180,17281748995341499385625023305551626248),(181,99139628415845147576139784),(196,9445602263832338882705),(209,1842008535035191302),(210,1040449724912705683),(211,532376181093206766191595561092),(212,13245334269153927553118),(213,548888),(225,68009493651589785581568052),(226,14905446628856175190060),(233,3991994022093203360272889059534160422334963716),(235,115457101755155197461012511),(236,10846928735012546469894),(237,10847144907794660253702),(238,3300664114626761056438986344254592105171714054),(245,1044962120432017543),(246,819750800968704134),(247,1035923583082487942),(248,1035927981732978822),(250,38387748713329811161595945),(251,2397551997206403532405198201845072300582821936),(253,38386604798998067085049887),(254,1720444882482872351),(255,8301890552836854833204),(256,9408852893622244491421),(257,11437274089914821238809),(259,1035945575865442438),(263,127008694083753),(264,9445881510101060608169),(265,732891938021772498227228360729),(267,1720444884228038718),(276,311992928795602618697247981598),(279,11274756136),(280,4169455095903125192750),(282,8301958157414907936913),(283,1616862092798517313),(285,126033210225740365873717273),(286,9408875411620918272162),(287,108504339189589114307657748),(288,111225344864161882049978405),(290,886454532439260765690788126724),(291,1603338648525709357),(293,267426484172910318936398544964),(294,693273021577870709375000322068),(295,7933005275836798148755),(296,9445746381769931989140),(297,77077322936091818874650696),(298,122060220391571),(301,11363446580124630286341),(305,108203214755541699262930991),(309,631418941572030865646854316182),(311,123709487833235),(313,16040902799),(319,89464347867014655639887880),(321,96716463916146683206115345),(327,18610368442077862137924355328336510980),(331,77378373745327714468077713),(333,279806488290705078612448911406),(335,70126183904713593882697881),(340,11437373169657520111635),(344,720662261975318589),(346,38386863157014934019563545),(347,9408875429214714847389),(355,7084265880767993774144),(356,77379554359467529997664415),(357,11437260579666835849238),(358,93695551342177711003418671),(361,819741999438700567),(368,2576168111189302633407583976308806),(379,123615875086324775648419849),(380,111225861386506744799698991),(381,1040455223679312073),(382,34156213174255431224787012),(383,1153061707776245966),(384,77378373745318368619258013),(389,11363487114170745634861),(393,3984960621472899309609),(394,4685936895723972141076),(395,1157565306396663958),(396,12685009052),(399,14610298723676822274079),(401,1906764406487333341657515841339414),(415,14093884496544902029359),(416,869299743725289634),(417,869299742987010207),(425,1785067471473855432441669295087623),(426,39549238965584192134406619435800870934),(427,99136086568917154631327761),(430,224307687571522),(431,1842008532686258180),(433,38387748713333109763326000),(435,11363464596172608782377),(436,17181761705),(445,2576123542324171682469133957726216),(446,7748194942241507982292309315633196),(447,1153061707440185501),(448,12581165904208838697001),(449,4685869359321949069343),(454,1148544363917926583),(456,38386641791565406776238111),(457,477427195468365828),(459,887298196832829572),(460,896305396087570564),(463,3911061064534164914182),(464,26856408471496634866208231671424183775909734703109),(466,1044947826981871749),(467,13691822212),(474,7084198282787278888969),(476,12027664488512367419398),(477,32040297706899067997011974),(485,127558852731015),(486,92362802372633),(487,1035941177416278150),(488,131407076245678),(492,102761941663535759114797065),(504,572019281995743280),(506,2393557092557860778723448497274888),(510,224307486244930),(512,923326993851793540),(514,1711437684972986421),(515,932334193106534532),(517,4685981958109330333749),(518,986377388634980484),(519,15100870713),(520,160950945671164982053787009065),(521,1044945627757215876),(527,21103786602893413379338831127438868488),(528,17281748935912820717339922856696512520),(530,1842030525603495980),(531,103064911087272209536065556),(533,140752589545632),(535,14430101654),(539,13208440776058034642985),(545,4132548098606896791568),(553,126035018231857714196570165),(557,103367511405016790553796627),(568,70126183859670450447646854),(571,15089733919008555704326),(573,12617996333166656798742),(576,1906764406486890619787100750528520),(578,38386641791578052368015415),(583,1148536115969646727),(589,108202919607636519910301769),(590,1040449724912943272),(597,131407076245671),(609,140202430685341),(611,8486470657788112715910),(619,9445746397715199402129),(626,9445602263833748168857),(628,6896781868043317499560550566633492),(632,1400676112652476457),(633,1612358493171146822),(636,6936876271849708409218719309029458),(638,1022608294040805997742117290071),(641,886400735277397600360252645383),(642,115759001155155279460483110),(643,32644834516281464938110996),(644,139654017433774),(645,108312164221061),(649,1603343596730744868),(665,968384433689485465),(668,38387564029692099542048816),(673,314470925933212750347397169200),(676,2576145826152975204138546903777321),(684,1044945625811280025),(687,33854018603831621241552942),(688,13503584176538181550119),(690,1044928033221836824),(691,139654017376430),(692,1387141674270367769),(693,127007083274375),(694,56827052695601102729699516954838286358),(700,3023177),(713,15643388478538002350130),(720,1603343596663513129),(724,14093884494344268242999),(731,945824577910272770927453806636),(734,1720444884026638398),(735,314470018906806646048475709472),(736,314470925970277389024216006687),(739,4169464116846275280940),(740,131407076245681),(745,1148548761293144223),(751,59489240650539215899052608955766726694),(752,1787965337157812228),(753,12580949705037439074324),(754,1823994134176776196),(755,1603340847951798340),(756,3514711),(757,981897982156275784),(758,15620214017937585642841472216462467092),(759,126035018231862663072858167),(760,124825944559043676800860182),(761,3252489),(762,4828271966373406558448462015237556442082164776),(763,2629943),(766,4560939335266536870730597434238268683336204294),(768,3514649),(769,3547417),(770,70126184003803232857030790),(771,62871706577752443885592712),(774,3350817),(776,3252519),(777,8301904128514037399709),(778,3350823),(781,3449129),(782,103669263244559687052861460),(783,17281748995341499459412008397556727816),(784,3547433),(785,213862125781058),(786,216061149036610),(787,1783483730447679532),(788,220459195547714),(789,1819512527466643500),(790,314470926228545305310361141292),(791,13134568226418313043973),(792,292185285142968258385817280553),(794,127006949040254),(795,76774205857308846144340022),(798,115154169283418501283086356),(799,104465886863513),(801,3137847),(804,3449189),(805,222658218803266),(807,80273342496875),(812,3547457),(813,3187015),(814,3252551),(815,3252569),(816,314472437090487265334995099689),(819,1153027619761283232),(820,127001042673703),(821,3514697),(823,15385134061506068627506),(824,15938536383717355175986),(825,217710416478274),(826,15790962431127678763058),(827,756685010740740136),(828,900800198816596040),(829,864771401797632064),(832,31133049917339089525612569),(833,3449173),(835,1603340847884345380),(837,3984965150913667457097),(839,7674552683927042113669),(841,2810167),(843,1143994578694602878),(844,103366958002694580072947734),(845,80273342496880),(846,963850593599782998),(848,9445881511752878506199),(849,2576098772038480030582613546893332),(850,3481957),(853,257522661258232984157601185800),(855,3449191),(856,3481959),(857,99139296662682197425553433),(859,3449175),(860,819735405523927094),(865,87971199107205),(866,34156139297190099395354641),(869,15237560108916392214578),(870,1035908187637710950),(871,684627416702812184),(872,123155101302916),(873,80273342496820),(874,657604719426961424),(875,900803498022150168),(876,572019281995628582),(877,572019281995726886),(879,123705863905344),(880,15237582629113283747895),(885,38387896309802597393875004),(886,279807698323284295070182088724),(895,1657386790178791441),(896,7084373967159050666048),(901,4169459615997909925924),(902,13134568226420125245481),(907,693273020434064476669653205009),(912,93696104744499372198453273),(918,1035946125218201747),(919,126034353923870186818412585),(925,2150098843603716468584700197396484),(929,103366404595866019574505497),(936,51177427936564980627961963804627206150),(942,1387141124581662756),(945,1044945619904946245),(952,711649014467035166),(958,100616454529047),(961,10330568524685056933913),(963,1477224663141916697),(965,115463853326510728799461423),(966,574464933503090080909326614660),(967,1022571721747150195846537592854),(968,508939747000229929),(969,7748672788607977055102741042888751),(971,31132348864502544201973768),(973,34155401359870407622139912),(975,70126184003803228830482501),(977,732910979747165599350059769881),(979,1612349146650828841),(981,1044945627757322376),(982,229255355891748),(984,1603338096756564009),(990,69122249362666984037601406715074740231),(996,15384913353235671457817),(1002,2150098843603384418180325745795078),(1008,292182262238096376660257587220),(1012,968374535467376775),(1013,9408852910117402279988),(1019,13208440776058034905161),(1023,11879620740),(1029,102761941622994015411838996),(1033,900803498021822473),(1035,12618036865012607426579),(1037,1035937871297044532),(1039,126452360929332),(1040,905316444572688534),(1041,1013431975439237265),(1042,10469515325),(1043,7379517371482253041727),(1045,215420307399721715249061290004),(1047,11363446580124630491177),(1052,2150098843603716459575852614696964),(1058,15089828501747556081668),(1063,119988322751631005075972102),(1067,208914457518133),(1071,940867074765079664595852181548),(1073,11806425149670295011373),(1075,1720444884563640382),(1076,1720444884563509310),(1077,1720444882952577055),(1078,12618104422856315822102),(1079,1148524020670759074),(1080,6752265019837868179496),(1081,1148541613997826208),(1082,3416421),(1083,15503794311),(1084,11363464597822077575193),(1085,124828342847463884556263497),(1086,140202162643142),(1087,3383639),(1088,160950945671164982053652693012),(1089,3383607),(1090,2547993),(1091,19607897943394122334570776875350802452),(1092,84628054252211732979302408),(1093,3416445),(1094,84628017358724685541613588),(1095,38385793119740276307787796),(1096,1013423729102028959),(1097,2810137),(1098,117653717458996),(1099,93694961032856553415680031),(1100,122060220391577),(1101,3383679),(1102,3137917),(1103,689133764974657566),(1104,12617964799721787023391),(1105,314470925970209835031416348680),(1106,1013397337601654920),(1107,869282149525799048),(1108,13208400242012188368966),(1109,1544783056203186196),(1110,3121473),(1111,192971404853314),(1112,716156463525953590),(1113,689133215487098910),(1114,17114661089),(1115,3121461),(1116,1153061706769375391),(1117,1531271706961149972),(1118,140202833617055),(1119,11437373172956122243091),(1120,11363487112520941248532),(1121,17181515945),(1122,1013431975439179921),(1123,1612349146651091017),(1124,1603338097092108329),(1125,3416405),(1126,1044962120432017577),(1127,38387195099316973690331184),(1128,9408663684156731105303),(1129,127008023060630),(1130,123709487833238),(1131,7932964725840985636894),(1132,118210990096519),(1133,4685936895723972198441),(1134,3137857),(1135,314465182982266337839064473622),(1136,11843079942089057009684),(1137,108202919607636518030991401),(1138,314468810017979600957679714348),(1139,139651399532613),(1140,314473646385435442613838397520),(1141,3023207),(1142,3911061060685136248876),(1143,103366404595866019775832071),(1144,9408852893621573304462),(1145,824242854582845492),(1146,140202162249881),(1147,3416373),(1148,1785000614852978297614542898905108),(1149,2793781),(1150,217902232402538453024372981780),(1151,108203030288100962167349295),(1152,2924885),(1153,31435687268180657363517460),(1154,855784546259771542),(1155,279806488290705078612448911404),(1156,160950341060667709701239373856),(1157,3514709),(1158,88520954216500),(1159,963858841211682880),(1160,88521223381056),(1161,8265046669162831880222),(1162,38385793119740276307787798),(1163,1013428126947205270),(1164,3383655),(1165,36266966164661851563418991479172555615123640885252),(1166,126033763628059828112760852),(1167,28412966746644428917776404),(1168,1013402285940875304),(1169,8560329678483520290951),(1170,10957937993564689965097),(1171,77378373745326065200660625),(1172,314470925933212750347128668192),(1173,1071984270166646953),(1174,968374536138596406),(1175,10920981434131632431142),(1176,103370499912668569754288150),(1177,38387896242220013063675951),(1178,3911169153674202636294),(1179,905311496300576913),(1180,15348200035464847687728),(1181,7121298999746992775313),(1182,572019279982460964),(1183,3911101596930945884178),(1184,508946894429560849),(1185,2793769),(1186,2109519168511405015395448205246472),(1187,314473645684251975838515740710),(1188,761196308493181061),(1189,6937351633872806237982882082660359),(1190,7261914757906156095120428235038757),(1191,115154538258862062625939497),(1192,3137879),(1193,67963718123630520544414784668303507460),(1194,96718751334929821528752159),(1195,3449161),(1196,13577744952702006001712),(1197,62126769479721),(1198,5679292592766211999118377204523028),(1199,257521149362949080337843781652),(1200,11363464596172743024676),(1201,1481732661419999252),(1202,93696104730989123407880230),(1203,93696104744503220824875046),(1204,11437553318590417379366),(1205,126457259827241),(1206,89464347826480609927438374),(1207,140203706032318),(1208,109964048244800),(1209,12617996333166656798775),(1210,12214706230),(1211,160950945671164982053786910752),(1212,160950945671164982053786877972),(1213,36876222287734175758221344),(1214,36876222287730876753510432),(1215,761170466546966615),(1216,1711434936193916973),(1217,905311496300576903),(1218,9445602257235269116061),(1219,11363446580124630458388),(1220,1603343596999467044),(1221,99135164164157825475747865),(1222,13422665800),(1223,118210453495967),(1224,14429184023),(1225,13422338100),(1226,109963377156150),(1227,109962437632040),(1228,130870057148278909912268808),(1229,3547447),(1230,89614560174121),(1231,2576145813759972875033059848003604),(1232,1387138925356941337),(1233,3547445),(1234,761170466546835529),(1235,1855545172642144297),(1236,14021128836867210903612),(1237,6652887872659006132038855888805913),(1238,3481969),(1239,140203706007647),(1240,12101573067495239655494),(1241,122060488827037),(1242,2531609),(1243,262474118076930293647676858374),(1244,1144038011216011390),(1245,2924841),(1246,100059920670745),(1247,105565330546713),(1248,11363446580124630417433),(1249,3481929),(1250,2695449),(1251,10469187605),(1252,1785067463615099645098992668409875),(1253,756683907134595081),(1254,693273021061361875310730182673),(1255,9371662145907978174590),(1256,2810165),(1257,3481897),(1258,89765988985562362099712008),(1259,84931392655893696445202454),(1260,1785067471473744751977227037753366),(1261,1153061708312879287),(1262,15975132598552018321433),(1263,1052373858783725450430630928388),(1264,97019543903250137147932680),(1265,1785012995462407642489164067422228),(1266,2576145825245690521095918101717009),(1267,566249466900702009775159551017757245325353),(1268,119793849991379067074883194032189142671380),(1269,93696104703966975753502742),(1270,103367511405016790554009622),(1271,97019543903250137147949064),(1272,208915397484604),(1273,12281438231),(1274,693273020434118520414937350149),(1275,89463204128348039465451528),(1276,17281748995341499459411999600389832712),(1277,59485346398182940409836670139309899780),(1278,12618104422856248598550),(1279,4685972950910142726188),(1280,140752589160543),(1281,2576145825245727450618361171550216),(1282,31132422651478839509983240),(1283,1013410532143865992),(1284,84122572750881),(1285,1035946124077498521),(1286,1013428127551512736),(1287,93696104744499372399837215),(1288,1711434936193818669),(1289,1013402835562471559),(1290,9445881489758954578080),(1291,37726326899145225320345661734525394021461258190852),(1292,905316444572688532),(1293,8265046661466384736409),(1294,96716463916146682937679889),(1295,93998336303003415255498774),(1296,124523196739434889154707524),(1297,122060220588185),(1298,963862685005815845),(1299,38387564223371075929227312),(1300,2576168112700828905866535981408297),(1301,117657945448500),(1302,115757894125304483883941893),(1303,160950945523586523114898718742),(1304,123158724812825),(1305,1153061708313141463),(1306,628943666177811923132552102024),(1307,732894658104826098746225115161),(1308,140202162249878),(1309,1013416029836214296),(1310,14647012062339038109700),(1311,2393604140929220610521119093817382),(1312,128108541313065),(1313,140752925032489),(1314,8194885799887723269923493007163424),(1315,963870936511266968),(1316,10846928735012546469897),(1317,77380661164111952100982929),(1318,14093884496544566927454),(1319,3137893),(1320,314472437459624835183314337840),(1321,3137895),(1322,111225344864159680946511889),(1323,160630559239934251580816217814850313961494),(1324,1044948926493425796),(1325,77380070868302693309612176),(1326,125732122559049518329397256),(1327,123155503587415),(1328,196271013724220),(1329,89766579335431311577227305),(1330,123709488226502),(1331,89467041267289802433413156),(1332,14905541226988472623148),(1333,123709756727494),(1334,118210789040275),(1335,9371914347487110922366),(1336,1008893737974292612),(1337,108203399286036679835312166),(1338,869298643609600157),(1339,127558851551271),(1340,1153045214363574432),(1341,123158724812887),(1342,123708011454516),(1343,4686004478307631349810),(1344,3023129),(1345,13356163207),(1346,15089945617330784911409),(1347,716156463525953588),(1348,93696104730989123407650835),(1349,4686004481607575781417),(1350,127006345191599),(1351,1148541615004549232),(1352,108205613039445111506534503),(1353,1035941177416278183),(1354,118210789040281),(1355,106115154305174),(1356,1720444882482815007),(1357,761183661088899096),(1358,140752589160529),(1359,15571099841),(1360,126034501659950163855482900),(1361,77378373722804218773110941),(1362,869299739899117598),(1363,9445881511752878268599),(1364,1049456922959610009),(1365,905311496569036933),(1366,1144014369366417449),(1367,12282257558),(1368,572005537026596895),(1369,7379566928127430246472),(1370,107598382910840814178697225),(1371,140200686051494),(1372,963880278937100359),(1373,127558852092039),(1374,1153061707440644256),(1375,8523332621290513440921),(1376,812122821762932697843544236040),(1377,14130714926600017281072),(1378,13577312602188096593959),(1379,572004986331258911),(1380,1153027620096704575),(1381,1153027618216861757),(1382,8052809885670516225224695043317785),(1383,819742001116930071),(1384,886400735498763035596462563366),(1385,76775091485678565994774549),(1386,16040517807),(1387,574474000446768720772995268740),(1388,140202162643145),(1389,13208400242012188368934),(1390,9445881507353287975057),(1391,963870386419851397),(1392,11363464596172608536595),(1393,2576098772038406225590269522468884),(1394,140202833682601),(1395,79169199677481),(1396,38386604799000266108305439),(1397,8191178623676855869590),(1398,9445602261084432236694),(1399,11363464597822077575188),(1400,981897982156210240),(1401,38386641791579701098307606),(1402,684626311486185496),(1403,13422633001),(1404,557124100439575547073593532471),(1405,118209782243481),(1406,756683909819277361),(1407,11363464596172743024681),(1408,105556404936721),(1409,864770297587703849),(1410,92362802389045),(1411,1144034165945630846),(1412,14056711752231344865328),(1413,711652309847171095),(1414,1400679964164415529),(1415,15385134061506068521010),(1416,9371765728147973546037),(1417,28317776302989068642133190450579977017154502541316),(1418,767558489956262898957153460249),(1419,905324141154082951),(1420,1603343596730990660),(1421,13171245515396144726036),(1422,25502244924),(1423,208915733028924),(1424,107598567396308043606433843),(1425,130857387499718),(1426,767558489734897463724165423142),(1427,108203214755541699262603271),(1428,13208400238713585934383),(1429,1785005566613209172068741805162504),(1430,487305287165304300059648064112083654426654),(1431,1603340847951962180),(1432,1720514703551979614),(1433,1071984270166909129),(1434,71946858757142748189193566066825379881),(1435,1035937878343753792),(1436,1029997546822997900654601773073),(1437,89464347826477860678475781),(1438,1030000268677015493443380781073),(1439,17281748935912820717339926705188536328),(1440,195720251244617),(1441,14093884494345342009403),(1442,65894390187793823386845316),(1443,981902380337037398),(1444,1785012996067018162277865350152212),(1445,51177427966275843802265994059768283142),(1446,124826276771579287373799446),(1447,123709488029855),(1448,96718751334929821461717024),(1449,252559716987521837668862312452),(1450,732891939128536614101445804040),(1451,14093884496544365264951),(1452,93996048654502607250948104),(1453,140202162446495),(1454,17281748935912820717348933904443293704),(1455,9445602263833278390417),(1456,1878060425221521476),(1457,119860593524848),(1458,92363339276341),(1459,8560226109437932347527),(1460,8560329690579020873862),(1461,1044949476249747589),(1462,1044949476451098822),(1463,2089249140121645640189681982504982),(1464,8560226109437932544153),(1465,108203214796074646000820303),(1466,1720444884563640414),(1467,792726454089752592),(1468,7895918079571503816727),(1469,262463237744585288282276012038),(1470,12027664488512367419431),(1471,767558491468895913001336619015),(1472,118209782268057),(1473,108203214755541699263078479),(1474,1013431975439212689),(1475,140202431144134),(1476,19647332235247982129446937),(1477,140203706351847),(1478,1711434935858372661),(1479,1076486768202145926),(1480,1153045210403168337),(1481,1022571721747150195846537224199),(1482,732894659248524227467590967313),(1483,9371765736939972976680),(1484,77380661308216144925737000),(1485,1035950524204638342),(1486,77380661164113053021962393),(1487,9445746393866841956512),(1488,9445746389468392456351),(1489,8486470657790797070470),(1490,314473646200774320701130924057),(1491,29621929536308950342115348),(1492,1711473419705221227),(1493,210564664926268),(1494,210565000470588),(1495,1657386792661680169),(1496,720663361822457991),(1497,108203214796074095909396553),(1498,77380661344276281718014086),(1499,14093884491596093440062),(1500,1035941177416278153),(1501,2576145825245727513670405222178824),(1502,1032478869355378394698168442901),(1503,123709487833241),(1504,87971199090823),(1505,140754602672223),(1506,38387896273771601955577903),(1507,123709957873821),(1508,140202632290494),(1509,12618144951403664564255),(1510,15237542081323004928022),(1511,6198813158030546354216),(1512,124825944730198607066185750),(1513,5903665252851260727429),(1514,1720444882952839230),(1515,11437553313092724842521),(1516,1932092624157089812),(1517,235851083227156),(1518,17181761737),(1519,881516074045042074632113782804),(1520,9445881510101060608168),(1521,9445602249538486378641),(1522,77380661308229888955900061),(1523,13134590746617285255204),(1524,8486502191234996043975),(1525,8560329699926614810820),(1526,77380661294719090073788573),(1527,812122821762932697843544301585),(1528,106114147688488),(1529,1878060425221562436),(1530,1153045213624901785),(1531,1603340847951962185),(1532,761196308224721041),(1533,9445746393866841620625),(1534,123709957873824),(1535,123709957873817),(1536,84628054252200188107210757),(1537,314468810017979600958149599278),(1538,262460819745340580137078677510),(1539,139654017433777),(1540,14899929223),(1541,689126064366452752),(1542,9445881514501254799550),(1543,8191322731717166416004),(1544,314470925933212750347397169193),(1545,9445881514501254660255),(1546,140202833535135),(1547,2924853),(1548,1013416029299327124),(1549,2474746155116483258299711521964052),(1550,14647012061239258005510),(1551,767558489956258394258014412822),(1552,77378373754328316653076637),(1553,77379554359468629844836509),(1554,4361136537787759961631504854425653),(1555,2393485284176568275008928950255638),(1556,869281050014171284),(1557,981897982155882520),(1558,1013429776953188487),(1559,1153045214564425881),(1560,1720444882952658999),(1561,1022566885453503855081363529753),(1562,761196308224721031),(1563,999917328065290393),(1566,1711434936193916981),(1567,123159933731020),(1568,123709957603409),(1569,3911061060682451566596),(1572,812120101089538254818597478468),(1573,127006345191593),(1574,1044962121572753543),(1577,122060220588179),(1578,693273021577830168731614085127),(1579,100615985504319),(1580,900812290423848985),(1581,1603338648525807652),(1582,100616656593031),(1583,1153045213625196697),(1584,693273020434064477219409002513),(1585,7932924198398115102855),(1586,12618104422856248205334),(1588,111225344864161882050388047),(1589,14094316844858177626215),(1590,7748791630851748451635522859499567),(1591,11437373172956055117849),(1592,103367843446410118131081241),(1593,8523359642336575668358),(1595,1531272257321115668),(1597,89464347826480609927438344),(1598,140200686051478),(1599,87971199082632),(1600,140202833592479),(1601,1022566885453503851782761398297),(1602,257509664124936379991893286920),(1603,945889557857612048679974879311),(1604,208915397091373),(1605,8560226109437798326417),(1608,2150190453584401461496005454520324),(1610,12282282047),(1612,1153061707440382111),(1613,208914457526331),(1614,12953329694),(1615,11363487114170745593876),(1616,8302016732800856170608),(1617,208914457567291),(1619,106115154411670),(1620,1860051524471373874),(1621,13577312604388730724423),(1624,14610330271413866733609),(1626,10805780510),(1627,12752183459),(1628,1153061707239137463),(1629,812120101089538250969568321543),(1631,106113676853272),(1632,12953329817),(1634,111225344855152482161532969),(1637,140200685887542),(1638,262472003194705813433917751340),(1639,981897982156128310),(1640,8301940144115842990225),(1641,9371959419221405409406),(1642,1035947774888738918),(1643,13208620922792378695783),(1644,99135754559057272326660164),(1645,119860593524788),(1646,77380661164111952570761376),(1649,981897982156013608),(1653,100065759117333),(1654,86871619387413),(1656,11363748325148357730340),(1657,15033630741),(1660,1603338648861311012),(1661,633902377621617310846252474518),(1662,10201464853),(1663,10470227989),(1665,761196308224704657),(1666,1008892638462648454),(1667,1013398437381013534),(1669,1153061707239252167),(1670,720662262310944915),(1671,119860593524892),(1674,123705863905296),(1676,10847144917140509089798),(1680,1842008533156143110),(1681,115457101795695841719599151),(1688,1044931882117308582),(1690,77378373722800370482389145),(1691,1013410532143866004),(1698,125732122559045669837373448),(1702,1013396238090027156),(1706,128104446869556)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569932 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x309461cc95b0ced 0x1a6c009800f0012 0x3096009800f0012 0x3c004801303ed) (w 0x7de290830d05c6 0x2dde13a828d16ed 0x1ebc4ad878503ee 0x19e43698afb0d72)) (q (w 0x24009867b0a66 0x14c428841f7801e 0x256c3c281f70f4a 0x1b4c612854d0f5e) (w 0x14cc33c867b035e 0x7de009800f0012 0x104057802116a5 0x4c49686b88a67))) (q (q (w 0x19da496c00f0012 0x22c41b04c25933a 0x4c35c8cb7155e 0x8e4119800f0012) (w 0x1b4c33d85b50816 0x1ebc0098009001e 0xd86186836e8473 0x4c33d899d0da5)) (q (w 0x304a4cec00f0012 0x231c2a687a10baa 0x15da463c31b1232 0x1af41858c3b8b8e) (w 0x1d942a288c70c66 0x1ebc3ca831d064a 0x23b2463c2e30542 0x10ec166830b1936)))) (q (q (q (w 0x9444188f71116 0xd842a286510ca6 0xa843d48795061a 0x14d433c88c705c6) (w 0x1e145bb829f0a32 0x1e7433d82c5133a 0x13dc3d786d303ee 0x4c39182390d2e)) (q (w 0xd82012c009001e 0x11fc5b286950cb2 0xebc2908491003a 0x30e214fc4570b36) (w 0x3c00480131186 0x741448676918f 0x231c33c8521053e 0x1ea400780090026))) (q (q (w 0x2abc0698cb70636 0xa7c2ea87a0853f 0x8e434b80250d72 0x1b4c0fb879d0cf6) (w 0x1ebc0098009001e 0x14c42ac40258e46 0x30940d7800f18e6 0x7dc36980250f4a)) (q (w 0x24009867b0e46 0x22bc2544025801e 0x2e0c1d683e083ef 0xa7e20e88ec8473) (w 0x1592254c0c11839 0x722acc3d30a6a 0x67c3d048af8a32 0x121a463c723004a))))) (q (q (q (q (w 0x2b0436a499d893e 0x2400980570116 0x16c1c94aaf801e 0x1b5463b8ac100c6) (w 0x86409d82990176 0x1a9c335890b155e 0x1ebc2a2839d17ee 0x231c3d08a9f0a32)) (q (w 0x6bc0d685590cf2 0x4c00480250f52 0x1a6a02dc723001e 0x19dc58283130a8a) (w 0x3c004801300b6 0x18e21483ce80b7 0x6b633b80230f5d 0x3c00480130a6a))) (q (q (w 0x1bcc236813c8433 0x1fdc35686b10cde 0x85a463c4dd0b4a 0x1a7c3b8889b0672) (w 0x231c34e8bf7177e 0xa842ce87af0a8a 0x2a7c10c86790a32 0x3c0048723004a)) (q (w 0x8663d987a10026 0x2400985590359 0x18c24341ad801e 0x1a740cf84b509b2) (w 0x6b433c84910f42 0x4c02d82190bae 0x94391800f0012 0xc6c5ea405b89ee)))) (q (q (q (w 0x11ec2f486f5196e 0x8b465380d30922 0x9457d879d075e 0x2a2c3d740638e46) (w 0x18c3cc85590cee 0x329c4588771094a 0x332c3d98595045a 0x1ae40128afb0f3a)) (q (w 0x1c8c009800f0012 0x85c3be878e80c7 0x18a0d6c89b0a9e 0x1a6a02dc78900b6) (w 0x4c35886f3027a 0x22a210cc00f0012 0x227c244422d8a32 0x127c25084a70d3a))) (q (q (w 0x122600780090026 0x9454f82190459 0x12242ad8595075a 0x3c20a83d3079e) (w 0x1c8c02d87a109ee 0x12d4345879c8433 0x1ebc17f8545093e 0x2400982190d2e)) (q (w 0x16c20a84f7001e 0x1e842ed8a9f0a32 0xc4c3c4405b804a 0x1ebc33b840f0a8a) (w 0x18c02d87990ab2 0x1e8400780090026 0x18e1988b4280b7 0x13fa10cc0c71015)))))) (q (q (q (q (q (w 0x18e2116c50116fa 0x1056150863313be 0x1d0a244c5db1185 0xc6c10b455993a2) (w 0x32dc44d87b30ab7 0x168435c869f156e 0x103c33b81af0626 0x14bc36685450912)) (q (w 0x4c3d085db0b46 0x1df63c4800f0012 0x8623c7c5370b45 0x32ac42f4219892e) (w 0xf9c12c8281118f 0x4ec02b89f7041a 0x1ea43ca880b0176 0x19ac35486210372))) (q (q (w 0x1a9437288750d7e 0x1a9c48582190e46 0xe7429385450e1a 0x299a405c7a1012e) (w 0x324060838b1072 0xafc41783030612 0x1a7449682a112c2 0x864391880b0922)) (q (w 0x268c48587450332 0x1c3435486a70c42 0x25c1ce86d30372 0x149c2ed87a90f2a) (w 0x1e842a2877d0cf2 0xafe00780090026 0x14c4366849700b5 0x3c00480130b46)))) (q (q (q (w 0x31c28386cc8e47 0x11ac22b802918e6 0x2433c87a9035e 0x1eca283c013001e) (w 0x135424f84b5027a 0x1a7c3a2889b0332 0x168c29886cd17ee 0x151429385070d3a)) (q (w 0x19e43d085db0e46 0x4c00780090efa 0x2a7c29887a48a0f 0xafc3c2850700b6) (w 0x23ec4d042bf8f42 0x159a283c1b90432 0x6bc2888515116a 0x1b4a0d7c7a10466))) (q (q (w 0x4c15f867b12b6 0x14c433b800f0012 0x3c0048013035e 0x16940678576835f) (w 0x8ce2a2851b0a9e 0x301444d831b1685 0xa1402286dd196e 0x22a44f886b904b2)) (q (w 0x169420586db0466 0x1ea411b854f0b2a 0xc340d786cd0a36 0x4c15f867b12b6) (w 0x1d12391c00f0012 0x2fdc3b28799056e 0x18e444186a50e42 0x167418685690c66))))) (q (q (q (q (w 0x3c00480130d9a 0x326452342b78542 0x175415b86b9071a 0x151436987230f66) (w 0x9408f87a10a36 0xafc33d81af0d9a 0x2600780090026 0x3e146817706ed)) (q (w 0x245a009c17718c1 0x2460740258202 0x266c0a086d2835f 0x41c35c8c310dee) (w 0x5cc615848d01a6 0x12d425b86970ee2 0xe6420681af093e 0x30fc0048401080e))) (q (q (w 0x242008407081a 0xe6425a8486856f 0xc3461342bf8012 0x2a5435c47218542) (w 0x101c15f8c3e8e47 0xafe004840d0802 0x145c33c8af70f45 0x1b342a6861b1646)) (q (w 0xdd449485bf0caa 0x241cc80970512 0x16fe2988ad68a2f 0x23a41eac3d509d9) (w 0x19e42a284f309ba 0x186e2d285190a6a 0x1bbc4458c3d0da5 0x19dc2df86cd03ae)))) (q (q (q (w 0x121c24f85a50a2e 0x10343b8832d187e 0x2420084070732 0x75e15f8697056e) (w 0x75c08988d5187d 0x242008407081a 0x121c25b8c3e83af 0x75c246811f022e)) (q (w 0x10042038399081a 0xc3436941d78012 0x145e5a6865106e2 0x1b4a2dfc61b0d99) (w 0x41c35c851705c6 0xadc1cc848d01a6 0x75c61582bf0d2e 0x2420684070802))) (q (q (w 0x12320d7c1af093e 0x30ac0d7832d113e 0x103415f869703ae 0x2420084070732) (w 0xce435c41af88d6 0x75e2358107113e 0x75c00483990919 0x2fc06285e483af)) (q (w 0x143c1368508856f 0x141c33c45178a2a 0x1ae433b82ed093a 0x7a40f086d30c37) (w 0x7b20f4c1d70d9e 0x101c2da85170a62 0x7a60f480090732 0xa8c658805d109d))))))) (q (q (q (q (q (q (w 0x261c4b68209054a 0x250c10c405d8372 0x1b4c03783cd13ee 0x79433b852f0cf2) (w 0x75c36781c703d2 0xe6420385b50a2e 0x186a0f4cc950012 0x75c36781e90a62)) (q (w 0x101c2da83990a2e 0x335a0f4c6d30012 0x146c37882db0d5e 0x12dc246813d022e) (w 0xc6c1cc8487093e 0x1b342ca854f03ae 0x10042038c3f03d2 0x22220ebc009081a))) (q (q (w 0x14bc36641e980de 0x86444d85eb176e 0x103404b8427134e 0x14640048401080e) (w 0x5a0f6c0c70a8a 0x1b3c0f686770c26 0x12342d186d3020e 0x30fc24385db093e)) (q (w 0x101c0d78af10732 0x75c0048401081a 0x103c29885be802f 0x266c43a86af059e) (w 0xa8437b86ef0de2 0x34c54f86d310d2 0xe64243849f091a 0x103420381af15e2)))) (q (q (q (w 0x16640eb80090802 0x307a00bc0170d72 0x5c61f41d78542 0x24200840d080e) (w 0x5c15f8696802f 0x31dc05d8c18802f 0x1a9c553890b023a 0x14640f9870d0a6e)) (q (w 0xe741e988bd153e 0x1dc40fe869683db 0xe1c272831b0696 0x1ae434f83031136) (w 0x1b3401185a10f22 0x67c54f85db0a5e 0x10042038017168e 0xafe04b8009081a))) (q (q (w 0xafe15f895b0cf5 0x2e5426d84510da9 0x176c0638aa10c32 0x256c5788d0f0332) (w 0x1b3c2a285290372 0x10342008407057e 0x101c61f80970012 0x17ac004840d0802)) (q (w 0x242008407081a 0xc440df8cf0857f 0x23c22a44e59422 0x16fe1f983f708ab) (w 0xc34007817713c1 0x19ec24980c705e2 0x23c24486cf0daa 0xfdc2df80570122))))) (q (q (q (q (w 0xe5c15f86770a6a 0x17ac00b8b470732 0x242008407081a 0x72466642bf8da6) (w 0x3ac23e82d1059e 0xe5e2cf84570ce6 0x16fe1d58cd912e5 0x6ec0da858f072e)) (q (w 0x270c352851309da 0x19fc342899b10fe 0xe5e1ce84910d12 0x26a22f5c01d0ced) (w 0x222c63b84f50572 0x13d61ce88cb10ea 0x2ec0638c191855 0x193c4ad85ea8c37))) (q (q (w 0x10042038017168e 0xafc2938009081a 0x1a9c30d8bd88cab 0xe74293870d187e) (w 0x149c32a8af10bd6 0x124422b86d30c9e 0x2d1c2a280d3057e 0x10342038401002e)) (q (w 0xbcc0f4461b8012 0x2f1c5f184ca83d3 0x1b5461585db03da 0x1b140f48c3f1a1e) (w 0x1954578839d0c36 0x151429384f50bf6 0x5c5a384570922 0x242068401080e)))) (q (q (q (w 0x2f0a0f6c2bf0da6 0x7b42f544cb8636 0x5c5a3864f0a4e 0x242068401080e) (w 0x153c24d4017857e 0xafe2568c0883db 0x7ea203c17503f5 0x162423f41fb82e6)) (q (w 0x40c34e440d8afe 0x2f400145eb81f2 0x186e2ea837e8007 0x193e5b1800b002d) (w 0x19562258c2d002a 0x135421584db095e 0x1dc05146798baa 0x115c2ac856880ef))) (q (q (w 0x31c2f640a38926 0x256c43245598926 0x14bc1df8b6c8bdb 0xa1c0ba8376877f) (w 0x11242278b068d73 0xf340dc89c88d9b 0x166c50b46cf817a 0x248a36ac06700be)) (q (w 0x7444f5407580ea 0x1d9615089e88e8b 0x25da149c29314e9 0xebc52b4771861a) (w 0xd823bec59f03a2 0x162c4f847858512 0x268c37282bb0f2b 0x15144c486a90d4a)))))) (q (q (q (q (q (w 0x1ea613a838a8f47 0x143e2878435090d 0x4b23d9c06f16a9 0x27da405c05f0082) (w 0x2992427c06f13aa 0x13744af48898792 0x235620e8934913f 0x122a44fc1b9113d)) (q (w 0x1e5416048fb895a 0x1aa435289a30dca 0x28fa160c5451312 0x27c442b857f0b8e) (w 0x245e28d84dd0a8a 0x225e19282e3112d 0x12d42ea86a10719 0x26aa350c5d50b46))) (q (q (w 0x3ec2464923892a 0x2d141de800a9253 0xffc21683be925b 0x11ea1dfcb230a2e) (w 0x39443f8c8314ee 0x250e193854288f7 0x25ce1198acb07e1 0xc6c2d9889d042d)) (q (w 0x9d41c583890606 0x22762d2854512e6 0x1b124b9c89b042d 0x112466d4895912a) (w 0x100c04f4977889e 0x554013813a813f 0xc0c41280cd0326 0x1f6405387688807)))) (q (q (q (w 0x1b7408380ff1136 0x100c29c85b30f9e 0x16942a280970512 0x26ae55587488807) (w 0x149c3b487d7030e 0x27263ef8029014e 0xdcc0b789490e91 0x41c3b487cf064a)) (q (w 0x27264e487d9177e 0x1c14019819d0275 0x21413a828d0442 0x196444d89c893a3) (w 0x15142d986e90dba 0x25224e4c9d10b4a 0x1ed44e488250326 0x100e54f87d10806))) (q (q (w 0x100c4e4c8b50fc9 0xa3457444038fc6 0x1c143b488250fb2 0x6740c381930916) (w 0x168c361816f099e 0x1f8c2018a9f0fa2 0xbc05644039392 0x64c3a4402f8276)) (q (w 0x15f24d5c9ab015b 0xa2c21f8303019e 0x1fc013870502aa 0x4ec2d280cd0a8a) (w 0x26ac3eb84030a32 0x1faa067c0cd0326 0xdfc26a842b013e 0x33406787e50baa))))) (q (q (q (q (w 0x33e3a480070326 0x17540148bb50fb1 0x100c28c80050fbe 0x293c10b437f9356) (w 0x1f3c1938bf70fd7 0x1fdc1d487d9186e 0x2ffc3e8823709e6 0x15144d587d70a32)) (q (w 0x1f9420185310fba 0x272606787b506fe 0x9d4382819d005d 0x23a45138439087e) (w 0x1f942d289c9093e 0x14c404287dd06fe 0x14642a280cf0f6a 0x1f8c4d587d70806))) (q (q (w 0x33e248879a805f 0x19e43eb899300da 0x1f943ec87e3015a 0x6744bb84da86ff) (w 0x1e6e3ef80288807 0x167c0788bcd0cc5 0x1b424887cf07d6 0x14dc4c98439154e)) (q (w 0x243433c84db0fae 0x14643cd87b50fa2 0x1e6c3da837f0baa 0x22d428c84030e0a) (w 0xdfe3ec87e50baa 0x1da21f5ca5b0b99 0x12f425784b506fe 0x1b121bfc49f0fca)))) (q (q (q (w 0x22543da44038922 0x1fa438287d71326 0x1b4c0398b1700f2 0x64c6a681390196) (w 0x1ce01787cf11e6 0x1e6e2a285378e92 0x169461888251755 0xc1c18788ec912b)) (q (w 0xa241b185390aaa 0x24362948599064e 0xc6c13a8ac30b75 0x2dd22ddc3870716) (w 0x6d444d85a90c5a 0xc0c4f8893d0dba 0x136c3eb84390b76 0x1f4454f85db0a5e))) (q (q (w 0x28a40fa87dd121a 0x15142d280970a52 0x1e6c3a481930b32 0x1f4c3ef849f06fe) (w 0x176c44e8d5483eb 0x302c30345a9953e 0xa3421c843b0e0a 0x15542bb857504ea)) (q (w 0x260417c830711da 0x1bcc44589ad13e2 0x1da466d886b0dde 0x1f6425984b7095a) (w 0x127c3ef87d30052 0xbe60c985450b4a 0x1f74048856b0385 0xbe4293851b0fae)))))))) (q (q (q (q (q (q (q (w 0x7d43da85a90fa2 0xdfc3cd87490326 0x7d614384068387 0x13520e1c1c30fc5) (w 0x1b4a056c1c3015a 0xbe62458c0901f6 0x27921bfc23709e5 0x64c3b48705104a)) (q (w 0x4e4452816f033a 0x8cc03988248b53 0x2443da8afd086e 0x22a440d8545011a) (w 0x8dc28d8597103e 0x1f4417c87d90fba 0x1f8c2ea87e50bb6 0x10de01781c3015a))) (q (q (w 0x1ed413a8535043d 0x1f3c19381d107e2 0x71c21b85a911e6 0x8dc4548adb1036) (w 0x165c3ee881f0a36 0x176c3e882f90fb2 0x1f9401781c30fc6 0x24c221bc0ad0baa)) (q (w 0x14bc222851708ae 0x1f5a2d4c7e50b2e 0x64c26985a91796 0x129437888950d6e) (w 0x2a1c3e787691532 0xbe43ec80d311e6 0x17543f285db0fa2 0xbc0e180ad0fc6)))) (q (q (q (w 0x2b1c03945a9886e 0x1bbc44589f1104a 0x16942a2832d03fa 0x176c3e882f90fb2) (w 0x2b43f185d50fca 0x14da039c02f0386 0xa43da840f072e 0x61c09a80bb1176)) (q (w 0x1f4c29380730ed2 0xbe43ec85450fbe 0x16a401781c30fc6 0x70e0658d4c80e7) (w 0xefc1e386d30e92 0x16a403987d70a5e 0x10dc01780ad0baa 0x4440858c0e805f))) (q (q (w 0x1abc2ef40738916 0x31459f40ad9336 0x12b44bb40c58376 0x65c088c4d509b6) (w 0x2504382874905f3 0x180c24b812c872f 0x21ac0b880dd0dee 0x12d425b87e50ed2)) (q (w 0xbe45e38705093e 0xbc393806f0e92 0x10de2ed8a3285f3 0x21ca29bc1a117f9) (w 0x68429b84af12ee 0x10fc0b881688a6f 0x16a429b87048b53 0x149c45e876901be))))) (q (q (q (q (w 0x25c1ce84970fc6 0x14de017872700de 0x1c143a4819709b5 0x15e466245df9282) (w 0x1f442ef84390d66 0x149c1e985450a6e 0x1c9c24b85d50fc6 0x1f4229bc1f3005e)) (q (w 0x1a841cb87cf05f2 0x1f8c04b85370fb2 0xbe62ea802f0e4e 0x175417c83690f69) (w 0xef41e182fe85f3 0xef62ea84b5090e 0x14de1e1852f077d 0x5cc4aa45798fae))) (q (q (w 0x1c140d081108bbf 0xf4c4c984970d8a 0x15141b487b50e4e 0x176c01785b50af2) (w 0x121c6048b8e8223 0x10dc25a87d705f2 0x1f74586814c8343 0x22f424e831b0ed2)) (q (w 0xbc39385db0b9e 0x153435087cf096a 0x68424487b5086e 0x1f8c53e889c829b) (w 0x1f5a0d0c5db0fba 0x1f7c24480290a3a 0x46608c874885f3 0x22a221bc489081d)))) (q (q (q (w 0x1b8c48c864907aa 0x1f621eac4dd0dba 0xda43ee814d05f2 0x6843f242f98bb6) (w 0x103c2ed836905f2 0x146c59742f98fb6 0xe12350c5450c0f 0x1f3a1c2c5cd0b92)) (q (w 0x1f6a2e4c0e511a2 0x99c1c486b38332 0x99e2eb834f0b9a 0x292c3b487170e09) (w 0x8040cc8be50f6a 0x319434a86030fb6 0x99c53a85d705f2 0x1c9c2e48a2b0f12))) (q (q (w 0xe1a3cdc3650fb2 0x167c3e7834b0d66 0x1e241338a750bae 0xff445f835e8d67) (w 0x2cac0628883039e 0x1c5c03485290bf2 0x9d438287e302e2 0x28414b84a30f6a)) (q (w 0xc6c1a287690402 0x173c5f687db0f9e 0x1acc3cd849f1972 0x1f4c3938a2b0b92) (w 0x175c17c83650fbe 0x1e243ec826714ea 0x99e01787da818b 0x285409f40c5818a)))))) (q (q (q (q (q (w 0x5343ed413f8322 0x149c3f140c5818a 0x1d220a6c7df0052 0x2b437840c5818a) (w 0x2b62cc85b90dee 0x249a14bc22b1a61 0x1b721a2caa30526 0x27c416e826509fa)) (q (w 0x1694181837914ea 0x99454e85ba84cb 0x1ed43f185290a8a 0x16943c486131546) (w 0xbc39384930b2e 0x1f940d087490332 0x9963ed85db018a 0xe1c18189f10fc5))) (q (q (w 0x237c346831b1116 0x9943e780e510da 0x165c2ed85a505f2 0x1c9c24980c50fca) (w 0x1f6c3a48199005e 0x68408887e284cb 0x44606287e50fb6 0x1e241ce86c50231)) (q (w 0x28ac13284a50ed2 0x151408887d9005e 0x1f6c2ed80c50fca 0x46401487b48233) (w 0x1f7c5ee87d70a4e 0x1f943ed81a10bb6 0x1f8c08887d9018a 0x4461d88d20818b)))) (q (q (q (w 0x178208ccbe9170d 0x21f20d0c06700be 0xc9c5ab42658852 0xde60ce8bf885f3) (w 0x13fa27ecb2716fd 0x16ee2c684870752 0xb7a2e4c45115b9 0x2fcc35f46b3821a)) (q (w 0x147437f85450f37 0x21ce47585749037 0x165411b851b1151 0x12b42598cda912b) (w 0x22ee0d08672914b 0x234643a888b1351 0x151429385750d7e 0x9c6138850891bf))) (q (q (w 0x153c28d879b0aed 0x1c066809e8f37 0x15145ef409f8326 0x31da475c8751196) (w 0x232c1ce85450bce 0x196c33e45e790ea 0x105c14684410772 0x22544748a27008a)) (q (w 0x153c28d82370a02 0x15142d284dd0b2a 0x12843258a688773 0x18cc44d8b750b72) (w 0xa20bc5a50b2e 0x23741b840038186 0x225608088a68cb7 0x10bc24683ef1771))))) (q (q (q (q (w 0x1de226807687df 0x35606a80db0bc1 0x164406dc58d12bd 0xf1c0f5444d88d2) (w 0x229e138851083d7 0x1eba34dc0170d35 0x5cc4f740098012 0x2b9c58145df8bbe)) (q (w 0x1c4c0ba87768f5f 0xdbc6918c0282eb 0x1a542f486590dea 0x15c401448e98b4a) (w 0x266c44d814105f2 0x14e44f886e90dba 0x346416845718b4a 0x178c23448f3859e))) (q (q (w 0x124c50f82ca8bc7 0x251a486c45701ca 0x17aa4aac2a10672 0x130444c45eb820e) (w 0xd1e1a389049133 0x1a02189c2e50625 0x1664031468185da 0xc6172803080c7)) (q (w 0x2dca054c59f0151 0xbb428349058b36 0x26ae17a8a1c8a0f 0x143a10cc2f30431) (w 0x1494491450f8792 0x7a624b81e89247 0x318a0f6c52103d9 0xbd400949c98206)))) (q (q (q (w 0x91615082448027 0x32124aec2ed12b9 0x14943d949d185ca 0x227e28f889e8f67) (w 0x18c220fc521083d 0x167433046318b3a 0x2ae14380aa8cc3 0x1df2208c2ef0821)) (q (w 0x14741ea477d8a4a 0x13f62ce84fc87ab 0x279a2ddc5830b75 0x166c52b49d58b36) (w 0x16a603585a893bf 0x59236ac06f0da9 0x167c2fa416588ea 0x14fc2f787f488eb))) (q (q (w 0x60c67645ef8a82 0x14ec5d445f599fe 0x2796598804293c3 0xa0a27cc4f916e9) (w 0xe643914283861e 0x1c8e3d8884a8733 0x1ec605388dd02bd 0x4bc09680e11a41)) (q (w 0xd7c69080d693cf 0x35e4f3806700be 0x279e15082e70579 0x32fa4f4cb250409) (w 0x1b424f5c11f1562 0x1da4f7c0fb020a 0x6c4af40778136 0x25841048415003e))))))) (q (q (q (q (q (q (w 0x137415081d1124a 0x97c666401b8372 0x31bc168847d083a 0xa84441887f0e86) (w 0x235200fc0e50b3e 0xb443a1847d03a2 0x17e4441887f0152 0x3942cf849308ae)) (q (w 0x197433942098542 0x74420e83ba8cbb 0x21fc168874308fa 0x167c22b88111106) (w 0x20dc1048c550542 0xeee24980c701ca 0x31c1dd8633130d 0x235423e43bb8542))) (q (q (w 0x2356072859f0e86 0x94a50ac3bb0fad 0x320441e42538f32 0xc6c1628327104e) (w 0xe241488ab2904f 0x2043b982c9031a 0x20042ed8253107a 0x28543df8833104e)) (q (w 0x167c3cc82cf0636 0x1f5a0c6c0e50926 0x28520c6c18d0542 0x12dc26a425385da) (w 0x1f2c31888588f33 0x2b2c15e48278ff2 0x25e250ac2a1059e 0x27140954a1785c6)))) (q (q (q (w 0x1a624e2c06b17de 0x121a455c4571156 0x17544534a1d97d2 0x229e46181e51896) (w 0x287e22b849118ed 0x31da519ca59040d 0x6746814a47818e 0x285e1508a16949f)) (q (w 0x2a5a52bc52b18f5 0x12416f4a5b81fe 0x30c12240498272 0x274c32088f7130e) (w 0x299616886450d62 0x7a23b2c4950ec9 0x224e22b86991126 0x248e22b89631245))) (q (q (w 0x2e9c344858f13b9 0x125c06381b90432 0xb6052802c8433 0x240a052c4930499) (w 0x1722126c8fd0b1e 0x52c49645c98baa 0x4ac0fc89a0925b 0xc8c34a86031346)) (q (w 0x115c07280c710da 0x10520fcc2a10b3e 0xd2c1f543238746 0x31c06f87e092c7) (w 0x27764658a1e8fc3 0xfe24c1c1051305 0x199456043c18782 0x7cc1e6821894cf))))) (q (q (q (q (w 0x4ba53ec7d914ef 0x2dd217bc12905ee 0x222c44d8c8911ca 0x1afc35e832b0642) (w 0x16942948baf06c6 0x2c2464d432b8b2e 0x812190c3070642 0x14440e387db012e)) (q (w 0x103c3ed42058a5e 0x1f5c1ef827f06c7 0x2ebc2be854d040a 0x19244d687dd0a26) (w 0x1b8c37282330c42 0x26040da830f0dd2 0x16942a2852903e6 0x9fe0f98362840b))) (q (q (w 0x2d9a0cdc19b126d 0xbc3934363878e 0x1b044ab87db0f0e 0x1b062a285290afa) (w 0x26412b81470da5 0x5542128039012a 0xc1c18785e102a2 0x2fc33983fd0606)) (q (w 0x179c4d480bb0c5e 0x1f7c3c488751116 0x125c2a285290fa6 0x262c3348bae8073) (w 0x186433286bf0426 0x26624b82890a52 0x179c4e381970071 0xbc39384970132)))) (q (q (q (w 0x10ec21f87db0e0a 0x14a43eb89930d82 0x18b419540398512 0x15e424f87d91452) (w 0x1f7c33c84d30fca 0xa242a285290fa6 0x2d7204cc03907a6 0x23b469080d50396)) (q (w 0x10f403483fd0ce6 0x5bc0cb85f50e0a 0x6ec3ed84690132 0x161c2c68307061e) (w 0x13b44d485130b02 0xa2413f87d30fbe 0x151446587270872 0x51e29488751116))) (q (q (w 0x2d744d68561175d 0x2b3406a85ff0bbe 0x60c220876900d2 0xa2413f85290fa6) (w 0x5bc3ee803907a6 0x5462978bea81ab 0x120405585d50995 0x1c140fd80df0fca)) (q (w 0x5bc0c181970ed2 0x15c1d487d90e4e 0x2662cb80988157 0x1f942d282050642) (w 0xfcc1fd80ab0cf2 0xe6c0a887d90fb6 0x14bc144827f028e 0x2ae2a284390072)))))) (q (q (q (q (q (w 0x28ac3ed83bd0af1 0x29143f2414787a6 0x110433c81770506 0x188c35d867d01aa) (w 0x1f7c33987db0c96 0x2cec32983d30fa6 0x2ebc20d85290c32 0x1c9c3a480ab0d7e)) (q (w 0x1f7401c814704fe 0xc7a055c2670512 0x165c64340d5959a 0x1f64476845702a3) (w 0x186c3f2857916a2 0xc1c18780d50ed2 0x1f4c3ef837506ee 0x2643ec40d58512))) (q (q (w 0x11442d282050642 0x19e438287e50af2 0x1f6c06a816f02ee 0x99c39381470e92) (w 0x1964301887f1136 0x2ac2be86c90d7a 0x14a4144803907a6 0xe63ee854504fe)) (q (w 0xe601c80c50fa1 0x2aac63f80530d35 0x12f43b440998272 0x2ae0b7817309aa) (w 0xddc06ac30711d9 0x55665188ec828f 0x51e0a386531116 0x6ee2a981cd0a01)))) (q (q (q (w 0x9fc3e987df028d 0x6ec48282890a8a 0xe426e87d90b36 0x107432541478a52) (w 0xfc42ca8a8b14d2 0x1f4c3ef820509e6 0x5520ddc2890072 0x2ebc0da85510aa6)) (q (w 0x21d444586bd1312 0xa242a286ad1232 0xe411b81ba82ab 0x115c06f8bd08377) (w 0x28ac3b486510b36 0x12d425e83750fb2 0x17342e5831b093e 0xa242a685d50156))) (q (q (w 0x9fc01c82670e4e 0x3143e881bb0fca 0xe34055814683f7 0x6ec3f284f70baa) (w 0x1e9c3e7870b036a 0x1f7c3e9854502aa 0x99c39381fb0072 0x1f6c06287d10512)) (q (w 0x309a055c7e30073 0x24320a3c307054e 0x394096803d007e 0x1144f6403f8b3e) (w 0x220c43f82cb059e 0x3942cf803f0bf2 0x76c27d8028807f 0x9ec23f86270c22))))) (q (q (q (q (w 0xb3c43183750b22 0x220c43f86570596 0x1ed43ef85f90c02 0x3143e8859f028e) (w 0x1c41d781da82ab 0x9ec31385f30c22 0x107462141b5851a 0x19444418c33117e)) (q (w 0x51c3e981b506ea 0x554600812d0b3e 0x39405587df007e 0x1f4418789bd0f9e) (w 0x27b416741b5818a 0x6ee2cf888310fe 0x76c40b8693117d 0x17cc30885e100e2))) (q (q (w 0xdd4146827b0c4e 0x1f4c0da81bb0ca2 0x3004096859f028e 0x2ac3ef803f02aa) (w 0xc3c4de87cf01ca 0x18aa038c0c50fa2 0x1c4517827b056e 0x167c0a387d3061e)) (q (w 0x1f7c01f81550252 0x26f43e780e50156 0xff2038c0c50fa2 0x17f461981bb083a) (w 0xfc03883710ca2 0x1f444de87d30fbe 0x1f3c2cf80e5018a 0x348c10b89b6807f)))) (q (q (q (w 0x1694441889b0596 0x11ac515803e80e3 0x23a423f403f823e 0x39422b8493056a) (w 0xfe41d481478b3e 0x1f7c29a808f08a2 0x1ed44de87cf0fa6 0x5dc38287db0156)) (q (w 0x55606287d1007e 0xf741fe81110255 0xad42508029028e 0x1f7c0aa87d7092a) (w 0x1f3c07289bd0fa6 0x1f441b680ab0f6a 0x4462fc803f018a 0x51e2e4814d0fad))) (q (q (w 0x1c4515845711dd 0x55408887d710fe 0xc3c1b681470fca 0x47c23587df060e) (w 0x1f3c2cf80e5137a 0x1c143ed80ab0f6a 0xfc0b9876902ee 0x26f42b880c50fa2)) (q (w 0x2ac3da87df01ca 0x1c63e780c50fa2 0x1ed403881470fc9 0x5dc38287db0156) (w 0x1f4401f81730ed2 0x10c4453403f818a 0x149c3eb88cd0a22 0x1f72038c51903ca))))))))) (q (q (q (q (q (q (q (q (w 0x1ed401480710a36 0x1c9c3ef803f0072 0x146c014403f805e 0x1f3a055c7df0fba) (w 0x1f7c014807103fe 0xfc18d80c50fa2 0xe43da403f8156 0xfe3f1803f00e3)) (q (w 0x1c9c06283970fa1 0x1f8c01f87d9005e 0x2ac46187d68157 0x23aa038c7e300e2) (w 0x26c40a786650176 0x51403983a9012a 0x134c21c897714d6 0x149c3c484b70316))) (q (q (w 0x129c47640958fae 0x26046518d2310d2 0x198c2c0888b1136 0xea44d8824b0cca) (w 0x1f7c21c897714d6 0x15144c985a50fa6 0x2543b4832d0a4e 0x125c4a087050e92)) (q (w 0x1f8c01787270fae 0x3143e8803f0fb2 0x2ae03885d50fca 0x23ac4f880bb0561) (w 0x4463eb85271116 0x153440f85311255 0x1bbc43585bd0f9e 0x127c452809b0222)))) (q (q (q (w 0x1da419680ab09a6 0x1c143a48095032e 0x125c01c89410f6a 0x1c9c06287d10fae) (w 0x1f942d287e3005e 0xfc3ec80710baa 0x121c24f83b8805f 0x3143e8837f0752)) (q (w 0xf4c2bc87dd0fca 0x175401f87d90fc6 0xbe3ed802f00e2 0xe61e484b3186d) (w 0x1764100834512c5 0x1c620482fe807f 0x27a2027c433009d 0x2560e4899b0c42))) (q (q (w 0x26e000893508b5 0x2e72055c34d14e9 0xc62062c34b0bae 0xfac1c283d10322) (w 0x25bc2e7819b086a 0x209c168831b01a6 0x2c142ce81d109e2 0xbc42c87f90542)) (q (w 0x146429787cb018a 0x20ec2eb85a31186 0x5160c8875e8223 0x236c18182750716) (w 0x1f2c58288590036 0x168c46185190a5e 0x51c2ed8850828f 0x20ec3fc811110ca))))) (q (q (q (q (w 0x51e03d8bb08223 0x5360a380f70d35 0x1d7a088c111005d 0x4d4361869b0196) (w 0x44441d8145162e 0x1a6c555875e829f 0x51458b814f01f2 0x1dfa088c1111076)) (q (w 0x51606980df152e 0x6e406384930841 0x146413a814500d2 0xd142d18aa30e32) (w 0x44439e8009005e 0x12243e585db086e 0x28040fc41459076 0x1d7c0a287f90926))) (q (q (w 0x10dc088873d005e 0x20ec24487cb0bb6 0x53e2ed8bdc828b 0x135426d84ad1941) (w 0x176c0a28847173e 0xc8c44f41459076 0x21420aac2a1130e 0x16943754145828a)) (q (w 0x6d60e88a648337 0x19c20ddc0c702a9 0xd9c11485ad012a 0x324168841501e2) (w 0x55427886310a96 0x74426e851f0626 0x167c15084570372 0x1e0c65482088393)))) (q (q (q (w 0x17e42cf82a108ae 0x2c140e441db8f06 0x21440cc875e8393 0x16740da4145828a) (w 0x26ca0dac2a105ce 0x116433741fb8962 0x12fc24541ff9626 0x1b0c127869a840b)) (q (w 0x84e08389831042 0xb0a114c0c7005d 0x149c1c042498492 0x1f0c50f8545073a) (w 0x1422127c833107e 0x22b45c642678bae 0x14c0b6427f86c2 0xa9e18288788507))) (q (q (w 0x173a15ac58b1719 0x22dc5c642b7895e 0x9c42e285a28597 0xb6c46685110862) (w 0x200a0f2c1e50a62 0x20244068801134a 0xc660f287f084e3 0x7941b485db0fe1)) (q (w 0x265424b8468863f 0x13a2190c7ed19d6 0x1ba437189a30d06 0x2e34249801d08ae) (w 0xf0c2d2830d0fde 0x1fec01789bd19d6 0x14c408f8ae5077e 0x1fe418c85450fea)))))) (q (q (q (q (q (w 0xc8e0f2831f0fce 0x1dac0c380990e95 0x2c7c36e889b014e 0x1fec1e1830d0fde) (w 0x24457283bf005e 0x1fe429883230e52 0xc640f2831f0fce 0x5c4a4874a8647)) (q (w 0x67410e8c7f03ce 0xc8439441e78116 0x1bfc2c6870703ce 0x1a0c32489ad09da) (w 0x2c7c0d886e30dca 0x1fec186893d132a 0x168c2ea802f0a8a 0x79e3f685270a62))) (q (q (w 0x79a190c889199d 0xc7c3f383190646 0x136a0f2c1e50ff2 0x256c01741e7889e) (w 0xc7e3db87e70633 0xba191c66517dd 0x1fc2195c7b714ee 0xc7c19587ed029e)) (q (w 0x5aa18fc7f903ca 0x1c343538bf50cd6 0x15c3f689950922 0x1f9c09d85db029e) (w 0xbc3a5895b1222 0x2ec3f885450a52 0x1ca43fc81e50f6e 0x53c3f6416b863e)))) (q (q (q (w 0x256c21387e7143e 0x1fc4207816b005e 0x7943db85290a8a 0x25645fa416b8ff2) (w 0x1d2c181838b04ea 0x67c2ed89a30586 0x1c343f386bf0d52 0x14a40dc895b1542)) (q (w 0x103c3db802f0a8a 0x29e404f83208657 0x2f0407d85db0732 0x256c4888d4d0fce) (w 0xcac05d802f0e96 0x1edc3fc8009177e 0x12744ca831f0e52 0x1fc40f2816b0fde))) (q (q (w 0x1a9437389a882d7 0x1d1a18fc6851216 0xf2c36183990386 0x79400481071552) (w 0x3fc668432182d6 0x29c50f87670f7e 0x1b74371889b0d06 0xc7c50f432b963e)) (q (w 0x168c3df8519073a 0x1f342ea834d97ba 0x67419087c10656 0xcae0b5854503ca) (w 0x101c13f8c570ecd 0xd342ea87cd0b4a 0x256c1868545081e 0xc8426785a2869b))))) (q (q (q (q (w 0xd343e08aa91446 0x794195870315fa 0xc860b5830d12b6 0x1efc381839d019d) (w 0x15c3e08aab00fe 0x353409d810710e2 0xc8405d87470326 0x5ac0f2895b0e4a)) (q (w 0x109c50f40cf805e 0xc863dc88010a52 0x1d9c1818ac903f9 0x1bbc213831f0f9a) (w 0xe7424884f5143e 0x2b245ea41fd88ae 0x2a8425283030dde 0x1efc3b9883d0f22))) (q (q (w 0x176c28c8a5b03fa 0xc840628a9f033e 0xa720fec545081e 0xa760048aa304a2) (w 0x1d1c37d839d0805 0xd0454643218ea6 0x242ed8251053a 0x25c4201870884a3)) (q (w 0xc8412887b91002 0x4d407c801700fe 0x2ec36f813b1782 0x7942a2802f03fa) (w 0x70a0fec16b019e 0xa76555867b0e02 0x53c0f586df0e9a 0x33c0b581fd0a5e)))) (q (q (q (w 0xd1436286f883fb 0x6e41268cff0332 0x1cc4017839d0922 0x1cac29485db029e) (w 0x103c00481fd0e4a 0x115c067854503ca 0x1fa41cc41fd82d6 0x1d3436181390386)) (q (w 0x1cac40181070dbe 0x5ac06781fd0012 0x9d40368a56819f 0x249c1c586210e22) (w 0xe7428983030d52 0x21244188a25127a 0x103c0cf8aa90f82 0x2bd410643218a32))) (q (q (w 0x18840cc83451026 0xe7428986a90e3a 0xc8439287310372 0x168c0178519154e) (w 0x7f406785db029e 0x794207816b0012 0x162416582bc819f 0x31da0fec30d0b22)) (q (w 0x149c1ce8497063e 0xad415e431f8a8a 0x1f0430080a4856b 0x30541de863b0ece) (w 0x2c7c2c587cd057a 0x7f418f87bf171a 0xc34063840f0a8a 0x321c4f2432192b6))))))) (q (q (q (q (q (q (w 0x134c3e6832b893e 0x124c05287670c36 0xefa1a6c0c7081e 0x1f041b6c3c3077a) (w 0x16140cb8451069a 0x226c00782bd0e06 0x196430189a310fe 0x14bc19086e90dba)) (q (w 0x31c0fe831f0f7e 0x1514186840f09ee 0x29b400b432192b6 0x11441e1836316d6) (w 0x6641a2434d8a5e 0xd8e400870f0bb6 0xfec02b8c5503b9 0x14a4063844d0736))) (q (q (w 0xd3440184930372 0x53c404870908a2 0x18645ca83630a5e 0x29dc2138aa10bf6) (w 0x2427b85290372 0x31c0f2840f02d6 0x10fc2f3893883bb 0x1efc62c87030a4e)) (q (w 0x2a8c0a7892704ea 0x7743dc85db0332 0xc8400483030612 0x31c0f2816b0a8a) (w 0x272c53341dd819e 0x146438187c9073a 0x168c1a287bf18b2 0x1ee42ed8199029e)))) (q (q (q (w 0x103c00481dd0f22 0x33c0f2816b0642 0xfe0cc803e83bb 0x1d320eec1dd005d) (w 0x53c3a9432192b6 0xbc3a3832114ee 0x33e0f280cf03ba 0x20020eec44f19c5)) (q (w 0x70c0d3434d94ee 0x34543af8bd30272 0x194c1b786b915ce 0x24186832d0e5e) (w 0x22d44068865020e 0x23ec5b18aa9153e 0xe45df81070efe 0x295a01cc7cb081e))) (q (q (w 0x2034580830d14c6 0x1a6c03f82510e32 0x2f0409d80f900ae 0x1d7c05d81931a9a) (w 0x211c22b8491049a 0x29dc1ce873d0072 0x6e4207883b15ee 0x26201cc7cb005e)) (q (w 0x1d7c38c8d15011a 0x2b9c44041a783ea 0x18fc04680bb0636 0x69c3bf8a071a6e) (w 0x2f742ea83bf10ca 0x2034186852f0372 0x11e20d3c02f029e 0x219424f83a90b2e))))) (q (q (q (q (w 0x11442e484d307e6 0x1d7c38c877f032e 0x21fc3008013014a 0x178c319863b0736) (w 0x1cf467e84930586 0x14bc0dc8457034e 0xbc0a7880d061a 0x4c1b688468027)) (q (w 0x1f2c20780390a5e 0x4e0b581e5019e 0xe64068a770289 0x1d4a052c01310a1) (w 0x29dc3b940cf94ee 0x7d64ad8802834f 0x2f0407c807f002d 0x932128c1350276))) (q (q (w 0xefa1b1cba70b1a 0x30a21bac52f0ace 0x1d5c08389c91a0a 0x10ec62443819982) (w 0x124465d81a307fa 0x19ac1c0883f049e 0xf4c1ce85130d4e 0x6e4294884d1032)) (q (w 0x68e3e1895b100a 0x341400b80f91851 0x7ac3ab8cc11556 0x20140d188330a5e) (w 0x68e01787c312b6 0x321c339809b0bc1 0x160429b883f18aa 0x13bc23183a308be)))) (q (q (q (w 0x213440c84f70a26 0x1a342fd8a771066 0x6e44298aa10dde 0x18b204dc5450a52) (w 0xb6c18d85b91a46 0x270402e8585038e 0x169404d86a91346 0x1e4442b88530622)) (q (w 0x1d5c0ca83450bae 0x18643778b950e26 0x33cc1e68aa10c7a 0x151440281a30e6a) (w 0x213440c800912b6 0x1f0c01781b90a52 0x79400980a502d6 0x31c47089aa8027))) (q (q (w 0x1caa02ec1f316ca 0x29dc39f409b869a 0x1d9a052c7cd107a 0x5cc571416b834e) (w 0x69e186802e8347 0xe7429581b906c5 0x74293886483cb 0x4aa0f5c861107a)) (q (w 0x21fc30088d51296 0x15a4319863b1106 0xb8c22b80e5018e 0x2643d5424f861a) (w 0x64c048834d9432 0x13dc3b0824f0e7e 0x7ac1e9853110c2 0xd8e009820f101e)))))) (q (q (q (q (q (w 0x2441df86351469 0x14c41b184930e7e 0x124c12741eb83d6 0xbc0f5885286c7) (w 0x6cc00f41eb9092 0x2d40f487650bf2 0x3942498457058a 0x93c4074381818e)) (q (w 0x1c6c22884d90bb6 0x76c095816f00d2 0x127c1c0883d0412 0x39406381f910a6) (w 0x218427b873f0926 0x1f34556802f1092 0x76e00982c503d6 0x214c54f85ed101d))) (q (q (w 0x7ac3e6802f0a5e 0x20f424881e48413 0x1f3455688490412 0x4c01782c503d6) (w 0xa841b387cc8413 0x2aac4e7424f8026 0x225c3c081930172 0xc3412786331106)) (q (w 0x21242978a9f101e 0xb143e68aad005e 0x144c43240b98026 0x189c04a86a9049f) (w 0xa84430882f0eba 0x19ca1c2c1b90026 0x18e443f89c30b7e 0x12a429583850c66)))) (q (q (q (w 0x20f4248835311ce 0x2ec3b088530172 0x2ab415081db0412 0x115c0f587cd005e) (w 0xb1405a88490b3e 0x93a05cc8610026 0x76e1ce86390d4a 0x15c28989bb13ed)) (q (w 0x203c0c8813b10ca 0x304064830d1072 0xd9c417875d0176 0x2943b081db130e) (w 0x2d4295839d0372 0xa8441e8861058a 0x29600982e503e6 0xd842c38b610ca5))) (q (q (w 0x1514293832504fe 0x20f45df88e70f02 0x2e4107880f05c6 0x76e00980a50f9a) (w 0x151418681fd063d 0x82639f81eb818e 0x83c40782e303b6 0x2943e68013107a)) (q (w 0xcc0d741db90a6 0x293c03a822118fe 0x824298808b033a 0xb8c146871b10a6) (w 0x1f34009883d0172 0x1d60ed8275014a 0x1d4407820f10a5 0x1d643280a50f9a))))) (q (q (q (q (w 0xba052c0dd0b51 0x374093407580ea 0x9bc0bb86010f02 0x31c34b871b0c76) (w 0x15c03e808f0ad2 0xfe4171830d0e7e 0x334c4078abf16d6 0xbc42982fb041e)) (q (w 0x1d41e1852f0026 0x4c162849d0172 0x86a03ac0b900ea 0x144a03ec1e10522) (w 0x2e60dc8987182e 0x17920d7c49512b9 0xc2c0e280f30042 0xb4415482bb057a))) (q (q (w 0x2d44cd89a312ce 0x167c17182a1058a 0x3ce508885e8043 0x21420e2ca9f107d) (w 0x1c720edc531153e 0x2b1c38f82c90262 0x1cd424485db0e62 0x2692098c0130012)) (q (w 0x330404c4209909a 0x20cc04883bf0eae 0x4c454f81db0412 0x14c40e2853100ea) (w 0x76e01d87568263 0x175c0048a9f0e6a 0x2192098c5310262 0x4c2d185d515f2)))) (q (q (q (w 0x1e4c23a42098a62 0x114c33886530dde 0x167c15082c5016a 0x169418682e308ae) (w 0xb2c4b0421b864e 0x169410d84e109be 0x1cf210dc30d05c6 0x64c04c42098412)) (q (w 0x2a6c41d83bf0ebe 0x124439e85a30baa 0x82629888470412 0x214210dc21b0039) (w 0x5bc61342098412 0x1ddc50c80f1064a 0xc343ab8a1b1a0a 0xbc2b582a105c6))) (q (q (w 0x167c39a85271066 0x2014426801d0026 0x93e1048131107e 0x86a137c5311169) (w 0x9bc03a832714fe 0x7cc27b859f08ae 0x86e01780130542 0xa3405d8a4f0e21)) (q (w 0x1d41938539133e 0x14c439985a30baa 0x86c186801305c6 0x8260178209049e) (w 0xefa10dc327133d 0x9c429880910132 0x168c2ea874d0dbe 0x14c412782090e56)))))))) (q (q (q (q (q (w 0x190c0a041318262 0x123424f80d30b7a 0x2422104c327090e 0xcc09d816f061a) (w 0xac10e82750362 0x18d407d869b010a 0x2e2c2e184870916 0x4c17182a100ea)) (q (w 0xae2988c4d0b46 0x159c603850d052d 0x15bc211855e849f 0x2e341b7879305f2) (w 0x222c32886f7163a 0x251c32088831336 0x93c28881c712d2 0x13dc28b830d0b4a))) (q (q (w 0xb8c15082c5016a 0x16642da8531005e 0x14c42878013064e 0x135c38e426f8262) (w 0xe7446f84390dae 0xef42ea84b50e62 0xc345c5854d0e6a 0x9bc03a802b0e7a)) (q (w 0xae0988531005e 0xac395820f0e69 0x93e127851684df 0x15142f3846109e9) (w 0x264443542718a4e 0xce432086ef05aa 0x3ec24542978b32 0x251c4a4849f0cf6)))) (q (q (q (w 0x16cc15986df0e9a 0xa5c43a888b0a26 0x25c42888527038e 0xce42a285a51002) (w 0x203403a8537049e 0x20145df85d50eda 0x143c626802b0b46 0x4c298802f0542)) (q (w 0x4d2015c13104de 0x3304682894913de 0x3134015820f0eae 0xae298813104de) (w 0x15c18187a914ad 0x18844d1813b06ce 0x144c05c86a90176 0x32441c41318372))) (q (q (w 0x261c417875d01ce 0x266c4d18965059e 0x6e415082c5016a 0x1234082869a81cf) (w 0x19b41f283a91252 0x166419c806d01ce 0x10e422780750e32 0x27c5ff8c5f096a)) (q (w 0x1d7c3bf8a7916c6 0x176c1ce813110ba 0xbc150819f177e 0x3ca04fc8890026) (w 0x26b456285750aaa 0x1bbc37989551116 0x1f1c3e5886b0a8a 0x169416280b50ece))))) (q (q (q (w 0x269c44d886a81cf 0x4c04f81450ee6 0x2a7c28c802f177e 0x12d421c807501ce) (w 0x317c0178519093e 0x2a7c5df840f17fe 0x4c162849d0bb6 0x27bc03f8712813f)) (q (w 0x1194614813b0d8a 0xa8458280b90176 0x1f6c295839d0a8a 0x1f0c41988510eae) (w 0xb1424e8cc1013e 0x32c204fc02b0026 0x27dc4b680610952 0x268c417875d1072))) (q (w 0x30406486a90c42 0x2d42a280b917ce 0x6e41ce82a1058a 0x1cc439e80618a56) (w 0x1cd404b814f005e 0x4c04f87390e4a 0x9f8056 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14499438108649850052614),(4,163),(5,119860593524869),(6,10470203527),(7,96718234826097957221376017),(8,119860593524871),(9,1892406),(10,119860593524883),(11,80273342496881),(13,314468205850096096134746775593),(14,92915846938711),(15,562164084209401963250408004945467362607129),(16,1072088113765385341526052610086),(17,508963386433118249),(18,1013428126947205273),(20,761166618121920564),(21,15503532056),(22,62871780459304331032797317),(23,52),(24,93696437024583479422476329),(28,504438346194690073),(29,77380661164101506740494489),(31,9408852893623184015517),(33,56826890406612503869032819384069505096),(36,824246703007907975),(38,1035923583082487951),(39,126457260597391),(40,91819959591047),(45,10939588632),(46,19647258416739891890298897),(48,34156065442650463425437737),(49,1720444884026351671),(56,1153061707776245979),(57,999917325649174660),(58,17047543934),(59,61964864567030738534408327),(62,8560329687829772050596),(64,38386641791565406776213535),(74,8782575543664582236356120462827556),(75,15099961385),(76,7416487421928554045576),(77,7379562404179454894121),(78,314472436537184036610168594463),(79,127008022994968),(80,77379554359460933263442077),(81,3210048753788418170905),(82,18777455028960228797934686447559974929),(83,1720444882482896927),(84,93694961005834405560000519),(85,7121303503895436451997),(86,2576168110282645202702860428959782),(88,130869245464505973024653331),(89,38387564200847579227545673),(90,1491011),(92,279805883458815347229790117908),(98,1148524020133855385),(103,900805690938171417),(104,11437445230550093045801),(106,32039412209136485448138796),(107,8296198800914594569773338146897945),(109,257516615891125525478438633492),(117,14647106643980540108804),(121,7707617740913359772144672207970350),(122,1992487067235100303366),(132,255042247670922653255986462727),(135,3911173662221564788740),(136,106113140654152),(138,7181353014),(140,77077507502626044510847176),(141,8560081978304991903909),(152,2854758109986846130783925471083765544761311273),(153,103366958029716727928602697),(158,1720444884228038750),(159,77380661164105355031191705),(160,11437553318590417379350),(161,9445602253386978418845),(162,12952928328),(163,905311496703254663),(164,11363487116369903132692),(165,1013431975708008608),(166,7416311780993062330500),(167,127008694149313),(168,115465033918149040544563279),(169,1153061707440193695),(170,3800281511003427250196),(174,140752522125384),(175,96718751334932021088870425),(176,11806208974138932191257),(177,215423632314701069900019286047),(178,6288121451129217603842244748959794),(179,217902232587023909809581105172),(180,17281748995341499385625023305551626248),(181,7379454321086194499609),(186,1008893187613794337),(196,9445602263832338882705),(198,93699130109615998618755097),(205,4686004478858192470076),(208,14647043593583743614985),(209,2576098772038406225590269455310868),(210,1040449724912705683),(211,532541),(212,13245334269153927553118),(213,548888),(214,68625107374388230801298229227124613190),(215,84628017435285879810891796),(218,3800277006303482814486),(221,3800281511003427250201),(225,1013396238090027155),(226,127557711700054),(228,3407756806343715187967625737445417),(233,3991994022093203360272889059534160422334963716),(235,93696104730988573517619222),(236,10846928735012546469894),(237,77380661303726289798316185),(238,68010121075104611535298600),(242,3246955750535561814036),(243,1153045213423599761),(244,10330505473189956755478),(245,4169292959169043144729),(246,108203546837467422681391177),(247,1035923583082487942),(248,1035927981732978822),(250,7896071216804321992745),(251,3911137632875260166174),(252,232759326963668714167600488473),(253,123709756268701),(254,3984870554428221333524),(255,20942311775022658761233101299507347279308310180313792891789316),(256,9408852893622244491421),(257,11437274089914821238809),(258,140202431144086),(259,1035945575865442438),(260,64987068286957137301004341),(263,127008694083753),(264,9445881510101060608169),(265,968384433085481113),(267,1720444884228038718),(268,328793562680729625),(269,314470924531237679448463941652),(276,204821),(278,59489565169092874325779411905010057288),(279,11274756136),(280,4169455095903125192750),(281,572019281995726896),(282,8301958157414907936913),(283,1616862092798517313),(284,59489605733910268203474826212166672452),(285,126033210225740365873717273),(286,9408875411620918272162),(287,108504339189589114307657748),(288,111225344864161882049978405),(290,108209781791901948936790020),(291,1603338648525709357),(292,93091309770781282659573780),(293,267426484172910318936398544964),(294,257518127564962922673771675668),(296,6752228991040647995505),(297,7379089482237511802905),(298,122060220391571),(301,11363446580124630286341),(305,108203214755541699262930991),(306,140202162659535),(307,1157556509699743918),(309,631418941572030865646854316182),(312,1878063172926644277),(313,16040902799),(319,36876222287734175489761328),(321,67102725648525156399825031),(327,18610368442077862137924355328336510980),(329,7121294490099111927953),(333,279806488290705078612448911406),(334,4564039870752610138754081379893312),(335,32040039420953539264233516),(339,11363487115820214427673),(344,720662261975318589),(346,940927521129788822255936380948),(347,1153061707440677054),(351,123709756727431),(352,4169428064408883724308),(355,7084265880767993774144),(356,77379554359467529997664415),(358,93695551342177711003418671),(361,819741999438700567),(368,2576168111189302633407583976308806),(379,67962460577096589955951829604918042644),(380,14093884496544365289527),(381,1040455223679312073),(382,34156213174255431224787012),(383,1153061707776245966),(384,77378373745318368619258013),(393,486445388296265769),(394,4685936895723972141076),(395,1157565306396663958),(396,7583834153),(400,864776897945837609),(401,1030000268677159626225790165009),(405,520008286304297976298397268974193741545544),(415,14093884496544902029359),(416,869299743725289634),(417,869299742987010207),(418,77378373722796522057474193),(419,869295345141883030),(422,70125113889962431865888904),(426,39549238965584192134406619435800870934),(427,99136086568917154631327761),(430,224307687571522),(431,1842008532686258180),(433,262474119146958555059021324313),(436,17181761705),(438,1044962122244219081),(442,1144045712495419566),(444,1013402835159793809),(445,2576123542324171682469133957726216),(446,7748194942241507982292309315633196),(447,572019281995808833),(448,262469585158554103044018348057),(449,4685869359321949069343),(456,38386641791565406776238111),(457,477427195468365828),(463,3911061064534164914182),(464,26856408471496634866208231671424183775909734703109),(466,1044947826981871749),(467,13691822212),(474,7084198282787278888969),(476,38387564200847579093205057),(477,495202312507312106577634598937),(478,140202833797321),(479,1144041864204722374),(480,8560226112736668483719),(487,1035941177416278150),(488,131407076245678),(490,115154538245350163896475721),(492,102761941663535759114797065),(503,1049465171444154505),(506,2393557092557860778723448497274888),(510,224307486244930),(512,923326993851793540),(514,1711437684972986421),(517,4685981958109330333749),(518,12618126937555850543126),(519,15100870713),(520,19647332235247982129578025),(521,1044945627757215876),(523,765085331731898899973743845420),(527,2576145825245727513674255190638600),(528,17281748935912820717339922856696512520),(533,140752589545632),(535,14430101654),(539,123708548587577),(545,4132548098606896791568),(553,126035018231857714196570165),(554,67707557565295731290742921),(557,103367511405016790553796627),(568,70126183859670450447646854),(570,589386673847030769942861214550203983839272),(571,15089733919008555704326),(573,8377209640305302768533059932708889),(578,38386641791578052368015415),(580,123708548587689),(583,1148536115969646727),(589,108202919607636519910301769),(596,1787965339506745350),(597,131407076245671),(609,140202430685341),(611,8486470657788112715910),(613,140754601893951),(626,14020912666830654840877),(632,1400676112652476457),(633,1612358493171146822),(634,126034501659967757987946549),(636,63477573697286618966887176396935454802),(638,7261870192367526728186649626689543),(641,886400735277397600360252645383),(642,115759001155155279460483110),(643,328793012924915737),(645,108312164221061),(665,252559716987521837670137520149),(673,314470925933212750347397169200),(676,2576145826152975204138546903777321),(684,232759023736089629429070028825),(685,1720480069539733607),(687,33854018603831621241552942),(690,1044928033221836824),(692,1387141674270367769),(694,56827052695601102729699516954838286358),(713,15643388478538002350130),(720,1603343596663513129),(731,945824577910272770927453806636),(733,108207052178212438181470291),(736,314470925970277389024216006687),(739,4169464116846275280940),(740,1148541613527785617),(745,1148548761293144223),(752,1787965337157812228),(754,1823994134176776196),(755,15385093521412169736212),(756,3514711),(757,824242854582845526),(759,1878101108091347026),(760,124825944559043676800860182),(763,2629943),(768,3514649),(769,3547417),(770,70126184003803232857030790),(771,1603343596999467076),(774,3350817),(776,3252519),(777,8301904128514037399709),(778,3350823),(781,140202833338525),(782,103669263244559687052861460),(783,17281748995341499459412008397556727816),(786,216061149036610),(787,1783483730447679532),(788,220459195547714),(789,1819512527466643500),(792,31435871618513509623963689),(795,76774205857308846144340022),(798,115154169283418501283086356),(799,104465886863513),(801,3137847),(804,3449189),(805,222658218803266),(807,981897982155833478),(810,1013429776953229513),(812,3547457),(813,14130498728526183071776),(814,179777265320002),(815,3252569),(816,38387195094808426260635689),(819,1153027619761283232),(823,15385134061506068627506),(824,15938536383717355175986),(825,217710416478274),(826,15790962431127678763058),(827,756685010740740136),(828,140202833682592),(832,3800421132487614603289),(835,1603340847884345380),(837,3984965150913667457097),(839,7674552683927042113669),(843,1143994578694602878),(844,103366958002694580072947734),(845,9798992004),(846,963850593599782998),(848,195720653889604),(849,2576098772038480030582613546893332),(850,3481957),(853,257522661258232984157601185800),(855,3449191),(856,3481959),(857,118209782268051),(859,3449175),(860,96716463916146682937729041),(865,87971199107205),(866,34156139297190099395354641),(869,15237560108916392214578),(870,9371959419221404950654),(871,415974452777891476355797950483),(872,123155101302916),(874,68623504908040331697814292930874253321),(875,900803498022150168),(876,572019281995628582),(877,572019281995726886),(879,123705863905344),(880,15237582629113283747895),(886,279807698323284295070182088724),(895,1657386790178791441),(901,4169459615997909925924),(902,13134568226420125245481),(907,693273020434064476669653205009),(912,292173496603566979559526236182),(913,13135117731545362112553),(918,1035946125218201747),(919,126034353923870186818412585),(925,2150098843603716468584700197396484),(929,103366404595866019574505497),(930,767558491468895913001538101270),(936,51177427936564980627961963804627206150),(942,1387141124581662756),(945,1044945619904946245),(952,19647332217233583619997728),(958,2089306092919866334079714331009046),(962,96718234826099056733233193),(965,115463853326510728799461423),(966,574464933503090080909326614660),(967,140752925032616),(968,508939747000229929),(969,7748672788607977055102741042888751),(970,208914793070643),(971,31132348864502544201973768),(972,1153045214094688415),(973,4685981960860659646512),(975,70126184003803228830482501),(977,4169428064409085190180),(981,1044945627757322376),(982,229255355891748),(983,105562780344361),(984,38386604799000266645168153),(985,732891635790277066021579030553),(990,69122249362666984037601406715074740231),(996,15384913353235671457817),(1002,2150098843603384418180325745795078),(1008,292182262238096388205599514649),(1012,968374535467376775),(1013,1607854893543776318),(1019,13208440776058034905161),(1023,11879620740),(1029,693273021061321333568704815111),(1033,900803498021822473),(1035,12618036865012607426579),(1037,4169428071556716175377),(1040,905316444572688534),(1041,1013431975439237265),(1042,10469515325),(1045,215420307399721715249061290004),(1047,11363446580124630491177),(1052,2150098843603716459575852614696964),(1058,15089828501747556081668),(1063,1785032801293999676972592634470422),(1067,208914457518133),(1073,11806425149670295011373),(1075,1720444884563640382),(1076,1720444884563509310),(1078,12618104422856315822102),(1079,1148524020670759074),(1081,13245271212161739063376),(1082,3416421),(1083,15503794311),(1084,11363464597822077575193),(1085,124828342847463884556263497),(1086,140202162643142),(1087,3383639),(1089,3383607),(1090,2547993),(1091,19607897943394122334570776875350802452),(1092,127008694264015),(1093,3416445),(1094,84628017358724685541613588),(1095,38385793119740276307787796),(1096,1013423729102028959),(1097,255042247670882119209132957718),(1098,968380033428299912),(1099,11437373174605322559519),(1100,120410952949913),(1101,3383679),(1102,9445602248436826906727),(1104,12617964799721787023391),(1105,314470925970209835031416348680),(1108,13208400242012188368966),(1109,31133086873886978448998420),(1111,128104446902359),(1112,716156463525953590),(1113,689133215487098910),(1114,17114661089),(1115,3121461),(1116,1153061706769375391),(1117,32039412240662230179397641),(1118,140202833617055),(1120,11363487112520941248532),(1121,17181515945),(1122,1013431975439179921),(1123,517290344499812282895978840813343884034092),(1124,1603338097092108329),(1125,3416405),(1127,38387195099316973690331184),(1128,1878060425221275708),(1129,127008023060630),(1131,7932964725840985636894),(1132,118210990096519),(1134,3137857),(1137,108202919607636518030991401),(1138,314468810017979600957679714348),(1142,3911061060685136248876),(1144,9408852893621573304462),(1145,51513548157273642612160143723340152838),(1146,140202162249881),(1147,3416373),(1148,1785000614852978297614542898905108),(1150,217902232402538453024372981780),(1151,108203030288100962167349295),(1152,2924885),(1153,31435687268180657363517460),(1154,13208377720715449393231),(1155,279806488290705078612448911404),(1157,3514709),(1159,963858841211682880),(1160,88521223381056),(1161,8265046669162831880222),(1162,38385793119740276307787798),(1163,7707595454968788352581631522209830),(1164,3383655),(1165,36266966164661851563418991479172555615123640885252),(1166,126033763628059828112760852),(1167,28412966746644428917776404),(1168,1013402285940875304),(1169,255042247670882127455470166036),(1170,10957937993564689965097),(1174,557140121105158536195325837472),(1175,10920981434131632431142),(1176,103370499912668569754288150),(1177,38387896242220013063675951),(1181,7121298999746992775313),(1183,3911101596930945884178),(1185,314470925933212749247617097776),(1186,2109519168511405015395448205246472),(1187,314473645684251975838515740710),(1188,761196308493181061),(1190,7261914757906156095120428235038757),(1191,115154538258862062625939497),(1192,3137879),(1193,67963718123630520544414784668303507460),(1197,62126769479721),(1199,257521149362949080337843781652),(1200,11363464596172743024676),(1202,93696104730989123407880230),(1203,93696104744503220824875046),(1204,11437553318590417379366),(1205,126457259827241),(1206,89464347826480609927438374),(1208,109964048244800),(1209,1860056472676524094),(1210,12214706230),(1212,160950945671164982053786877972),(1213,36876222287734175758221344),(1214,36876222287730876753510432),(1215,761170466546966615),(1217,968384431541919879),(1218,9445602257235269116061),(1219,11363446580124630458388),(1220,1603343596999467044),(1222,13422665800),(1223,118210453495967),(1227,109962437632040),(1228,130870057148278909912268808),(1229,3547447),(1230,14430027871),(1231,2576145813759972875033059848003604),(1232,1387138925356941337),(1233,3547445),(1235,1855545172642144297),(1238,3481969),(1239,140203706007647),(1242,2531609),(1243,262474118076930293647676858374),(1244,1144038011216011390),(1247,105565330546713),(1249,3481929),(1250,18777455028960228797934669954281537553),(1252,968374535937269895),(1253,756683907134595081),(1254,693273021061361875310730182673),(1256,31434285166996323473629192),(1257,3481897),(1258,69122087103394688369871064290384298025),(1259,84931392655893696445202454),(1260,1785067471473744751977227037753366),(1261,1153061708312879287),(1262,229254013460500),(1263,17282053251296826103403107055718154262),(1264,208920095178859),(1265,1785012995462407642489164067422228),(1267,11363464595622852763668),(1269,58336611337118160037535799),(1271,1008924524299870340),(1272,208915397484604),(1273,12281438231),(1274,693273020434118520414937350149),(1276,17281748995341499459411999600389832712),(1277,59485346398182940409836670139309899780),(1278,12618104422856248598550),(1279,4685972950910142726188),(1280,140752589160543),(1281,2576145825245727450618361171550216),(1282,31132422651478839509983240),(1283,1013410532143865992),(1284,84122572750881),(1285,1035946124077498521),(1286,1013428127551512736),(1287,93696104744499372399837215),(1288,1711434936193818669),(1289,1013402835562471559),(1290,422001315452576165707069563522202468532244),(1291,19647332235249081842401300),(1292,905316444572688532),(1294,1035949974515990728),(1295,186922815791124),(1296,124523196739434889154707524),(1297,122060220588185),(1298,963862685005815845),(1299,38387564223371075929227312),(1302,115757894125304483883941893),(1304,123158724812825),(1305,574473699359156085214063673476),(1307,732894658104826098746225115161),(1308,140202162249878),(1309,1013416029836214296),(1310,14647012062339038109700),(1311,2393604140929220610521119093817382),(1312,128108541313065),(1313,140752925032489),(1315,12544182331974579822617),(1316,10846928735012546469897),(1317,77380661164111952100982929),(1318,14093884496544566927454),(1319,1013402835159777425),(1320,314472437459624835183314337840),(1321,3137895),(1322,111225344864159680946511889),(1323,89463204128348039935238152),(1324,1044948926493425796),(1325,106115154305177),(1326,125732122559049518329397256),(1327,123155503587415),(1328,196271013724220),(1329,89766579335431311577227305),(1332,14905541226988472623148),(1333,123709756727494),(1335,9371914347487110922366),(1336,1008893737974292612),(1337,108203399286036679835312166),(1338,869298643609600157),(1340,1153045214363574432),(1341,123158724812887),(1342,963817604156563481),(1344,3023129),(1345,13356163207),(1346,15089945617330784911409),(1348,93696104730989123407650835),(1349,4686004481607575781417),(1351,1148541615004549232),(1352,108205613039445111506534503),(1353,1035941177416278183),(1354,118210789040281),(1355,106115154305174),(1356,1720444882482815007),(1357,761183661088899096),(1359,15571099841),(1360,126034501659950163855482900),(1361,77378373722804218773110941),(1362,869299739899117598),(1365,905311496569036933),(1368,572005537026596895),(1370,107598382910840814178697225),(1371,140200686051494),(1372,963880278937100359),(1373,127558852092039),(1374,1153061707440644256),(1376,812122821762932697843544236040),(1379,572004986331258911),(1383,819742001116930071),(1384,886400735498763035596462563366),(1385,76775091485678565994774549),(1386,16040517807),(1388,140202162643145),(1389,13208400242012188368934),(1391,963870386419851397),(1392,11363464596172608536595),(1395,79169199677481),(1397,8191178623676855869590),(1398,9445602261084432236694),(1399,11363464597822077575188),(1400,981897982156210240),(1401,38386641791579701098307606),(1403,13422633001),(1407,11363464596172743024681),(1410,92362802389045),(1413,711652309847171095),(1415,15385134061506068521010),(1416,9371765728147973546037),(1418,767558489956262898957153460249),(1419,905324141154082951),(1420,1603343596730990660),(1421,13171245515396144726036),(1422,25502244924),(1423,208915733028924),(1424,107598567396308043606433843),(1425,130857387499718),(1427,108203214755541699262603271),(1428,13208400238713585934383),(1430,487305287165304300059648064112083654426654),(1433,1071984270166909129),(1434,71946858757142748189193566066825379881),(1435,1035937878343753792),(1436,1029997546822997900654601773073),(1438,1030000268677015493443380781073),(1440,195720251244617),(1444,1785012996067018162277865350152212),(1445,51177427966275843802265994059768283142),(1446,124826276771579287373799446),(1447,123709488029855),(1449,252559716987521837668862312452),(1452,93996048654502607250948104),(1453,140202162446495),(1454,17281748935912820717348933904443293704),(1455,9445602263833278390417),(1457,119860593524848),(1460,8560329690579020873862),(1462,1044949476451098822),(1463,2089249140121645640189681982504982),(1464,8560226109437932544153),(1466,1720444884563640414),(1468,7895918079571503816727),(1469,262463237744585288282276012038),(1472,118209782268057),(1474,1013431975439212689),(1476,19647332235247982129446937),(1478,1711434935858372661),(1480,1153045210403168337),(1481,1022571721747150195846537224199),(1482,732894659248524227467590967313),(1483,9371765736939972976680),(1484,77380661308216144925737000),(1485,1035950524204638342),(1488,9445746389468392456351),(1489,8486470657790797070470),(1490,314473646200774320701130924057),(1494,210565000470588),(1495,1657386792661680169),(1497,108203214796074095909396553),(1501,2576145825245727513670405222178824),(1502,1032478869355378394698168442901),(1503,123709487833241),(1504,87971199090823),(1506,38387896273771601955577903),(1508,140202632290494),(1511,6198813158030546354216),(1515,11437553313092724842521),(1517,235851083227156),(1520,9445881510101060608168),(1521,9445602249538486378641),(1522,77380661308229888955900061),(1527,812122821762932697843544301585),(1528,106114147688488),(1531,1603340847951962185),(1533,9445746393866841620625),(1535,123709957873817),(1537,314468810017979600958149599278),(1538,262460819745340580137078677510),(1542,9445881514501254799550),(1543,8191322731717166416004),(1544,314470925933212750347397169193),(1545,9445881514501254660255),(1546,140202833535135),(1548,1013416029299327124),(1549,2474746155116483258299711521964052),(1552,77378373754328316653076637),(1553,77379554359468629844836509),(1555,2393485284176568275008928950255638),(1556,869281050014171284),(1559,1153045214564425881),(1560,1720444882952658999),(1562,761196308224721031),(1565,7464206541237527728224084374716460),(1567,123159933731020),(1568,123709957603409),(1577,122060220588179),(1578,693273021577830168731614085127),(1581,1603338648525807652),(1582,100616656593031),(1588,111225344864161882050388047),(1589,14094316844858177626215),(1590,7748791630851748451635522859499567),(1591,11437373172956055117849),(1592,103367843446410118131081241),(1595,1531272257321115668),(1598,140200686051478),(1599,87971199082632),(1600,140202833592479),(1604,208915397091373),(1605,8560226109437798326417),(1608,2150190453584401461496005454520324),(1614,12953329694),(1615,11363487114170745593876),(1617,208914457567291),(1621,13577312604388730724423),(1626,10805780510),(1628,1153061707239137463),(1632,12953329817),(1638,262472003194705813433917751340),(1642,1035947774888738918),(1646,77380661164111952570761376),(1649,981897982156013608),(1657,15033630741),(1660,1603338648861311012),(1661,633902377621617310846252474518),(1662,10201464853),(1663,10470227989),(1666,1008892638462648454),(1667,1013398437381013534),(1669,1153061707239252167),(1670,720662262310944915),(1681,115457101795695841719599151),(1690,77378373722800370482389145),(1698,125732122559045669837373448)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569932 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc060cb0500c1 0x30a2073c84d0f86 0x1d5c5558d05029a 0x39c127c833028e) (w 0xac4f58ab10eee 0x214404f883f0026 0x39e2eb80750e6a 0x1b4461480f70eed)) (q (w 0x226c5558d051532 0x269c1e38cc10eae 0x14bc01783bf160a 0x175c03a80e714f6) (w 0x20fc009802b0f86 0x39e39a8851013e 0x14bc01780c11065 0x1f0c42880e70b46))) (q (q (w 0x39e0158013109a 0x2dea098c39d0261 0x254054882f0eba 0x2e4354899b1346) (w 0x151416280b50e1a 0x2562cf81b90542 0x4c4418883708ce 0x146401782a1033e)) (q (w 0x4c20785db0b46 0x32ac02140a9829e 0x13dc5ff849f08f2 0x115c009859f106e) (w 0x2a8434686bf08c6 0x20c441b80950152 0x53c2a2840f0262 0xbc15085a30a32)))) (q (q (q (w 0x10e0cf80130bb6 0x62402b8ac10e05 0x3c418188b30ece 0x268c50a82bd01a6) (w 0x179c34486410cca 0xa840048365143e 0x2a6248859f073a 0x1c0c56082710cc9)) (q (w 0xe7400485db17c6 0x292a05cc14f0f7e 0x24c03a813f0526 0x2e43b38adf158e) (w 0x30645e0813b00ae 0x12443a380a90176 0x67c02187bf0f82 0x53c004840f058a))) (q (q (w 0x176c01785a30a32 0x18439840438026 0xbc02187390e4a 0x103c04f8013029e) (w 0xac2021c02b01ce 0x9d404989d1004e 0x2ec1e9898517c6 0x30ba013c05703ca)) (q (w 0xe4411a8075151e 0x4743bf8093016e 0x2f0409d802715be 0x7943af80bb1832) (w 0x1f2c2958491033e 0xb1400488470e7a 0xac20785db0026 0x10c017814507a6))))) (q (q (q (q (w 0xba013c0e7013e 0xc6439e404380c2 0x9c01587250e56 0x239449883be80c3) (w 0x21fc1d1862701d6 0x1e444d380950622 0x166416280b50a52 0x4c297845700ea)) (q (w 0x1ee404b8809005e 0x2002049c80d1006 0x4c40680930086 0x2efc3dc80971012) (w 0xcdc19c88050eda 0x4c03a83270662 0x27e0c381528087 0x124434889c306ad))) (q (q (w 0x1c2440089fd12e2 0x127c3dc844b089e 0x136c25a88030b3e 0x135425a880301e2) (w 0x20342ea801315e2 0x2de2b18c0c8153 0x27c3b686df0151 0x27e2ea80b7056e)) (q (w 0x12f43b3895b0efd 0x27c192802f0b9e 0x27e18d80130baa 0x1f0c05bc31910a1) (w 0x10c04f80b9900a 0x10e015802700c2 0x27e2a2839d11a1 0x2e2073c5b10d89)))) (q (q (q (w 0x2cd205cc02b004e 0x104208ec2a105d2 0x16e4211855f04ee 0x91c47641319862) (w 0x1bdc58e813082a7 0x16642d2811d0dd2 0xc3415082c5016a 0x2bdc62d883a8263)) (q (w 0x16042cf8847077a 0x626617875e830f 0x12d425e8acf108d 0x1a940c382cf0312) (w 0x2bfc31986391106 0xa8420782c50372 0x4c403a85d5061a 0x13dc00980430056))) (q (q (w 0xac3e580610172 0x73c5a54187805e 0x23dc17c89690aaa 0x1bdc057853b1106) (w 0x245413f86510ca6 0x2d41448785023a 0xa842d28599058a 0xba057c30d133e)) (q (w 0x348c299411d880a 0x226c0a089690576 0x1ba436e899b1346 0xc344cf80af023a) (w 0x16642d2802f0542 0x4c16280b509ee 0x10c05c8187081e 0x11d45cc40af8056)))))) (q (q (q (q (q (w 0x25ec374827b02de 0xb1405a89f104fe 0x15143e3830d081e 0x9ec02087d4823b) (w 0x259c16782bb057a 0x266c4d1836f10c6 0xa8416280b50cb2 0x12bc0ee4041861a)) (q (w 0x67426a84db0856 0x1efc49086788313 0x1b240c487030dfe 0x4742bf85a70082) (w 0xbc20784f70f8e 0xc343c880130baa 0x61c0578075005e 0x2e4015840f0086))) (q (q (w 0x1b7c26a404180c2 0x200c2ea84b5015f 0x4c2cc859f00ea 0x12f4054876c823b) (w 0x1b7c05784b9095e 0x18405c80a98baa 0x2be01580270082 0x24a0c3c89b134d)) (q (w 0x304400852f1666 0x1e4418488090026 0x348c2a6840f0f72 0x2bc03a81870b72) (w 0x1043dc811d0086 0x18405c802b081e 0x9c020880d004e 0x169405480748087)))) (q (q (q (w 0x10403080b90086 0x9e017802b004e 0x166419385450335 0x1060728b788057) (w 0x10e1e38abb07ed 0x4600a80110c9d 0x4200ac19703cd 0x65c00a8a7917f6)) (q (w 0x24e352859280c3 0x199421d8cab07c1 0x149c3e540a98d7e 0x1f0a05ccaf7015f) (w 0x26d412d40c18432 0x23f2033c06713ea 0x4760e080db81b6 0x61e32386010255))) (q (q (w 0xb3c4b280e116a5 0x242c63b858308b2 0x1f242b486410c76 0xb1405a8305063a) (w 0xb9c10c80c70542 0x19e06180668313 0x221a061c30512f1 0x1624370419b85ce)) (q (w 0x1cc47e8633093e 0xa8400c81c104b6 0x1ce06088328033 0x20fc42683631009) (w 0x9c00980c189ee 0x21dc5b441dd805e 0x4c162826706d2 0x2c8c297851504da))))) (q (q (q (q (w 0x141d3804283cf 0x2db421684548087 0xb140218b691646 0x45a11ac52f0026) (w 0x77446984870982 0x8d420980070016 0x2c8c5b6842d03ce 0x9c08f8013058a)) (q (w 0x1e297804307a6 0x261c12f803d136d 0x180c4d181d70256 0xc4418486951336) (w 0x124c051847f13b2 0x167c07280c708ae 0xb9c150883f109a 0xbc005c3a90786))) (q (q (w 0xf627b8013004e 0xbc27b800b000d 0x1d2003c0270026 0x304017400b8b86) (w 0x10e009802707a6 0xffc021803d03cd 0x824005403d800e 0x168c2a68805090e)) (q (w 0xf41e18b3303ce 0xffc297802f0026 0x1bd45ba4007800e 0xc4418485e911ca) (w 0xea412b80a308fe 0xd541df83750a9a 0xb9c15082c5016a 0x167c22b852f005e)))) (q (q (q (w 0x9c249801301ca 0x66a005c80900ea 0x19e40b7891f0996 0x167c063800b0baa) (w 0xb9c249800701ca 0x200c01780270026 0x21741b188468017 0xbc013801309ee)) (q (w 0x14fc60d403d87a6 0x31c1b184570a82 0x10e2cf82e70542 0xc6c1938c8100e9) (w 0x13dc02140c18026 0xc341e980270026 0x267c03a4043805e 0x1dd438880c10b92))) (q (q (w 0x23dc3298161001e 0xf402180c70ad2 0xbc173800b061a 0x2e00380270026) (w 0x18cc441816508f5 0xb9c15080a30ad2 0xdb4005403d8926 0x136a005c0070a5e)) (q (w 0x2a021c1fb0caa 0x4a003c007029e 0x2e013802f0a0e 0x784148811b00f9) (w 0x175c66e407d8456 0x2e54030870e8183 0x26340dc8aa10c32 0x176c10787bf15ee))))))) (q (q (q (q (q (q (w 0xb9c4198753028a 0x1c0138013005e 0x5c405c8168822f 0x272c381843901ba) (w 0x1e6400a84db02d6 0x2e61ce849705ce 0x2c05c888919c5 0x1c009819914f2)) (q (w 0x2e2ed8027005e 0x1cc00580cf0e8d 0x45c003801305ce 0x2e0178027018e) (w 0x6fc0e0891b0ce5 0x9c406d86410152 0x21442cc85270a8a 0xb1405a85d700ea))) (q (q (w 0x31c00982e70542 0x21340138497005e 0xa645af4073873a 0x17ec13888508173) (w 0x2e4389806b0256 0x1cc180877701ba 0x2403e875714ea 0xb9c0058531041e)) (q (w 0x31c08b84970026 0x1d7a005c027005e 0xb9c3a9874d03d6 0xbc00380270026) (w 0x18240bd80d680e7 0x18941fe8bd717de 0x2a432085fb0cca 0x125c293854504e2)))) (q (q (q (w 0x2004404880d12e2 0x2e617382c5016a 0x640708189051d 0x504544878b1912) (w 0x1ba43bf8497073a 0x20ec09888831136 0x18cc4d1817702e6 0x15a45c4888f133e)) (q (w 0xb9c15084f7018e 0xc3400485a50b32 0x9c00980b9064e 0x66005802f000e) (w 0x29205cc30d1711 0x1c2424b839d0a4e 0x2e4400880d0eda 0x1354030831b02de))) (q (q (w 0x175425a85cf0c36 0xb9c150801900ea 0x1c0138013005e 0x86a00cc00b00e6) (w 0x7ac4284061861a 0x9c009802f05ce 0x6440280071066 0x2a8459e400b8016)) (q (w 0x10429389c48033 0xa641808711108e 0x14c403e80a114ea 0xb9c53e839d0f82) (w 0x176c3aa879d0026 0x9c24b802f018e 0x1ce003800b1062 0x4c17381eb108d))))) (q (q (q (q (w 0x200c0038831004e 0x1ce005802f00e6 0x1f62d988b713cd 0x27e42fc80450be1) (w 0x296070805f025a 0x15d42be825d0c55 0x222c4d684e510ae 0x1514320864511ee)) (q (w 0x2c039883e8173 0x20e43d685fa8017 0x1b3c09683110612 0x1bc0dc8791109e) (w 0x39416280b503e6 0xb9c24a80670a4e 0xe0c3bd40738542 0x176c06082c900ea))) (q (q (w 0xc34404875b0332 0x4c01782e70606 0x2d4a060c00b004e 0x266c30182d11016) (w 0x2c7403e86e9017a 0x89c42687c70182 0xb1405a84f70a82 0x3942cf82e70542)) (q (w 0x2c24a802f0026 0xf7c46840cf804e 0x183c47986410172 0x4a402f80030bca) (w 0x151416280b5025a 0xa8417380670a4e 0x27c42c4801e81b7 0x17e447b888b09ca)))) (q (q (q (w 0xb9c16280b50bf6 0x2f406d40e1892a 0x167c17380e10252 0x36e039849501ca) (w 0x220c168825f136d 0x2f40cd81290bf2 0x617382a10002 0x294206843b01e5)) (q (w 0xb4412f8b530762 0x222c441887f18de 0xb1405a85fb0bf2 0x149c2a280e50b3e) (w 0xa84173849500ce 0x21d455a40a580e6 0x183c47986410172 0x17c15c80030bca))) (q (q (w 0x4052812d0252 0x33c06d83110612 0x1254293806700e6 0xa8416280b509ee) (w 0x2c072859f05ce 0xbc0048013004e 0x22140c640018a8a 0xbc17380c7111a)) (q (w 0x2c00380270026 0x26d44f340018002 0x72001c2e70252 0x19e293800b109a) (w 0x2f6c320863b1429 0xb9c063845709ea 0x1ce24a80e50b3e 0xf433f8311003d)))))) (q (q (q (q (q (w 0x2d4063845718ee 0x4c24a82e7058a 0x7e017800b004e 0x4c00f80c10079) (w 0x2c24a8009005e 0x7a01ec067004e 0x7aa00fc03d0f8e 0x9c009802f05ce)) (q (w 0x9c0398012807b 0x19e2ed800b005e 0x135421584af0021 0x19c3dc4073802a) (w 0x149c00f8531007a 0x1f0c000816f0a8a 0xb9c10c801f0a62 0x60178013004e))) (q (q (w 0x4a00fc2e70775 0x2c003802704a6 0x13dc1b1403d8002 0x2c01780270026) (w 0x19e0038001106e 0x1efc033820f1001 0x20cc0008007007a 0x11fa000c0070002)) (q (w 0x1a34485812b07b2 0x19c433786750c06 0xa8429f80c708ae 0x4c072859f05ce) (w 0x9c0058495005e 0xcdc18889b6807b 0x31bc16885690662 0x17c5ed86470c76)))) (q (q (q (w 0xa8427b81af0256 0x4c072859f05ce 0x9c0058495005e 0xbc06385a5007a) (w 0x31da01ec075004e 0x17ec46580c708ae 0x9c24a802f007a 0xb9c1c0403d8016)) (q (w 0x5141b1880080bf 0x4c27b803d106e 0x2c003802f004e 0x804406403d8002) (w 0x1f2c31d8569061a 0x1d7c063838117b6 0x2c173885d10a2 0xbc0008013004e))) (q (q (w 0x441d803d0012 0x70c34d4001800e 0x14d441b88ae800f 0x342c50e400b916a) (w 0xb8c3904013890e 0x4e25a8012804f 0x1754000800b1062 0x1342005c8b50a6a)) (q (w 0xf617f85cb085a 0x1cdc38a82f1001d 0x4f2033c091011e 0x1d844128075975a) (w 0x43af874d0eb2 0x1d4c244849f0016 0x2642668b70814b 0x1cf454d88c30326))))) (q (q (q (q (w 0x43a05cc83b0a6a 0x187423c84f9145a 0x124c60d801d054a 0x1dfc25b884708ae) (w 0xc3417880c70346 0x169405c802f09ba 0x217440688650b2a 0x2c0008859028a)) (q (w 0x2eb405cc0a5093e 0xfe403b8206817b 0x3c0338cd50e2a 0x196425b84bb0962) (w 0x2c7c5d286e90ef2 0xbc405e8a4d0a8a 0x2e4052849f0002 0x230c26784cd0a6a))) (q (q (w 0x322a033c02f0b4a 0x3c303871b0736 0x1ba437186590c92 0x11412c8c04817b) (w 0x22a456d85770183 0x18cc31c8919135a 0x162c2bf82bd0b8e 0x6fc05e89f11946)) (q (w 0x151406382f10582 0x20b4430802f0a36 0x230c266806710b6 0x2c05c81f30002) (w 0x1d441e40678a6a 0x127c0058001106a 0x24404c8b70819f 0x1cdc03a873e81b7)))) (q (q (q (w 0x230c26684cf01b6 0x4067853500ce 0x2e4052849f0016 0x184c4004067834e) (w 0x30451340cf8fda 0x284442b84f315b6 0xbc060c5450a36 0x1bbc378888b0d5e)) (q (w 0x16942ca854f027a 0x12244038809101e 0x7cc0008067019e 0x294004849f0016) (w 0x2f1446340678172 0xb1405a854509e6 0x26b437886af0a9e 0x222c2d28a110de6))) (q (q (w 0x146c067c13d0dde 0x19c05c849f01b7 0x203c4048001100e 0x386017800b0912) (w 0x23dc46884670579 0x171c65588a8821f 0x146c2a28ca311da 0xaf4569873e822f)) (q (w 0x45c37489a30ad2 0x190435686bf059a 0xa8416280b5021e 0x146c2ce88610a8a) (w 0x442d87a3037e 0xc3401582e3061a 0x127c00580e1005e 0xba015c0670172)))))))) (q (q (q (q (q (q (q (w 0x20d403380e18816 0x2c015883d0002 0x66444e40678172 0x19c40085db0237) (w 0x20f40008835014a 0xae05c800b0056 0x25fa033c5a512f9 0x20ec0008835106e)) (q (w 0x107432e822c814b 0xdfc2a7851b0772 0x176c400883b046e 0x13742ca88371022) (w 0x7da05cc001106a 0x10a4268412b883a 0xac096c487143a 0x29405c88310002))) (q (q (w 0x2272052c00b107a 0xbf205cc5db033e 0x2dc41fb84390736 0x38439b41318122) (w 0x226c2ad40e18002 0x27c40e386dd05b6 0x1ca4017830d0db6 0x1694000873701c2)) (q (w 0xdfc1d4813081c3 0x153c26e85450a36 0xd32098c0a50a6a 0x24429a814f8326) (w 0x407081310eb2 0x12243a640e1814a 0x29429a8091029e 0x29424480e10e56)))) (q (q (q (w 0x4c60c9875e81c3 0x260c2388033181d 0x286429a80010426 0x1fe20a7c09118fe) (w 0x2aac4cd878d112e 0x29c3af86f7005e 0x211c41080910a6a 0xac0528131029e)) (q (w 0x534019847082c3 0x5843bf80ff1426 0x2440988a191042 0x1cf405285350002) (w 0x159424480e1101a 0x1812019c0a50a6a 0x14c3d540e1806a 0x31fc41085350d2e))) (q (q (w 0x14e4dc8a190122 0x53c029800501c1 0x1cfc04889b91432 0x2c00085650066) (w 0xce05285350056 0x15144458795021d 0x9d40e3891680a7 0x23c11080bd043a)) (q (w 0x194c007871b08a2 0xb040d881bf00a6 0x151418680c705e2 0x203c01788650a36) (w 0x2c000885b105a 0xcc05284890a6a 0x2f60c588228017 0x15d2070c7790e2a))))) (q (q (q (q (w 0xdfc28d86070ec6 0x1b8c32480e10a9e 0x16942a289f1001e 0xc34329815f0d7e) (w 0xdc44f9812681c3 0x2f438c817700b2 0x1fe437489a30ea2 0xc34063807d0b66)) (q (w 0x211a02cc85d1052 0x34c08981290926 0xc6c193897505ba 0x2f60af877f06e2) (w 0x2d8c1fd802d14b1 0x52c0fd8451011e 0x5bc0bb875f0e32 0x16543c98059017a))) (q (q (w 0x169406388590efe 0x194c0af86ef0bf6 0x429a80e1061a 0x1ad432c815e805b) (w 0xea408984ff0efe 0x124c42384870916 0x20a442c846913fe 0x13ac2c2858f0b22)) (q (w 0x2c7c2d987f909ce 0xb0c43c82bd193e 0x23dc465888b0ad2 0x16940638001005a) (w 0x237410b402d861a 0xb202cc32d02be 0xcc00580a50056 0x266c37b8216805b)))) (q (q (q (w 0x2c3a05ecbd70672 0x14c4c48607055e 0xea445486ad10ea 0x146c00e8803090e) (w 0x20342a784dd0a8a 0x440385951012 0xac01684890b4a 0xb6017800b014a)) (q (w 0x386150832712f1 0x27c2087c2f1005d 0x21d444589890566 0x121c1d484f30d5a) (w 0x146c00e8803005e 0x440385a50a8a 0x4a6244880d1012 0xcc005802d021e))) (q (q (w 0x2014005c02b014a 0x33c4ce883e8057 0x13cc1d4884d003a 0xac0a2851b0016) (w 0x114c22f8606805b 0x13742cc85a50a8a 0x51401686ad10ea 0x2c000884b0056)) (q (w 0x1b6c12188ec805b 0xccc16d81c70db2 0x85c253831b0676 0x2ca447640cf827a) (w 0x215c27985771956 0x222c35789ad1422 0x33c37786f10de6 0x7441f898f0eee)))))) (q (q (q (q (q (w 0x153c28d85a50a8a 0x212c40c884d0b2a 0x2c000802d0fe2 0xae017802b028a) (w 0xf4c016c0010f1d 0x1b0c024869a819f 0x1edc3b380ff0386 0x1f2c059840b094a)) (q (w 0x176c2ea87b90f9a 0x124400087c5019e 0x1d9a024c02f0326 0x406980df04d6) (w 0x1d9c0b987b8819f 0x11fc4ee868c821f 0x115c248859b019e 0x8a400087c5075e))) (q (q (w 0x5467140cf8e4a 0x1c2098cbfb14f2 0xb20a7c001095e 0x2fc433c41618bb6) (w 0x46c3a3416582c2 0x1f2c0b287cd0bb6 0x46e3e180010f8a 0x257a0b2c5d71495)) (q (w 0x13ba0b4c3a30382 0x1f120b5c5470482 0x65c09841898002 0x194c28d80528263) (w 0x636013802e8317 0x46620484bf0231 0x8bc2a28067005d 0x69e078877c80cf)))) (q (q (q (w 0x3ca006c00d1781 0x108c0fb41af98da 0x7762d285b910d2 0xb0a0f0caed1841) (w 0xc439d41e78366 0xb42018c2a105a2 0xcc40184187830e 0x6dc0d982e712ca)) (q (w 0x8260dc89a08063 0xb7c028821503dd 0x2e4424420f8272 0x44208211108e) (w 0x227442342118bb6 0x210410880c51092 0xd9448780010bb6 0x11bc4544211907e))) (q (q (w 0x1ca210ac0750a9e 0x1cdc017831317c2 0xf4c00587250002 0xc6439542198baa) (w 0x2c39285450432 0x195210cc73d07a6 0x401e421b888a 0x15643e0403d8baa)) (q (w 0x5cc40642278ece 0x43e08783210efe 0x256c42385590efd 0x1d341868227061a) (w 0x127c25e84b5021e 0x2c207802f007a 0x6201ec21907a6 0x151401780c70372))))) (q (q (q (q (w 0x201c40687090a36 0x2c20780010f72 0x1a44a2401987a6 0x216438c81b90a3e) (w 0x31c18687af12b6 0x1c0c0c5800e821f 0xc3408787c50f96 0x19e40cb8019005e)) (q (w 0x4005840f007a 0xf4200cc21907a6 0x22dc08b403d95aa 0x6fc2c5857f057a) (w 0x14c35f86ad0f46 0x140a087c30d0a36 0x2c9c30881271492 0x21e43a885850c4e))) (q (q (w 0x2e3437489a3057a 0xddc13d810f00fa 0x6fc26e80c70a8a 0x1ab42fd86530f46) (w 0x45e186851b00a6 0x136410d82fb00e1 0x15fc5394071896a 0xc440df87a2824f)) (q (w 0x23dc44582b48317 0x25ec27387708433 0x169419382a105c6 0x1fac3504227861a) (w 0x8ae2d2837c8453 0x2c62116c1451019 0x3334056423592e2 0x15240e8828104f2)))) (q (q (q (w 0x906250854f0b4a 0x5660ac815b059d 0x3b60e780ed05a1 0x1002070c2e301c1) (w 0x211a0adc0cd0196 0x442041cf83ea 0x90e066875483eb 0x1c44123c39d1035)) (q (w 0x64c3aa4253949e 0xba121c2430276 0x2143e08211039e 0xe743cb42578486) (w 0x95c3f7802f144a 0x1f0402b80011082 0x21c4188085081e 0x73c3e042438486))) (q (q (w 0xde438841cf86ca 0x2ec10c86bf0dfe 0x17ac186854504a6 0xcc12180011082) (w 0x43a12bc847023e 0x7f43208c1b059a 0x151412980bb0432 0x137440a8843061a)) (q (w 0x1674423811f0066 0x1fbc15080011082 0x73e01781cf04ae 0x16542a782371521) (w 0x94c065875483fb 0xcc1218c5d0d3a 0x211c0008841023e 0x94e5d682168487))))))) (q (q (q (q (q (q (w 0x90c3f782e3005d 0x211a0e7c1cf081e 0x200c00088410172 0x8043aa4243839e) (w 0xcd45bd42018f3a 0x3b40aa854b065e 0x103c18984f10c62 0x22f43ba82010f82)) (q (w 0x90c424802f0542 0x7143f785190b3a 0x210c0e788030422 0x3b60008841102a) (w 0x191405686b1024d 0x3b6076883e815b 0x2b60e880ad01a1 0xb64575804d02d9))) (q (q (w 0x291a026c34901fe 0x1043f741278726 0x1ba4508416d85a6 0x7162d289a3082e) (w 0x196a0e7c5d50f99 0x2ca100c0a7065a 0x1fa45e74211892a 0x1edc08382510272)) (q (w 0x3012121c02f0816 0x31c4e64045808a 0x95e21d857484a3 0x96653582bf079d) (w 0x19a12dca4907d1 0x1f2c381828d02ee 0x19e08d87b9170a 0x96212eca8114a9)))) (q (q (q (w 0x4ba12cc0010812 0x31ac2dd412f9502 0x19da133c54f0b12 0x4d40c980fb1556) (w 0x64c4c18193179e 0x46c00c826b8f86 0x146c0c4426d8f86 0x2e3401741898f96)) (q (w 0x1f2c2a2811b0f72 0x9be13687cd0b4a 0x1f1409e849f00cd 0x9bc36e889b0002) (w 0x1f0c3e5826b0e4a 0x73a135c26d0f9a 0x1c0c0c981310486 0x8bc0f5881b0e4a))) (q (q (w 0x43e289970f7e 0xbc08d87b904d6 0x2bc3df41318f86 0x4c609887ca815f) (w 0xc3c1838907144d 0xdfc10a890508de 0x19e42a287cd046e 0x1eec3e387cb0312)) (q (w 0x1f142cd811b0f72 0x64c24887bf0002 0x4c43e084930e4a 0x8e405f88ba839f) (w 0x270c3588a1f07ce 0x166c34686911196 0x254a05fc3af09ba 0x12841fe86150742))))) (q (q (q (q (w 0x116c3db80cf0f9a 0x2fc3a184790d32 0x2bc02483af0e4a 0x1eec3e387bf132e) (w 0x1f1426e859b08ae 0x73c09887c10002 0x6403387cc8093 0x47c024811b093e)) (q (w 0x9ec14280d480cf 0x8dc5138075120a 0x643e640af8a8a 0x1f1c08f8067015e) (w 0x1ee400087c50f76 0x1f2c09887c10236 0x7f2033c0490312 0x300c12940bf81fe))) (q (q (w 0x2fc3db8b9711fe 0x8dc05784a50ece 0x1c940c986790f9a 0x1243e5818900ce) (w 0x46c3e287b909ba 0x1f043dd87c70002 0x1263a387c30262 0x2943df81bb1069)) (q (w 0x20da033c00105ce 0x6a427940a59682 0x1cf451d889c815f 0x42ed8737017f) (w 0x33e1a5873f0e6a 0x2fda06ac30d00a5 0x12a448e411b8a3a 0x11e41d5893f0ce6)))) (q (q (q (w 0x1bc407780e90d6e 0x29c2528af30dde 0x29e2488457061a 0x114c4b084e31719) (w 0xc342d288f71116 0x3ac33940e988ae 0x32407486410282 0xc340b38491090a)) (q (w 0x23e2074c49108ae 0x88402440eb818e 0x16e02d87a481df 0x4c636180790d35) (w 0x1dda0b3c1d10b81 0x148c0b341898946 0x6a62eb885282cf 0x1220a3c185028d))) (q (q (w 0x175c016407980f2 0xf4c3ac803b0377 0x42eb811f00b6 0x8560cf8678839f) (w 0x40e788351096 0xc4c10a87f0839f 0x3140e7802f0a8a 0x3162eb8049005a)) (q (w 0x47c062803302b9 0x1df2062c1110bae 0xec1508049160a 0xbc3bb875701e2) (w 0x16c5e4835117fe 0x12442eb811f0002 0xe74350875e82bb 0xc6c06880490076)))))) (q (q (q (q (q (w 0x47c000805b005e 0x21d434a899b0bae 0x57424f81330d1a 0x3142488457039e) (w 0x16c11e81ba82bb 0xe240ddc11f0002 0x3141e985d702ba 0xd2c3a5415d9982)) (q (w 0x5740dd813f0712 0x175c06283d31982 0x31608f800100b6 0x12941ce887b1441) (w 0x296c26d87410872 0x1d2c3b083af0922 0x146400087590ea6 0x4f43fc413f953e))) (q (q (w 0x4ce09985e90dea 0x1fcc3fd84a50922 0x2614551876b0fda 0x115c08f800100b6) (w 0x1294099415d818a 0x124400087f308ae 0x1fe40368a028267 0x50c5f180490e0e)) (q (w 0xebc24881330ed6 0x16c3f687f30ff6 0x4ce062811f0002 0x9d40998d350059) (w 0x402d813f02ba 0x1d82099c0c5023e 0x70a09fc759113a 0x2aac58b869b01f2)))) (q (q (q (w 0x57444e87f282bb 0xf4c088813f0c6e 0x4ce06280010266 0x212c429889d10a1) (w 0x3140008cc10266 0x4cc2ed87568267 0x129402687768377 0x1484059801d093e)) (q (w 0x2134000884b0922 0x122026c5db10a2 0x244c01584a51516 0x21442cd804d1066) (w 0x6ec42587f110a6 0xd9409985db1982 0x122026c0c50002 0x72402441338f22))) (q (q (w 0x2184000885b0016 0x1b40e8861e8017 0x1c6c0248b05087e 0x2f8c0a1886504ea) (w 0x15145fb41bb930a 0x2284346887510ca 0xebc3b081bb0f02 0x176c28c800b0922)) (q (w 0xd94429885b153e 0x47c000805b005e 0x2e4005c04d018a 0x6ec558877e8377) (w 0x1d7a0e1c00b009a 0x16c0e18143027e 0x27ac062811f0002 0x3162ed804d0016))))) (q (q (q (q (w 0x2ac43bc81430eb1 0x402d85db018a 0x316005804d023e 0x212c00e852110a1) (w 0xac062884d0002 0x4d200ec00b06ca 0x51c5558d05029a 0x90405940c59066)) (q (w 0x214429180c5075e 0x212c42687770eae 0x27ac08f80010356 0x2c1400580810092) (w 0xbc02682a1003a 0x741e98161018b 0x4440dd80c48287 0xecc47641618286))) (q (q (w 0x53400341bb8a92 0x1d6441a8aab028e 0x3140a181610ef2 0x27ac00e8b050102) (w 0xbc02682a10002 0x118c04a40078016 0xcc21b85190092 0x21544258835153e)) (q (w 0x1340178001023e 0x7600384910222 0xe2441782750375 0xc6c19888f70bde) (w 0x146402480ad13aa 0x6ac54f85db0066 0xa841628457023e 0x24cc2a78cc10b3e)))) (q (q (q (w 0x1c24881110b4a 0x2c00e804d005e 0x59c12787768103 0xd94040802b0092) (w 0x2c00e804d1982 0x7600384910222 0x124400e802b1609 0xd94026800b000e)) (q (w 0xec3a94007805e 0x402d883d0bae 0x2e1b2811f0056 0x2aac4c18c7f0d35) (w 0x175c3b08191003b 0xac00588c30122 0x2e00380ed06ca 0x238a026c0230eb1))) (q (q (w 0x153c291813d14a6 0x1a6c07d8d0c8103 0x1340c88aab1306 0xbc00580491066) (w 0x44400380ed0002 0x3ec1f78c7e8017 0x5c555813e809b 0xb40388983009a)) (q (w 0x67c54f85db0066 0x3b4000811f0016 0x1fea005c111000e 0x1d2a038c83d0426) (w 0x3400b86c3020e 0x168c026800b0222 0x400380ed0bae 0x260c5558016801b))))))))) (q (q (q (q (q (q (q (q (w 0x134006803b005a 0x402d85d70b46 0x44400380ed023e 0x1fcc05c87f0801b) (w 0x3403880010426 0x1c07681110016 0x1cb43618016801b 0x1fb400bc1071392)) (q (w 0x1c0768001001a 0x282a006c00b0222 0x3b400083650056 0x41c63e8853000e) (w 0x1c076800d033e 0x2c006819f0fe2 0x3600080168017 0x30d200bc5db0351))) (q (q (w 0x1d844a4869b14de 0x4429819f009a 0x3b400b802d0b46 0xae00583d3000e) (w 0xb4015801303b5 0xf4c08f800100b6 0x1c07680170016 0x32448c82448027)) (q (w 0x232418a89250d3e 0x176c50587f11096 0x401781f3005a 0x2c1e9800701da) (w 0x1cb4098402b8026 0x40c28101112a 0x407d872c805b 0x1360828c348077)))) (q (q (q (w 0x1de43bb80b90efd 0x25243af405b8002 0x21440cf804d0d36 0xf4c01580490076) (w 0x1c600380ed0016 0x13434d8949027d 0x16d4000819f0bb6 0x3b41e9803b0026)) (q (w 0x2c0158049000e 0x134114884a809b 0x402d833900e2 0x124016839d0026) (w 0x3b400583d30056 0x33040064013800e 0x1c076804d0fe2 0x2e009800b07a6))) (q (q (w 0x21440cf820f153d 0x2c3fc8107068e 0x401580490026 0x4ca003c00701da) (w 0x122005c033081e 0x16740fa400d843a 0xae44d81dc8027 0xb63bb81730e69)) (q (w 0x1cd2019c1070226 0x167c009404d82ee 0x16e2ea814e8027 0x2412026c04d0e25) (w 0x15044f040718a36 0x1de0bf8076812b 0x1a2a05cc00105fd 0x17645f240c58a3a))))) (q (q (q (q (w 0x4462ca8a8a81f7 0x1eca098c1950689 0xb940aa413385da 0x50e1778784827f) (w 0x19820a3c2e50c61 0x15745e2414f85ca 0x58617281f882ab 0x22aa0b3c4951125)) (q (w 0xbc40f541778922 0x1ce0cb807282ff 0x5a204fc527013d 0x125c12840c98192) (w 0x616186821882d3 0x35a0c8c5a51749 0x147c00d40d7892e 0x2b617280ac8037))) (q (q (w 0x103a0cac2f10345 0x146c0fe41298252 0x46c2d58bbc833f 0x12401484dd0b36) (w 0x1a4435889c3129a 0x33e40bb83d3014a 0x124434c868d10ea 0xa61ce851d08ae)) (q (w 0x122052c2950091 0xa6402441778522 0x6a629a80488347 0x122045c08b0091) (w 0x244024408f811e 0x21604280488123 0x1220ddc1df0091 0x78c02440898112)))) (q (q (q (w 0x12610f80488387 0x8aa0e4c1f303dd 0x1ef407a41cf8b2a 0x1244053872f049a) (w 0x6e41ce84570052 0xbbc186801b0b2a 0x46c2d887c88037 0x6ec53a40a790ea)) (q (w 0x19fc36a8d4481eb 0x1cdc00388068377 0xc340a441db8002 0x77e2a882568293) (w 0x31fc09c81030d35 0x7ae065869a83c7 0x7aa045c08b0271 0x41c09c81350fd2))) (q (q (w 0xd640e441eb8d86 0x1a6c0d286b305ba 0x4dc043809100f6 0xba45b741ef820e) (w 0xc940ba818c83e7 0x27bc3f8868f0b3a 0x288c214843301a6 0x212c262887d085e)) (q (w 0x1ddc00388050002 0x5bc0c641f591ea 0x2142ce83250276 0x4144f787f102b6) (w 0x212c3d080d3020e 0x63600388050002 0x1fc20fcc325142d 0x5bc18681f91702)))))) (q (q (q (q (q (w 0x4dc09c80bb005e 0x12341e78a9300f2 0x1ddc0038805031a 0x4640fa8c3f11ea) (w 0x2a0c1e741198002 0x6360008107091a 0x34432289d3125d 0xbc000884b03a2)) (q (w 0x4640c687f1064a 0x1ddc003880503ea 0x10bc0c6411991ea 0x464428418d820e) (w 0x283c2fb81428233 0x23d43bb4143864a 0xc940a3802e83eb 0x201408387f1028f))) (q (q (w 0x4425851f000e 0x7e604380cd026e 0x1fc20a3c51f028d 0xf140ad814703de) (w 0x27bc102848d187e 0x212c3d08ad903f2 0x7d400388050002 0x4dc46c8d04828f)) (q (w 0xc940b7802682b7 0x27bc3f88aab0b3a 0xbc0ad80d3020e 0x4640fa81470122) (w 0x44258007100a 0x23fc087807c804f 0x14c01986ad0fe2 0xc342a281170a36)))) (q (q (q (w 0x31c402885105e2 0x168c2eb802f09ba 0x4425884d1032 0x43e01387350352) (w 0x1cd400081b51095 0xc942e987768233 0x46401741478636 0x46608780d3004e)) (q (w 0x276c55b8ad90955 0x21420dac0010bae 0x2dc40241ef92b6 0x4643f881b5016f) (w 0x7bc0d4410f821e 0x201418b802f0b46 0x13240164119836a 0x2064017848b022e))) (q (q (w 0xbac000884b109a 0x214439a81190fe2 0xb406e81f283eb 0x51c51c87350eee) (w 0xa240e88a3f0a9a 0x214428d854503ea 0x4643f8859d09ba 0x6a20a3c0011096)) (q (w 0x151401785a30626 0x51c40281450bae 0x442581190fe2 0x28c4013810f07a6) (w 0x20fa013c0270e6a 0x466013810f94be 0x1fc435081c30f3d 0x1ba437180210c92))))) (q (q (q (q (w 0x3bc0e38275122e 0xb040d881bf001a 0x256c04881a908ca 0x4425884d1032) (w 0x1c402830d107e 0x464013802f10a2 0x86013883f14f6 0x1d5a013c13f0fe1)) (q (w 0x2d6410140218042 0x46617a81d101ba 0x23b208bc95b022d 0x226c35f833f18d2) (w 0x269c43a870b10ae 0x16842a2894f0316 0x20640dc85a50222 0x214c2ca854f109a))) (q (q (w 0x442585230042 0x201424b814505e6 0x1ab44cd81fe827f 0x121c1d484f30d6a) (w 0x62c064849f0612 0xa8406d815500fa 0x1694063859505ce 0x32628d84dd0a8a)) (q (w 0x21d4337845d0d41 0xccc022414789ba 0x13fc280821718da 0x153c35686bf0dde) (w 0x51a0aac5a50b2a 0x55443a80531642 0x15142d285950316 0xb020d8c51b09ba)))) (q (q (q (w 0x5aa0f9c2ad0556 0x1bbc0aa82670126 0x7cc0a386ad0d7e 0x1fc44c787770362) (w 0x151426e851b0192 0x2064063813f0b4a 0x47c52f883f109a 0x201424b81450a9e)) (q (w 0x214c000884b0b2a 0x1b2a049c02f0042 0x165448c889b04ce 0x24c0038734827f) (w 0xa840174093900a 0x21a42d2846d0ce2 0x442585950dee 0x844298093064e))) (q (q (w 0x126432f8672828b 0x51408f884d1032 0x1bdc43488670846 0x442585951336) (w 0x24c0108853064e 0x5bc113802e828b 0x24c01088530272 0x34c0a0802e828f)) (q (w 0x844298145028e 0x212c28e84dd0126 0xd450441418002 0x20fc3bb86050402) (w 0x41c07f81030f1a 0x401088530f42 0xd6049802f061a 0xb7c0e18d050ead))))))) (q (q (q (q (q (q (w 0x5043f88035026e 0x212c28e851f1066 0xbf201ac5190002 0xdfc2a283d707b6) (w 0x168c0d4883309ba 0x4425854f0bba 0x24c1b2802110a6 0x50631f87768207)) (q (w 0xd601a810310a1 0x40e0dc8b1b1191 0xbc01a81ef0125 0x214c1298850806b) (w 0xc34000884b0042 0xcb40a041458126 0x8442981450636 0xd404982e30fe2))) (q (q (w 0x2e2439a4035805e 0x844298327006a 0xc3401782a10126 0x5220a0c02f0126) (w 0x4940eb864111ee 0xd439a81410246 0x8442983270b32 0x2142091c02f0126)) (q (w 0xbc44268819022e 0xbc01a87350126 0x214a092c0011096 0x212c0498021033e) (w 0x49401988510002 0x43c09187f10126 0x4846134033806a 0xd6150832701c2)))) (q (q (q (w 0xcc02580470919 0x41c5d18a94808f 0x404263404b8002 0x12c3f8837b02ea) (w 0x2143898525050e 0xec425869b00fe 0x8442988330002 0x11c01980570126)) (q (w 0x2064467802e8097 0x234389828700ff 0x1b440d2884b0122 0x12c0238033010e) (w 0x386049802110a6 0x48616e82690391 0x3843f881238d66 0x21c36889ef034a))) (q (q (w 0x11c019804b0122 0x1b4408681228097 0x172070c001008e 0x1c4c017830d0372) (w 0x125c41980e10106 0x24c019804b0e6a 0x38403f87f081c3 0x214c04980011096)) (q (w 0x119408c407f8042 0x44258777005a 0x1cd4049803300ae 0xa8424f89468233) (w 0x464085802f0916 0xa1c38980830da2 0xc9c0e885a500fe 0x214c17a80e10fe2))))) (q (q (q (q (w 0x11c01980930042 0x442584971066 0x1a8a03fc04b0e6a 0x314c24f82dd0636) (w 0x165401a87f1021a 0x8442980011096 0x13402380890da2 0x24c1788033011e)) (q (w 0x20cc03f802f018e 0xc340258735092e 0x20fa01ac093005e 0xb7a023c0350926) (w 0x21c36880f90242 0xcc53d800100f6 0x11c39a8035107e 0x11cc5a686168097))) (q (q (w 0xba4502820b08de 0x29ea026c1d10a3e 0x1341438713011a 0x12c3f880011096) (w 0x8442980470e6a 0x20fc01980570126 0xd40874021806a 0xcc0488a7a808f)) (q (w 0x11c0108035107e 0xb7c0e386aa8043 0x1e404286d101f2 0x14741d7802100ae) (w 0x2142019c0011096 0x31dc34286a50d42 0xe7406981370176 0x212c010802908ae)))) (q (q (q (w 0x3412019c0330002 0xd609a813900f2 0x29c468280850275 0x32d43bb803501fa) (w 0xb8c15081630eae 0x201401987f1005e 0x212c41983af000e 0x7c400640338002)) (q (w 0x34c014404781de 0x13607880288097 0x148410b854f0a09 0x1fe17180e880f7) (w 0x21fc2a689af10d9 0x1a842a2869f147e 0x2bcc42988510a36 0xb5c13a80ff0eee))) (q (q (w 0x3bc02384dd038e 0xdc22b80d3001a 0x14302839b0a16 0x1c402846b0042) (w 0x244000884b0b36 0x104a002c0330352 0x24400081c31466 0x24420940378352)) (q (w 0xdc02380550352 0x6a40488001001a 0x1543ff8048801b 0x42098a59040e) (w 0x1400681a90122 0x2da002c46b0066 0x712002c005000e 0x9844b6400d8a9e)))))) (q (q (q (q (q (w 0x2bba019c279175e 0xca414d40378612 0x128c1518b4913c6 0x37c2ac80eb018e) (w 0x32444fd4047861a 0x152c2d58c1b054a 0x18e448c86a50d0e 0x240c16183a30c66)) (q (w 0x166c26e851f0372 0x275c62a405588ae 0x20e2cd80e3076e 0x19603281b71289) (w 0x22a45ba8263053d 0x165426e89ff0b72 0x6fc27740878b4a 0xc442a58a610a96))) (q (q (w 0x1e4042869a8113 0x16002883e80f3 0x2b42042ca8507f9 0x2aac0f1408d838e) (w 0x3860c980b78122 0x24ea074c5b11875 0x3d402440eb8346 0x3ae0d1808f01d6)) (q (w 0x6641c481771845 0x16002873481df 0x3d609d80f700f1 0x1c8c0dc84670585) (w 0xf3a07bc875061a 0x30a027c04f0506 0xe8c08e40c38546 0x3f647b8c9e81f3)))) (q (q (q (w 0x42e2618ad90021 0x1dfa086c10703d5 0x1de2087c73d032a 0x43c03a8737032a) (w 0x2e2087c49f061a 0x175425a84d104ca 0x4662ea8abc8173 0x476178825d02d1)) (q (w 0x67a015c02b0c65 0x102c3f881138226 0x20ca090c0011096 0x42a091c73502fe) (w 0x123c12a869b074a 0x3c38981230352 0x1fc40a488f70ca6 0x48442984c916b6))) (q (q (w 0x1cd41788cf3061a 0x42c01681168217 0x1cd4178885112b6 0x44258819109a) (w 0x25a432181dc805b 0x42e40c884d064e 0x74408588f510a5 0x5f408687f10b3a)) (q (w 0x4425846b02ae 0x194c47b80f68217 0xbbc000830d0d72 0x3de086818f0e26) (w 0x16740e884f1141d 0x42c3bb80f70fe2 0xd207bc0011096 0x56a080c17d0202))))) (q (q (q (q (w 0x41e083818d0122 0xb3c0b780d30069 0x14c329864106e2 0x167419288510a36) (w 0x41c3f882a105c6 0xb407b81010eee 0xb618680011096 0xd6224844f0021)) (q (w 0x17441d8b850e31 0x216467e873d0206 0xbbc18681b912b6 0x17600084b700a7) (w 0x1cf438f832d1821 0x31c087805281ef 0x3de177830d01ee 0x3dc080c95b10b1))) (q (q (w 0x74a07bc05d0002 0x230415e85c70b0a 0x194c48c88f7054e 0xa241bb80650ca2) (w 0x20b443081730a46 0x31c177878110ca 0x12d402941038e7e 0x17418680010206)) (q (w 0xb400080f70202 0x250c196876a80a7 0x1fe202ec2891822 0xbbc186805d029e) (w 0x4340008bbf0202 0x7440a1405d8326 0x1e0443287fb0b3a 0x1745df811910b6)))) (q (q (q (w 0x40298193021a 0xac2b44053805a 0x217439e87f9064e 0x1c1a015c0b5061a) (w 0x1fb401a8521023a 0x7ec10d405d84b2 0x153c205872900ba 0x55c23585950056)) (q (w 0x60c5a784b709a6 0xbc406380608057 0xac39b88590fe6 0x73a015c001169e) (w 0x194c44d88f70492 0x6440af80c30ca2 0x1dfc1788173065a 0xc344148cfd0e7a))) (q (q (w 0x8cc1b5811680bb 0xbc402c876f04a6 0xcb41294061861a 0x102c08a80610e3e) (w 0x64202ec30d00ba 0x21643bc82f10a8a 0x11ac015805d0e6e 0x114412c402b8002)) (q (w 0x194c007871b0d9a 0xbc43fd856911ee 0x219439f8b4f09a6 0xc3430d84b70306) (w 0x5cc08b885a801f 0x1cfc3c0886105e2 0x3c05c8865105a 0x72007c0010056)))))))) (q (q (q (q (q (w 0x33434d401d8122 0x1e409c813b020a 0x3c0c9801d0076 0x1d2a007c02d00a6) (w 0x1d7c02e840b0226 0x1d5c05c87590ec2 0xae007800108d6 0x1d45d9832d03ed)) (q (w 0x2c26e823704a6 0x1d6c3b0875f0b2a 0x1d5c05c830d0eb2 0x3c015811f0356) (w 0x22a007c46b0002 0x29c320402b833a 0x274c0188132805b 0x165431986391106))) (q (q (w 0x3c402403183a2 0x222c35780c08077 0x17618881e680a7 0xc2448c889b010d) (w 0xbcc3c8818b134e 0x212c40c884d0a46 0x2ca402240618002 0x2bc56d830901d2)) (q (w 0x26b450880750a36 0x1bc4379888b0d5e 0x2064426813d0dde 0x4425854f0b2a) (w 0x11616285a510a2 0x3cc42b833f1875 0x1ac444586bd0de6 0x13cc25381551232)))) (q (q (q (w 0x121c4c783a90eee 0x137428d85450112 0x21341628045093e 0x442585951032) (w 0x11642880610b4a 0x107420c887309e5 0x1f418488ed01b6 0x137428d85450112)) (q (w 0x1143f882e71266 0x33cc428854f0b4a 0x213440c87351096 0x2902022c0010076) (w 0x175c00085a3036a 0x1f613985d080c3 0x9a043c1a90b45 0x31c000884b00c2))) (q (q (w 0x179c19140278e6a 0x1474098871310a2 0x241ce80011096 0x1a240ac80b080c3) (w 0x1ddc51e85e101ae 0x19cc1fe8393024e 0x1ab427e82391172 0x29c32085fb0cca)) (q (w 0xa84173859d01f2 0x14741ce80610fe2 0x9c043883309ba 0x214c00b80c70eae) (w 0x213440c87351096 0x402288050126 0xcd44764027801e 0x11dc001819b0612))))) (q (q (w 0xa022c0dd07fa 0xff402284770622 0x4bc2bd400381ba 0x1bc145843f02e2) (w 0x23dc01b88ec808b 0x10842fd81b300c3 0x22603780c703d2 0x6dc2d88ae106bd)) (q (w 0x8342bb88ed0396 0x26b402e8037146e 0x17ec2ff88f713a6 0xff4296806f018e) (w 0xbb 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,231),(1,160630891242672288606809710979449637511174),(2,15034138648),(3,1581209),(4,163),(5,8301543779513636659224),(6,6267579038454410225365020440010805),(7,14428938293),(8,14631420108),(9,14362271799),(10,1153045213423575185),(11,17248559230),(12,1148541613528055960),(13,21103644626026187780689317257359564841),(14,7933005263191676231720),(15,60449501038489697494835225),(16,1835097),(17,508963386433118249),(18,1013428126947205273),(19,123159731961909),(20,56630687899670),(21,1013394038865403944),(22,11474338724744893210649),(23,52),(24,51344007465686460214930986561232511001),(25,911213333594123930694171615273),(26,123709689569425),(27,1387141124581662740),(28,504438346194690073),(29,123159732289589),(30,131407076245687),(31,9408852893623184015517),(32,963857185367072791),(33,77379554418021471375057053),(34,153825908842794726370348128893001204400145),(35,153825243904275802258618304079580469911577),(36,1044931881714384936),(37,83020040822857),(38,463918595274367007),(39,569519521055222926080761659551),(40,91819959591047),(41,38460411710526992186536067693709946807352121794600),(42,17614360250243054924073121179578474516),(44,314470925933212749247616901145),(45,17114603739),(46,3133408526302435886172545652071677754087907353),(47,32039744282049511516610585),(48,8458027271587563772338000246439956),(49,1720444884026351671),(50,2109519168511405015395447467048965),(51,8301935592680882348057),(56,1612350795918532687),(57,1153061707440169105),(58,572019281996005436),(59,7564070381167729320071),(60,84122438541352),(61,314472437459593292941881753638),(62,9445881510103006822543),(63,2576158205552777775641736742625333),(64,38387564200847578019323945),(65,2089306092920198375465342843650055),(66,34156065465173959791558705),(67,17181515816),(68,9683608105859910035411340021638883473970327396374),(70,886415545135228242131799433289),(71,110510650499112),(72,110511187370024),(74,25502941291),(75,15099961385),(76,7416487421928554045576),(77,7379562404179454894121),(78,314472436537184036610168594463),(79,229255758291004),(80,77379554359460933263442077),(81,3210048753788418170905),(82,106114751766568),(83,15385048468371318153241),(84,1030000268824805644656580304964),(85,7121303503895436451997),(86,314470019275912664308439752745),(87,4686022496006085263430),(89,38387564200847579227545673),(90,1491011),(91,7416415364334516117544),(92,17114603735),(94,38387564200826136401535001),(95,77379554359447735969308696),(98,486445390913790025),(100,4361032535711153205502433208737817),(103,869299743725125656),(104,11437445230550093045801),(106,15385093521410626093109),(112,8301940157310250983464),(115,34155401359870407353901073),(117,4706016738280661644627941843410984),(118,14362550358),(119,77379554359468629039489064),(121,7707617740913359772144672207970350),(122,5903674260050582601768),(125,9408852893621774704797),(126,15384877322239427846164),(132,255042247670922653255986462727),(134,968374535937302681),(136,572019281996005417),(139,2292174759633242376583514580844569),(141,195720318345289),(148,8302034742796016418873),(149,3911137632874790404126),(150,9445768917363543695560),(152,9445602261083559796881),(158,1720444884228038750),(159,8377167518912928885890822242582578),(165,1013431975708008608),(166,7416311780993062330500),(168,115465033918149040544563279),(169,7220800293624010394679364599365678),(174,8301940157310452342937),(176,28413003779744166194782233),(178,9408708775684919787665),(179,31133049917337439318515734),(180,84627500890423569485602833),(182,963870386418819095),(187,106114751782952),(191,508946894429790233),(194,15385070981971408494612),(195,19607897928538539447156311339269521416),(196,1008893184325640271),(208,14647043593583743614985),(209,106114751537192),(211,2089306092919866334079714331009055),(212,15638011944),(213,548888),(214,68625107374388230801298229227124613190),(215,34897589233779776067310530576057350097992923234357),(216,21103786607845173573234214491012792351),(221,38002844989234405781991613984824363281728458375193),(236,10846928735012546469894),(237,6845628440),(239,111225344855152483705151561),(240,633883637795498102418650144918),(242,3246955750535561814036),(244,10330505473189956755478),(246,108203546837467422681391177),(251,3911137632875260166174),(253,123709756268701),(260,1387138925356982297),(264,38387564200847579160322073),(267,1720444884228038718),(269,123709689569481),(278,7516782656),(280,4169455095903125192750),(282,107601777508084738211725376),(285,126033210225740365873717273),(287,108504339189589114307657748),(291,508963387641176081),(293,267426484172910318936398544964),(300,123709756727496),(301,446499316638704860130174583087850481582119),(312,1878063172926644277),(313,16040902799),(334,4564039870752610138754081379893312),(339,11363487115820214427673),(355,7084265880767993774144),(361,819741999438700567),(368,2576168111189302633407583976308806),(379,67962460577096589955951829604918042644),(382,34156213174255431224787012),(400,864776897945837609),(401,1030000268677159626225790165009),(405,520008286304297976298397268974193741545544),(416,869299743725289634),(417,869299742987010207),(430,224307687571522),(447,572019281995808833),(456,38386641791565406776238111),(463,3911061064534164914182),(474,7084198282787278888969),(476,38387564200847579093205057),(480,8560226112736668483719),(490,115154538245350163896475721),(506,2393557092557860778723448497274888),(510,224307486244930),(517,4685981958109330333749),(523,765085331731898899973743845420),(527,2576145825245727513674255190638600),(528,17281748935912820717339922856696512520),(545,4132548098606896791568),(589,108202919607636519910301769),(633,1612358493171146822),(673,314470925933212750347397169200),(676,2576145826152975204138546903777321),(694,56827052695601102729699516954838286358),(731,945824577910272770927453806636),(755,15385093521412169736212),(759,1878101108091347026),(774,3350817),(776,3252519),(781,140202833338525),(788,220459195547714),(798,115154169283418501283086356),(805,222658218803266),(819,1153027619761283232),(825,217710416478274),(828,140202833682592),(832,3800421132487614603289),(844,103366958002694580072947734),(845,9798992004),(856,3481959),(859,3449175),(875,900803498022150168),(879,123705863905344),(886,279807698323284295070182088724),(895,1657386790178791441),(907,693273020434064476669653205009),(929,103366404595866019574505497),(930,767558491468895913001538101270),(958,2089306092919866334079714331009046),(973,4685981960860659646512),(977,4169428064409085190180),(983,105562780344361),(984,38386604799000266645168153),(996,15384913353235671457817),(1008,292182262238096388205599514649),(1019,13208440776058034905161),(1033,900803498021822473),(1035,12618036865012607426579),(1037,4169428071556716175377),(1045,215420307399721715249061290004),(1058,15089828501747556081668),(1067,208914457518133),(1079,1148524020670759074),(1089,3383607),(1093,3416445),(1096,1013423729102028959),(1100,120410952949913),(1101,3383679),(1102,9445602248436826906727),(1105,314470925970209835031416348680),(1112,716156463525953590),(1114,17114661089),(1115,3121461),(1122,1013431975439179921),(1127,38387195099316973690331184),(1131,7932964725840985636894),(1137,108202919607636518030991401),(1138,314468810017979600957679714348),(1142,3911061060685136248876),(1144,9408852893621573304462),(1152,2924885),(1160,88521223381056),(1164,3383655),(1166,126033763628059828112760852),(1169,255042247670882127455470166036),(1174,557140121105158536195325837472),(1177,38387896242220013063675951),(1187,314473645684251975838515740710),(1192,3137879),(1193,67963718123630520544414784668303507460),(1197,62126769479721),(1205,126457259827241),(1208,109964048244800),(1209,1860056472676524094),(1218,9445602257235269116061),(1228,130870057148278909912268808),(1229,3547447),(1233,3547445),(1238,3481969),(1247,105565330546713),(1260,1785067471473744751977227037753366),(1261,1153061708312879287),(1263,17282053251296826103403107055718154262),(1272,208915397484604),(1279,4685972950910142726188),(1280,140752589160543),(1281,2576145825245727450618361171550216),(1283,1013410532143865992),(1286,1013428127551512736),(1288,1711434936193818669),(1295,186922815791124),(1311,2393604140929220610521119093817382),(1313,140752925032489),(1320,314472437459624835183314337840),(1322,111225344864159680946511889),(1323,89463204128348039935238152),(1326,125732122559049518329397256),(1329,89766579335431311577227305),(1332,14905541226988472623148),(1338,869298643609600157),(1340,1153045214363574432),(1355,106115154305174),(1356,1720444882482815007),(1360,126034501659950163855482900),(1361,77378373722804218773110941),(1362,869299739899117598),(1365,905311496569036933),(1372,963880278937100359),(1395,79169199677481),(1401,38386641791579701098307606),(1413,711652309847171095),(1416,9371765728147973546037),(1418,767558489956262898957153460249),(1419,905324141154082951),(1428,13208400238713585934383),(1430,487305287165304300059648064112083654426654),(1435,1035937878343753792),(1436,1029997546822997900654601773073),(1454,17281748935912820717348933904443293704),(1474,1013431975439212689),(1478,1711434935858372661),(1480,1153045210403168337),(1481,1022571721747150195846537224199),(1485,1035950524204638342),(1488,9445746389468392456351),(1501,2576145825245727513670405222178824),(1508,140202632290494),(1517,235851083227156),(1545,9445881514501254660255),(1546,140202833535135),(1549,2474746155116483258299711521964052),(1553,77379554359468629844836509),(1565,7464206541237527728224084374716460),(1568,123709957603409),(1590,7748791630851748451635522859499567),(1591,11437373172956055117849),(1592,103367843446410118131081241),(1595,1531272257321115668),(1599,87971199082632),(1604,208915397091373),(1614,12953329694),(1615,11363487114170745593876),(1628,1153061707239137463),(1638,262472003194705813433917751340),(1657,15033630741),(1661,633902377621617310846252474518),(1663,10470227989),(1667,1013398437381013534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2569932 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xe7428e80a714b9 0x24e000812c8117 0x1bbc3a9849704e1 0x1d7c3b08759027a) (w 0x22743bc40b18e3a 0xe7419140c18efe 0x442c87150bce 0x1ac38c40c3892e)) (q (w 0x35e24b889d0116 0x2455180a50681 0xb9c44e87f881b7 0x1ac04540d781ae) (w 0x30c06b871b1622 0x1cfa035c0c7092e 0x322045c737017e 0x1fb441a883d106e))) (q (q (w 0x2d4045806b1076 0x3bc26d843901b6 0x4405880150332 0x1464049849f0966) (w 0x176c04385a304b2 0x2401380b90002 0x2ca41ea80f2802b 0x1e6c05482fd0d5a)) (q (w 0x25c426e854504e2 0x20244008b37092e 0x20342a785950ffa 0x203c2d28001100e) (w 0x6c411f406b8172 0x34c46b84f302e2 0x324243848b0752 0x1ac5c287090252)))) (q (q (q (w 0x201c3fe8809018e 0x2e4407880d0002 0x1bc405e805280d7 0x12dc09e876d0dde) (w 0x1d342d2806b093e 0x201c40685950a9e 0x5440788090e56 0x9c05c8001001e)) (q (w 0x121c1f68092802b 0x9c2ed84d10b46 0x1d84088875880a7 0x1c74029849f0072) (w 0x3c00a80b90002 0x45214039804e 0x66426d8a790436 0x9c00a85db0072))) (q (q (w 0x1ebc2a286ec8073 0x201c2a78097170a 0x31c05c880f0002 0x442029c72b101a) (w 0x1d3404d8053093e 0xe44078807101a 0x2e4000800f002a 0x1c01d4015804e)) (q (w 0x4fc34f4027802a 0x743f382350542 0x16943a686df021a 0x76c406851b09ba) (w 0x1c05c880f023e 0xe6003874c803b 0x2264506892d009d 0xce43b684b7004a))))) (q (q (q (q (w 0x148c2a780ad0636 0x2444086880d0fce 0x2e4407801d0072 0x400381db004e) (w 0x240078015023e 0x56004886e801f 0x261200ec0090685 0x2453a40258012)) (q (w 0xe60048aa2804f 0x3ea01dc0090141 0x24098404f8012 0x1ae00480aa80a7) (w 0xfa045c00902c9 0x240f0403f8012 0x26e00480ee8127 0x308a050c00901d5))) (q (q (w 0x741c340098012 0x4d40658078803b 0x29400e40798272 0x26a00ec0250302) (w 0x26a054c19901b6 0x6b2035c01d00d6 0xebc2a78919011a 0x215c6368152811b)) (q (w 0x1a7c35e86f313e2 0x23425086b10dba 0x169410887f709ba 0x155c02e40ab8a8a) (w 0x17629681e90112 0x21141cf80e700c9 0xa2c02e80e301b2 0x14b445183fd018e)))) (q (q (q (w 0x26b40d7405d80de 0x17e42ff888b1136 0x1402032c5a50bf6 0x1b7448c8b9303b2) (w 0x226339861101e6 0x28fc35e825f12e5 0x894111827d1876 0x124c2a785a50112)) (q (w 0xdc19e82168113 0x1ba436e89a31136 0x18a432685a501e6 0xecc25082e0806f) (w 0xecc25080ae815b 0x1a44cc40af8b4a 0xbdc61d817b0d92 0x8941118279039a))) (q (q (w 0xff4291803700ca 0x4f201bc6290c16 0x115c2528c7112a2 0x1a344a940658926) (w 0x150c53480fd037a 0xaf41618085054a 0xc34178800d054e 0x192c2498457018e)) (q (w 0x1afc019400d87fa 0xbc43e440338c32 0x7444ef4085861a 0x9a058c2a105ca) (w 0x76012801d02ee 0x115c0c2868d0ad9 0x136c2578034804b 0xe7453140b989aa)))))) (q (q (q (q (q (w 0x202205ec52b14ae 0x1cfa05fc739000e 0x1f9a061c80f000e 0xf2064c729000e) (w 0xf64ed8cb9086a 0x1f2065c0ed0e65 0x2c2c47884bd06a2 0x1284118407d81a6)) (q (w 0x1ba409e80630b66 0xaf431989a31136 0x16942a782a11266 0x1534609876c80c7) (w 0x1d14471831b01e2 0x166c441891901a2 0x1c39e40d1812e 0x5fc41840d7901a))) (q (q (w 0x21e2ed808681b7 0x326064802303b5 0x75436381df11d9 0x2f6c2d883090622) (w 0xb9c07280a313b2 0xebc24984570542 0x1ab459640dd8a42 0x179c06280df0156)) (q (w 0x1d2c26e85450052 0x21c3a9852101ba 0x1d642cd875b0e9e 0x1c38e84930002) (w 0xcc03880f281cb 0x2a8431e85af0d5a 0x148c2a281b900aa 0x33fc24980e5012e)))) (q (q (q (w 0x3c3aa80070e3a 0x1d6c3a780010eb2 0x206c01586fa8067 0x1c74014839d01a6) (w 0xae000875902fe 0x1d8402ac0af0019 0x6a42d185d50016 0x3c3aa802b0ea6)) (q (w 0x1d6c3a780010eb2 0x1d5c019874d061a 0x1d7c01983210ebe 0x3d403c402b8eae) (w 0xd3c013403382fa 0x111c1e040278712 0x2f2203bc0770022 0x1c40040af8692))) (q (q (w 0xb940d340e58e62 0x176c04d40e78542 0x12841408ccc8137 0x204499854900f6) (w 0xebc0e8859b0b4a 0x2c2c003876c8103 0x39e150877d01ce 0x3a63b680070e3d)) (q (w 0x31da075c00f107d 0x115c063811b1202 0x3ac4258545092a 0x3c00288330002) (w 0x23941d982e081df 0xc442d2845711da 0x169403189330612 0x1f840c4800280c7))))) (q (q (q (q (w 0x9c045400385ce 0x5bc0b887130346 0x5c00e877710a6 0x5c00e87770006) (w 0xa84173810900c6 0x33cc42680211032 0x4425859b023e 0x146c044400388ae)) (q (w 0x2064250854509ba 0x284389859b109a 0x212c03287770692 0xc3f881a90002) (w 0x11f40698a96804f 0x9c09e86f10d6e 0x1fc422b859b0042 0x212c03287770006))) (q (q (w 0x5c01e40278002 0xc3f8802710a6 0x151401b40038002 0x19401182f30b36) (w 0x9e22b85a5015a 0x24c24f80d307e9 0x843bb8c9d015e 0xd2c000884b0b36)) (q (w 0x6cc0e68060806f 0x10845ae85fb0312 0x37c38b817107ea 0x1a4145803702ae) (w 0x214c00b80530e26 0x148c01187f1004e 0x33cc2cd800305e6 0x2064010884d100a)))) (q (q (q (w 0x408f80eb1096 0x3c00280ef0056 0xbc40b980468007 0x1694056800c802f) (w 0x1c41fe400d88ae 0x1ab40e080d912a6 0x3543d180250d1a 0xbc418685450a36)) (q (w 0x9600b84570b36 0x844268cf3001a 0x47c41f884b1032 0xe0018001001e) (w 0x2144001800f0009 0xd3c052803a8007 0xb458a4005802a 0x1dd4150801305ce))) (q (q (w 0x2a4035831b0fde 0x20c440185db0136 0x3c07688410e66 0x36001802b0002) (w 0x31bc32085270bcd 0x26c054831b0fe6 0x201c06384930bb6 0x5600081db106a)) (q (w 0x2d434685ef01b9 0x166c22b82c50e86 0x860638491075e 0x176c00e82d30051) (w 0xc00a80210fce 0x2a200ec00d0056 0x2ac40740218bb6 0x14842cd876d182a))))))) (q (q (q (q (q (q (w 0xb601087fd0922 0xb201bc0df0051 0x7401080371012 0xac001800d002a) (w 0xb62ed806a803b 0x1e401980cd058d 0x341c074802d0e56 0x1c0268728806f)) (q (w 0xec02687e68077 0xf602580788077 0xec010872b0dbe 0xc0068015006e) (w 0x1fb2006c01d0056 0x394400802100ce 0x36001802b001a 0x18c00ac019101d))) (q (q (w 0x20243fe87e7137e 0x31c08f8001100e 0x3404388030926 0x2e6a00ec00f0006) (w 0x23c5c283f900ee 0x1ff405680890e12 0x124c2cd84571012 0x146c26e8545058a)) (q (w 0x1db40fd821b0b4a 0x168c2ea880f00ca 0x200c00088070352 0xac00e8087001e) (w 0x294200ec00d0006 0x9d416a848309f6 0x1bc4024899b0d6e 0xce421c80510dee)))) (q (q (q (w 0x1a6c2a784a51532 0x31fc06182a107f2 0x17543f380d30132 0x38403c8aab0122) (w 0x1cac01b85a30dbe 0x201c22b859b003a 0x340d480871006 0xc0158001001e)) (q (w 0x21240278040801b 0x8240e88031030e 0x25c01582a10026 0x210442188150006) (w 0x4e007806f0002 0x280c02283ad03ed 0x10fc2ca854f14a2 0xfc13a87111092))) (q (q (w 0x4c3f7803900a6 0x125c03781990bb6 0x210c42088311006 0x25c015800f102a) (w 0x4006896b0006 0x17438a4013818e 0x1fcc01f805310b6 0x20d4403805f0bb6)) (q (w 0x404b881d10aa 0x124c491401d8926 0x1694056839e8063 0x304a01bc49308ae) (w 0x1fec55288f104e6 0x5b42ed8031006e 0x1fd406980d901be 0x3c34081670fce))))) (q (q (q (q (w 0x25c22b80830002 0x31c00684930006 0xec00f87ec8077 0xc0068013003a) (w 0x2eec37e401f8056 0x24c13a8349154a 0xb142ed803900a6 0x12f41ad8cfa8077)) (q (w 0x1db401b880f0baa 0x124c000803b1012 0x34c06c80df1a0e 0x20c03781670062) (w 0x31c249809708ae 0xfc013883c8063 0xc441b88111002 0x4c249801d003e))) (q (q (w 0x34001802b018e 0x2c403e80c28027 0x1c2ed87290102 0x2fc0d580970002) (w 0xfa200ec1db075e 0x198c21c8035076a 0x16c06884bd09b2 0x20436f80c30baa)) (q (w 0x743f3872b01ce 0xebc05f81ab012e 0x34c20f401d83b6 0x24c36b88130186) (w 0x176c0678053007e 0x76c07280070332 0x15c62083e8800f 0x129433180e9140e)))) (q (q (q (w 0xebc059808d093e 0x1b7c0ed859b0922 0x30c2ea8a42803f 0x74003872b003e) (w 0x4c06580e50922 0xac000800f12d6 0x2122003c00d0006 0x6642ed8679113a)) (q (w 0x400788411006 0x4e00380030056 0x6642ed8a0102c1 0x124c00088070fe6) (w 0x1dac5d08042803b 0x176c33c87fb00ca 0x7401187e70332 0x6e45508b38803b))) (q (q (w 0x9d438a85190a8a 0x176c01c80530b46 0x25c00088070332 0x8e03280c0803f) (w 0x6e406f80690841 0xd2401187810e36 0x14c13a86670012 0x6642ed803f0072)) (q (w 0x124c06380970002 0x31c01340098a46 0x1ff440480150926 0x31c00e801f0012) (w 0x1c006802b023e 0x30a004c0130006 0x6642ed803f113a 0x2c5c14e401383b6)))))) (q (q (q (q (q (w 0x324009872b0dbe 0xac00680070012 0x1ccc06d80078006 0x45a004c00f01da) (w 0x2054424867902de 0xbc400088411086 0x1c00780ed0e66 0xee2006c0030012)) (q (w 0x3402c837f0256 0x1ccc178800907a6 0x3b440a88431082 0x1c1868001001e) (w 0x40bf88348013 0x4e35681ec801b 0xe3c1ca88110476 0x20dc0c28012802b))) (q (q (w 0x5402a853b0a7e 0x4e06382f1061a 0x4c24980c70049 0x5fc4084013801a) (w 0x1484356849a802b 0x14f429f8837030a 0x3400a80130a76 0x2400382f1018e)) (q (w 0x1fcc07f8778801b 0x6ac2cb807f15e6 0x124439b885508ae 0x2e438a401381a6) (w 0x175404f86bf0dfe 0x64c03c801310b6 0xc340008737106a 0xcc06688b08027)))) (q (q (q (w 0x1ca43b5819300f2 0x9ec2b9825a802b 0x192c534807b06e6 0x25429086730c22) (w 0x29541ae860d02f2 0x198c35e8b8d1422 0x5404686510dba 0xebc248809d015a)) (q (w 0x6ac18683650a42 0x1694205859b08ae 0x4c186800b0a9e 0xc0038009001a) (w 0x91c37c40158056 0x1cfa00ec193032e 0x2e44125401f807a 0x151426e839d018a))) (q (q (w 0x175424883af0a42 0x34009801d003e 0xac00180070012 0xc006800b002a) (w 0xcaa006c007061a 0x6140a5868d0dde 0x22440fd85450022 0xf4c00087790306)) (q (w 0x152008c5970b6a 0xbc43d8877b0ede 0x127c03a4013861a 0x60c0fd821b09a6) (w 0xc343d880110026 0x124c063845705e2 0x5c30d87788023 0x440e885510b6))))) (q (q (q (q (w 0x20b401240138926 0x124c06385a30baa 0x22d443040138026 0x2c0d480110026) (w 0xac004800d07a6 0x256c003830d0006 0xb9c1c84007800e 0x8401687f90efe)) (q (w 0x25c0f240098926 0x124c06380090017 0x26a004c80d045a 0x219400585db000a) (w 0x31c116880d0012 0x6841f140058926 0x110c0718673073e 0x5a440b869902a2))) (q (q (w 0x17ec332868d0dde 0x20a455c883b010a 0x124c178845710ba 0x13ac1614009908e) (w 0x1bbc20b8185123a 0x306c15185b713fe 0x166c2d2830d09ba 0x22dc644400b88ae)) (q (w 0x134c24f800b193e 0x20a400481fb0436 0x1694000885910ba 0x1dfc0c18493018e) (w 0x14178830d0f62 0xac003800f108e 0x6ec50f40098006 0x13741ce80a70a3a)))) (q (q (q (w 0x216455c883b0146 0x124c06388290002 0x211c00282f1061a 0xc003802b001e) (w 0x141b2811f0032 0x2194015800f108e 0x1600180070012 0x26000802910b1)) (q (w 0xc9c05d882b0efd 0x1fe409d814d05c6 0x20ec05b80911556 0x1e406980d70012) (w 0xa441d40098e7a 0x34c00488650cf2 0x64c000885900f2 0x25ac00d40098e7a))) (q (q (w 0x216442e88291076 0x572005c0d70002 0x127c462400d8326 0xc9c467894715ce) (w 0x343fc82a103a2 0x442c85a50016 0x2404b873d1052 0x211c00280d7061a)) (q (w 0xc0158007001e 0x2b9c03680bc8003 0x19e4039883b0e32 0x25c00088650baa) (w 0x1cf418681930012 0x1c423800501ae 0xbc007802b0006 0x0)))))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h42 h46 h50 h62 h64 h92 h108 h120 h122 h124
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u110 := (R u46 Z2329 46)
  have u45 := (R u62 (R u46 (R u42 Z2335 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2341 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2346 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2348 42) 46) 62)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2569932 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4067,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1007,(R u101 Z1890 101),Z3437⟩,⟨Z179,Z1195,Z2195,Z3708⟩,⟨Z545,(R (R Z1496 u89 89) u125 125),Z2616,Z3899⟩,⟨Z806,Z1647,(R u57 Z2920 57),Z3980⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4091,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1041 u92 92),(R u37 Z1971 37),Z3515⟩,⟨(R Z296 u69 69),(R u57 Z1239 57),Z2399,Z3776⟩,⟨Z569,Z1557,Z2653,Z3920⟩,⟨Z823,(R u50 Z1728 50),(R u124 (R u122 Z3089 122) 124),(R Z4000 u48 48)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4126,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1077 21),(R (R Z2033 u38 38) u48 48),Z3574⟩,⟨(R u42 Z469 42),(R Z1313 u58 58),Z2421,Z3828⟩,⟨Z645,Z1580,(R u37 (R u21 Z2720 21) 37),(R Z3940 u14 14)⟩,⟨(R u50 Z903 50),Z1798,Z3237,Z4024⟩⟩,⟨⟨⟨Z151,Z4160,Z151,Z151⟩,(R u21 Z1142 21),(R u46 (R u42 Z2124 42) 46),Z3651⟩,⟨Z520,(R (R Z1393 u89 89) u123 123),(R u50 Z2545 50),Z3875⟩,⟨Z753,Z1603,Z2832,(R Z3960 u14 14)⟩,⟨Z969,Z1839,Z3321,(R Z4045 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4073,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1013,(R u101 Z1895 101),Z3470⟩,⟨Z183,Z1200,(R (R Z2218 u105 105) u108 108),Z3715⟩,⟨Z550,(R u62 Z1507 62),Z2627,Z3903⟩,⟨Z811,(R Z1657 u92 92),(R u57 Z2924 57),(R Z3984 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4095 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1985 101),Z3522⟩,⟨Z401,(R u57 Z1251 57),(R (R Z2404 u45 45) u48 48),Z3783⟩,⟨Z588,Z1561,(R u50 Z2660 50),Z3924⟩,⟨(R u21 (R u1 Z847 1) 21),Z1765,(R u57 Z3118 57),Z4007⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4132,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1083 21),Z2046,Z3579⟩,⟨(R u42 Z479 42),Z1352,Z2427,Z3832⟩,⟨(R Z665 u69 69),Z1585,(R u62 Z2768 62),(R (R Z3944 u14 14) u90 90)⟩,⟨Z941,Z1808,Z3257,Z4029⟩⟩,⟨⟨Z158,(R u85 Z1166 85),(R (R u42 Z2141 42) u58 58),Z3656⟩,⟨Z525,Z1399,(R u50 Z2557 50),Z3879⟩,⟨Z772,Z1611,(R Z2855 u120 120),(R Z3964 u90 90)⟩,⟨Z980,Z1843,Z3328,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4079,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1021,(R u101 (R Z1904 u69 69) 101),Z3501⟩,⟨Z187,Z1213,(R u42 Z2225 42),Z3721⟩,⟨Z556,(R u62 Z1518 62),(R (R Z2642 u113 113) u123 123),Z3908⟩,⟨Z815,(R u37 (R u1 Z1672 1) 37),(R u57 Z2928 57),Z3988⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4104,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1064 85),(R u101 Z1996 101),Z3547⟩,⟨Z429,Z1296,Z2412,Z3789⟩,⟨(R Z612 u92 92),Z1566,(R u124 Z2682 124),Z3928⟩,⟨Z883,Z1774,(R u62 (R u46 Z3178 46) 62),Z4015⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4137 u48 48) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1105 85),Z2055,Z3614⟩,⟨(R (R Z510 u90 90) u106 106),Z1365,(R (R Z2482 u108 108) u110 110),Z3840⟩,⟨(R Z720 u110 110),Z1589,Z2812,(R Z3948 u14 14)⟩,⟨Z945,Z1817,(R Z3261 u125 125),(R Z4035 u90 90)⟩⟩,⟨⟨Z164,(R u85 Z1170 85),Z2177,Z3663⟩,⟨Z531,Z1406,(R (R u50 Z2565 50) u58 58),Z3883⟩,⟨Z782,(R Z1629 u64 64),Z2866,Z3968⟩,⟨Z988,Z1863,Z3341,(R Z4056 u48 48)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4085 u48 48),Z35,Z35⟩,(R Z1036 u92 92),(R u37 Z1960 37),Z3509⟩,⟨Z287,Z1225,(R (R Z2248 u48 48) u60 60),Z3752⟩,⟨Z560,(R (R Z1551 u90 90) u126 126),Z2647,(R Z3914 u120 120)⟩,⟨Z819,(R u101 (R u65 Z1698 65) 101),(R u57 Z3012 57),Z3994⟩⟩,⟨⟨⟨Z88,Z4109,Z88,Z88⟩,(R u85 Z1069 85),Z2011,Z3568⟩,⟨(R (R Z455 u89 89) u105 105),Z1305,Z2416,Z3823⟩,⟨(R (R Z616 u92 92) u108 108),Z1572,Z2700,Z3934⟩,⟨(R u50 Z898 50),Z1787,(R Z3233 u64 64),Z4019⟩⟩,⟨⟨⟨Z146,(R Z4150 u120 120),Z146,Z146⟩,(R u21 Z1130 21),(R u57 (R u42 Z2074 42) 57),Z3619⟩,⟨Z516,(R (R Z1388 u89 89) u92 92),(R Z2486 u108 108),Z3866⟩,⟨Z725,Z1597,Z2816,(R Z3954 u14 14)⟩,⟨Z957,Z1822,Z3300,(R Z4040 u90 90)⟩⟩,⟨⟨Z175,Z1189,Z2191,Z3670⟩,⟨Z541,Z1470,Z2600,Z3895⟩,⟨(R (R Z799 u14 14) u48 48),Z1634,Z2882,Z3974⟩,⟨Z992,(R Z1869 u108 108),Z3432,(R Z4061 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4069,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1010,(R u101 Z1891 101),Z3439⟩,⟨Z180,Z1196,Z2196,Z3710⟩,⟨Z546,Z1500,Z2618,Z3900⟩,⟨Z807,(R Z1653 u92 92),(R u57 Z2921 57),Z3981⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4092,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1044 21),(R u37 Z1972 37),Z3517⟩,⟨Z331,(R u57 Z1242 57),Z2400,Z3778⟩,⟨Z572,Z1558,Z2654,Z3921⟩,⟨Z830,(R u50 (R u42 Z1732 42) 50),(R u124 (R (R (R Z3103 u92 92) u108 108) u123 123) 124),Z4003⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4127,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1078 21),(R (R Z2035 u38 38) u48 48),Z3575⟩,⟨Z473,(R Z1314 u58 58),Z2424,Z3829⟩,⟨Z647,Z1582,(R u101 (R u85 Z2742 85) 101),(R Z3941 u14 14)⟩,⟨Z921,Z1799,Z3245,(R Z4025 u48 48)⟩⟩,⟨⟨⟨Z154,Z4161,Z154,Z154⟩,(R u21 Z1144 21),(R u46 (R u42 Z2128 42) 46),Z3652⟩,⟨Z521,Z1395,(R u50 Z2548 50),Z3876⟩,⟨Z756,Z1605,Z2849,Z3961⟩,⟨Z970,Z1840,Z3322,(R (R Z4046 u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4074,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1014,(R u101 Z1896 101),Z3472⟩,⟨Z184,Z1201,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3716⟩,⟨Z551,Z1511,Z2630,Z3904⟩,⟨Z812,(R Z1658 u92 92),(R u57 Z2925 57),Z3985⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4096 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1060 85),(R u101 Z1986 101),Z3524⟩,⟨Z404,Z1289,(R (R Z2406 u45 45) u48 48),Z3784⟩,⟨Z589,Z1562,(R u50 Z2663 50),Z3925⟩,⟨(R u21 (R u1 Z849 1) 21),Z1770,(R u62 (R u46 Z3166 46) 62),Z4008⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4134 u48 48),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1085 21),Z2048,Z3596⟩,⟨Z486,Z1362,Z2434,Z3833⟩,⟨(R Z666 u69 69),Z1586,(R u62 (R u50 Z2771 50) 62),(R Z3945 u14 14)⟩,⟨Z942,Z1811,(R (R Z3258 u123 123) u125 125),(R Z4030 u120 120)⟩⟩,⟨⟨Z159,(R u85 Z1167 85),Z2170,Z3658⟩,⟨Z528,Z1400,(R u50 Z2560 50),Z3880⟩,⟨Z773,Z1614,(R Z2856 u120 120),Z3965⟩,⟨Z982,Z1844,Z3333,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4080,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1022,(R u101 Z1932 101),Z3505⟩,⟨Z190,Z1216,(R u42 Z2227 42),Z3722⟩,⟨Z557,Z1529,(R Z2643 u113 113),(R Z3909 u48 48)⟩,⟨Z816,(R u37 (R u1 Z1677 1) 37),(R (R u57 Z2929 57) u58 58),Z3989⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4105 u48 48),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1065 85),(R u101 Z1997 101),Z3563⟩,⟨(R u65 Z434 65),Z1299,Z2413,Z3791⟩,⟨(R Z613 u108 108),Z1569,Z2683,Z3930⟩,⟨Z894,Z1782,(R (R u62 (R Z3180 u58 58) 62) u64 64),Z4016⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4140 u48 48),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1107 85),(R Z2060 u120 120),Z3615⟩,⟨Z512,Z1366,(R (R Z2483 u108 108) u110 110),Z3841⟩,⟨(R Z721 u110 110),Z1591,Z2813,(R Z3949 u14 14)⟩,⟨Z946,Z1818,(R (R Z3263 u123 123) u125 125),(R Z4036 u90 90)⟩⟩,⟨⟨Z172,(R u85 Z1171 85),Z2179,Z3665⟩,⟨Z532,Z1408,(R (R u50 Z2566 50) u58 58),Z3884⟩,⟨Z783,(R Z1630 u64 64),Z2875,Z3969⟩,⟨Z989,(R Z1865 u108 108),Z3353,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4086 u48 48),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1037 u92 92),(R u37 Z1961 37),Z3510⟩,⟨Z288,(R Z1230 u120 120),(R u101 Z2317 101),Z3756⟩,⟨Z562,Z1553,(R u50 Z2648 50),Z3917⟩,⟨Z820,Z1712,(R u57 Z3013 57),Z3997⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4110 u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1073 85),Z2017,Z3569⟩,⟨Z459,(R Z1310 u58 58),Z2417,Z3824⟩,⟨(R (R Z617 u92 92) u108 108),Z1573,(R u37 (R u21 Z2710 21) 37),Z3935⟩,⟨(R u50 Z899 50),Z1788,(R Z3234 u64 64),Z4020⟩⟩,⟨⟨⟨Z148,Z4153,Z148,Z148⟩,(R u21 Z1131 21),(R u57 Z2080 57),Z3620⟩,⟨Z517,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R Z2487 u108 108) u110 110),Z3868⟩,⟨Z727,Z1598,Z2823,(R Z3955 u14 14)⟩,⟨Z959,Z1823,(R u124 Z3309 124),(R (R Z4041 u48 48) u90 90)⟩⟩,⟨⟨Z176,Z1191,Z2192,Z3680⟩,⟨Z542,(R u85 Z1475 85),Z2604,(R Z3896 u14 14)⟩,⟨(R (R Z801 u14 14) u48 48),Z1640,(R Z2884 u64 64),Z3975⟩,⟨Z994,(R Z1870 u108 108),Z3433,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4070 u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1011,(R u101 Z1892 101),Z3446⟩,⟨Z181,Z1197,Z2214,Z3712⟩,⟨Z547,Z1501,Z2619,(R Z3901 u90 90)⟩,⟨Z809,(R Z1654 u92 92),(R u57 Z2922 57),Z3982⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4093,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1050 21),(R u37 Z1974 37),Z3519⟩,⟨Z335,(R u57 Z1245 57),Z2401,Z3780⟩,⟨Z578,Z1559,Z2657,Z3922⟩,⟨(R u21 (R u1 Z836 1) 21),Z1751,(R u62 (R u57 Z3106 57) 62),Z4004⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4128,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1080 21),Z2042,Z3577⟩,⟨(R u42 Z474 42),Z1341,Z2425,Z3830⟩,⟨Z648,Z1583,(R u62 (R u50 Z2764 50) 62),(R Z3942 u14 14)⟩,⟨(R (R Z934 u90 90) u114 114),Z1800,Z3246,Z4027⟩⟩,⟨⟨⟨Z155,(R Z4164 u120 120),Z155,Z155⟩,(R u85 Z1156 85),(R u46 (R u42 Z2130 42) 46),Z3653⟩,⟨Z522,Z1396,(R u50 Z2551 50),Z3877⟩,⟨Z762,Z1606,Z2850,Z3962⟩,⟨Z971,Z1841,Z3325,(R Z4049 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4075 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1015,(R u101 Z1898 101),Z3475⟩,⟨Z185,Z1202,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3718⟩,⟨Z554,(R u62 Z1513 62),Z2639,Z3905⟩,⟨Z813,Z1659,(R u57 Z2926 57),Z3986⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4101,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1061 85),(R u101 Z1987 101),Z3525⟩,⟨Z405,Z1290,Z2409,Z3786⟩,⟨Z590,Z1563,Z2666,Z3926⟩,⟨(R u85 (R u65 Z862 65) 85),Z1771,(R u62 Z3167 62),(R Z4009 u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4135 u48 48),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1103 85),Z2050,Z3610⟩,⟨Z496,Z1363,Z2469,Z3835⟩,⟨(R Z670 u69 69),Z1587,Z2806,(R Z3946 u14 14)⟩,⟨Z943,Z1813,(R (R Z3259 u123 123) u125 125),Z4033⟩⟩,⟨⟨Z160,(R u85 Z1168 85),Z2171,Z3660⟩,⟨Z529,Z1402,(R (R u50 Z2562 50) u58 58),Z3881⟩,⟨Z775,Z1620,Z2862,Z3966⟩,⟨Z983,Z1850,Z3337,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4083,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1025,Z1958,Z3506⟩,⟨Z284,Z1219,Z2232,Z3724⟩,⟨Z558,Z1540,(R (R Z2644 u113 113) u123 123),Z3911⟩,⟨Z817,(R u37 (R u1 Z1678 1) 37),(R u57 Z3010 57),Z3991⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4107,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1066 85),(R u101 Z1998 101),Z3564⟩,⟨(R u65 Z437 65),Z1300,Z2414,Z3792⟩,⟨(R (R Z614 u92 92) u108 108),Z1570,(R u124 Z2693 124),(R Z3931 u48 48)⟩,⟨(R u50 Z896 50),Z1783,Z3211,(R Z4017 u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4148,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1110 85),(R Z2061 u120 120),Z3616⟩,⟨Z513,Z1367,(R (R Z2484 u108 108) u110 110),Z3854⟩,⟨(R Z723 u110 110),Z1592,Z2814,(R Z3951 u14 14)⟩,⟨Z954,Z1819,(R u124 Z3296 124),(R Z4037 u90 90)⟩⟩,⟨⟨Z173,Z1182,Z2187,Z3666⟩,⟨Z533,Z1411,(R (R u50 Z2567 50) u58 58),Z3885⟩,⟨Z785,(R Z1631 u64 64),(R Z2880 u64 64),Z3971⟩,⟨Z990,Z1867,Z3410,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4089,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1039 u92 92),(R u37 Z1969 37),Z3512⟩,⟨Z290,(R Z1231 u120 120),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3763⟩,⟨Z564,Z1554,(R u50 Z2650 50),(R Z3918 u14 14)⟩,⟨Z821,(R u50 (R u42 Z1726 42) 50),(R u57 Z3014 57),Z3998⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4113,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2021,Z3570⟩,⟨Z462,(R Z1311 u58 58),Z2418,Z3826⟩,⟨Z618,Z1574,(R u37 (R u21 Z2716 21) 37),(R Z3936 u120 120)⟩,⟨Z900,Z1796,(R Z3235 u64 64),Z4021⟩⟩,⟨⟨⟨Z149,(R Z4154 u120 120),Z149,Z149⟩,(R u21 Z1133 21),(R u42 Z2119 42),Z3642⟩,⟨Z518,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u57 (R u50 Z2490 50) 57),Z3873⟩,⟨Z734,Z1600,Z2824,(R Z3956 u14 14)⟩,⟨Z962,Z1828,(R (R Z3314 u120 120) u126 126),(R Z4043 u90 90)⟩⟩,⟨⟨Z177,Z1192,Z2193,Z3689⟩,⟨Z543,(R u85 Z1481 85),Z2613,Z3897⟩,⟨Z804,Z1641,(R Z2885 u64 64),Z3976⟩,⟨Z1000,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),Z3434,Z4065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4072,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1012,(R u101 Z1894 101),Z3467⟩,⟨Z182,Z1199,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3713⟩,⟨Z548,(R u62 Z1504 62),Z2626,Z3902⟩,⟨Z810,(R Z1655 u92 92),(R u57 Z2923 57),(R Z3983 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4094,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1052 21),Z1983,Z3521⟩,⟨(R Z352 u69 69),(R u57 Z1248 57),Z2402,Z3782⟩,⟨Z586,Z1560,(R u50 Z2659 50),(R Z3923 u90 90)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1763 u106 106) u114 114),(R u62 (R u57 Z3112 57) 62),Z4006⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4129 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1081 21),Z2044,Z3578⟩,⟨(R u42 Z475 42),Z1349,Z2426,Z3831⟩,⟨Z650,Z1584,(R u50 Z2766 50),(R Z3943 u14 14)⟩,⟨Z936,Z1801,Z3247,Z4028⟩⟩,⟨⟨Z156,(R u85 Z1159 85),(R u46 (R u42 Z2135 42) 46),Z3654⟩,⟨Z524,Z1397,(R u50 Z2554 50),Z3878⟩,⟨Z763,Z1608,(R Z2853 u120 120),Z3963⟩,⟨Z972,Z1842,Z3327,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4078,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1016,(R u101 Z1901 101),Z3500⟩,⟨Z186,Z1205,(R (R Z2221 u108 108) u123 123),Z3719⟩,⟨Z555,(R u62 Z1515 62),(R (R Z2641 u113 113) u123 123),Z3906⟩,⟨Z814,(R u37 (R u1 Z1666 1) 37),(R u57 Z2927 57),Z3987⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4102,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1062 85),(R u101 Z1995 101),Z3545⟩,⟨(R u1 Z408 1),Z1293,Z2411,Z3787⟩,⟨Z591,Z1565,(R u124 Z2681 124),Z3927⟩,⟨(R u85 (R u65 Z868 65) 85),Z1773,(R u62 (R u46 Z3168 46) 62),(R Z4010 u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4136 u48 48),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1104 85),Z2052,Z3613⟩,⟨(R (R Z509 u90 90) u106 106),Z1364,Z2471,Z3839⟩,⟨(R Z719 u110 110),Z1588,Z2811,(R Z3947 u14 14)⟩,⟨Z944,Z1814,(R (R Z3260 u123 123) u125 125),(R Z4034 u90 90)⟩⟩,⟨⟨Z161,(R u85 Z1169 85),Z2175,Z3661⟩,⟨Z530,Z1405,(R (R u50 Z2563 50) u58 58),Z3882⟩,⟨Z777,(R Z1628 u64 64),Z2863,Z3967⟩,⟨Z985,Z1854,Z3339,Z4055⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4084,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1034,(R u37 Z1959 37),Z3508⟩,⟨Z285,Z1222,(R u42 Z2238 42),Z3727⟩,⟨Z559,(R (R Z1548 u90 90) u126 126),(R (R Z2646 u113 113) u123 123),Z3913⟩,⟨Z818,(R u101 (R u65 Z1692 65) 101),(R u57 Z3011 57),Z3993⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4108,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1068 85),(R u101 Z2000 101),Z3566⟩,⟨(R u65 Z443 65),Z1302,Z2415,Z3820⟩,⟨(R (R Z615 u92 92) u108 108),Z1571,(R (R Z2696 u114 114) u120 120),Z3933⟩,⟨Z897,Z1785,(R Z3232 u64 64),Z4018⟩⟩,⟨⟨⟨Z141,Z4149,Z141,Z141⟩,Z1129,(R u57 (R u42 Z2067 42) 57),Z3618⟩,⟨Z515,Z1384,(R Z2485 u110 110),Z3861⟩,⟨Z724,Z1596,Z2815,(R (R Z3952 u14 14) u48 48)⟩,⟨Z956,Z1820,(R u124 Z3297 124),(R Z4038 u90 90)⟩⟩,⟨⟨Z174,Z1187,Z2188,Z3668⟩,⟨Z539,(R u21 Z1449 21),Z2594,Z3886⟩,⟨Z794,(R Z1632 u64 64),(R Z2881 u64 64),(R Z3972 u48 48)⟩,⟨Z991,(R Z1868 u108 108),Z3424,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4090,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1040 u92 92),(R u37 Z1970 37),Z3514⟩,⟨Z291,(R Z1232 u120 120),Z2382,Z3775⟩,⟨Z565,Z1556,(R u50 Z2651 50),Z3919⟩,⟨Z822,(R u42 Z1727 42),(R u57 Z3015 57),(R Z3999 u48 48)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4124 u48 48),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1076,Z2030,Z3572⟩,⟨(R u42 Z463 42),(R Z1312 u58 58),Z2420,Z3827⟩,⟨(R (R (R Z640 u5 5) u14 14) u45 45),Z1577,(R u37 (R u21 Z2719 21) 37),Z3939⟩,⟨(R u50 Z901 50),Z1797,(R Z3236 u64 64),Z4022⟩⟩,⟨⟨⟨Z150,(R Z4155 u120 120),Z150,Z150⟩,(R u21 Z1140 21),(R u46 (R u42 Z2122 42) 46),Z3645⟩,⟨Z519,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u50 Z2542 50),Z3874⟩,⟨Z747,Z1601,Z2829,(R (R Z3957 u14 14) u120 120)⟩,⟨Z967,Z1831,Z3319,(R Z4044 u90 90)⟩⟩,⟨⟨Z178,Z1193,Z2194,Z3707⟩,⟨Z544,(R u85 Z1487 85),Z2615,Z3898⟩,⟨Z805,Z1642,(R u57 Z2919 57),(R Z3977 u120 120)⟩,⟨Z1003,(R u101 Z1889 101),Z3436,Z4066⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
