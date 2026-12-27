import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2613037 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136354475212896) (lf 155653) (lf 155653)) (lf 132504104607919) (lf 69825364418639) (lf 3506487)) (node (lf 29139004465157) (lf 35738221977629) (lf 16712016041) (lf 3375481)) (node (lf 52231030431771) (lf 12027664488512300269574) (lf 1007667) (lf 126454441230366)) (node (lf 10920688686960707141640) (lf 132506252353741) (lf 141303956119745) (lf 105565330604086))) (node (node (node (lf 2483200005) (lf 136355548954736) (lf 2483200005) (lf 2483200005)) (lf 11363716799950764785700) (lf 1843297) (lf 3244363)) (node (lf 47830836371463) (lf 139100905971885) (lf 13429788191944845393964) (lf 3408255)) (node (lf 1843357) (lf 745549) (lf 2089143) (lf 1335363)) (node (lf 10994736881380318609442) (lf 5839052823) (lf 3547567) (lf 117660629778496))) (node (node (lf 1122313) (lf 1396149973036711958) (lf 15570862244) (lf 3318163)) (node (lf 1220745) (lf 69823216672799) (lf 69826438094895) (lf 136349106503696)) (node (lf 29140078370853) (lf 7315497029) (lf 14020088513050675216444) (lf 16912449571)) (node (lf 12684992677) (lf 122060556427418) (lf 3359007) (lf 15436636262))) (node (node (lf 112710479093893) (lf 16711622837) (lf 66527500754985) (lf 3260781)) (node (lf 981871590655615122) (lf 17248559281) (lf 13577312605488510795824) (lf 15771861020)) (node (lf 56628540137479) (lf 7449731087) (lf 1153061708313116862) (lf 136350717116456)) (node (lf 16040452263) (lf 139103322218701) (lf 3244331) (lf 16107044948)))) (node (node (node (node (lf 9518817198302440767492) (lf 15772467302) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 132504104607913) (lf 123710025195735) (lf 3350935)) (node (lf 10182981046450943836164) (lf 33538661785629) (lf 16175145129) (lf 3473785)) (node (lf 10671579287) (lf 14430036103) (lf 8389599349) (lf 138549069316126)) (node (lf 97318121824421) (lf 132506252353681) (lf 3162371) (lf 117659958689846))) (node (node (node (lf 7231862348606289805445) (lf 139654620758136) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11363716799950764670996) (lf 15101321425) (lf 3277139)) (node (lf 10671546515) (lf 1564735) (lf 139104396091597) (lf 85771570872336)) (node (lf 1843345) (lf 1794253) (lf 2039929) (lf 14362001443)) (node (lf 1433763) (lf 6510272597) (lf 3244303) (lf 15772155968))) (node (node (lf 9731907719) (lf 855785096552431766) (lf 57731273482279) (lf 3514795)) (node (lf 32437673631771) (lf 1581121) (lf 132507192058031) (lf 10469269532)) (node (lf 99517413531813) (lf 15906513101) (lf 140754468831452) (lf 98967321215016)) (node (lf 1433647) (lf 68725718605853) (lf 3195173) (lf 16107724912))) (node (node (lf 43432789811215) (lf 16711622825) (lf 1621361844068098088) (lf 3211631)) (node (lf 1286173) (lf 581699) (lf 141303419347121) (lf 139648446742556)) (node (lf 96218610196615) (lf 16040714439) (lf 141304358969585) (lf 105565196386356)) (node (lf 35737416622121) (lf 1008927827197264028) (lf 3457327) (lf 123159664394326)))) (node (node (node (node (lf 1204359) (lf 139653412798566) (lf 1204359) (lf 1204359)) (lf 8855234388183685070992) (lf 140202833862871) (lf 3473729)) (node (lf 10537312389) (lf 139101174472891) (lf 876643) (lf 3375485)) (node (lf 15100797085) (lf 15638077639) (lf 8389566517) (lf 12080021539)) (node (lf 6789194545579406164104) (lf 102157552558725185994768402) (lf 3252619) (lf 15772074038))) (node (node (lf 4764852231) (lf 846777897163456660) (lf 17248821457) (lf 3473751)) (node (lf 14429708439) (lf 35738356211743) (lf 9298240007368015970476) (lf 100065222246416)) (node (lf 1335331) (lf 1794243) (lf 8523849851) (lf 15435874339)) (node (lf 3288703013) (lf 189122443133012) (lf 3277079) (lf 139650862661696))) (node (node (lf 11342520453) (lf 12416639145) (lf 13208364209916567371814) (lf 3424615)) (node (lf 120407194837147) (lf 175926223028284) (lf 9372022478413690945710) (lf 100066027552796)) (node (lf 12148121765) (lf 15906611405) (lf 1153060608667254972) (lf 13087604776)) (node (lf 3154436111) (lf 53332555702301) (lf 3211559) (lf 16913031292))) (node (node (lf 1812111379) (lf 12819341499) (lf 15638257833) (lf 3375473)) (node (lf 10478164998020038606860) (lf 1630403) (lf 8892402629997261095088) (lf 98966650126366)) (node (lf 8486322024707362447522) (lf 53331750395921) (lf 141304224751857) (lf 117659824472116)) (node (lf 62126769446957) (lf 1826911) (lf 3424565) (lf 131955757547606)))) (node (node (node (node (lf 1597587) (lf 16912449643) (lf 1597587) (lf 1597587)) (lf 3959873587) (lf 140202833862815) (lf 3211591)) (node (lf 1237015) (lf 106115557138589) (lf 1941613) (lf 3506557)) (node (lf 15100797073) (lf 127556637982856) (lf 2040023) (lf 12885426211)) (node (lf 8560118009301034123400) (lf 102762974726246480931749908) (lf 3326211) (lf 139650191573046))) (node (node (lf 10134560903) (lf 103366241058964) (lf 15906414757) (lf 3211609)) (node (lf 100615985488019) (lf 34638576148511) (lf 69826572574799) (lf 117657408552976)) (node (lf 811043) (lf 6241787981) (lf 8523833403) (lf 16107044899)) (node (lf 7315365933) (lf 6241869907) (lf 3326235) (lf 14362894422))) (node (node (lf 1384585) (lf 12953526453) (lf 1071984270166769830) (lf 3260777)) (node (lf 120407194820755) (lf 12953575613) (lf 62129856716849) (lf 10469670940)) (node (lf 30239724216359) (lf 7449747535) (lf 1720444884832075838) (lf 126455112319016)) (node (lf 91277957943850287122137102) (lf 68725718491165) (lf 3457321) (lf 15033172052))) (node (node (lf 84672462880915) (lf 68723839311931) (lf 16712081641) (lf 3539313)) (node (lf 121506572230805) (lf 1613957) (lf 958563) (lf 13087522846)) (node (lf 26940786663461) (lf 16174948559) (lf 141304224686273) (lf 131953475846196)) (node (lf 62126769446929) (lf 69825498701903) (lf 3359031) (lf 126458870415456))))) (node (node (node (node (node (lf 548869) (lf 138553498501216) (lf 548869) (lf 548869)) (lf 106114751766697) (lf 69825364418591) (lf 3522871)) (node (lf 46732801187861) (lf 68723839311925) (lf 1908905) (lf 3408249)) (node (lf 10551960982613777399830) (lf 14430101703) (lf 811059) (lf 15771877406)) (node (lf 10920940892388331929636) (lf 16175079633) (lf 141303419248833) (lf 12214362166))) (node (node (node (lf 13221568645) (lf 138554572243056) (lf 13221568645) (lf 13221568645)) (lf 11363716799950764785684) (lf 53332690051153) (lf 3293515)) (node (lf 47832447049751) (lf 139100905971869) (lf 16980517101) (lf 3441023)) (node (lf 15100780689) (lf 12175328519692063703106) (lf 1892567) (lf 1597603)) (node (lf 1433773) (lf 52232641372183) (lf 3383707) (lf 123158187999296))) (node (node (lf 22541129293831) (lf 1396146124410372118) (lf 15839297700) (lf 3375457)) (node (lf 1515669) (lf 69823216607263) (lf 110620845065368920025317422) (lf 138548129792016)) (node (lf 29139809902597) (lf 7315628109) (lf 141304224653501) (lf 16912769148)) (node (lf 15906218149) (lf 1810525) (lf 3490079) (lf 876611))) (node (node (lf 112711552966797) (lf 12953526441) (lf 66528037642281) (lf 3309933)) (node (lf 981886983952629915) (lf 9445602264933595545776) (lf 13577312605488242360368) (lf 131951865233436)) (node (lf 88858040197222780681601030) (lf 14027448519) (lf 141304359002361) (lf 138549740404776)) (node (lf 16040583343) (lf 123709890863261) (lf 3260715) (lf 16643981396)))) (node (node (node (node (lf 1106053) (lf 131956831289446) (lf 1106053) (lf 1106053)) (lf 132503030800529) (lf 140202833862875) (lf 3375425)) (node (lf 10537312403) (lf 68723570810925) (lf 16712016041) (lf 3539321)) (node (lf 8191210140077751713934) (lf 15503777927) (lf 8121131093) (lf 139648580960286)) (node (lf 97318121824393) (lf 8855446076609906966672) (lf 3187075) (lf 123157516910646))) (node (node (node (lf 1543577607) (lf 139654889193596) (lf 1543577607) (lf 1543577607)) (lf 103916265447589) (lf 17248821471) (lf 3391829)) (node (lf 12282159251) (lf 35738356244535) (lf 139104396091565) (lf 86871082516496)) (node (lf 1843393) (lf 1925325) (lf 206716307144808) (lf 14362632278)) (node (lf 1925295) (lf 8120885333) (lf 3178773) (lf 131954281152576))) (node (node (lf 11342520455) (lf 101717107974313) (lf 61029942616103) (lf 3195235)) (node (lf 50029859676187) (lf 35738356260913) (lf 140203907735759) (lf 10940022812)) (node (lf 99517145063557) (lf 14832738501) (lf 140754468831420) (lf 100066832859176)) (node (lf 3288719399) (lf 53332555767885) (lf 3227941) (lf 16643981379))) (node (node (lf 9961593105863934074886) (lf 9150449853405433594024) (lf 16175145191) (lf 3244399)) (node (lf 33537051025429) (lf 680003) (lf 132507057660081) (lf 10603487262)) (node (lf 100616656707719) (lf 1712209) (lf 141304358969569) (lf 12080144436)) (node (lf 35737416622097) (lf 1135030266232520860) (lf 3211569) (lf 126458199326806)))) (node (node (node (node (lf 1335431) (lf 16108052592) (lf 1335431) (lf 1335431)) (lf 8855301943827497320592) (lf 123710025162911) (lf 3506497)) (node (lf 12147990677) (lf 103916399665309) (lf 1007723) (lf 3391869)) (node (lf 1302673) (lf 14027382921) (lf 7852433461) (lf 12080930868)) (node (lf 8560118009301034123428) (lf 6241820755) (lf 3260675) (lf 131953610063926))) (node (node (lf 2617434119) (lf 103366442524836) (lf 1153045214564942032) (lf 3490135)) (node (lf 12282159239) (lf 69823350956087) (lf 1957999) (lf 9664225296)) (node (lf 303139) (lf 1925339) (lf 8389615707) (lf 15436374118)) (node (lf 4094042157) (lf 189124053745748) (lf 3293463) (lf 688195))) (node (node (lf 1122437) (lf 136901614297257) (lf 13208337187768711561254) (lf 3457383)) (node (lf 102814874558611) (lf 1441187619047702576) (lf 1974385) (lf 105563585773596)) (node (lf 12148056197) (lf 15906480269) (lf 2089087) (lf 11274977320)) (node (lf 7449468967) (lf 68725987057693) (lf 3309863) (lf 17046683715))) (node (node (lf 10134659219) (lf 12685107355) (lf 136905372803303) (lf 3441009)) (node (lf 10478164998020038557708) (lf 1613893) (lf 9445818464107209818288) (lf 100066161770526)) (node (lf 8486285992611741450374) (lf 62128917192721) (lf 141304224751841) (lf 123157382692916)) (node (lf 35737416572945) (lf 69825498701915) (lf 3473717) (lf 136353804124246)))) (node (node (node (node (lf 873787397950718084) (lf 16913358972) (lf 873787397950718084) (lf 873787397950718084)) (lf 3691405331) (lf 122610245099679) (lf 3342663)) (node (lf 30238650327059) (lf 139101174472885) (lf 68727060930637) (lf 3539325)) (node (lf 15101075615) (lf 127557309087880) (lf 2039991) (lf 12886237248)) (node (lf 8560118009301034107016) (lf 1761367) (lf 3350935) (lf 12885450816))) (node (node (lf 11208302727) (lf 1499191) (lf 15839592644) (lf 3227993)) (node (lf 118208171532435) (lf 69823216705591) (lf 69826572574767) (lf 123154966773776)) (node (lf 1351843) (lf 7315529805) (lf 2072701) (lf 16107462768)) (node (lf 11879686309) (lf 8255168603) (lf 3440925) (lf 15033172035))) (node (node (lf 15944059559941) (lf 136902151184565) (lf 1908841) (lf 3309929)) (node (lf 120409073901723) (lf 12953559225) (lf 62129722499121) (lf 117658213859356)) (node (lf 30239321546759) (lf 6375989319) (lf 1720444884831944766) (lf 11275165736)) (node (lf 11879702695) (lf 139103322218715) (lf 3522857) (lf 15435874388))) (node (node (lf 1220629) (lf 33539064504349) (lf 1974505) (lf 3359091)) (node (lf 14832607389) (lf 13758931077) (lf 958515) (lf 10603888670)) (node (lf 57727112241189) (lf 132506252353743) (lf 141304224555201) (lf 136351522422836)) (node (lf 91880723694654925561987088) (lf 69825498701855) (lf 3408183) (lf 15033262176))))) (node (node (node (node (node (lf 286739) (lf 139653010145376) (lf 286739) (lf 286739)) (lf 132503030833321) (lf 69825364353055) (lf 3359035)) (node (lf 46732801122309) (lf 68723839311917) (lf 16712081641) (lf 3424633)) (node (lf 10551960982613777399822) (lf 15503843527) (lf 679987) (lf 131951999451166)) (node (lf 10920940888539839889416) (lf 15101206673) (lf 9482770506746634698944) (lf 13087719478))) (node (node (node (lf 11074183301) (lf 139654083887216) (lf 11074183301) (lf 11074183301)) (lf 11363716796102272647188) (lf 1585320401457348688) (lf 3342667)) (node (lf 47832446984199) (lf 7084401006900703232156) (lf 16175177933) (lf 3506559)) (node (lf 15101075613) (lf 1695949) (lf 1892535) (lf 688163)) (node (lf 1417379) (lf 12617996332616565440534) (lf 3178761) (lf 126456722931776))) (node (node (lf 22541129293829) (lf 1396149973036613654) (lf 1892455) (lf 3408225)) (node (lf 101165137297544) (lf 106115691405495) (lf 140203907735783) (lf 139647641436176)) (node (lf 10773096719422698307588) (lf 14027432133) (lf 141304224522429) (lf 17046683683)) (node (lf 15906349229) (lf 53332555817045) (lf 3522847) (lf 1925187))) (node (node (lf 918828892453732493) (lf 136902151184553) (lf 1621361844068098150) (lf 3342701)) (node (lf 981886983818403986) (lf 1597507) (lf 13577312604388730732592) (lf 136349911810076)) (node (lf 88859811084653856798556166) (lf 14966989007) (lf 141304359002353) (lf 139649252048936)) (node (lf 16040452239) (lf 139103322218653) (lf 3309867) (lf 16912449620)))) (node (node (node (node (lf 1335429) (lf 136354877866086) (lf 1335429) (lf 1335429)) (lf 7084346957107568115856) (lf 123710025195679) (lf 3408193)) (node (lf 12147925139) (lf 68723570810909) (lf 893035) (lf 3187075)) (node (lf 1302685) (lf 8486466157489704943750) (lf 8121131061) (lf 11274616867)) (node (lf 128104984289447) (lf 5839167571) (lf 3195139) (lf 126456051843126))) (node (node (lf 4764803079) (lf 101716973625493) (lf 141302345474257) (lf 3490133)) (node (lf 14429642899) (lf 69823350956091) (lf 132507057627309) (lf 10939924496)) (node (lf 15101075601) (lf 1695939) (lf 17249018041) (lf 15033172003)) (node (lf 1532067) (lf 8120967255) (lf 3211543) (lf 136352327729216))) (node (node (lf 1122439) (lf 12416639157) (lf 61029808365639) (lf 3359079)) (node (lf 10404369013426366930962) (lf 1441187619047702576) (lf 140203907735727) (lf 92369446043676)) (node (lf 12148088997) (lf 15906480325) (lf 140754468700348) (lf 105564391079976)) (node (lf 4228259887) (lf 68725987057749) (lf 3260709) (lf 16644595832))) (node (node (lf 14027202705) (lf 4228358203) (lf 16712016103) (lf 3285391)) (node (lf 51129237069845) (lf 811075) (lf 9445818464107210014928) (lf 10940039198)) (node (lf 127005875314855) (lf 62128917192783) (lf 141304358969537) (lf 13087703092)) (node (lf 62126769446959) (lf 1135028616763637916) (lf 3375413) (lf 14362173526)))) (node (node (node (node (lf 1597575) (lf 16643981419) (lf 1597575) (lf 1597575)) (lf 3691421747) (lf 140202833862863) (lf 3522881)) (node (lf 12147925125) (lf 139100906021045) (lf 1941739) (lf 3416479)) (node (lf 1581215) (lf 127557309087940) (lf 2089209) (lf 12214255651)) (node (lf 8560081976655523119240) (lf 5704933397) (lf 3293443) (lf 136351656640566))) (node (node (lf 4764917767) (lf 103366442524820) (lf 13060772241828601151522) (lf 3539287)) (node (lf 14429642887) (lf 69823350956079) (lf 69826572574823) (lf 13087408144)) (node (lf 319523) (lf 1053962173398220994) (lf 8389615675) (lf 1925155)) (node (lf 7315267629) (lf 1794139) (lf 3162395) (lf 1597524))) (node (node (lf 11342585993) (lf 16711622839) (lf 13208364209916567142438) (lf 3539303)) (node (lf 120407060603027) (lf 175926223028272) (lf 62129856946225) (lf 10469531676)) (node (lf 6641602578041397330052) (lf 8707854109071898083468) (lf 69827243663423) (lf 117659019165736)) (node (lf 4228243471) (lf 68725718556749) (lf 3375401) (lf 17047249022))) (node (node (lf 10403094675) (lf 1548349) (lf 16175145191) (lf 3457393)) (node (lf 10537361557) (lf 1679557) (lf 9445818463007429755056) (lf 105563719991326)) (node (lf 8486322024707295297670) (lf 12396716465226540220432) (lf 141304224751809) (lf 126455917625396)) (node (lf 62126769446953) (lf 69825498701911) (lf 3506485) (lf 138552827412566)))) (node (node (node (node (lf 1409359877) (lf 17046683755) (lf 1409359877) (lf 1409359877)) (lf 1482805) (lf 122609976598687) (lf 3162443)) (node (lf 47832446984211) (lf 139101174472877) (lf 68727060930605) (lf 3359103)) (node (lf 1286289) (lf 127557309071496) (lf 2089191) (lf 548899)) (node (lf 385069) (lf 6376054855) (lf 3416479) (lf 13087801408))) (node (node (lf 11208417415) (lf 11437260579116744491030) (lf 15839592612) (lf 3277145)) (node (lf 100615985488007) (lf 34638307647519) (lf 69826438291535) (lf 126453501706256)) (node (lf 1368227) (lf 5436448781) (lf 14020088513050675347548) (lf 16643981347)) (node (lf 12685025453) (lf 14967087323) (lf 3490077) (lf 15033983072))) (node (node (lf 24740957921293) (lf 12416622761) (lf 66528037642343) (lf 3342697)) (node (lf 120409073868947) (lf 12953559217) (lf 13577312605488510992464) (lf 123155772080156)) (node (lf 56628540153895) (lf 7449731143) (lf 1720444884026638398) (lf 15771959336)) (node (lf 12819243183) (lf 123709890977949) (lf 3162411) (lf 876628))) (node (node (lf 29139004465171) (lf 68723570860085) (lf 16175145129) (lf 3391859)) (node (lf 8117414155484147122316) (lf 1630279) (lf 1007715) (lf 117658348077086)) (node (lf 57727649128487) (lf 15101206733) (lf 141303956250849) (lf 138550545711156)) (node (lf 106114751783081) (lf 69825364451415) (lf 3424567) (lf 15772418144))))) (node (node (node (node (node (lf 548883) (lf 15435915366) (lf 548883) (lf 548883)) (lf 106114751733905) (lf 105784551419033653416149022) (lf 3391803)) (node (lf 10182836931262867980292) (lf 68723839311901) (lf 136905372803241) (lf 3449251)) (node (lf 10551960982613777367054) (lf 15503909063) (lf 13651140117477859147826) (lf 136350046027806)) (node (lf 10920940892388331929608) (lf 16174948497) (lf 9482770504547611443392) (lf 12214501430))) (node (node (node (lf 13221798021) (lf 138555109113976) (lf 13221798021) (lf 13221798021)) (lf 93091568025196665124454420) (lf 15101321437) (lf 3178833)) (node (lf 10256777031044682629126) (lf 9298023808194401632412) (lf 16175177901) (lf 3539327)) (node (lf 1581201) (lf 1679555) (lf 1761463) (lf 1335380)) (node (lf 1925293) (lf 122060220711062) (lf 3211529) (lf 12885778496))) (node (node (lf 1188959098322862084) (lf 11437260579116744491030) (lf 61029942616163) (lf 3490145)) (node (lf 1269787) (lf 106115691372719) (lf 132507192058063) (lf 86871887822876)) (node (lf 10773132750418740527108) (lf 14832771277) (lf 139104127525053) (lf 17046986878)) (node (lf 15906218125) (lf 68725718605909) (lf 3178789) (lf 16107044931))) (node (node (lf 25840603766799) (lf 16711688377) (lf 13282196226605860044840) (lf 3162479)) (node (lf 981886983952621714) (lf 565315) (lf 141303419363565) (lf 138548935098396)) (node (lf 100617059377319) (lf 16040730831) (lf 141304359002337) (lf 100067638165556)) (node (lf 1450033) (lf 139103053652125) (lf 3326251) (lf 17046683732)))) (node (node (node (node (lf 1597573) (lf 138553901154406) (lf 1597573) (lf 1597573)) (lf 8855301943827497320616) (lf 123710025162959) (lf 3440961)) (node (lf 99516339626131) (lf 106115557187765) (lf 909419) (lf 3219847)) (node (lf 10671595665) (lf 14027382981) (lf 8389566549) (lf 11275624488)) (node (lf 101716705222821) (lf 5704933395) (lf 3227907) (lf 12214689846))) (node (node (lf 1543626759) (lf 103915996881045) (lf 15101305041) (lf 3359063)) (node (lf 10671546503) (lf 35738356211759) (lf 16980484269) (lf 98965710602256)) (node (lf 1008911880251736208) (lf 1925327) (lf 140754200363192) (lf 15033720928)) (node (lf 1053944579064430754) (lf 8120967253) (lf 3227927) (lf 138551351017536))) (node (node (lf 11342520455) (lf 12953526455) (lf 13208364209916567371846) (lf 3408231)) (node (lf 87421711769747) (lf 1441187619047702576) (lf 132507191861423) (lf 98966515908636)) (node (lf 11342749829) (lf 13758931085) (lf 139104060407996) (lf 11274838056)) (node (lf 7449485359) (lf 53332555767837) (lf 3309861) (lf 16912449603))) (node (node (lf 1543675923) (lf 94905178124558541550665754) (lf 1908967) (lf 3342703)) (node (lf 10478164998020038606868) (lf 1614019) (lf 9445818464107210014896) (lf 92369580261406)) (node (lf 127004935774343) (lf 62128917192781) (lf 141304358904033) (lf 12080283700)) (node (lf 35737416605737) (lf 1135030266232406172) (lf 3391797) (lf 15772336214)))) (node (node (node (node (lf 1335443) (lf 16644923512) (lf 1335443) (lf 1335443)) (lf 3959857203) (lf 123710025097375) (lf 3547567)) (node (lf 810733704834072708) (lf 106115557138605) (lf 1958123) (lf 3441021)) (node (lf 1843359) (lf 114362498449544) (lf 2040039) (lf 12215148598)) (node (lf 8560118005452542083208) (lf 6241820693) (lf 3318163) (lf 138550679928886))) (node (node (lf 4765048839) (lf 101167217803412) (lf 15906709669) (lf 3178841)) (node (lf 14429905047) (lf 69823350956063) (lf 62129856897103) (lf 9664364560)) (node (lf 417827) (lf 1679437) (lf 8523833435) (lf 1925283)) (node (lf 7315234853) (lf 6376104027) (lf 3277083) (lf 14362001475))) (node (node (lf 1187977) (lf 106115288703145) (lf 13208364209366475784230) (lf 3178857)) (node (lf 120409073885339) (lf 175926223011888) (lf 62129856913457) (lf 13087506460)) (node (lf 1368103) (lf 6376005711) (lf 1720444884832075870) (lf 123156577386536)) (node (lf 7449468943) (lf 68725718556701) (lf 3424553) (lf 14362001492))) (node (node (lf 10403111059) (lf 35738222026805) (lf 15638257833) (lf 3482023)) (node (lf 12684861595) (lf 13758931077) (lf 1007733) (lf 10603749406)) (node (lf 1384489) (lf 15101206735) (lf 141304224686305) (lf 15772057652)) (node (lf 62125695639569) (lf 53332690001951) (lf 3522869) (lf 139652339056726)))) (node (node (node (node (lf 2483101701) (lf 17047576702) (lf 2483101701) (lf 2483101701)) (lf 11363464594523139899412) (lf 9371954918371161129118) (lf 3195211)) (node (lf 30238650327047) (lf 103915996946589) (lf 13429734148749316948012) (lf 3383707)) (node (lf 1581213) (lf 647245) (lf 2089175) (lf 1597475)) (node (lf 368675) (lf 6376054807) (lf 3514795) (lf 12885590080))) (node (node (lf 13356032135) (lf 1396149973036711974) (lf 129757942939812) (lf 3211615)) (node (lf 118208171532423) (lf 69823216672815) (lf 69826438291503) (lf 15771762704)) (node (lf 1351717) (lf 6241755205) (lf 14020088513050675347516) (lf 16644333688)) (node (lf 15906250925) (lf 14832853147) (lf 3522845) (lf 15435874371))) (node (node (lf 42333143965709) (lf 136901614280873) (lf 62129454243881) (lf 3178861)) (node (lf 837756402579759250) (lf 17248559289) (lf 13577312605488510992432) (lf 126454307012636)) (node (lf 56628540203047) (lf 7449862223) (lf 14093884496544365527102) (lf 131952670539816)) (node (lf 16040468655) (lf 139103053766813) (lf 3195179) (lf 1925204))) (node (node (lf 46732801122323) (lf 35738221977645) (lf 2040041) (lf 3252619)) (node (lf 1302559) (lf 56630687883271) (lf 1007699) (lf 123155906297886)) (node (lf 57727649128485) (lf 16174948557) (lf 141303956250817) (lf 139650057355316)) (node (lf 132503030849705) (lf 69825364451359) (lf 3473719) (lf 131956428636256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e4a416c2b105a1 0x1f62417c78d08ba 0x20ce3eb8831875a 0x20d61d783ab0fd1) (w 0x14c42ad48339066 0x156a41cc2c1106f 0x1a7c317483b89fe 0x17e634f85f88c5f)) (q (w 0x1a4a41ec3fb1071 0x1916322883f8d2a 0x3f61a7834b01f9 0x68415f8159047d) (w 0x16442e385e1028a 0x242c4858f0b16 0xd3e25a85588697 0x37a420c14d0471))) (q (q (w 0x90207ac0f500ea 0x21160518843842a 0x1a44423c69f0d39 0x14c420185410ab6) (w 0x2a4057801a9093 0x103c18183a68153 0x1eb4134874c9097 0x1f8425187e4909b)) (q (w 0x15d42b987a2909f 0x200c2c087ae90a3 0x984297885390a2 0x1a7434f868090ab) (w 0x2166130852e90af 0x122c297485b8fc6 0x15cc42fc26910bb 0x1dec3b987490efa)))) (q (q (q (w 0x17c434385ba90c3 0x218e34a860c8b77 0x14bc432c2671099 0x21a6347861e90cf) (w 0x213443282630ec1 0x19863368660909b 0x219609581150dfd 0x21ae34e869f0c85)) (q (w 0x19ee2d1867b0a0d 0x122c2b1c5630a5d 0x974130876090db 0x17c634385f090df) (w 0x1e8a438c45d09c5 0x45c37a487390ca 0x21ce439812b10eb 0x1d5c401886d1001))) (q (q (w 0x17e42f6486d900a 0x18aa43cc23f10ef 0x16ec113462b8d2a 0x168c2f6487b81e6) (w 0x191e32486468b47 0xb3443ec8630bdd 0x1a94323842490ff 0x1d24134877a9103)) (q (w 0xc241d3486f90de 0x2216159855a9107 0x182a443c25f10b9 0x159c2a648898d3e) (w 0x22361c1831a9117 0x1b1a447c50b0731 0x17e43054891823e 0x2256242852e9127))))) (q (q (q (q (w 0x6ba2d6c5ad014d 0x74411f42038406 0x85411241d183aa 0x8a427d821e83ab) (w 0x8a628c87f6843f 0x1a7c33848978a2a 0x226625185508ce3 0xb522cbc5970b65)) (q (w 0x167c2de45b39126 0x179432086228b3f 0x6a2dec1a10646 0xa6c2a6489b8612) (w 0x6842cd85e6913b 0x21e643c81d48bcf 0x227e36c811f0f3d 0x65a43cc21510f1))) (q (q (w 0x5ac12448a1807e 0x109443588389147 0x16be33f85ae90d7 0x229636c80930edd) (w 0xd1618c83450635 0x6a453c6950bdd 0x1e523e6c73f0f9a 0x17d2454c25104d2)) (q (w 0x1a72455c62d0c92 0x22b616a88899112 0x1da2316c6490c59 0x226a457c7730256) (w 0x4ac3cf489b85e2 0x1e82459c7d91163 0x22de3f488b58256 0x10a61d384290635)))) (q (q (q (w 0x22e6090811f0f45 0x1bfa45dc42b0a99 0x65a45ec121021a 0x1a1245fc13b027a) (w 0x230e30788c18d0e 0x231e16a88c58a56 0xe9a464c4091105 0x1a7c32648cb8826)) (q (w 0x14de29b855a8c9b 0x10ca466c4a309d9 0x17940d048cf87c2 0x1d5c13488008bcb) (w 0x19c6338869c91a3 0x234e25a855d10e2 0x10a618384770851 0xf0246ac36909a1))) (q (q (w 0x1be400d48d781aa 0x2d405686f98dda 0x2a437e48d98162 0x2a646c872b0f72) (w 0x66246dc5270e2d 0xb4246ec4890412 0x17c434b48df9126 0x1a5e343869691c3)) (q (w 0x1502471c8e10a81 0x15d43d048e587a6 0x239e14682810fea 0x23a609f84990879) (w 0x8f2475c1e705ad 0x8f6158882d1126 0xb42476c5f90d21 0x237c11f48ef8c16)))))) (q (q (q (q (q (w 0x23b411f48f18566 0x23b629882b30a82 0x1d9a479c2610edd 0x8fa47ac25504c2) (w 0x15b43f348f78566 0x218c349456d8f3e 0x23c247cc2d110c7 0x1ec06248fb8506)) (q (w 0x175c343860e91fb 0xd361a684b091ff 0x18d2480c60b05a9 0x240e30183a50b42) (w 0xa341e988e30441 0x21a433449058a22 0x17f2483c4c30646 0x8fc2fec6a30d0e))) (q (q (w 0x19fc2c749098ab6 0x12c2485c0090bc2 0x243621d84410386 0x175a487c2a1035d) (w 0xa5448745d78d0e 0x16743498540921f 0x244e10a82209223 0xf0248ac6930a7d)) (q (w 0x8fa068c0d107be 0x53421e4917842a 0x16662cd85989233 0x11040df84e90699) (w 0x97c0a6843d0336 0x166e3248632869b 0x245a319c5310a79 0x14c42a0491b8566)))) (q (q (q (w 0x247e1608908923b 0x1502490c53107f6 0x23e42a049238d22 0x21f643e82d0924b) (w 0x218c29f49278446 0x24ae24e853e9253 0x14fa48ac59d1229 0x163c00444d589aa)) (q (w 0xd0429e458f8b22 0x162c32f849e8683 0x176a2c8c3230c3a 0x168430145db8b42) (w 0x17da497c23f125b 0x242c0d045a18b42 0x17862f081a08bef 0xc8a485c503047d))) (q (q (w 0xa3c0d746218c42 0xa7c14981ae9263 0x19d633b8674853f 0x23da499c1c10469) (w 0x14042ad493590ee 0x162c2c48008926f 0x162e33b85d88b13 0x90a2ecc2b10489)) (q (w 0x13ec4924939842a 0x249629888f10566 0x150249dc8df122d 0x24fe111893d8a02) (w 0x16762ce85ef0d26 0x10f22dac68d0b69 0x17d449f41898312 0x14ba2f7c5110d32))))) (q (q (q (q (w 0xac448b469384d2 0x21f643e82208d33 0x21a619188690c7d 0x24c24a0c1f305ad) (w 0x54c11b4931852e 0x251643b82229287 0xb544a3c8930489 0x100c15b855a9293)) (q (w 0x253623f852e9297 0x10dc119494f8b02 0x1bca21bc52f0a96 0x6fc2a549518806) (w 0x254e25a8556837f 0x255606480cb0b79 0x1a8a338c67109c5 0x206c49849578d0e))) (q (q (w 0x12fc2de49598536 0x100c41c495b897a 0x91c28283a49073 0x91a318c5ff0c62) (w 0x1a8c2ff855f0a02 0x194432986870cee 0x257e27e844e92bb 0x18c24b0c3d70a81)) (q (w 0x18c616080a30806 0x185c2818603048d 0x20e44ae86a708a2 0x180e16080a30806) (w 0x1a7241cc29b086d 0x255c32845a38b46 0x194e33b86528d3b 0x25524abc4850fc1)))) (q (q (q (w 0xf5c424406780ce 0x22ac1cc495d851a 0x15f4239852e92c7 0x1a1634b868488e7) (w 0x142c3f246978a82 0x128c2a549658a12 0x1f8425a87da92cf 0x16662cc800892d3)) (q (w 0x3bc079805d12a9 0x25ae20483a692ab 0x180a4b6c411074d 0x11ec27a4603896a) (w 0x212615b884892df 0xb4c4b8c8890ab9 0x24cc11b4973896a 0x100c15b89729267))) (q (q (w 0x25de25a84de92eb 0xa1c1eb850f1091 0x185630b86149093 0x25e61c184750635) (w 0x236a328c6870ca1 0xa440d746878476 0x14444ae4291853a 0x236e0fb87aa853b)) (q (w 0x15622e2c6170b89 0xc2c4bc495d8a62 0x25ee14389408617 0x1b424bec5311295) (w 0x1b7a4bfc797050e 0x22b24c0c80f050e 0x20da456c97d056e 0x4f40b849838806))))))) (q (q (q (q (q (q (w 0x134624b84d082e3 0x5d2186c2f10619 0x4f40b94175827a 0x12c624a84b082e7) (w 0x23520aac13b02a9 0x15f444a48d5892e 0x128624684a0930b 0x58a24fc48d093d)) (q (w 0x4d40b24163826a 0xe46175839082cb 0x130a180c2e90601 0x124421a44c3891e) (w 0x5160998144886b 0x7520a3c133028d 0x14a443341d58a1a 0x21e6286887890cf))) (q (q (w 0x6fa2ecc0a30bb1 0x123c4ad41bf8542 0xd2e099834a92b7 0x222cac5950011) (w 0x164c004458d8b1a 0x164e2ee81a08013 0x6822eec5df0341 0x17a40ec41a18bc6)) (q (w 0x177e302826e83b3 0xc8a137c60704dd 0x187c19145e38c3a 0x181631183228bd3) (w 0xe42191c6250645 0x192c21a43918c52 0x141e33e8506886b 0x177a2e0c69f0b81)))) (q (q (q (w 0x1a5413745df8d3e 0x141e34a850684df 0x170a0ecc67703b1 0x185c2df45c38c92) (w 0x181e34686668b7f 0x178a2c9c68d0b25 0x1a3c2e445e38d1a 0x1636347858c8b93)) (q (w 0x17a22eec68f0bb9 0x1a3c21a45e98d1e 0x172e33f85ca886b 0x173230bc67f0c75) (w 0x19b432c45cd8cda 0x2633680088c3b 0x16520d0c66d0341 0x190430245958c82))) (q (q (w 0x16e630485b88c0b 0x6a196c32d0035 0x1c7c00d42ef85de 0xb96172801a8c13) (w 0x6a178c2f10035 0xcc400d4327864e 0x187e3a8801a8663 0x6a311c7b50035)) (q (w 0x1f4400d46258f3a 0x18ee3ea801a8c53 0x6a320c7c90035 0x1e1400d46498f72) (w 0x19663e0801a8c97 0x6a333c7bd0035 0x1ad400d466d8eda 0x6e36b801a8cef))))) (q (q (q (q (w 0xcd200cc0190669 0x3c19a467d8e46 0x5600a8334801f 0x182219ac7370cf9) (w 0x1c8417246098262 0x10d609c843485cb 0x188a30fc70f0c3d 0x1c6c31246238e4e)) (q (w 0x18a63a186288c4b 0x190231dc7470c75 0x1cac32446418e76 0x192e38b864a8c93) (w 0x199a32cc7330cb1 0x1c4c33646678e5e 0x19de35686768cdb 0xd3200dc6cb0035))) (q (q (w 0x231416b434d8902 0x211444982cc8cfb 0xadc463467f8562 0xc2e026830a8d1b) (w 0x1a3e14082830dcd 0x3c00a80190f99 0xbe418e4695902e 0x183234fc47b0706)) (q (w 0xa041eb82d70b3a 0x1f32356c0830a26 0x90235ac0b30156 0x211236bc2b10146) (w 0x230c16847178582 0x1c7e140867c8e37 0xadc38dc71b0a55 0xe0c244831a8e47)))) (q (q (q (w 0x1de425a87748e6f 0xadc15887988ea3 0x1e160fc88c68edb 0x8da3cec8c51059) (w 0xa1c367414b8296 0xdec21947b58506 0x40c03381068f73 0x19fa033c10700d2)) (q (w 0x2514422467f8502 0x14da3dec2b1042a 0xdbc191453787e6 0x7d416b436d86da) (w 0x4d409981828f83 0x34620d80d08f93 0x23c06780bb00f1 0x181433184a0811f))) (q (q (w 0x33e10d82408177 0x1572331c15d08a5 0x18923e8c2c107f6 0x1f5600780150032) (w 0x90a462c501047d 0x2fc441494582b6 0x261e2e28102817f 0x1234249853f1031)) (q (w 0x262620e83a69033 0x15624c5c5350a81 0x23144c6c1cd039e 0x189a462c1cd0396) (w 0x114a1bac3750bc6 0x73411f46278a06 0x4d40998184931f 0x262e13c898a9323)))))) (q (q (q (q (q (w 0x264e019803508a5 0x25624cac0210309 0xe9a4acc29b0e86 0xfc41d349978132) (w 0x1f563d487d49333 0x2644ccc2fd1331 0x267629c85589337 0xbc24cfc6530d11)) (q (w 0x19bc26149a18032 0x3c00a86488cdf 0x61a4d1c7ef0032 0xb4247fc2d511fe) (w 0x183c16849a58c2a 0x26a64b882d4934f 0x26ae1f383df0d29 0x22124d6c69d0ab9))) (q (q (w 0x17e442382410a02 0x26c6423855a935f 0x26ce04c82fd074d 0x26d61bc837f0d29) (w 0xacc47cc8f91239 0x26e64968654936f 0x1812494c92905a1 0x15721f9c3f907e6)) (q (w 0x4ec11949bb8d4e 0x26fe1e68796937b 0x268618183091341 0x204c00c80150c81) (w 0x182c2fc82409383 0x26be15989ae9387 0x12602483870635 0x8e18d80230629)))) (q (q (q (w 0x236a480c9af1201 0x5744a448db83e6 0x271e0ae8182938b 0x26a24e4c5310aad) (w 0xc024e5c3fb056e 0x57c11f4037806e 0xa0c29f49cd855e 0xfbc19483ea939f)) (q (w 0x12142bf852e87d7 0x12161b8842487df 0x22ea4e8c5070d41 0x15dc2a44427884e) (w 0x3924e9c4a31177 0x129427a49d584e6 0x1916322842493af 0x20dc29889110d41))) (q (q (w 0x1392488c3d3051a 0x12d42ae49d986e6 0x27762ba883893b7 0x277e25381510879) (w 0x8fa4f0c38309e9 0x1e6a4f1c135026e 0x9843b549e584ce 0x27a61d487b293cf)) (q (w 0x1a4416784d50ab1 0x141c33d860d0d42 0xbb417582150506 0x1eea26ac2b30a62) (w 0x45c3dd49eb8752 0x261c31a49ed8752 0x1bdc0518403074a 0x31c17582e913da))))) (q (q (q (q (w 0x27aa4c3c7b30566 0x261c3cd87b30256 0x14643db85150fa6 0xebc3d949878f06) (w 0x27b604a82e493d7 0x27be4f5812b0f75 0x10ca4f8c9870f96 0xefc4e949f38706)) (q (w 0x1dac04a823893eb 0x1b541728281029e 0x210206bc0d701ba 0xa0406f876b00ea) (w 0x48c36a811901d2 0x1acc0fa874f01ae 0xacc168878505aa 0x1f1c1df888b0fa6))) (q (q (w 0x1f3c4f587bb13ea 0x46437b40d78c2a 0xb440fc82b10d66 0x1f1c06b82750cfa) (w 0x1f3c4f587bb13ea 0x148c3db40d78c2a 0x11743df87b30756 0x14ac06b868a81bb)) (q (w 0x1f3c4fa87c701ba 0x1eca06bc9eb0f76 0x1e0c06b80dd8a16 0x27c43cd89870f96) (w 0xacc33d88ee81af 0x10cc2b787d30a62 0xa0c10a82ed05d6 0x23be22e87849117)))) (q (q (q (w 0x1edc4fbc3ab0f65 0xa1c1eb88f893f3 0xacc4fdc1210daa 0xeac3db851f0fa6) (w 0x1f2c284879b0f66 0x261c4f880d70f06 0x27c64f587ba81af 0x35e4c387cb01ae)) (q (w 0x27f617281530471 0x854141867b1245 0x382491c2ed05d6 0x27fe09080e1822e) (w 0x148c3e388ef0f7d 0x1f3c21384330aee 0x1f4c00c89fb06fa 0x9cc158851f1096))) (q (q (w 0x38c35986f700ee 0x484094811713fe 0x109e3e287b30a16 0x27e2359c4a30a91) (w 0x1e0c3cd80d7084e 0x147c3db442793e2 0x3c17248ef8756 0x28061bd89fb8032)) (q (w 0x1eca1a3c7c5068e 0x27544fe4a0391de 0x88c455888e93ab 0xbac10a80830502) (w 0x1daa455c50b05ce 0x275636a88ab13aa 0x116c3db83030045 0x8e285852b0756)))))))) (q (q (q (q (q (q (q (w 0x164c4bc84bf0f7d 0x1edc2d5830300a6 0x15641d58087050a 0x211c447898b0a82) (w 0x1a0c340862b107e 0x3c29889230046 0x3a41f283e30f9e 0xbac3e282e513aa)) (q (w 0x1c00187c30e3a 0x1f4c15983c305ce 0xe28583471406 0x1f3c36a82871239) (w 0x212c00c83e107c6 0x1f1441f83ab0f6e 0x23e2003c50b0786 0xf8c3e786d5050e))) (q (q (w 0x1edc425801907c2 0x142c00180770756 0x280c3e982b30f66 0x27c421383c30f8a) (w 0xe06b87830f36 0x1d3c3df80590851 0xeac231845d0f6e 0x23bc3e940238a56)) (q (w 0x1dc0118683000e 0x8e17c8316800f 0x109c3d9800713fd 0x1f1c06b879b13e2) (w 0x22ac3b540038006 0xb9436a87b3012a 0x374001807501f2 0x1e0c3cd84270786)))) (q (q (q (w 0x1e1d587b68007 0x38a043c0830445 0x16406240dd822a 0xbb4174866281f3) (w 0xe4f78002868f 0x27b2213c3811401 0x10642b0442980ea 0x1f0e18383188e3b)) (q (w 0xea4477c5190f6d 0x275628a87d292f3 0xc3e589790f65 0x39c08880e492f3) (w 0xf942a640e584e6 0x3944f6c57301cf 0x35c4bc87bb01c2 0x2172070c0030f96))) (q (q (w 0x4ac1f440e584ca 0x3721a8c35101a6 0x15342a58351023e 0x27a43dd40dd8aea) (w 0x27be130823486a3 0x20c11185bb01dd 0x1dac10a82810a26 0xf9436a87b313de)) (q (w 0x31c1e189e90f76 0x15cc1a8407580ea 0x14643db80750a9a 0xd4203ac0dd0f36) (w 0xf0c1cc40dd822e 0x20c4b182228b77 0x1ecc17382eb0a26 0x37407b80e285cf))))) (q (q (q (q (w 0x38403a88ef04e6 0xc3e580d70f06 0x3761a3874e80eb 0x372070c9c305a1) (w 0xb5206ec45b090e 0x25e43dd496383e6 0x109e3e2842692f3 0x222a4f4c5311109)) (q (w 0x248c3e383c3084e 0x1dac213c51109aa 0x109a445c53104c2 0x48415344278a62) (w 0x10a44f7893304e6 0x14ba213c4270ed6 0x2112214c2670b02 0x1edc15880a31206))) (q (q (w 0xba420c84110dee 0x27a2491c3f105d6 0x248c3e9853113a2 0x85417682eb07e2) (w 0x222c4ea49238a22 0x222e130876b1246 0xc491c5150f95 0xd3c34e844e9267)) (q (w 0x274617682e9096a 0x27444fec5170f7d 0x24cc21387d29403 0x1f3c4bc888b0592) (w 0x35c00187cb00ea 0x14c450044278f06 0x10ac29749338f9e 0x25e4445893308b6)))) (q (q (q (w 0xacc06b80030f96 0x1e0c03a87cf084e 0x14bc06e87be8857 0x10ac3e3857d08e6) (w 0x14c444286a30ca2 0x1d43e789791116 0x1e0c06b80030f96 0x1f2c4ea842707e2)) (q (w 0x4ac3cd40038006 0x27f2001c9790006 0x1444283864f068e 0x96c3a7876b042a) (w 0x14c417682eb04ca 0x96c29740758f9e 0x37623687be81af 0xb52213c0b51105))) (q (q (w 0x117c4e8442b8562 0x220e15888de88e7 0x10f22e1c5c30c01 0x144426a488b8946) (w 0x24ce1f8843289ab 0x23da12dc25b1071 0x140441cc655125a 0xba425a847308ae)) (q (w 0x115e159815d05da 0x88a4bcc3f513d1 0x88a500c2150a22 0xb7c0624a038502) (w 0x261c4f587ca85bf 0x27de4fb87ca93d7 0x170e08185c30481 0xacc1a784f70a55)))))) (q (q (q (q (q (w 0x281e10a8506940b 0x1eda504c0b51191 0x27fa4fbca0913ee 0x27ac3dd89f70022) (w 0x88a001c003130e 0xbd418b4987842a 0x23403c431786fa 0x232400a49eb815a)) (q (w 0x544fd48c99096 0x1a0429549f78f8a 0x1a7e029869e93f7 0x2d418483171191) (w 0x1f140038317809a 0x267c29548c98f66 0x1efc3a7834713ff 0x142c22d846f0906))) (q (q (w 0x11021a3c7830f66 0xc4f582e502a6 0x1ecc00383471192 0xb944f58006868f) (w 0xc3d9834705f2 0x10241e040079192 0x102420789f685cb 0x232615982ce868f)) (q (w 0x4ac36a88ab0f35 0x14c01148ab8242 0x28261bb89f68047 0x240c38b4a0b87b6) (w 0xa0449347178146 0x1bdc36a82b11207 0x45c09083970f36 0x14343d988ab0256)))) (q (q (q (w 0x1e0c003876b042a 0x1464026830c800f 0x145c23f831d062a 0x1e6a455c32505ea) (w 0x1f4c3e787c709aa 0x15ac2b9857d0b02 0x24ae142892a941b 0x22ae00388ab0f95)) (q (w 0x854507c2b30481 0x1c28b87ca9423 0x1d3c22b89e49427 0x1e0c297826913cb) (w 0x284c3df80070f96 0x275600387cb13aa 0x248e3e980071245 0x275400384810f95))) (q (q (w 0x248c00387cb13ca 0x46c37b49e58f06 0x115c0ae879b0c62 0x21743a7463185d2) (w 0x279428c87b70c62 0x248c25a844f0ca6 0x1f2c3c182ed05d2 0x3744ea845b000e)) (q (w 0x37600387cb13aa 0x18c63e987170ded 0xbac174840b081a 0x1054318471787e2) (w 0xba438b89f7082e 0xd1c3db83f105d6 0x11e442c441793ce 0x1b5414082e68c63))))) (q (q (q (q (w 0x1f2c13381210f36 0x1dac10a83c3000e 0x105c21986310f06 0x1f2c45580dd0f8e) (w 0x1f1c44a8783000e 0x37600387cb01ba 0x8cc0e2c1c50961 0x1d3c12f814d087a)) (q (w 0x1f1c4e8847308b6 0xacc4fe87cf0a62 0x16043cd8a0d0ed6 0x22ac2be856b0fa6) (w 0x1f2c06e85730f06 0x1d43cd40dd800e 0x1f1c297845f08ae 0x1efc216838308fe))) (q (q (w 0x145428b83c10fa6 0x1c3e580030f06 0x374504853b01ba 0xc1e08a0880eb) (w 0x37403a87cf1416 0x9140ae89fc8007 0xb041d28635125a 0x10343e986f70146)) (q (w 0xd943db89f70816 0xba400183f1068e 0x1c3e5878305d6 0x217c3a7400381ba) (w 0x10c400387cb0006 0xe06e837d01ba 0x19d4270400786a2 0x376141822080eb)))) (q (q (q (w 0x23ba173c92d1375 0xa8c44c4007800e 0xbae151896685d3 0x27c20b7c16f032d) (w 0xe00387cb0006 0xe0c18e40078a4e 0xd4614082d0868f 0x27e20b6c16d032d)) (q (w 0x146c3e54007800e 0x2262003c003000e 0x15942a4440d8aee 0xca420f44178946) (w 0x53404682368653 0x3c00c8622885b 0x188a218c7df002a 0x17da22bc08d012a))) (q (q (w 0x273412182ab00de 0x5341194473847e 0x7f60fe82028bef 0x80e1a183b70645) (w 0x704013c02702a9 0x58a0e0c43d0876 0x58e227845303a6 0x166231ac4fb0481)) (q (w 0xb9236ac07f010a 0xdf400a42e587b6 0x3c4e046f786ee 0xa3447247179026) (w 0x25140a2476b8a62 0x17842ca85cb014a 0x4dc06e45cb8bca 0xacc2d940dd8266))))))) (q (q (q (q (q (q (w 0x1e0e1d487248b67 0x182c167479b8e52 0x37628880dc8f7f 0x1ce23e3c1170e59) (w 0xebc39247cf88f2 0x22661d587248fa7 0x12d422848ab8e52 0x23be143871a91cb)) (q (w 0x14aa491c50b0e49 0x1cb24ddc58b0d12 0x267c22849c18256 0x2540a5499f8a56) (w 0x254304414b8496 0xe0c2784609811a 0x23362bb88cc93a3 0x275639283af0e59))) (q (q (w 0x146c39e85271155 0x279e28c873c93cb 0x1cc24f8c735062d 0x14ac4fbc4610a46) (w 0x23dc2fc86811246 0x1cf4386851f0e8a 0x4dc09a826104ba 0x4ac38c89e50e2a)) (q (w 0x27de4fb870c93f3 0x8d437582750479 0x16406280990162 0x279438a8137026a) (w 0x27c44fb823d8c12 0x1826095871913f2 0x23dc4f8c51f0e89 0x27ea4fbc137026a)))) (q (q (q (w 0x18244fb89f98bf2 0x1c5409587191246 0x1f3a304c9e713ca 0x4e409a8451096a) (w 0x23dc38c47cf88b6 0x195449684370536 0x145c3a287310f9e 0x4d42b985150a5e)) (q (w 0x10de4f28715026e 0x10dc39e86091155 0x22ae44c873c886f 0x1824394843704c2) (w 0x182628a8744886f 0x248e09b813511ee 0x27524f3c5190e51 0x1e6a4fbc73d086e))) (q (q (w 0x10dc39689f70a32 0x1e6e3e9873c886f 0x25b23e9c9ad08a1 0x114c04c874505fa) (w 0x17e4326824311ee 0x25b609c8137026a 0x1c524d6c5fd0ab1 0x253c38c89e51246)) (q (w 0x1cc43e786089247 0x145c398446d88da 0x14bc2be8739096a 0x1d1429882b30ab2) (w 0x194c353846d0a2a 0x1c6449185ff125a 0x1d044f28715129e 0xe34283446d886e))))) (q (q (q (q (w 0x1f3e09c81370a1e 0x1ca2236c26108d9 0x11b439685190752 0x4d4472446d8e4a) (w 0xfd42ab48e58272 0x11b445549238a62 0x253e1d5873c9157 0x1424295896d0d01)) (q (w 0x11b439e84370e82 0x22ac39489e50e2a 0x1cd418b823c886f 0x1c3412e88ab0e52) (w 0x11b439e843708c2 0x11b439e873113aa 0x8f645587290a46 0x10de12b828f0bed))) (q (q (w 0x1cf439283af1381 0x8f611e871908da 0x37611e80dd0e21 0x1cc2236c4630a55) (w 0x145428b874511ca 0x25b648d87189157 0x1c644fbc91b0c11 0x4d43c1872d0852)) (q (w 0x253c23f823d0e22 0x14c430447838e4a 0x17ec3e783ab0e7a 0x1cf2304c7250f06) (w 0x182438a88990a36 0x79c13a82e28c13 0x278c3e482210552 0x4dc49685db0b42)))) (q (q (q (w 0x25b411e87110266 0x1c344558655125a 0x217422d87390e8a 0x4d429789850a2a) (w 0x1b2232ac23d0e22 0x884041827501ce 0x144c0998137044a 0x27da073c23d0e22)) (q (w 0x1c6407385ed0bf2 0x146c38a865504ce 0x4d41d4872d0ae6 0x253c11e87110a26) (w 0x182639286090e82 0x278232ac2b705a1 0x1a6c2a0478391d6 0x18244f347c98a62))) (q (q (w 0xbe402983188f9f 0x182429187289133 0x1d1432688e49157 0x1ca4295851f0d02) (w 0x8f4388850d0c12 0x1cf4455873108ba 0x27fc47248eb8f9e 0x117411e87110a1a)) (q (w 0x1c52472c7cf0e7a 0x4d404c80b70486 0x253e3048729026e 0x20c4b6c1210d91) (w 0x4cc112872513c3 0x1c443e7873d0a1a 0x1ce24f3c137047a 0xd9c26848eb91d6)))))) (q (q (q (q (q (w 0x12ac1b3c4ef09ea 0x4c416382c5035e 0x59c14842c58e6a 0x148416282e30492) (w 0x93c39a81310412 0x89402088fc8263 0x1a2c2ed85a11322 0x4c438684610a56)) (q (w 0x143409981370e62 0x93c475823d0e22 0x4c645587cf0e7a 0xb1616081150dd5) (w 0xb1e131807b01f1 0x45437582c113e1 0x4d4163887905c7 0x1ca411e87110266))) (q (q (w 0x1c543e7873d0c12 0xb8c39442c78262 0x27e448b42e38c12 0x1c3423082e30957) (w 0x1c544558731058e 0x1cf428681350262 0x4c611e87110f9e 0x1f3c39e89e713a9)) (q (w 0xb8e3e7879a858f 0x25b411e83510e21 0x229c30682e30e5a 0xb1e0988719058e) (w 0x1f1a268c5270e29 0xadc3758725075e 0x1c64163851f0e8a 0x1cf430487290262)))) (q (q (q (w 0x39c39241318f9e 0x1f3c39e89d5114e 0x39e098894f0bf6 0x147c394413188de) (w 0x2394163c7450c12 0x4c639c81310e62 0x1d04098847b01cd 0xe44330849e81cf)) (q (w 0x19ec1a183930772 0x4dc298891d0a7e 0x18240cf8139000a 0x1c4414184d30a1a) (w 0x168434d85ed047a 0x39c3e7873d01ba 0x16304872913e2 0x1c64098c2e31381))) (q (q (w 0x11742954005800a 0x1cc20cfc7310273 0x22ac0cf43919156 0x1c6406e88a70d06) (w 0x8f4388850d0262 0x1cf407380050e72 0x1a744a940058f9e 0x4d4162887881cf)) (q (w 0x1cf44f287150266 0x4c611e87110f9e 0x1c542fc82c513c5 0xb042e1419f93ca) (w 0x1bac04c80eb07f6 0x47c08a82df0d92 0x67c2f6822100b2 0x4ac396813100f6))))) (q (q (q (q (w 0x4cc09b89e50e2a 0x1411e87110a1a 0xe42098c7cf0e7a 0x1cb42bb873911ca) (w 0x229c06e874105c6 0x16002894f0bf6 0x1c941d781210e59 0x17b411082810d92)) (q (w 0x1c442868133026e 0x1c643e7873d047a 0x94407c40dd8262 0x3742fc88f70e2a) (w 0x1c6409b8135000a 0x1342002c07b0262 0x8942f685f911ee 0x4d40988719000a))) (q (q (w 0x18243948133026e 0x1c443e7873d0a1a 0xe42002c2c7047a 0x1c343e7873d08c2) (w 0x27841124005800a 0x14295868b0b42 0x143409981370e4a 0x8f438887cf0e7a)) (q (w 0x163e7873d13aa 0xbaa06ec2ed0869 0x123410141318aca 0x4d612e842c8267) (w 0x2ea09bc5110ed5 0x117450240bb891a 0x80e286871e833f 0xc8a11ec5111221)))) (q (q (q (w 0xba2162c3c50796 0x15c444a42c787ca 0xb8e485845085bf 0x65a0e6c1cf039a) (w 0x25a174c04b02d6 0x90a008c0110016 0x51a04bc09d0436 0xfdc3fb41478b8e)) (q (w 0xfd438542eb87f6 0x23ea175c2eb0dfa 0x6433b42ed842a 0xe4635f8015001e) (w 0x138a1c9c3e50a9d 0xb3a1dcc1cb03a6 0xfde15982151386 0x90411f8033014d))) (q (q (w 0xf401f83a6885b 0x134642b852a886b 0x912304c6710ab9 0x16f2330c2c10146) (w 0xff600283fd0802 0x2552257c4af0a91 0x144ad4671800a 0x162600285888cef)) (q (w 0x1632004c0050011 0x142cc458d800a 0x163e002858e8b33 0x17922cac0050b29) (w 0x1403345e5800a 0x179e00285e680cf 0x164a2f0c0050bc1 0x142ee4593800a))))))))) (q (q (q (q (q (q (q (q (w 0x68600281a08bbb 0x11ca2dec0050b79 0x1436a4473800a 0x1600285ca8d93) (w 0x172e24484a309e1 0x12e42f382c50849 0x73c24781f109b2 0x4bc04587cc89b3)) (q (w 0x66c1c3816b004a 0x208424485cb0332 0x16405b80c509b2 0x108416483a90fe6) (w 0x1e543f181e70966 0x14e441b80ff104e 0xadc2ae80070ab6 0x15c43f0402587f6))) (q (q (w 0x11c440644d98fca 0x11f441045cb92e6 0x2443e645cb8b96 0x2dc062812f0116) (w 0xea43f146d58fe6 0x13dc49b89268dd7 0x1c3615b83fb0ab6 0x208410586eb0da9)) (q (w 0x14940cd880d096a 0xba621080ff05d2 0x8ec17480250b95 0x191c09f855d0592) (w 0xadc1fd82d10c26 0x6440f385ca804b 0x1e5448d8157032e 0x17e409f83fb004a)))) (q (q (q (w 0x9615b82d10c16 0x172c25a888b1041 0x17842e981b102ca 0x27c0e9858f0b2a) (w 0x22a44d7891b00de 0x123c4138059004a 0x156c29c88370aba 0x8409f817707f6)) (q (w 0x1c34168860b0bf2 0x592012c007056e 0x74c22585950ba6 0x26bc48d806f013e) (w 0x1e1a174c5f907f6 0x20ca2e5c3af04a2 0x1e1c02c80c5016e 0xba42e583af0842))) (q (q (w 0x157400380250a56 0x1ec1fd855b09ee 0x2304305802102ee 0xadc38682d10c1e) (w 0x40c0178104804b 0x172e36480cd05d3 0x13dc01285f10441 0xadc1fd89370ab6)) (q (w 0x107a012c2b7134e 0xebc3a945f1877a 0x1f6a388c7610dab 0x245c3c383af0a4a) (w 0x14ac1d7846102f6 0x1bc04f834a82f7 0x1fcc2938795135e 0x1c440a0817b0dd6))))) (q (q (q (q (w 0x15742478937000e 0xfec2ad853909ee 0x230430585f9056e 0x229c11080210c1e) (w 0x24dc01282d10c1a 0xadc1fd855b09ee 0x14643fa40258e1a 0x1d520bdc7e50752)) (q (w 0x15c442e47158a32 0x1fc438fc2690e33 0x18f2392c7150a32 0x1ca61d984690c3a) (w 0xdbc1d986170c41 0x1bc03881028e5b 0x3342da85aa80e3 0xe9439245b58112))) (q (q (w 0x16241b781410062 0x123c41d85e30b26 0x842ad85390a6e 0x41c1b081d700e2) (w 0x178e1fd82b70aba 0x1aa398c5290765 0x163c2d4862106e2 0x18dc39883a50062)) (q (w 0x16d407684250bc6 0x40c08381d706c2 0x18bc010848f1076 0x14dc2e0817b00e2) (w 0x20dc2ad85390aba 0x58a018c2b707f6 0x1784261814108d2 0x61a035c66b091e)))) (q (q (q (w 0x171c081c14508ca 0x12fc0e781d30cae 0xdc4023806b033a 0x123c1ac836d0c42) (w 0x412035c6570b4a 0xf44076862106c2 0x16642e9806b084a 0xe84050858f0b2a)) (q (w 0x157424789370dae 0x156c29c84fd0a6e 0xfec03885ab0112 0x18dc1d98021056e) (w 0x73c081406b8a52 0x264a081c19d097e 0x178426181410e52 0x185c2e4861d0206))) (q (q (w 0x1cb41d986390c7a 0x16d4076842506b2 0xcc015802f020a 0x1ac30385890142) (w 0x14a427e848f0062 0x17e4038864d0042 0x14e42ae85370b82 0xbe15b83fb0ab6)) (q (w 0x41a018c1410e49 0x74c0eb81030056 0x16dc2e6861d0342 0x1ae24782e9019a) (w 0x169c0e980470205 0x16342f085cf0cb6 0xc4035858f0b2a 0x123c1fd836f06e2)))))) (q (q (q (q (q (w 0x16e42e540318a52 0x10941ac80310646 0xbc1d483970106 0x14e4010848f02f6) (w 0x157441b85370ab6 0xadc1fd85c100e2 0x184c2eb8647000e 0xadc168860b0c1e)) (q (w 0x24dc43e80250e1a 0xadc1fd855b09ee 0x122c02c819a804b 0xc64d286a6805f) (w 0x1692012c2b7004a 0x16542e7406b8b12 0xfd42ae4071828a 0x3c00a86668143))) (q (q (w 0x13b2066c7fd0032 0x1142076c4a906fe 0x26b448b41038a06 0x41e0af84bf057e) (w 0x884111802100e1 0x58e125823280e3 0x229c1eb8083127d 0x9344a1417b907e)) (q (w 0x71c03241a1812a 0xac44418240838f 0x144c140808683a7 0x204c104875c83af) (w 0xeac29189a285d3 0xd66199832f0656 0x125424b838309d9 0xdb61ac881686c3)))) (q (q (q (w 0x1f7a1b7c4950a95 0xece3f783718756 0x245a1b8c371102d 0x118417443d182ba) (w 0x14c41a742e988ba 0x20dc1ff867688cb 0x35c01345a58ab2 0x15fc23c843b087a)) (q (w 0x33206bc495034e 0xebc3ef457f875e 0x14aa2d4c0cd0b4f 0x15fa2dac5310d2e) (w 0xcbc195847b06c2 0x160c2bf45b78666 0x35c40b87df0b6e 0x35e199832f0656))) (q (q (w 0x142440d857b0b51 0xccc197832b0a56 0x16a62d388168b07 0x8442d4812d0ff9) (w 0x35e06b81ab034e 0x16f2096c3a90fbd 0x99c4a64211893a 0x35e06b82e1093b)) (q (w 0x35a0c3c15d030d 0x147c1d945a984c6 0x1fba2dbc515102e 0xb742a545b9875a) (w 0x160a16ec81b092a 0xdcc43886731182 0xba416e857b019a 0xcbc103839103ce))))) (q (q (q (q (w 0x207c25a832b0666 0x35c10488130b6e 0x15d442e42dd9036 0x16a440d82dd102e) (w 0x4941f642dd81ae 0xdac1b987fd0866 0x19d44a9887107e2 0xcac3408689108e)) (q (w 0x14c429d84b50666 0x205c28482e90a56 0x16a42db881f10ba 0x81c1c882091026) (w 0x35c1958333065e 0x35e17082dd03ce 0x49606b85171011 0x206c0d5895906dd))) (q (q (w 0x10f4013843a840f 0xb7624a81a7004f 0xdb2174c53112c1 0x35c40487df024a) (w 0x205c1ac87de81af 0x125448c41258a2e 0x211c49b823e8657 0x1a2c340892d0667)) (q (w 0xdb61d1824486b3 0x207a1c8c32b0eed 0x79c46483ed8a3e 0xfb22c1c0d70f52) (w 0x94412443ed8566 0xaa42c18791016e 0x35c3d481e7059e 0x1b841c9881a8b07)))) (q (q (q (w 0x125413a82810506 0x1b821c9c0d70f52 0x24741eb85a98242 0x15bc2bb881f1036) (w 0x14ac22e881306c2 0x1834307883f1182 0xebc3fe83930b06 0x1ddc28683b30fbe)) (q (w 0xd8609288090656 0xe4e1b08515102d 0x160e13b827f0bcd 0x58425e86c90265) (w 0x2214111853f123a 0x229c41f89170ab2 0x182c30685f9108e 0x144c1598215059e))) (q (q (w 0xa9a099c2830a62 0xa9e11982370126 0xea440d85730ff9 0x14643f787df0266) (w 0x146c0c787910a5e 0x207c1958777087a 0x12541b088170726 0x35c3d481e70f8a)) (q (w 0x1fba099c1251012 0x14643fe812d825a 0x83c297857d031f 0x98406b81ab034e) (w 0x15c18d436185ba 0xd8609983608727 0x24b40ae862711ed 0x1726340864d0d16))))))) (q (q (q (q (q (q (w 0xc0618085990c35 0x7c10d83a306ba 0x60c12285590056 0x27a40c388f70b92) (w 0x24b4298815d0566 0x1a04423868b0bb6 0xae23085090a56 0xac1aec5270f21)) (q (w 0xe2427685771036 0x83c24b8495041a 0x205c3fe81ab034e 0x2024099875d06c2) (w 0x79c06b87a9024a 0xd8440b83b30f8a 0xd842dc88168057 0x17241ae402b8056))) (q (q (w 0x494404875d08c2 0x4cc3d48361102e 0x1f7a015c02b01ae 0xbf41c9435d8a16) (w 0xe1c1ae852b0056 0x6ac0d3820f041a 0x2024099875d08c2 0x35c1b08817024a)) (q (w 0xd862c685ac8057 0x125c1c4856f09d9 0xfb416a4389892a 0xe4e06b87a903ce) (w 0x16e2023c06b008d 0x14843c8406b8726 0x14ac345861500d6 0x20243ae846106ba)))) (q (q (q (w 0x207c1c487fd024a 0x4cc106820f0056 0x1ae06b81ab034e 0x15a41aec38709d9) (w 0xac40f806b102e 0x69c099820d041e 0x35c24a81ab092e 0x5dc23d820e8057)) (q (w 0xac06b81ab034e 0x4ce04986e080d7 0xac03584830eb9 0x1ae14386e08057) (w 0xe9a1c4c0b70491 0x13dc48443938162 0xe8e1ac852b09f6 0x24b41b643b387e2))) (q (q (w 0xacc34585c906b2 0x80c1c8436d82ba 0x1ea40f3811d0dc2 0x494404845d01ae) (w 0x84c107802b031a 0x35c0d581a71026 0x83c23d8048841f 0xfc06b81a7041a)) (q (w 0xac09281ab02e6 0x1cdc01f830c81af 0xcbc3f783ad0ffa 0x35c0c5820f024a) (w 0x149c0ba41738056 0xebc3fe87370612 0x35c0c581730fbe 0xac09281ab041e))))) (q (q (q (q (w 0x12540c6818881af 0x146c0b841738056 0x49401581ab02e6 0x1efa015c0d7102e) (w 0xb7206bc5f903ea 0x14fa0b8c26904c2 0x5c429741738a62 0x16041d487fc82e3)) (q (w 0x14643f787df02e2 0x4b628c812c8313 0x62e0b88573031d 0x1c20c6c1f50eb9) (w 0xf44111824100de 0x246c4958161042a 0x24b429885110506 0x1a8441f86a70b42))) (q (q (w 0x6320c7c2b308ca 0x27ba0c6c2cf0656 0x1ddc13a82870266 0x202428d8791031e) (w 0x204c2b5881f0a2e 0x206c09687fd0afa 0x5c40c487a90316 0x63c3bb818d0f8a)) (q (w 0xacc23286a70c2a 0x145c28d88090f22 0x204c0c487a90f8a 0x1ff42b5881f0afa) (w 0x62c40d8171025a 0x4ce0ab891a825b 0x155a096c47f0259 0x197a0b8c3f9097a)))) (q (q (q (w 0xab44ce41898b26 0x6360fa82ce8317 0x20da0d3c53112a5 0x17420d5c50909a2) (w 0xce426e420d8bba 0x1a0c41f849b0a7a 0x592107c6890cea 0x257c1a74165841a)) (q (w 0xb760968370841b 0xb7616e85270fdd 0x81e40d857b040d 0x205c3c281290d7d) (w 0x15dc409432b825a 0x20b413a836f0656 0x1a2c30a81170e06 0xacc3ef850b0a56))) (q (q (w 0x4b440b82dd0f22 0x81c16ec7a91036 0x4840358654840f 0x18543d481170e06) (w 0x81c284852b0d16 0x1ae095812d102e 0x16a2103c2dd0ff9 0x1a0c14187df02f6)) (q (w 0x1ac3bb850d0a56 0x1ea409688170ffa 0xacc168406b840e 0x1ff4095806a840f) (w 0x1ac2db881e80d7 0x11744e8881280d7 0x205c0158495092e 0x1ac22d87fd025a)))))) (q (q (q (q (q (w 0xac09288088057 0x1ae0f982028057 0x254c092c4fd08a1 0x169c0154203896a) (w 0x882015c12d102e 0x1684167891702f2 0x16c2096c615125a 0x163a0bcc42d0012)) (q (w 0xd5c27142dd810a 0x15dc163432b86be 0xcbe251896e858f 0x1aaa00ec01d1329) (w 0xd2a19cc1170252 0x60a1a5c2150282 0xf1c310436f8366 0x11ec21f437187aa))) (q (q (w 0xf9436843918946 0x96411843e58f16 0x10b608b86c687db 0x12562bb85790f45) (w 0x1de224bc15d08a9 0x13b229ec7730aee 0x15dc3c9436986d2 0x11ac21d45578f16)) (q (w 0x27604e80ce8ad3 0x6ba067c1f509c9 0xac1a641af8056 0xa7e015829e869b) (w 0x24c2272c02b1219 0xac14845998056 0x169e015890e8523 0x52007c02b001d)))) (q (q (q (w 0xac00c40158056 0x16a601589a08033 0x7f218bc02b062d 0xac37b41fd8056) (w 0x14d410c867a8057 0x47c09586dc8a6b 0x16de007866c8b5b 0x16e600780190c95)) (q (w 0x16de00c80150b6d 0x187a2e5c0830b59 0x22422e6c00f0032 0x11c422045cf822a) (w 0x1c40d882ce88e3 0x9fc2f240718442 0xa1c36645d184ee 0x178e02c87368ba7))) (q (q (w 0x1b72303c4b30ac1 0x1aa2216c8bd085a 0x1aaa30bc10d0226 0x185e30b86c7023a) (w 0x228a0b1c14d02c5 0x244333461b8166 0x484369461d8116 0x77c2d346278256)) (q (w 0xdfc076854b09ea 0x5400d454b8952 0x1aa200dc00f0032 0x1732317c1210252) (w 0x542dc45cd802a 0x120c0fe819a8b73 0x6420fec14d086e 0xb3a21bc5a703ba))))) (q (q (q (q (w 0x12ec26f4637931a 0x2f405c87cc8c7b 0x58c11784368173 0x2343e6861b02d6) (w 0x209c0a586b501f2 0x1c1c02c873f1092 0xeac09086e5022e 0x52e2908828817b)) (q (w 0x1eb205ec3ab017a 0x200405e822f8256 0x2f61d4851b0756 0x1da442481210d9d) (w 0x145437884290efe 0x1dcc43081170916 0xeac1d480bd0ef6 0x92c3bd40bd82ee))) (q (q (w 0x2f61d580bd04a6 0x1642f184891141 0x20fc49e824684a7 0xb4c305860d0bf2) (w 0x55c0f382870562 0x7f40cb819b0f5a 0x1cfc1eb814d0906 0x28c09086e500b2)) (q (w 0xea440081170e0e 0x11dc0b742478f2a 0x76c2d385f682df 0x120c21bc1970336) (w 0x91c413814d08ef 0xeac39f80bd00b2 0x53402c8476848f 0x91c287882708ef)))) (q (q (q (w 0x14ba123c3ab0e7e 0x195e243861b8afa 0x8c6049829f0461 0x10f214fc6150cf1) (w 0x22fc21b465f8a86 0x122c02c8437829a 0x1641a6885c8cd7 0x1a5e2b9885c8ce7)) (q (w 0x91e123866b0ce5 0x5ba339c5010ab1 0xbd40e2404f809e 0x1aa6220816f887a) (w 0x53424589850466 0x84624d82108d57 0x6224dc6970d55 0x2582355c3dd07c6))) (q (q (w 0x20fc09086cf0f6a 0x145c3ba84650d42 0x1dfc3b485310566 0x145428787790852) (w 0x1dcc43086570916 0x91c3bd87670752 0x21bc05e81770756 0x10fa05ec1770756)) (q (w 0xfa2123c4a505ea 0x145441246bf877a 0xf6c1f085b68d93 0x18de15a86368b6f) (w 0xc3231ec1ed0c79 0xd8e18c831d06c6 0x120c0a782f9087d 0x18542d080708dc3)))))))) (q (q (q (q (q (q (q (w 0xbe40b683628def 0x94435a80b3029e 0x1b920b6c0590906 0x1ad604183638242) (w 0x5d2381c2f90881 0x66c0cb870d83b6 0xf541e385bc8e4b 0x6260c4849e8e53)) (q (w 0xa762d682c10539 0x75a24fc2690cad 0x85436b4657914e 0x195e32b85fa8e5b) (w 0x1cc60cc85f90265 0xb5239ac37309c5 0xf8434a473983f2 0x7e44ec473d87b6))) (q (q (w 0x1d1615b89da8e83 0x20023aec1f912e5 0x146c3c6476b822e 0x1e4604186e88eef) (w 0x1e321a5c1430695 0x144c503479b8a2e 0x116626384588f53 0x259a08dc11b0ddd)) (q (w 0x1eac0e0c4a30382 0x2134134826108be 0x1e9422d85290a5a 0x16445f44c78a2e) (w 0x1d64231880a8a5b 0xbe40a784708f7f 0x1934423820288e3 0x55c09f88788f8b)))) (q (q (q (w 0x1dac38347c78106 0x3cc02f86708f9f 0xcbe1c1832e8ce3 0x13ba182c30508b1) (w 0x133c27641db83b6 0x76e0f081da88b3 0xb440f0c889126d 0x702267c2b311e2)) (q (w 0x10f20e0c4790ae2 0xcbc3efc0270376 0x1fbe23d84a31002 0x10f23fec3df0a9d) (w 0x146c3c9480988d6 0x205e2ca85d09027 0xf9628d83e50a99 0x206e1e885fd13b5))) (q (q (w 0x75a40fc33b0175 0x1b7c3bb883b842a 0xa04159887e90af 0x1dde36f877710ae) (w 0x249a42bc1ed0ba1 0x19d406741e183c2 0x229c49b8222819f 0xb3c305860d108e)) (q (w 0x21fe43f822290e3 0x71a441c2150566 0x11ec12341c786a6 0xc1623a8304848f) (w 0x18ca017c269005d 0x15dc19743538a12 0x18ce2868986865f 0x25da236c50908d9))))) (q (q (q (q (w 0x11840c3489188ba 0x11e0038046830f 0x273a0fec25703f9 0x97423b42578a22) (w 0x5ee288817a88ef 0x732108c48d0421 0x97c24d41cd82be 0x5ee146817a8937)) (q (w 0x24ba44ac653092d 0x276c3e986a70a06 0x15c431847d3896a 0x228628d878a8c63) (w 0x1c2a451c5151009 0x1ba433f88ab822e 0x70441281f50242 0x14543b2877f0f32))) (q (q (w 0x228e1d488a30a36 0x16ea45ec4030e89 0x16ee220854d05e6 0x12d440d839d092d) (w 0x16ec2b887ff08be 0x88c1128275027e 0x17fc453862b0ca6 0x145c3fc83d10bf6)) (q (w 0x11fc3c582b3042a 0x1d5c3b985130a36 0x22f245fc3a9071a 0x27b245ec8450bfa) (w 0x7d43bb888304ea 0x1d643cd81c11016 0xf423bbc5130a36 0xa041f2479b90ee)))) (q (q (q (w 0x100c43843e584ea 0xf9408b86f30eda 0x15cc2a9881303ea 0x9d42dd43e58a36) (w 0x18ac1128223027e 0xf442fd85bb914e 0x7041f282b3042a 0x145c3bb8513071a)) (q (w 0x27b436643e58ae6 0x85449382750502 0x144c1f2874b0566 0x228c45f851b0752) (w 0x100c08b86f087cb 0x7043bc845f0fa6 0x1d9c3ba82b302ba 0x145c28d83e50e92))) (q (q (w 0x22521f2c8a3117e 0x11fc1f24777873a 0x204e24e87a287cb 0x11fc28a84290f61) (w 0xea41f288511026 0x90c1d0849690ef 0x16ec0ae85fb0c9e 0x11fc21445bb896a)) (q (w 0x1eaa44ac7810c9f 0x70428982150b76 0x219c26387a50ed2 0x22541c6852f0852) (w 0xea442888130a36 0xf9443b851708fe 0x9144dc849687cb 0xacc3e9839f073a)))))) (q (q (q (q (q (w 0x117c28d878b02ba 0x1fe431887ff096a 0xea428a88050a2e 0x131c23f8854898f) (w 0x131e1d4853b0eae 0x98426385731299 0x18c632684968b77 0xf921cec39d0c16)) (q (w 0xacc45e43e58b76 0x4ce09981988b77 0x220c2f681e70e61 0x43436e828103ae) (w 0x214410a85bb0dfe 0x122c42e80591142 0x145c43687f90ffe 0x218428982690e32))) (q (q (w 0x14ec1d483e502ee 0x1cc61f282690d2e 0x1cc4335c25f0cd5 0x169c4b343e587ca) (w 0x128c23d84ed03be 0x26e42294731865e 0x117c0c14453847e 0x215639f84769027)) (q (w 0x1fbe40085770fdd 0xadc438828106c5 0xe7c400876b0e0e 0x20840fa877b0a26) (w 0x1d841d488290fde 0x45c383487187ca 0x22561c1873090ef 0xea4400873f0aee)))) (q (q (q (w 0x1daa438c87107ca 0x2032451c3e50752 0x22f64d484b50a4a 0x1c1c15b80a30f2a) (w 0x21c441081f51146 0xf944148761073e 0xf941d487ee90e3 0x7cc09486c08fdf)) (q (w 0xe0c39887ee917f 0xea4400873f0aee 0x100c43b473187ca 0x20a415b88bc8fdf) (w 0x22f44808794917b 0x20a44518707056e 0x20840fa87ef07ca 0x20043b088710e62))) (q (q (w 0x8bc1f288290752 0x1cc61f283a91002 0x19fc3f7c5210f29 0x1b943b587070ef6) (w 0x4a436081f30242 0x2004398812b0f5a 0x19fe1f287610752 0x4fc11980c30471)) (q (w 0x17642ff858b0306 0x1474406815d08be 0x7cc38389671042 0x4ac3d681290d82) (w 0x21c62b385210f2a 0x574451c51d1019 0xb3430585f90bb2 0xac44388275117b))))) (q (q (q (q (w 0x7cc33f85210f2a 0x4a409586c10f5a 0x1d84398876b0e0e 0x19fe1f283a91002) (w 0xc320f0c1e105a1 0x1cdc1c184a306d2 0x1d7441085770906 0x3e40088525101a)) (q (w 0x1ef43ca88a902da 0x1eb420182b70502 0x4ac38386e50d82 0x144c08b81210252) (w 0xea4400839b0ef6 0xf94414867f00b2 0x19fc1f2873f08ee 0xa043de87ee82db))) (q (q (w 0x1dac383877b0a26 0x4ac3d681210dca 0xf941d4880102da 0x5b61f2867f10aa) (w 0xc363c580a30859 0x7d440285b30f15 0xc3450887ff0eae 0xc3640287730f16)) (q (w 0xc343d188530939 0x131c3b980830382 0x5b429d851b0752 0xcce2fc8332861b) (w 0xc341b4c3a91001 0x7741de8560861b 0x11ec2a584ef07d2 0x133409886b30946)))) (q (q (q (w 0x4c62b289670b4e 0xea41dec5151001 0x20c368430d861a 0x1e443bf43e58ece) (w 0x131e04186de87d3 0x20c369454b8eea 0x20c43045b38ed2 0xacc40d467f8d9a)) (q (w 0x17fc22f84b50eee 0x574041891b0dc6 0xb541ce87d28e63 0x1de43a8845f03ea) (w 0x152c0ae82b30e62 0x99c0e085b30cfe 0xfa428d894d07ca 0x5b4210853b0242))) (q (q (w 0x145418685730a2e 0xe74130894c873b 0x1daa1cec30d0ae6 0xf961ce830d0842) (w 0xc340b686b50ef5 0x225418643e9873a 0x152e1ce83e90e7e 0x9d446d82b11179)) (q (w 0x4ac43886c10f5a 0x1c1c29087950252 0x1b5c29287948b67 0x20342fc8847126e) (w 0x26a416a84b50c16 0x100c15b81f50cff 0x20842d98829045e 0xf9438383e90a96))))))) (q (q (q (q (q (q (w 0xf961ce8761061a 0x19fa1f4c125069d 0x45c3838403056e 0x20a441087ad03ea) (w 0xf942b385770af6 0xc36186839d0ec2 0xacc25f82e71399 0x22842dd842c85cf)) (q (w 0x21443ff886d0ff2 0x2184041885f0ae6 0x9a41d485170e32 0xc340bb816d0a76) (w 0x11a21cec30d0cd6 0x11dc3bd43e58cba 0x200409086e50106 0xc341ce873f0752))) (q (q (w 0x11843fc416d82da 0x11843af430d8eae 0x118c3ff439d88ba 0x133427644698eae) (w 0x4c44b383830b4e 0x5b2098c4a30aca 0x36c1e0416d8756 0x1336042881681b7)) (q (w 0x13b63bc845d0ee9 0x20122a5c0991421 0xb522b2c5770aca 0x10c22d9c2d110ae) (w 0x6ba2ddc3db07c2 0xa242f2465d83ba 0x85c111428984f6 0x9fc0f888828cd7)))) (q (q (q (w 0x8540a080048cff 0x62002c23b0006 0x16ac04446b591ae 0x2512044c0070b12) (w 0x179c33740a5814a 0x1f404085948b13 0x48436c42898512 0x19be14d89668b57)) (q (w 0x1c663c082810da1 0x1f12398c3790635 0x26f4389475182ba 0x1dae1cf88848ebb) (w 0x10da3bbc2c30ab9 0xbf422a44378906 0x1b7c22e86e288ab 0x1eac22e87a48fdf))) (q (q (w 0xad425f8558902f 0x46e08d874c90a3 0x215620180a3135d 0x22242bc1f11121) (w 0xacc3a5406f80de 0xa0c49448618eca 0x21c6342852a90db 0x12442478461133d)) (q (w 0x1fb4293878e8923 0xdc41e480888f1f 0xdc6003858f0c42 0x208a137c0c904dd) (w 0x1e1a44ac8030afa 0x20c49348a98d5a 0x9cc07b80de917b 0x153403bc10900ee))))) (q (q (q (q (w 0xb5414f84e08213 0x1e2425a81f90566 0x1e843f886b90fd6 0xe0c28c851b112e) (w 0x152424c836b0a2e 0xa9411580c491af 0x12bc139844101ea 0xc3c18883130a9a)) (q (w 0x45c1728109074e 0x4261ed81210866 0x4d43aa84630cf9 0x9d413980df054a) (w 0x1fc4164854d095e 0x5b4090850b07b6 0x1fc40fc83c10706 0x5b408b82c90212))) (q (q (w 0x37e1ed84330706 0x10840958109116d 0x42206fc16d01be 0xe1406f86b90256) (w 0x37e0b683db0866 0x235c2a682db1299 0x4243f942e5870a 0x37c0b6843305ca)) (q (w 0x284206fc3db0256 0x4263ca82150cae 0x3d2172c2810e45 0x216c15240f584e6) (w 0x1f8c23f894d05b6 0xc3e1ed84af0a9a 0x1d4c3088463019d 0x7e423b80cf85ae)))) (q (q (q (w 0x1adc16d879f054a 0x33a152c2750e4e 0x1adc3cf80f903f2 0x3d418782a50256) (w 0xf0403b827301ee 0xe143f0811706d6 0x10cc1c184af01be 0x152424c854d04ea)) (q (w 0x33e204807787b6 0x37e3b7816d0ee1 0x3d64d1816d0861 0x1dba07bc15d0955) (w 0x1572139c50b0a1a 0x18d2152c3f90972 0xacc47c82d11126 0x18943ce86f885b7))) (q (q (w 0xebc311430f8c96 0x1e240b687868623 0xe161d587a08627 0x17e446086350a55) (w 0x12821e0c60b0c1e 0x8d2250c5e70cca 0x87413a8287114a 0x12be4d8860a8957)) (q (w 0x9231ac2810049 0x5b43ec46578506 0x1be6291872a8ccb 0xa9a42dc3dd0669) (w 0x6b60d6813b034a 0x64c39280550425 0x4f409d8013034a 0x192a02ac4810352)))))) (q (q (q (q (q (w 0x4c00680170a36 0x6b40b68456827b 0x4ec0098261046e 0x1c20d2c5190e56) (w 0x246c04e83d102c2 0x1a6c30a892d0b42 0xacc29882150a7e 0x196428a8747027a)) (q (w 0x1d0c28882830a2e 0x11e421e84990946 0x1cac31287210276 0x1cfc0d2866d0a32) (w 0x1c600b800d0026 0x8ec222826900a9 0x156038873f027a 0x24b432986a707d1))) (q (q (w 0x5741e8845f0bfe 0x4f415980550c3e 0x6943368625096a 0x1cec00b800d0026) (w 0x18ea02ac73f00e2 0x5c39f80550a2a 0x1cca02ac013001a 0x15639f80550a2e)) (q (w 0x216a038c4a31011 0x13442ac413d87c6 0x188a0d2c5090a62 0x6a6009800d002e) (w 0x188a0d6c869080d 0x5c37c82138756 0xa9e3998013001a 0xfa602a83ab0e4d)))) (q (q (q (w 0xa9c2308117061d 0xc3e00680170026 0x142c18783af0e5d 0x484397430f84ea) (w 0xc3c30f46f9875e 0x4ec11c823704ba 0x3438980550352 0x1d7209dc0170026)) (q (w 0x30e0d4830f0186 0x1bb41d781170e5d 0x6a4285864b0f3a 0x4c00680170c4a) (w 0x1c3c12e875d04ea 0x14b2061c7130186 0x116c230870f04ba 0x4ec15387130186))) (q (q (w 0xfa4324868700aa 0x30e0098017001a 0x5c00685270c91 0x147c31d413b8026) (w 0x1fc0428178854f 0xacc1534085842a 0xb44009800d002e 0xfa409d864b0c92)) (q (w 0x4c00680170c4a 0xc3e37c86ca854f 0xa9c30688a703ae 0x192c10a81a90c4a) (w 0x3402a83e90276 0x4ee06180170026 0xc3a153c07f05b9 0x6a4061813b0502))))) (q (q (q (w 0x3400b862500aa 0xc4439740558026 0x4c00680170256 0x193c02a40c380aa) (w 0x4ee13383ee80ab 0x146439583a90c45 0x1cbc00b8013001a 0x36061873f00aa)) (q (w 0x272a00bc2bb1339 0xdc2274055896a 0x160407240c388a2 0xb7628586228353) (w 0x18ea187c0b11195 0x149c28f864b0566 0x85414180e087d3 0xc4618880cc8a5b))) (w 0x1a8c46082dd0a55 0x196422e89db05bb 0xfc428c85230f9a 0x312c51f0c76)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,421967749017621098016838501415330152333316),(3,67),(4,1805979735667294212),(6,163),(7,119860593524869),(8,98966516703367),(10,119860593524871),(11,1720444884026351671),(12,119860593524883),(13,981897982155915292),(14,10920940888539839766533),(17,13960265861),(18,4685909879624235917343),(19,1062977067489263784),(21,123709689569415),(23,136901010202788),(24,210560839303228),(27,1468220762757849127),(35,81073589989720068),(36,1085495066833854599),(39,1040432680335081607),(42,38387564200849226951163935),(51,389300641935232441916208542080267184160785),(53,36573843258872979710517265),(55,3099179117818564100100),(56,139104396042404),(58,15680241429891399680048),(59,1153060607929073883),(66,51509329334361160360861263422269071366),(67,93091568137790504300855325),(68,3099179116718851145732),(71,968373436358566035),(75,1396163716931960851),(78,1396163717401862163),(80,14093884489946423287870),(82,11437373169107428777991),(84,83021986971678),(92,9150409306713055330424),(93,37480722203628425615786028),(94,92914571714612),(95,122060220391559),(97,886463599641382996314285588558),(102,1008926177124515936),(103,1153060607929049303),(104,1139531116677685405),(107,11474383756343523115049),(109,999920078253678751),(110,26374619235),(111,139102583685172),(112,2398355985748178911254),(114,140754200043689),(115,13245334269153927553118),(118,9445872508952140120269),(122,1139530566855147724),(123,299616552193217522953412321321),(124,101166412382356),(126,7564052382712138514580),(129,13208364209916566986790),(131,4686022490505305563183),(132,5030488230267736517742854200860694),(141,1013402279430389790),(146,13208422760010325221414),(150,8782570580117619737042018246213673),(152,9408979020804317946018),(153,51512290811308670691255920481228218421),(154,12148088979),(155,14020097521897922011165),(156,1693419988130340967),(157,16712081601),(158,1013431426018992285),(162,1315075283132653572),(163,1747425245675167748),(165,136351723798648),(170,810742502202318980),(177,103366375415977),(178,262474118076930293647676858374),(182,16979255381),(183,9298240004616753750180),(184,14093884496543895789647),(185,14020097521899197530172),(186,1035927981531652230),(188,51509329287318229683920250671667920900),(189,1878069769794920477),(195,89464975227449398050234376),(196,33853944816841031409844268),(197,1720444884026400827),(198,11806425149670295044137),(199,314474553079777614694311190581),(207,945899833727092297571810943031),(208,12282404997),(210,4686036011203483729982),(211,14093884498193834369118),(212,136904298733737),(213,4686036011203080994878),(214,2150173131189928875084353894891550),(215,102266259734690),(223,1153060604975915181),(224,1139547611097104552),(226,1135039063399170237),(227,130302598054029),(230,108210298305266000844955695),(232,1396146124410445839),(233,2398346975799809400854),(234,11363739315200122454036),(235,11363577191111095369757),(236,128452426897000134244352014),(237,9445818463007429484711),(240,314471832295536067992506245140),(254,869294245227544712),(257,945894393560867997995703713830),(259,1441221704109490231),(262,7748766872050630666602952947974206),(263,933444573054567718107344601165),(264,309519165997544756919495245870),(265,657599221734514775),(271,1387141674136010772),(276,139654687866966),(279,136354542321728),(280,6789217066326187851933),(286,38388006895683748747452445),(291,16174915748),(297,8892344054610574737543),(299,14020088513050138124341),(301,1153060609539449013),(311,1032478867289171909012273487901),(313,12080586869),(324,262463237855265752723526688774),(328,1139516821281816738),(334,3914819528057224908090858336067615),(335,3023169),(338,14093884491595690663998),(339,14647097636781151133702),(354,123314344747336099095494722),(355,1139543211976859805),(365,38388006873149807557795862),(366,14130863559683251052648),(367,139104932995256),(369,886458763938104537795170590758),(370,314473344264642967556459847709),(371,38387195225417763256680495),(372,114852638899398224623665181),(373,1144031963700273247),(374,4686035980413466746918),(375,887298196832829572),(376,896305396087570564),(384,25994783133581884581265412),(386,132506654990502),(389,132506655137927),(390,8486511172590022500448),(391,123709488152735),(392,554663031657996733410490482809),(393,139102583701558),(395,15101255815),(401,15053020595190753755202),(403,923326993851793540),(404,9371954918370355814558),(405,13577312602189103489072),(406,932334193106534532),(407,139104395993264),(408,986377388634980484),(409,15237582613717973393446),(410,119860593524899),(412,15099740176),(416,114852565098911131373248581),(418,127557107761288),(419,1085495068646211720),(421,421971238626495623837783361260723659489286),(422,9482761497894152642696),(423,14093884496544566927422),(424,1441187619047645213),(425,14020097521899533074524),(428,13909417040410885677094),(430,9445818464107210014865),(432,25994340227052891329839108),(433,136354542321692),(435,633902075796053850299794063534),(436,1117015860943970389),(438,933445176853336177676560818217),(439,89464347848994209547993124),(440,2535563671855190644012429787316228),(442,277330608654923736974124138512),(450,963875881494421568),(452,968378385838825638),(456,139104395755684),(457,122060220711071),(462,1080956277666685031),(465,38387859353256356462649382),(473,67402300461503032393654310),(476,13577312602188096593959),(478,140202765910112),(480,11843354688055209811990),(488,11437445230550093045801),(498,1837534626181881896),(500,7932757550916841250879),(501,138553499295900),(502,869298094323564692),(503,136905372475576),(505,122408425186410819356295234),(507,38385793119740276307787798),(510,2576128491667288936085707345477676),(518,1139543211977179324),(523,140204713058524),(531,14899929223),(532,136904768757953),(533,1441187618577842207),(534,6442696732),(536,119860593524820),(538,122060220457095),(539,1139511872942579848),(553,257522661627091298389806432294),(554,13208765033582005379110),(555,99515802632276),(556,77380144848956864553672879),(562,14093884498193834369086),(564,8855446054064213532768),(566,1693422187489140777),(568,15503532165),(569,3456759802610970310560007358970267057571020804),(571,139100369002658),(578,12986944728738600427537),(584,4464634542225271103526),(586,1157564208629153856),(587,108202919607636518030991401),(589,136904298635433),(590,17181909185),(591,136905372737705),(592,37480722275684918933962796),(597,6789217039382783467581),(599,1445725307562344510),(600,1135039063399170220),(609,13503521126143398363182),(611,8486204891529061244949),(614,17613995112394178188941906138840055814),(615,4685896368825353822246),(616,210564597842024),(618,38388006967726499579748405),(620,1157562001754292308),(626,1135039063063625924),(630,8855473082259047522356),(643,15385134060406556999730),(662,4611978786491718869014),(666,124826203083700328024465463),(667,1720444883154198590),(670,9482765963555997745204),(677,11437661439067005837365),(683,9482765964655509372982),(689,1148557009912398008),(690,1157564208629399648),(692,132506990731460),(694,1157562001888280640),(703,8265123243004034752597),(705,15089914069593136472110),(708,277332120402588641210264829996),(709,3481897),(710,1769950938648330244),(711,1787965337157812228),(712,277331515939624790701357154348),(713,1751958533056086060),(714,1823994134176776196),(715,3318039),(716,869298644079460514),(717,3514711),(718,126035128903311657187844116),(719,3514653),(720,3547445),(721,3137845),(722,519972560685230346670207241320874834755615),(723,1139514621721690274),(724,8043748802220791185540),(725,15100182556),(726,12952797212),(727,3252503),(729,122113314206249757130080309),(730,38388007003782237251141692),(731,9335065932723052249140),(732,981897982156128310),(733,1139534415615606868),(734,262470492037476332793191841836),(735,3547421),(736,3383583),(737,28412044404934394966654998),(738,3547423),(740,933445176853336168330711982121),(741,869247510345326613),(742,981897982156013608),(743,12952256540),(744,14905446628856040955950),(745,6198808639032118452264),(747,3449129),(748,11437373174605322436639),(749,3547433),(750,1769972931565568044),(751,124826092160020613624643610),(752,1783483730447679532),(753,132506252263593),(754,1819512527466643500),(755,1842030525603495980),(756,14499618272979467206722),(759,15790975927630359339028),(760,9371954918371362455710),(763,103366442524841),(764,3383607),(766,3137847),(769,2576175538829575279709225532833823),(770,14942340130748496445506),(771,1153061707239112815),(772,314470926191642825358326612016),(778,3547457),(779,2013495312),(781,1121528813937500344),(782,1008892638194090080),(783,756685010740740136),(784,14610298737421724516418),(785,80273342496852),(786,67405547201066493331513406),(787,15100018716),(788,1134987379439861884),(789,3416405),(790,3514709),(791,15099723792),(792,124825649627337669183201321),(793,11363739317949035880468),(794,4685909879623765975069),(795,115464222261428487545389103),(797,1143994578694602878),(798,111225861386506744799698991),(800,1080944183911415920),(802,1715924790651093072),(803,3514721),(804,963850593599782998),(805,819735405523927094),(806,3383655),(807,16711950529),(808,3449191),(809,3481959),(810,1441221704109490207),(811,4686035998006323879967),(812,1035908187637710950),(814,860289795288826018),(815,1157564208025936036),(816,11437553330685045162015),(817,108202698242201285109932073),(818,139103254085719),(819,1008886589873487968),(821,11363716799951167463444),(822,810728206269186100),(823,1153060609002578101),(824,386578382959305066761281567924922548912145),(825,1720444884026376243),(826,3481969),(827,314470321470415540720478142508),(829,15237560107816880586802),(830,4464634540573453680688),(831,314471832996512338944708681748),(834,3121529),(838,38387859407305049750503455),(839,1134992872366907445),(841,140754200363177),(842,1117012568181407864),(843,1139547610023395497),(844,11437274089915827929119),(846,3137895),(847,16175079557),(852,1135039063063503012),(853,1013431426018943123),(854,4612068860133399461917),(857,140754468872412),(858,8191345273908451582099),(863,1008928926910218396),(868,136905304817776),(874,92367097700392),(875,11437373174605322534943),(880,15839076485),(885,136347495702615),(891,589388334651804284785403324724320158236678),(897,15570600069),(902,1035927981732978822),(904,136350716928040),(906,136900472651816),(907,1080983771162443888),(908,7084369465202650300469),(909,4464634540573453697084),(910,9445881514501254660255),(911,139104932995241),(913,38387859407305049750601759),(916,2535563671855448907461402672087084),(918,11437373174605322559519),(920,1085495067438268552),(922,111225344864159682556985361),(923,1085491218543353992),(924,1441214007528112145),(926,9335169517714511872120),(928,111225344855152483302383633),(930,115457101755155197461012511),(936,1022576860013929463193736241193),(949,115457101795678796068085783),(950,1144014365272825887),(955,14093884489946221633567),(961,792359005287492332801132863548),(962,36574286196931570010931217),(967,7181353014),(968,9371648620261259255829),(973,11400551742402673942569),(974,36574286156377732552253471),(980,126035018141778574823579701),(986,810733703222796349),(988,9445818456959444811983),(990,287228385649131817761157406740),(991,8855473075661977755750),(992,1441214007528095785),(993,1044962121572974728),(994,124826276857169123925016614),(995,413521845775871021164353986589),(996,15938558905564990767164),(998,1116972980930379896),(999,136347495694366),(1000,14093884489946423025695),(1001,314470925970277392872976605222),(1002,981897982156210240),(1007,1062977067489304744),(1015,8855473069064907989020),(1022,1139540462795194525),(1033,89464680079540369936924708),(1035,8855473088856117289024),(1036,1711506404651393084),(1037,314470925933343354736255344681),(1039,37480722203630075017445420),(1046,1441187618913443871),(1047,8855473083358559150134),(1048,123153423196244),(1049,15034138745),(1050,123159664599125),(1051,1720444885033271358),(1052,13245334237813953413158),(1053,11363577191111229612061),(1054,14093884498192760234015),(1055,3416445),(1056,103366241099924),(1057,1396149973036736534),(1058,11437373172956055117855),(1059,3383679),(1060,38388006850642804872568861),(1061,123709488226454),(1062,101712879157288),(1063,130300450308180),(1064,14093884496543895527471),(1065,1157562001754161216),(1066,15237582609869884022815),(1067,911162256773433678778197352493),(1068,140754200363189),(1070,140754199969961),(1071,17181909161),(1072,9371765736939972976680),(1073,3121473),(1074,12952797214),(1075,1153058409374285864),(1077,314474552489441286233616998431),(1078,37783433390988081605623861),(1079,101712879058984),(1080,209465086214248),(1081,6442975262),(1082,123707943551006),(1083,136354542321694),(1084,36572293687334791633207316),(1085,2352987313126665153439487945244684),(1086,35061247124809994111172644),(1087,287221736446443471758726397972),(1088,1724931989905834064),(1089,314471831225602389870454898708),(1090,14093884496543291547703),(1091,140754199945385),(1092,3137857),(1093,139104396050596),(1094,1085495068646228104),(1095,102763159193687218027266068),(1096,111225861422538290866479152),(1097,2629943),(1098,9482761497890326970464),(1099,16711139414),(1100,15570878597),(1101,968383332164452484),(1102,1153060607593291957),(1103,5637668892),(1104,136904230830134),(1105,140204376522854),(1107,3416373),(1108,55010736771247720987230237),(1109,139653077254174),(1110,4686035992508765700127),(1111,98962489475124),(1112,15100182592),(1113,6443139136),(1114,123709420126272),(1116,10536878144),(1117,1139543212715417820),(1118,287227781186231020394604019741),(1119,9150598436451156107305),(1120,3449209),(1121,3088705),(1122,14094708658021262041135),(1123,4464634540573453697072),(1124,11806488200064943972400),(1126,9335137999664684212432),(1127,9445872500154973159629),(1128,1008908029410410536),(1129,314473344153958015459305963568),(1130,1144045712428294318),(1132,118207634505758),(1134,8892199939422498898056),(1135,170978420703292),(1136,3121461),(1137,11400650854583918886972),(1139,77682671352606235182931997),(1140,15570149413),(1142,2576175539735826751410799137669158),(1143,37783396497497735163265053),(1144,4685765761687045423142),(1145,136901613486132),(1146,136901613240372),(1147,11437553318590417354790),(1148,38388006981251042357264444),(1151,31434469665959508711882760),(1153,35061247124806145618976788),(1154,37783433305389451108974621),(1155,2271904730338006202848682145497134),(1156,38387896201690914952200230),(1161,11363716799950899028004),(1162,15385147574505182167100),(1163,1396149973036736550),(1165,11437553318590417379366),(1166,14020097521899197399100),(1167,38387896201687066325860383),(1168,38388006895662307465281567),(1169,14093884498193632993367),(1170,38388006873149807557795878),(1171,35061247124809994111172628),(1172,37783433390988081605623868),(1173,114852565098911132782436397),(1174,3547447),(1177,1153045214430625887),(1178,11400659830442998251558),(1179,1720444882952634419),(1180,1396146124611698710),(1181,2398355985748178935846),(1184,1441187618913329169),(1185,101167217672325),(1187,1445689568937689110),(1188,2398355982998929981462),(1189,14093884496542821785631),(1190,17181909176),(1192,6715326481396765745206),(1193,14093884496544566927454),(1195,136904834941012),(1198,1720444885033402430),(1200,114852565098911130903347229),(1201,1441187619047546897),(1202,16912425077),(1203,140754468872380),(1204,1080990362929848404),(1205,1013430327111630998),(1208,1445725306757038142),(1210,314470925933311831188466696223),(1212,115457101809195093984813111),(1213,11806479192864413949969),(1214,14093884498192089227295),(1215,9297978754048064987190),(1216,9298194926832661831741),(1217,14093884498192089202719),(1218,136905372737720),(1220,968387732626989206),(1221,14020088509750529499195),(1222,1720444884831576111),(1223,11437229051170506792998),(1227,122060220710935),(1228,118207567093831),(1229,118203875909655),(1230,1720444884026376251),(1233,981902380337037398),(1236,4685968442362645954608),(1237,9335169515514481582200),(1239,15237582613718174720022),(1241,122060219670551),(1242,1117025213370474616),(1243,38388006981251042357248055),(1245,163285597847656),(1247,9297978721614351212598),(1250,31132238211059700178690070),(1251,89464348038150891925479460),(1252,1720444885033402462),(1253,4685968444011913281567),(1254,11437445232199360462895),(1257,139104395993308),(1259,9445818460806795862192),(1261,14093884491596093440062),(1262,1139547607875911861),(1263,132506721886381),(1268,14093884498192558989367),(1269,118209647952019),(1271,136901815607444),(1273,1153054010859307228),(1274,1139543211977171099),(1276,170982179242088),(1280,11363757332347545362452),(1281,93091568047714663261249556),(1287,11437553318590417354774),(1288,11437553318590417379350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613037,get4 s2613037 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613037 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x140449689970481 0xb740cf834f0d16 0x189400682f108ba 0x1a520cfc51f0c76) (w 0x192c32c819f0a32 0xcb419385270a46 0x67e1f4800d0662 0x80a16ec45f0ea1)) (q (w 0x17fc49686530d4e 0x67c09587d48407 0x341938331065a 0xc9c28c87cd0622) (w 0x67e0068331065a 0xcb40cf82131345 0x84e0068331064e 0x84c34a847f09c9))) (q (q (w 0xcb4177833109a6 0x84e29d800d064e 0x67c10980f50c51 0x341988327065a) (w 0x1de2b3807681eb 0x67e19584b91391 0x84e04680950c91 0xc4605580b30c91)) (q (w 0xcae02580510c91 0x6438b800f01e9 0xd9a015c37d0056 0x68e0d181bb0386) (w 0x204a1a7c15d1271 0xa0c43e437d83ea 0x97407c43e98a22 0xea4114882881f3)))) (q (q (q (w 0x1562114c7e7075e 0x211c1b889e906be 0x182c010807d0066 0xfa449380e107b2) (w 0x85447889b705a2 0xa1c28882b30a62 0x139628b880e86e3 0x3a1b2c3650715)) (q (w 0x13b21c5c5a90606 0x14643bd44ed8a46 0x16a626980df09da 0x25f4312c5fd0cc1) (w 0x145428c877f0ee2 0x1d240ae81170de2 0x1dd428d876710be 0x37c3be463b8a2e))) (q (q (w 0x10a431d87688c97 0x18ee28c864b08fe 0x57422f810311ed 0x2f43b74103896a) (w 0x40c3a485190ee2 0x1a9c49686a30ca2 0x15cc3be82b308ca 0x15ac3bf85810ed2)) (q (w 0x2f631d857d0ef2 0x2f605e851b0ecd 0x2f605e85170ee9 0x23e231dc8891109) (w 0x7cc456464b856e 0x2d4056866c8cb3 0x1df428c80de8cdb 0xacc0ae87d28d0f))))) (q (q (q (q (w 0x194417146cb88be 0xb2445742e3925a 0x1bb61d4876e8ca3 0x156435382e30d45) (w 0x11ec1bf89d685c7 0x1c5e1d787728df3 0x806100829112cd 0xd4a148c4a50ad1)) (q (w 0xebc3b7456990e2 0xeac3b847218ee6 0x1cce1fd886a8e4b 0x83239dc2b30ab1) (w 0x83625a864d108e 0x10922dac5090b69 0x139c2a6474386e6 0xcbc38b44e78a9e))) (q (q (w 0x37c276876f0a9b 0x1c5e29d86870ef6 0x33a3a3c45b0fbd 0x14f606f87730a7a) (w 0x14ec34383af0ef5 0x1c4c1c585e28e93 0x1dcc29e89d307c2 0x13b425187470b52)) (q (w 0x14ec343877b01be 0x1dec3b783af0e2e 0x16da276c53b0d0e 0x14f606f89d31096) (w 0x1dcc2d4c7490edd 0x37c370866d0a7a 0x15e4100453d8946 0x128c29e87de8403)))) (q (q (q (w 0x1dec3b7854d08f6 0x194229ec53b0d0e 0x37a2a6c7690b52 0xbf422740df8a3e) (w 0x16de09486ae8b53 0x13b408b868d0de1 0x1dec13980df0efe 0x16dc0fc853b0d0e)) (q (w 0x1c842a6853d0ef2 0x37e29d86870ef6 0xca2276c2190bbd 0x1841aa4325864a) (w 0x14240b9406185ee 0xca6159896282e7 0x188a29ec2690ec5 0x1972055c0b30156))) (q (q (w 0x1b620dec271037a 0x1fca138c79f050e 0x3d4320454d9066 0x54c17d844281eb) (w 0x544150823885f7 0xa8620189a882a3 0x110e3b787250ef5 0x16de3f1816d0fe5)) (q (w 0xbbc07a84750631 0xdfc18e447585e2 0x178e2bb866e8bbf 0x140427b89f911ed) (w 0x128c23d843c8c83 0xb3c0da853e8cbb 0x218c48e466d850a 0x19be1598287059e)))))) (q (q (q (q (q (w 0x1efa343c215123d 0x2dc188439d873a 0x1de20580768623 0x63a23bc00d08ed) (w 0x15e44b3418f89aa 0x128624684a089ab 0x4c22c4c48f0b11 0x1c042413188f6)) (q (w 0x13c2388474810b 0x11d602c81fc88e3 0x1c12357c45d101d 0x208a370c70108ba) (w 0xbd414846af8d5e 0x1f6c23087528523 0x14cc1db85408de3 0x18c25683548a67))) (q (q (w 0xd561c2879e80c7 0x263c0c143858f5a 0x11be2378702895b 0x1c4e05680b50ccd) (w 0x1c5e3f5816d0fb5 0xbc406a80ad00f1 0xa8206ac38b0612 0x75c3d742a1856e)) (q (w 0x1a3c45e472584ce 0x4ac09087af0dce 0x21743b1468f842a 0x1df4289868e8e8f) (w 0x1e5c3f282b30936 0x15ac429882b0a36 0x1a3e3b184210e8e 0x1a3a3a3c215124d)))) (q (q (q (w 0x484373453d8a7a 0x229c10a87250d1f 0x1df43fa88450bf6 0x145441582c104c2) (w 0x9543cb81170e12 0x1c9628c87e5129a 0x17e444a810309c9 0xadc4b1860b0c9a)) (q (w 0x1c94429856b1056 0x1e5a081c53d0842 0x1c2436181030a36 0x250a081c1170252) (w 0x230c4b144e5812a 0xeac413453d8a56 0xea440147258206 0x7dc02347258e4a))) (q (q (w 0x1612023c1850306 0xa240ea47498a2a 0x1f923a8c50d1226 0xdfc18a475d8e4a) (w 0xebc3f2437f85ea 0x1d7429187f48eeb 0x1de63b18461101e 0x18a23dfc3af1005)) (q (w 0x114a3e9c0b5015a 0x172429584fb09f2 0x9742fb445382ba 0x3e427287d289f3) (w 0x1f9439287f504ba 0x14643ba882681f3 0x13963f287250fea 0x200c095879d0f5d))))) (q (q (q (q (w 0x149c3cb850b09ca 0x146441384f904ea 0x13e63f287250fea 0x1c242fbc1170f7d) (w 0x146441386af09f2 0x13e63f287250fea 0x13c27c87370f7d 0x1464413805904ba)) (q (w 0x25404686290612 0x5343f287250fea 0x1464413404f81f2 0x3e63f287250fea) (w 0x1f94392851f0fe9 0x1b0c09487be89f3 0x142c415868d03e6 0x1de43d784f90e12))) (q (q (w 0x1f94027876301f2 0x13e07c87e50bee 0x200a07cc2b10a79 0x13e027812b09ca) (w 0x1dbc1d5851f0ee1 0x382272c0bd0ef6 0x19ba27cc2790432 0x26da29ec50f07ae)) (q (w 0x185419445f787ae 0x1dca314c9790d4e 0x14643b880bd0dda 0x110e2938443017b) (w 0x1dea06fc0df0ef9 0x164a357c0bd0e42 0x139435742af855e 0x37c3da85f689cb)))) (q (q (q (w 0x110c3b3876f04e6 0x1dec3b484e50efe 0x1abc09086cf017a 0x17244d98244817b) (w 0x24b4159815d08c2 0x194405e40df8d16 0x1e1205ec6af0842 0xebc3f442738562)) (q (w 0xebc12d87f28887 0x1f5c2f187e90af2 0x11f4195819a84b7 0x9641048135029a) (w 0x24b42ed84ac88fb 0x6f427944ad82b2 0x1054265837b0ac2 0x259c1ed83e11346))) (q (q (w 0xdee39589d30946 0x1396041828d0c65 0x113a279c5990179 0xa0443f435b86b6) (w 0x268a227c083042a 0x2f22b0c3db07c2 0xcfc1a0429b8536 0x102c20a89a2867f)) (q (w 0x57432082e28683 0x11ac4ef440b8566 0x11ae1e787e4882b 0x2222ccc577119d) (w 0x384010809b013e 0x1fc41d487e08113 0x12742c087ff0a32 0x1d743fa413b8276))))))) (q (q (q (q (q (q (w 0x18ce0b687e08bc7 0x12fc0af81cd03b1 0x762320c2bf03a2 0x74425f815f118a) (w 0xebc3f041d1857e 0x238a0ecc13b1042 0x1434272828d07ae 0x76409587fe89cb)) (q (w 0x1946438817283b3 0x1fdc357c3ab0fcd 0x1b6c1d586d88d87 0xec01c82488d9f) (w 0x1fac1d587da8073 0x6de0db821e8ddb 0x20ca0b9c28b02e6 0x1c86095821f8a4e))) (q (q (w 0x1cde1e683d30db1 0x1e1a332c6650fd1 0x140412b475d8752 0x1da608188028ecf) (w 0x1b6a3b3c7670445 0x3a3b7c6d902da 0x24723b8c3e307ba 0x12643c1477391c2)) (q (w 0x1684306869b04ae 0x1de61418531114e 0xf7e1ef83e70861 0x28021f3c3a91009) (w 0xaac27c477b8506 0x1df621487e889f3 0x144c04188e7124d 0x21601980848eff)))) (q (q (q (w 0x1684508891b044a 0x144c10a82b3125a 0x24b40428a108f07 0xbb4012891d0d36) (w 0x1ed614185130566 0x8541208085047d 0x89404f84cc810b 0x16843c18a110442)) (q (w 0x85411d8003125a 0x6742c844cd8a26 0x854096419d920e 0xd0c1af819c825b) (w 0x95c4f48559076e 0x1a6c353891d1032 0x8ec0018531025a 0x1e7a0cec5110506))) (q (q (w 0x1e7a1dbc7a102da 0x26223dfc7a10752 0xacc0ce47d38162 0x1f564f780bc833b) (w 0xbc20cec53b0339 0x1d8a355c7710d56 0x84448345d38ba6 0x24a4299873b0686)) (q (w 0x211c4d7883f1032 0x384305860d09f6 0xc16882db09f2 0xb6e15985310476) (w 0x1b6a2e9c5d30e99 0x1cea3b8c7a1050e 0x9dc0b247df8bfa 0x204e13b89269013))))) (q (q (q (q (w 0x1f7e29887df1421 0x144449488e907d1 0xac429648198506 0x12042b586929047) (w 0x15041eb8786908b 0x14c44a986a1107e 0x1b4438c87990a22 0x146c05e878d0f26)) (q (w 0x1c660d485170936 0x235242dc49b0179 0x15cc349486383be 0x21a60c7885a8d27) (w 0x48408b89510e31 0x134c28d85190f12 0x40c42288690206 0x212408b87008e33))) (q (q (w 0x48428c86df0fd6 0x40c38c87db0a2e 0x1a4e24585170d26 0x45c07781010de9) (w 0x16fc42381a708ca 0xa342a0869b0d22 0x1e9436983d70106 0x1e7c28785310a2e)) (q (w 0x5dc43388530352 0x216c09084210916 0x127c3d541018d26 0x212428c87f08d27) (w 0x48408b86e30e0a 0x1a5c081849f0fc2 0x6a4080869304d2 0x2f439687f68203)))) (q (q (q (w 0x182c24d85190bf2 0x7e43cc876d05a6 0xa1c28d81a90f62 0x45c36286e90e16) (w 0x6a43d881290242 0x1a5c081849f104a 0x406422810104d2 0x40e10a82b3124d)) (q (w 0x1cca0d4c29d10c9 0x4dc44f429d86e6 0x1f6449186a1107e 0x1b6a169c9690fae) (w 0x4fc017449b823e 0xea424d82e1120a 0x14c40728519042a 0xbc1d48788805f))) (q (q (w 0x1fa2017c5190a36 0xb4c017878b0352 0x39428c85750bc6 0x40428b826507de) (w 0x1e82017c0bd0a36 0x1e7c3d183a90a32 0x1e8a017c101005e 0x150c0e283ef0f7e)) (q (w 0x110411982f5087a 0x97c4438519029a 0xbe2458101005e 0x1d92080c15d06f9) (w 0xaac15741c58a2a 0x9961d7875684bf 0x2f206dc41b01b5 0x68c21e42998532)))))) (q (q (q (q (q (w 0x9e28b8479004e 0x14a4164884d1299 0x24b448b41a38b02 0x1d541d48752855f) (w 0x68c3ab82d38a32 0x1d4a170c7110347 0x1d5a1bec7550756 0xb8617083ef8256)) (q (w 0x68c3b0812b04c9 0x150e18187d28937 0x17da349c3ab0ea9 0x14ec3a686cd0ba6) (w 0x1a5e3b0850b0242 0x1d8c19788631199 0x126c1c185530d2e 0xdfc4b585cc8d2f))) (q (q (w 0x187c056884b0d2e 0x1d5c3aa83170d3e 0x116c1ce83af0756 0x1d843a9850b0a56) (w 0xe061c0859886ff 0x16722ccc51f0ec9 0x24c05e459d8a22 0x12ec4c684e28127)) (q (w 0x96612c80bc89c7 0x6446c82f1074d 0x2f234bc015001e 0x98405e41498292) (w 0x8de11b80bc84c3 0x2f211ac2350179 0xa5c05e428f851e 0x8e611c80bc852f)))) (q (q (q (w 0x2f2046c08d0179 0x8b405e4095812a 0x97612e80bc845b 0x2f2125c24b0179) (w 0xa4c05e424d849a 0xa5614a80bc8527 0x2f20a6c14d0179 0x874135415382a6)) (q (w 0x55610e815484d7 0x2f2115c22b0179 0x8cc05e42a38546 0xd361a680bc8467) (w 0x2f20dfc1bf0179 0x250c05e45a78b4e 0x23e04780bc8e23 0x2f238cc8410179))) (q (q (w 0x27ac05e476d913a 0x115e22b80bc8f7f 0x2f209ac1350179 0x87400842c7858e) (w 0x6860d080bc8023 0x2f20fec1fd0179 0x11dc05e416382c6 0x8c611880bc88ef)) (q (w 0x7023e9c8590179 0x4c405e41c1843a 0x10de21b80bc8263 0x2f2255c4ab0179) (w 0xbec05e43ed87da 0x5460a880bc85f7 0x2f2027c04f0179 0x84c05e425b84b6))))) (q (q (q (q (w 0x11f623e80bc8427 0x2f223ac4750179 0x277405e4415882a 0x9e10e8026817b) (w 0x8763f185170fb5 0x21a411c0a31045 0xd7c0d64087842a 0x6b62988559106e)) (q (w 0x19d43408847033d 0xaf42f2419f8d12 0x16542d880a70572 0xaec1a540098012) (w 0xaf609587e88573 0x1bf2172c50d05c9 0xaa2d8c6fb02da 0xa4c11c402b86ee))) (q (q (w 0x150428787e28527 0x1f161fa87c49083 0x19161e98645026d 0x1502422c15d1249) (w 0x1d9a429c2870a1e 0x1d9e28888a7107e 0x1676295859d0d05 0x18e22d2c5310b49)) (q (w 0x7643d5458d8b1a 0x134626889da83b3 0x21661ed83e10715 0x70242dc2611309) (w 0x1f8c42d87e3093e 0x8fc281866290b7 0x1a2c340892d0c9a 0x219e16488b090c7)))) (q (q (q (w 0x1f8a31dc63b1191 0x20ca434c259017a 0x219e434839b10ce 0x219e43385230fad) (w 0x234c0fb84750ea5 0x1adc1b988670fb6 0x22cc09382c107f6 0x1c9c43481150df6)) (q (w 0x192393c7e10592 0x49c14b81c705f6 0xbe41f68029023e 0x1c92014c15300a6) (w 0x149c3cb405382da 0x149c1db40658bc6 0xafc03288650f02 0x2582032c2b50586))) (q (q (w 0x218a0e3c50f051a 0x181c24b429782ba 0x1a0414b864d0552 0x181e36786e485f7) (w 0x56e0ad809f0485 0xbd4252847b0875 0x1c960958832894b 0x218e10a828101c1)) (q (w 0xbb2433c5710fe1 0x48436d486982ba 0x21c628d878890d7 0x49243fc64f0fe5) (w 0xb8c41cc5011072 0x194c09248858566 0x12d42ff82e30ca7 0x225c443c2b31236)))))))) (q (q (q (q (q (q (q (w 0x5740e087f108be 0x70628b87eb0eaa 0x225641688930d31 0xa0c44ec8f1112d) (w 0x98410a81c10fea 0x146c3c4815d129a 0x1e843aa85170fd6 0x57415982e28383)) (q (w 0x117c25a8871113f 0x1fd43fb87f10a62 0x7042b9856b0afa 0x1fac3aa887f0f42) (w 0xd320e0c7f30a2e 0x63c1a6c1350656 0x1e243d085730fea 0x1fc43fb877d0a5e))) (q (q (w 0x9a428a84810a36 0x1fac21081c1093e 0x20620e0c7f30a2e 0x127e29882b3042a) (w 0x1fcc1a687f3090e 0x1dcc111434d8a76 0xf3410a82830f6a 0x7041a685848ee7)) (q (w 0x217c2a9853b0f42 0xac437e434d8fe6 0xd3444b87f28efb 0x1c7e38f87f2869b) (w 0x4ca3dac10d0df9 0x272c35381e7125a 0x1dfc36d87b50fa2 0x16444b82b3096a)))) (q (q (q (w 0x145c3f5848b10ba 0x7043f487f304d2 0x1c7c3f88477042a 0x1f5c1a687f50f42) (w 0xd3628d87f28267 0x4ce09984778f12 0x1fcc099857510bd 0x11f41b987f08917)) (q (w 0xb041e9823d0e66 0x11f424587f488fb 0x1b6c35c86fd05d6 0x1e2408f8127022a) (w 0x4cc28d88970a2a 0x4ce0e087e90fe6 0x4cc12d84a3004d 0x1822013c7f30aea))) (q (q (w 0x117c25a837303ee 0xca4199860a83ef 0x7dc3f880270f42 0x5742a981c10fd2) (w 0x145c3f581330eaa 0x98416f40278fe6 0x1b6c36586350fe2 0x1ae4093811d0f42)) (q (w 0x145c3f582c1004e 0xfec09987550fe6 0x225c23b81c10fd2 0x1fca12dc7f30fea) (w 0x68418842df8a2a 0xcce141893a8623 0x1ae41e987430275 0x1fcc08f81270db6))))) (q (q (q (q (w 0x1a9432380ff05d6 0x96c1a68789107a 0x7043f482df0fee 0x11f608e877088ef) (w 0x1e8419484cf0d72 0x20f4353861508ee 0xbac1a6878902ba 0x3fc12d82df0fee)) (q (w 0x1fa43f985170fd6 0x96e09987550382 0x145c3f58845112d 0x1e243f983d30ee2) (w 0x1d5408686db069a 0x1bf408a87a10266 0xbae0e087e904b6 0x57414082151139))) (q (q (w 0x1f4a23bc5170fd6 0x1fac22d845f10ce 0x4cc3aa87f30a2e 0x198a245c2eb0fea) (w 0x114281821b0602 0x122c47f88f70086 0x182c1fc85f90c9a 0x5741598329004e)) (q (w 0x1fac3db834d0f12 0x7cc0e087e90a2e 0x4cc3aa81130d72 0x96c37e81150f42) (w 0xbac3fa85150fee 0x11dc43840278fe6 0x4343d086db004e 0x1fcc12d86fd022a)))) (q (q (q (w 0x17fa013c1330eaa 0xcbc3f441338ca6 0x79c0fa83af0fe2 0x1dc43fb87f50d1a) (w 0x1fac04984610a42 0x1f5c2858525046a 0x70613a80270592 0x1fd212dc32f1065)) (q (w 0x1fc435c825b08fa 0x9c0f381f503e6 0x84c11a425b8592 0x11843f887eb0616) (w 0x183c460852b08c6 0x1f5c28582d51066 0xac43c442eb804e 0x70613a81c105d6))) (q (q (w 0x10dc04987710fe9 0x9d438c81350656 0x1d5412d81c085d7 0x20ca0e0c2c905d6) (w 0x1bf412dc027022e 0x13406241c18382 0x117412987f085d7 0x11c406287eb0426)) (q (w 0x142c395867d1066 0x5340e080270fae 0x1e22129c1350656 0x1fdc15883018a42) (w 0x66c22d87230e36 0x1f5c285825303ce 0xcac0a681c1004e 0x94e12d86fd026a)))))) (q (q (q (q (q (w 0xb3a1a6c213046d 0x79c22d82b10782 0x2cc0c881970f12 0x94c04c834d007a) (w 0x4d4195825b0dfa 0xf60e08027029a 0x1fc43f5830b1065 0x9c1e0846308c2)) (q (w 0x2c05482b105a2 0x7043c4834d0132 0x2a2005c03d0eaa 0x7040058153105a) (w 0x1fd2059c3110f12 0x101425988cd05b6 0xe0c3fb863b0e76 0x5f43f888330a3a))) (q (q (w 0xf04423845b08c6 0x5743f580b30c16 0x904122850102b2 0xf43aa81c1004e) (w 0x54c05482b10132 0x237c18887890016 0x2c0a980a90562 0x2e0e083110f12)) (q (w 0xac435c81130df9 0x70416b82d103e6 0x1fd2054c03d0eaa 0x1fdc29e807913ea) (w 0x55c182851d1346 0x10411b813f0302 0x1ae436d80c503e6 0x48414882130c92)))) (q (q (q (w 0x1fac185869f0252 0x118c23088330fe2 0x183c46085d70a56 0x9c3eb850b0152) (w 0x2e005803d0eaa 0x14ac34586151281 0x9c3eb850b0153 0x1ae409484428167)) (q (w 0x14943f584610166 0xf43aa800b0f12 0x2e01387d70382 0x2c01ec7250f41) (w 0x86c053400b804e 0xa5c47b8245006a 0x16242d7815d08c2 0xacc345892d0bc2))) (q (q (w 0x4d612c800a8167 0x14fa0acc03d05bd 0xd24258417d8a02 0x151422c85a68383) (w 0x94e2868a028427 0x218a12dc8810e89 0xc2148c2b10146 0x1aca018c97d056e)) (q (w 0x27437b42db8ae2 0x24243538161125a 0x276141821513d2 0x1b341e681210ead) (w 0x20fc48e82df87ae 0x1d4c28781a70d42 0xc2e09085d2860b 0x1d8416983050eae))))) (q (q (q (q (w 0x1d4c287853b0272 0xc160d386a31182 0xc140d181390ec1 0x143c0d386a31182) (w 0x149c43043058ea6 0x1a04423855d0623 0x154c3a9850b0272 0x6e41674139896a)) (q (w 0x1c520f8c1f109be 0x4e43b0875300a6 0x14c3aa82e10e9a 0x27209cc753060a) (w 0x1d54130874b10c2 0x1d5c28c89850a36 0x1d8c169850f0a62 0x154c3a9874f05b6))) (q (q (w 0x1d2a04ec1390ebe 0x23041bf82db8a4e 0xeac3aa88370d46 0x1bba182c7610ea6) (w 0xc1415b832b822e 0xc163a9876104ca 0x128c36a88bb0ead 0x2743b083050ec6)) (q (w 0x27609c875f088a 0x1d4c04e849b0e99 0x1b541698760813b 0xc161eb88528273) (w 0x1d821a4c09d0b31 0x1d541d5834d8a2a 0x1d4c04e87650692 0x6c60d88912813b)))) (q (q (q (w 0x1d4c28b86930ec1 0x27604e87590a46 0x12d427183b90249 0x19d434088470c9a) (w 0xd7c0c543498d12 0x1d4a1afc5910312 0xafc16d42df85be 0x110e08d87568773)) (q (w 0x101419144598622 0x179c1f9845907fe 0x119413683b90bca 0x1d3c3ad84b5041e) (w 0x6e434088470aa6 0x20fc1a985310a82 0x1d4c285852b0d06 0x13c40f3868c8647))) (q (q (w 0x1d5c0d283830966 0x1d4c28583fb056e 0x101a0d2c2e10e9a 0xc86190863f075e) (w 0x1d6c0c485dd063e 0xb843a6898b0736 0x1d4c2858683107e 0xb843a681a510a2)) (q (w 0x1264191875f08f6 0xb7c2a083530372 0x1a0c41f809d0a62 0x142c2958681108e) (w 0x69629187590ea6 0x1d8c3a9840d04c9 0xdc09241b9834a 0x17742ac820d0c32))))))) (q (q (q (q (q (q (w 0x18f442b82cb06ae 0x153c24c889109ba 0x19341cd875b0316 0x1a2433a8681108e) (w 0x9d43a9850b0a56 0x30a01bc75f096a 0x15642ee84fd0c32 0x72c09240c3933a)) (q (w 0xdcc1f742cb931a 0x9b42ee85eb03f6 0x6cc1ab82cb0186 0xe6c3ad889109ba) (w 0x19d434088470c9a 0x1d4c285852b0d12 0x992136c74d096a 0x9b424c85510af6))) (q (q (w 0x6e43af80370e9a 0x1d643a9809d04ea 0xde0d287630a46 0x6e62ee83210941) (w 0x1a04423801705b5 0x7ec1b9844284db 0x6e42f5889109ba 0x1a2433a826d0bba)) (q (w 0x1d4c285852b096a 0x30c188875b0736 0x19342a9839b0eb6 0x142c2958681108e) (w 0x12820dcc4b50ea6 0xc7c1ab84dd04da 0x14ac34486750372 0x6e625a87530a16)))) (q (q (q (w 0xebc3ab867d0235 0x6d63a9850b036a 0x6d442b811b04c9 0x142c29586890cea) (w 0x1942ac411b8ea6 0xcec05d83af0776 0xd2416583571122 0x1d3c25a811b0372)) (q (w 0x19d434088470c9a 0x1d4c285852b0d12 0x2ee2bb89f280cb 0xdc032875f04ca) (w 0x148c3ac809d07e2 0xde0d287630ea6 0x30c1a4881f0c79 0x1a2c30a82b703e2))) (q (q (w 0x19d434088470c9a 0x1d32032c4b50d12 0x2ec3af80650256 0xfec1ff84050eae) (w 0x14ac0d28763006e 0x2741f8874f0eb6 0x142c29187590736 0x48436640378ea6)) (q (w 0x1d8c18588f907ae 0xfec15b87570176 0x1d4c285809d07e2 0xb843a68523073a) (w 0x45c1324037806e 0xde3a980370dde 0x166401b85190ec1 0xd34032c37d006f))))) (q (q (q (q (w 0x46e201832a8177 0xb4c3ab80bb0eca 0xdc3aa80650ec2 0x21240294037813a) (w 0x276140810280cb 0xcc42140bb8106 0xc2c48e41a5922e 0xf0c4a986a1107e)) (q (w 0x68c287816d006e 0x71429885170eb2 0x4e43ab83ab0ec2 0x71408d875300a6) (w 0x1d5c3a983ab0ec2 0x58437b411b8272 0x2804476869b00fe 0xa0c10a8779123a))) (q (q (w 0x1d2c430886f0a1e 0x1d7c4c2857d0a36 0x1d3428a81c50236 0x145c0d1847f0eb2) (w 0x1d3c02983ab0ec2 0x1d5c01b83c30ea6 0xf742e6411b8272 0x4e43ab803707c6)) (q (w 0x6d608d87148347 0xf0c48e868506fd 0x46c3aa8523006e 0x16643a987610a16) (w 0x1d8c0da811b0eaa 0x46c3aa82db0ba6 0x2b4011861e836b 0x1734011c3771096)))) (q (q (q (w 0x1c3c1f083db10b2 0x4e43ab8317006e 0x6d20dcc11b0eaa 0x6e409c87570256) (w 0x68c1c58022836b 0xc5c0da83e307ba 0x4e43ab811b0eaa 0x71a011c70f006e)) (q (w 0x141427f81d711c2 0xde2f7862d0732 0x46e3fb816d0fcd 0x1a5209cc2630045) (w 0x1df416a41a38812 0xad41fe41b5822e 0x11940d3820f0316 0x24ac3408847096a))) (q (q (w 0x62e2988683107e 0x23ba0b1c1630045 0x26fc3c341b98a12 0x1cdc23586e6838b) (w 0x7c617c87c283af 0x7ee3c383ab0f11 0x83e35b816d0d71 0x1cac2a382130ac1)) (q (w 0x5360a680228427 0xda131c529004d 0x1a408240378106 0x19cc4934069880a) (w 0x84c42384b30106 0x195422d860b119a 0x45c37e8723056e 0x10bc36d87d70a16)))))) (q (q (q (q (q (w 0x1fdc09587a101f6 0x98c3f9857706f6 0x3ee2bb86b304ea 0x416005824d0f11) (w 0x3ee2bb80fb12cd 0x8a109c2c10355 0x254014419b8336 0x2540a983ec8053)) (q (w 0x9b614d823484cb 0x17c02e84ed0b79 0x17142df806901e2 0xb042a0869b0d22) (w 0x1e2c28f88050a62 0x38c0e48527076a 0x1cbc13a828f09e6 0xf5c11a80c70ff6))) (q (q (w 0x219409385ad0d76 0x1c28588b9022a 0x13c3df87d90592 0x4ac333808d04da) (w 0xa612c8029026a 0x4ac01485191001 0x148c3fc4029826a 0x7f4186821280d3)) (q (w 0xfc4293878b009a 0x148c4328013074e 0xc2405a85191002 0xc9435f876c8027) (w 0x276c03440c7874e 0x2d418483a707e2 0x3c6026843681c7 0x230407884690a55)))) (q (q (q (w 0x1e2c16080e30d46 0x31c2bc87ff0a4e 0x154c009804f0612 0x200428580b504b2) (w 0xb2445c87d90a32 0x2012009c865022a 0x4d401480130a3e 0xebc3ed40138256)) (q (w 0x211c41e82288053 0x31e284852b0d02 0x31c071c3af0df5 0x4c09a851f022a) (w 0x3c60468236818f 0x31c29183af0de1 0x1e1a063c013026a 0x31c293826d875e))) (q (q (w 0x4a063c013026a 0x1354393428f875e 0xa6c3f385270f0e 0xa3c063804f026a) (w 0x7f2063c1350a3e 0x31c0fec059001a 0xa3e291880c818f 0x1b043ca82c103ee)) (q (w 0x1c1c1fd81270a4e 0x45441484d51042 0x4d40fe80230026 0xa7436041f7818e) (w 0x208408a81270e0e 0xf3429387951052 0x8d20fec7e3009e 0x226c18d429d811a))))) (q (q (q (q (w 0x1c1c399836b08f6 0x149c3ca81150182 0x1f8c13283cd0e7e 0x2d41758259053a) (w 0x13c0fe829d0f9a 0x4d412c826503ee 0x30606388290026 0x20f4350883f1081)) (q (w 0xf4c29881150e0e 0xa6c02782990dca 0x20a4293879504ea 0x31c00981350182) (w 0x2b405a87cc8027 0x4d428c80128183 0x2452009c1350a3e 0x38430684fb0a02))) (q (q (w 0x57430140c785a2 0x4d61f387e681c3 0x3820fbc3ab06d1 0x146c3f140e188be) (w 0x3843ae878a83fb 0x1bfc1d486fa84cb 0x146c08a813504ca 0x4c28a80bd009e)) (q (w 0x1f8a05ec12b04b2 0x9660fb81359062 0x2f409581f70025 0x7dc41987e283ef) (w 0x2f409580130736 0x4ec1b440bd8046 0x4c1d580130256 0x2f409d8135017a)))) (q (q (q (w 0x3423a812b0026 0x12e0258022817b 0x4a09ac12b1001 0x1fe20fbc12b04b2) (w 0x1f6c00983a90c9e 0x4e05e81f70a2e 0x12742c083a91141 0x14543278804817b)) (q (w 0x6a405e41f78752 0x2f60fb80130752 0x2f40d4c519004d 0x1a7424b40bd8a52) (w 0x69e25a845f034e 0x6a20e3c531038d 0x96629481f780a6 0x14642f140bd817a))) (q (q (w 0x9942ba849c84cb 0x394017856c84cb 0x892017c0bd0592 0x25c15c8047003a) (w 0x80c2ea85ed05fe 0x1c1fa87c5034e 0x14c417182150a22 0x8c22f84b502ba)) (q (w 0x16042b687d90352 0x4c3ee82650592 0x14a410e802f0276 0x253405e851b0f0e) (w 0x1204011402f84ce 0x2f60cb8022808f 0xe22072c8dd0045 0x1174034413b849e))))))))) (q (q (q (q (q (q (q (q (w 0x107420d80cc832f 0x6a608f86e4834f 0x1ada037c02100dd 0x93e35c86c10756) (w 0x2332132c38d0fb1 0xbba133c38308f6 0x12240114299801a 0xae1c1802a8537)) (q (w 0x69a15ac4110681 0x172c00941a78826 0x4f609e86aa8573 0x21a165c56706f5) (w 0x12340c440878a26 0xb4e14184aa8313 0x1a5a16dc48d0b21 0xa0c3b342df866a))) (q (q (w 0xb8e230840a85c3 0x12175c5310c6d 0x1c00440058286 0xde14680368013) (w 0x14bc134c2690045 0xbfe243802285df 0x8a102c2050045 0x82401141498292)) (q (w 0xc2e24180228413 0x8a105c20b0045 0x16401141ff83fe 0x146028802280b3) (w 0x8a128c2510045 0x59c011424b8496 0x5a60b4802282cf 0x8a0a7c14f0045)))) (q (q (q (w 0x974011416b82d6 0x64e0c9802284bb 0x8a0c8c1910045 0x65401141998332) (w 0x5560bb81548047 0x3d20bbc17704d5 0xac18a419588f6 0x552135c6230afe)) (q (w 0x70e21d84410386 0x9aa186c5190f99 0xcc419382f10532 0x6561868195065a) (w 0x9ae02c829b0631 0xeac324800d0329 0xb0442141958c46 0x9a417f861a861b))) (q (q (w 0xa64178826a8623 0x982178c0f5001a 0x6543e682990386 0xea432441c385e2) (w 0x15f433386230a32 0x1f3407a81c30a5e 0x6543e68479032a 0x82c09740f581ea)) (q (w 0x70627581c0832b 0x70e28b802f0f49 0x81610281ff035d 0x7760b381dd0491) (w 0x29c2e380010289 0x9dc13f85970b26 0x58411182250ba2 0x85411f80850482))))) (q (q (q (q (w 0x628985a1125a 0x1ce4053c11d0d81 0x51615886790c2a 0x182c22585f90d31) (w 0x7e43a0873909c2 0x51408e86c106e6 0x43437241458562 0xa6c18d420b879e)) (q (w 0x103c0d1429980b2 0x20a44ba87068347 0x64429080b903ce 0x2e60b580390492) (w 0x9263fa86510fed 0xfc427e85a9074d 0x210c26885590132 0x1934345892d0582))) (q (q (w 0x14342958681108e 0xc343c542f1896a 0x14344fc8099016e 0x125413a887c861b) (w 0x222c359854f027e 0x1dec45c43158946 0x1a843d485a1072a 0x1a1c22486dd0d4e)) (q (w 0x14c410984e5106e 0xfc42f883151006 0xde417c8713074e 0x3fc2a9829904d6) (w 0x11ec29187f90a1a 0x9ae16082150fb2 0xb04135846101ed 0x3de29187f90a1a)))) (q (q (q (w 0x3dc135c5270f15 0xc561bc829881ef 0x97218fc51f1065 0xa5c29543218a5a) (w 0xc9615887468647 0x12193c31f0779 0x35c2ec42ab8556 0x167206bc15d0562)) (q (w 0xaac080432b8a1a 0x162c11f8097139a 0x8542f685f30bf2 0xf5c195410182ba) (w 0x1bfa155c2810106 0x84e1f881a70426 0x21ca195c2c10dfd 0x4c29187f905e2))) (q (q (w 0x20043ff8197100a 0x9ac19387a3005e 0xc9c07b8804865b 0xbc4008013065a) (w 0x12940d343318f46 0x1c4c1d383310dfe 0xcb2198c32d1132 0xae443c433588f6)) (q (w 0x6640cd8157027e 0x200400981390412 0x118419142b9805e 0x14343ec82b90647) (w 0x4c293878b065a 0x1fe43d1802f1002 0xcd419882fd0a46 0xae419180588573)))))) (q (q (q (q (q (w 0x4c293878b0a1a 0x1fe43d1802f1002 0xcd419882fd0a46 0xae416088728573) (w 0x149c3c58327100a 0x1e8c01788011066 0xadc4b186ba8573 0x201436e842d023a)) (q (w 0x1a2191c2b9064e 0x11ec2ef432d88c2 0x27436e433185ea 0x1efc03c807b0c3a) (w 0xae4397889b01b2 0x142c10f878b100a 0x150c16f80bf074e 0x1ffc19881a701fe))) (q (q (w 0x20cc3ec8327032e 0x2740a78702813b 0xe9c18387f908c2 0x1ffc198845b034e) (w 0x97204ec833032e 0x200c0cd853110da 0xe4424c84a70382 0x1fe4230814f087e)) (q (w 0xacc17c831d0a46 0xae4402821f0f16 0x65c3ff845b0a16 0x2fe19387d91066) (w 0x128c0d3c7fd0db9 0x21f440182750502 0x4fc0a6821507d2 0x87c3c582b30882)))) (q (q (q (w 0x116c28582b9100a 0x118419381970ffe 0x1f6441985230ff2 0x9d414081a685bf) (w 0x8541f4887d1006 0xacc09f814d0872 0x69e15c8327100a 0x1cbc184861d01a9)) (q (w 0x2ec36e40d59066 0xc9c40280f701aa 0x142c37f88330572 0x24c0ca40bb8fb2) (w 0x2ec12e80c50336 0x1fe423082df034e 0x1e2c15c82c90a46 0xcc422d850b043e))) (q (q (w 0x1f6441981970ffe 0xc5204ec0bf013a 0x274066838b065a 0x1cbc0cb87ff0662) (w 0xe2c398409d9066 0x222a05fc72f019a 0xd64401815d034e 0xe9c18c83f10426)) (q (w 0x1e2c04e852b0566 0x201415c850b043e 0x2fc29187f9064e 0x1f64419847b0662) (w 0x2ec12e819a819b 0xbf414b82f9034e 0x2fc29187f90566 0x79c295847b0662))))) (q (q (q (q (w 0x1e2c41980cd0d1a 0x1bfc1938805043e 0x27415c87d90a16 0x2ec23d84408177) (w 0x75403f84cc8177 0x73405d813f029a 0xe6c3fd86ff0d1a 0x193434585a1125a)) (q (w 0x33417e82970d02 0x20cc29187f90566 0x1f64285809d0a56 0x1e2c15c8327100a) (w 0x1e0c0a6407f843e 0x95c3df40bb827e 0x126444d853101b2 0x222c21e82f91006))) (q (q (w 0x1fc07f80bb0882 0x1fe406682fd052e 0x11ec19880bf0a46 0x20cc1cd82b30e5e) (w 0x14ac341883f0d16 0x142c10f878b013a 0xc9c40282b90fb2 0x276c4cc820c80ff)) (q (w 0x1ffc03480bb908e 0x274295868100fe 0x1e2c15987d90a16 0xae41938805043e) (w 0x97438840699066 0x24b43fc824502ba 0x142c295868b08de 0xc3404a81530fb2)))) (q (q (q (w 0xae419388050566 0x2c437f87130132 0xc840cd407f9066 0xe4425381c11006) (w 0x1fe4230814f087e 0xc6418e87ff060e 0x201415982f9032e 0x1c4c04c82b9064e)) (q (w 0x1a403f845b1066 0x2472034c21f0f16 0x1f6441f83d70a1e 0xb44018860d085a) (w 0xae419388050566 0xa1c04986dc80ff 0x14643f4807f0506 0x146c3c582b9018a))) (q (q (w 0xcca03fc0691002 0x1fc134826102ba 0x1e2c15985170ff2 0x201403488010a36) (w 0x244a03fc2b9064e 0x17ec1fb88a702fe 0x9841e882830a22 0x141a04ec2b304d2)) (q (w 0x1f7c2fd844704ca 0xae410a85111422 0x2fe19388050a62 0xff204ac0950e21) (w 0x31c0f484cf0686 0x13e40ae884503de 0x8d40a68275138a 0x1bfa063c2b3046e))))))) (q (q (q (q (q (q (w 0x1b743ec80af00ca 0x31c039809301ea 0x14643f480bf012a 0x1eec03f8099013a) (w 0xae419388050ff6 0x146c3c585170ff2 0x1992039c0691002 0x1cc401807f8a32)) (q (w 0x2002039c0691002 0x1fe401806900fe 0x161404ac04705dd 0xb24193853b09a6) (w 0x13a421e409d8572 0x127c0a680af8336 0x14bc15c8327100a 0xbfc468851b0f16))) (q (q (w 0x200403f809d0ffe 0x146c400409d80d2 0x17dc36e40bf80d2 0xc9c40280c50126) (w 0x98405f878b0572 0x1fc28780691002 0x26446f8244818f 0xc9c40282b3018e)) (q (w 0x2fc3c5815d0572 0x200404e85170ff2 0x251c19140c780d2 0x1b7404980c50132) (w 0xae419388050566 0x1fe405f878b02ba 0x2004130809d0a2e 0x31c3ec40cd80d2)))) (q (q (q (w 0xae403f80cd050e 0x19b41a1835e818f 0x1a9c299860b04ae 0x242447685f90d36) (w 0x144410a83d1025a 0x12fc25a80c70506 0x1e2c159815d113e 0x1fc298809d017e)) (q (w 0xae43fd87bb00e6 0x1a440085170ff2 0x8a034c327100a 0x61a011c157027e) (w 0x200428584611376 0x7cc3ec80410a32 0xae402c80570d76 0x9ac03485230ff2))) (q (q (w 0x22b429e842c80e7 0x1f6435d878b03e6 0xc9c40280570a36 0x20043f480690572) (w 0x200a03fc0731066 0x1fe039807f0cca 0x1fc034c05900d1 0x66c38680bc80ff)) (q (w 0x2fe0a68236813b 0x158a063c27d0cd5 0x57444340cd808e 0x5240cd40d588be) (w 0xee0b4803b035e 0x3c00a801901e9 0x561f083db001f 0x3d200cc40f0f71))))) (q (q (q (q (w 0x64a06cc69f062e 0xb041e8403b8076 0x526146808681ef 0xec0cd805101e9) (w 0x24c118829303fe 0x53412e80f10536 0x53e09086de8077 0x178a0b4c25d0015)) (q (w 0x7e439a417f81f6 0x65e1d78326832b 0xb820bdc17b0c4d 0x1b3a063c0c70312) (w 0x48c12741898242 0x7ec41d82730d9e 0x14a408b86fd0a42 0x1434295868b0b42))) (q (q (w 0x622091c3ab0fe2 0xeac07d85e30556 0xf0c01b41238246 0xad409084330c0e) (w 0x1641a3833105e6 0x15bc1c1850d0a52 0x1fc41d582cb0bc6 0xeac091845b08ba)) (q (w 0xd5428f831f0dda 0x14843c341238a3e 0x1f5c08b86fb0e5a 0x1434295868b125a) (w 0x69e08b86fa8313 0x1e7c28f8189063d 0x132c2dd41898246 0x1bea0e0c417119a)))) (q (q (q (w 0x14843c381171046 0x20cc1c181c10fca 0x62422d845d0fc2 0x48c3cf87db0fae) (w 0xeac0b441238a3e 0x53418b809c8313 0x97402c830b0a42 0x48c0c48123032e)) (q (w 0x1c5c22e87f08313 0x259413941c182da 0xac37d824f00ee 0xfc18d81170252) (w 0xc2c0a680bd013a 0x117428f879f0a52 0x48c12e80590fb6 0xc7c3f081890f0e))) (q (q (w 0x272015c5210312 0x53401fc0bd007e 0xa6c18f83830532 0x48c12e80590056) (w 0xae18f812b0a42 0xb440d281b31011 0x1a64158842b0396 0x48e28e802a80ef)) (q (w 0x6d428f852103f5 0x7d4295868b0c2a 0x1bb43f887a108c2 0xeac0cb851f0256) (w 0x62628e81230a16 0x19ea0d9c1170de5 0x1bea0dac21b071e 0x12b43a841cd821a)))))) (q (q (q (q (q (w 0x14ac34585a1042a 0x740ea41f98a1a 0x57404d80090286 0x16842ed83d1069e) (w 0x26496821502b6 0xac405183c105a9 0x45c37d85210f0e 0x1f8423188b103ea)) (q (w 0xc7c0c4851f0fae 0x48413841438246 0x1a2c30a82d48313 0x7fe009878083ab) (w 0x5520a3c25f028d 0x147c18041bb8376 0x1dec2f1420d8756 0x7c23980fb028e))) (q (q (w 0x11440c1802d0a06 0x1bb40c3815d05f6 0x106438e84b3098a 0xac428f87ed0dfa) (w 0xc0a1856f0552 0x16842ed892d0476 0x14ac340864d0d16 0x147c0ac401f8246)) (q (w 0x142c106801f005b 0x1bb200fc1970756 0x48c230851f0a3a 0x178c14282d6828f) (w 0x147c0ac861501f6 0x65c1d58147003e 0x51c295868b0286 0x142c463401f8a16)))) (q (q (q (w 0x51c1d5802d003e 0x147c094824e803f 0x7c09181f30a52 0x7e1d5802d032e) (w 0x24b42ec851f0fad 0x4b2016c15d0d16 0x4c44b2412d8506 0x1bec016852b0a1a)) (q (w 0xc7c091800d022e 0x7c29087870286 0x4c628e87da805b 0x4c2016c01f005a) (w 0x7c091802d08c2 0x1860308154805b 0x7c01688b1063d 0x1b8c140879c803f))) (q (q (w 0x1ac2016c50d0e0a 0x1cec3c74123823a 0x16f2098c493091e 0x204a0a1c6770eee) (w 0xa7c0ca4147842e 0x14643ca41558e72 0x160c153892682b3 0x17e434c89cd02c2)) (q (w 0x181431085b30c16 0xf2c1e28513058a 0x29a0c1c2b1042a 0xac40c184b702aa) (w 0x4342918707101a 0xc0ac8519102a 0x146441041558a4e 0x2120aac15502b3))))) (q (q (q (q (w 0xacc01282d11126 0x1a9c0e582ae810b 0xfe4260855d1352 0x4cc08341838566) (w 0x85433b89cd02be 0x246c0118224820f 0x8e0f3892d0b42 0xfcc2ae89a90d4e)) (q (w 0x203433b81070ba2 0x40c0a3827f0a46 0xacc10a87cb102a 0x144c1cb80590536) (w 0xf141e581550a32 0x41c20b8828820f 0xf0c0aa85190f2a 0x7ac08786c0820f))) (q (q (w 0x41e2938106821f 0xe5c081858307c9 0x4ce26988150a26 0x21628980850205) (w 0x182c383810f05a9 0x273417385f907f6 0x60c302865b08ce 0x85441482b30266)) (q (w 0xf2c1e287950a3e 0x41c26987cb102a 0xe5c192410f8a4e 0x51424c854f04ea) (w 0x43c41085130786 0x4cc10587068267 0x149c3ca41339146 0x8a099c133028f)))) (q (q (q (w 0x12e435389a9072e 0x17442de83f3054a 0x8541e583c50a26 0x8e13b827f0566) (w 0x26a4308842300e9 0x8c0f684bb05aa 0x9d42a880590932 0x20541e182b3010a)) (q (w 0x20a42c381470f96 0x1084164839b0266 0x43c410810708b6 0x73c2c440238a32) (w 0x146401187e280eb 0x1b941e787e28047 0xfa2011c5190046 0x85419282b10112))) (q (q (w 0x1f8a044c5110506 0x14640118827079a 0x18603180608047 0x714031c0890399) (w 0xf341e981d703fa 0x18412341078a76 0x147c414406185ea 0x7d41478055021f)) (q (w 0x1c1a02ac0231042 0x1b9402a8133821a 0x29a02ac7e3079e 0x9dc33b89cb03e6) (w 0x20a43e5802504fe 0x3c254806082ab 0x1c1c0688543136a 0x8c1e1851f02aa)))))))) (q (q (q (q (q (q (w 0xf2c1e28107104e 0xa3c3f183cf0dca 0x1f9a011c51900aa 0x146c3c340558a2a) (w 0x41e09087f880c3 0x2ea0aac1210fb1 0x2ee15985f90a96 0x8e090802300e5)) (q (w 0x1e6a039c4af05a1 0x25720afc83b0566 0x640074183908e 0x662bb8381019e) (w 0x4220c3c4a90a91 0x68a05bc099016e 0x42600c8577030e 0x51a0c3c0830fc5))) (q (q (w 0x1f8c28982810206 0x146401186e5030e 0x6a2011c519021e 0x8c3d687e3079e) (w 0x47c3d641879002 0x1eb40958186832b 0x1e02011c5190046 0x9d426a41878a4e)) (q (w 0xcf43388374832f 0x3bc07981710196 0x8f42df88470586 0xfec34d86910c8a) (w 0x32e14681370a62 0x169a079c00d035d 0x341c54171801a 0x6a600682008347)))) (q (q (q (w 0x226a0d7c00d0379 0x3401d41bd801a 0x3600682048077 0x203425a87d1028d) (w 0x211c08a87070a46 0xfec01184250c86 0x1b020e2c1150e0e 0x43a0e5c373024e)) (q (w 0x200441081cb038a 0xefc2a741c58f5a 0x73e08a87068397 0xfc41fd83930e0d) (w 0xe6c04287e283af 0x21408741eb8502 0x51c140839b0fc6 0x2163728801038a))) (q (q (w 0x1f8c04185130205 0x214087822f0502 0x5e2042c1470dca 0x1f610a807d0102) (w 0x5d2040c73d0211 0x165400885e50392 0x27c04d80c9018a 0x167c03380ef0132)) (q (w 0x17402f805b0b82 0x89c43d85ed0bea 0x144c3608197042a 0x209c3f181270106) (w 0x8c3ca82c1047a 0x4fc0cc88150f96 0x21414d82090336 0x1c1c41483fb0dca))))) (q (q (q (q (w 0x147c2938059022a 0x1c1a02dc7ad109a 0xd3c16080990216 0x17e41df86bf07a2) (w 0x78c04385ed0d66 0x1be413a89b503ca 0x135427a84ef06ce 0x1f8c23d81a90946)) (q (w 0x1eb404286e50af2 0x16c3ca880d1052 0x21c3f1405b9002 0xa3409b869b0b42) (w 0x1b943ca805b104e 0x4ea02dc8291002 0x13541b382d903b6 0x15e423d81a90946))) (q (q (w 0x16e3d6805b010a 0x16c41380cb039d 0x8c41487e30106 0x134c37288150f96) (w 0x20043d6880d010a 0x7ac372405b8a3e 0x16c28f81471052 0x4ac02dc5231002)) (q (w 0x212c040808480bb 0x16c3f186e5016e 0x209c1b8814680b7 0x20a402e87ad00b6) (w 0x16e28f86e5102a 0x16a02ec3fb04b5 0x136c0a2405f832a 0x434383805d1396)))) (q (q (q (w 0x16c01185270f2a 0x2004414805f096a 0x8e406851f1042 0x1ff202ec10d00b5) (w 0xa644da80678946 0x2060458091037a 0x2161bc83030531 0x209c012827500cd)) (q (w 0x139c27840878cae 0x3f43e680d3001a 0xc74254842705ee 0x21c4da8695083e) (w 0x26ac01282750102 0x1c1c32b8827010a 0xa6c02c805b00ba 0x17628f88011052))) (q (q (w 0x17e43058329014d 0x16c10a815d11ee 0x17c02e8829028e 0x50a011c80d0046) (w 0x211c3238537090a 0x272c3058613097a 0xadc1fd81f312c6 0x48428f802280bb)) (q (w 0x1f22011c52300b6 0x16e1598283025a 0x16a02fc281040d 0x23840a4405b8a22) (w 0x14640114081838e 0x21e0ce880e8047 0x20443ed8773101d 0x8c37587f28117)))))) (q (q (q (q (q (w 0xa0c29880728123 0x2441178800813f 0x1b941488876814f 0x1e5404888010fe6) (w 0x20040908023014e 0xf5c01b40a78122 0x24409a40378a22 0x1c1c032814a816f)) (q (w 0x200409086e5022e 0x8c3f980a70122 0x2463f180b70f5a 0x29e167888912b9) (w 0x2de11082890449 0x1f9a064c023004d 0x1c5a065c05307ea 0x34e04885170046))) (q (q (w 0x1ec2077c02f0f4d 0x3543f340fd805e 0x145c069880e8213 0x15d41db40d38122) (w 0x11c011884d0a5e 0x25c4103410b8122 0xa043f384b50566 0x13dc073410b8216)) (q (w 0x141d080b7092e 0xaec12180a5012e 0x206c10185ed057e 0x3bc07e84b505ba) (w 0x57422f82150006 0x161417740058212 0x14023810b005e 0x244065805301a6)))) (q (q (q (w 0x32402987870192 0x1606480530fc2 0x24204bc02f0f01 0x1600280a58a2a) (w 0x1405bc51b0121 0x32e017879e800b 0x39e04880d38752 0x183441f81370fcd)) (q (w 0x1e4a077c28d0f82 0x4264058825108a 0x4240fa86ad01dd 0x14ec28b8585012a) (w 0x29416483d3051a 0x244064800501ce 0x2960658090800b 0x1b62002c0b70009))) (q (q (w 0x1401186db0752 0x5b4458400580fe 0x1084011876904c6 0xbc04840e78122) (w 0x4262b9809481df 0x242073c0e70009 0x145408d41098212 0xc4c38b80d581aa)) (q (w 0x1da428b80230212 0x39c04880050842 0x5b43f080910a36 0x1084011876904c6) (w 0x3f2073c0050122 0x32c04b80810a2a 0x39c048851b0122 0x14540408810812f))))) (q (q (q (q (w 0x20628b878d0fb6 0x14540c782911155 0x1e1c03281b28213 0x20428a81090f32) (w 0x39c00280910192 0x24744124081812e 0x168404a869b0ad6 0x1e4c3f083d71076)) (q (w 0xa3428880050102 0x2dc048809701ce 0x1e341b88810800b 0x40441d4081900e) (w 0x22a40c787e7103a 0x32428a81f50102 0x1b22040c0910a2e 0x202c3c987e102be))) (q (q (w 0x39c04885170102 0x24428d8005012e 0x63c28a86e8800b 0x146c36885170dbe) (w 0x39c04880ef0da6 0x32a002c0050dc6 0x8c048826300a6 0x283c2fe80a08103)) (q (w 0x25625a82150566 0x1c5c04a80cd0235 0x14c03087e50a2e 0x244134802304c6) (w 0x25405181cc812b 0x98c0298061000a 0x18406a80910046 0x145c3f287170fb2)))) (q (q (q (w 0x8c048826300a6 0x98c02987e10102 0x1409080230122 0x25601786f48103) (w 0x24401180d3004d 0x1e1a050c07f012f 0x3a4048851b00c6 0x9c1d48081000a)) (q (w 0x18e01180a100fe 0x1603181210009 0x8540ae89350ef5 0x145c043881080c7) (w 0x20600284d30122 0x213c35b84b306b9 0x182c35383290aba 0x23dc26c85f9125a))) (w 0x1f9c1fa82b310d2 0x8c013800509a6 0x1f6c030815d042a 0x43c0910a2e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4828255632321009331477151394882273417061793822),(1,1491011),(2,16107110453),(3,67),(4,589389166230694606219403856973695744811039),(5,117660092907572),(6,132503634845736),(7,14631420108),(8,85771907293237),(9,1581108),(10,139103322218702),(11,1720444884026351671),(12,9335137992517187502295),(13,981897982155915292),(14,10920940888539839766533),(15,2089081),(17,14429388853),(18,4685909879624235917343),(19,14362280022),(20,126451958202465),(21,140203168571432),(22,4868169541081386663410921189597237),(23,2040001),(24,4686035992508765798431),(27,4612068861783472250909),(28,855785096552194183),(29,132501687664680),(30,117655865049152),(31,574473698805677192465142054952),(35,16712015912),(36,1085495066833854599),(37,9195020328),(39,16912449588),(40,9195003944),(41,8322211925),(42,16711139412),(44,1122344),(45,38388006873149807222235177),(46,1416241616946047114659289559685935325293830161),(47,11806488200064608411677),(48,16710795318),(49,314474552710671590386160705556),(50,4685864854623413854237),(51,1139543211574263965),(52,15033172008),(53,36573843258872979710517265),(55,3099219652964123844614),(56,139104396042404),(57,4686022485558174400572),(58,33854018585804027250221100),(59,6491138628033189119776483652730911),(62,51509329287318229683933761471288352774),(63,1835104),(64,628949706711286881876865097769),(66,132505581248552),(67,628943662082166301178886266921),(68,37782031208725760820109340),(69,42208100602878679869259147054854627381),(70,10000425012),(71,968361341596360756),(72,16643981365),(73,10537312308),(74,136899801382942),(75,65977207750709),(78,574473698252265853157117050920),(79,4686035996357056512053),(82,65976335335477),(83,38388006954214600984723504),(84,36574286156377732552138769),(85,100615448461396),(87,77682376285819732105429032),(89,2311098319362081328184796555477713460535403047150168645662),(92,185592989285589705623300575792623215253167734033711144),(93,8377167518912596803964546518016053),(94,8560118003803140194344),(95,101165002293288),(96,1117010915222388856),(97,4259929638372505564529667108835480893705797676),(99,567642165837551512716315800057129845751828),(101,16710795328),(103,1153060607929049303),(104,1139531116677685405),(105,136895707930688),(107,279805581928377254618731978783),(108,132506252402834),(109,990912328974688415),(110,26374619235),(111,7647018130938571280943393435738153),(112,314474553079777626238512078879),(113,86869539561502),(114,8892199939422297325608),(118,9445872508952140120269),(120,101166076813364),(121,12483674284),(122,9798992004),(123,93696436957029485011869727),(124,299616552193046382318341840913),(125,1139543211977130070),(126,139654687866944),(129,38387674710156541732233236),(130,117653515976756),(131,126454374121568),(135,136353871282296),(141,139654957023358),(145,100066094661648),(146,13208422760010325221414),(152,1720444883825246273),(153,136349978918942),(155,14020097521897922011165),(156,12953526312),(158,8302030241950000717958),(165,136351723798648),(166,11073388584),(167,126458937524252),(168,139099831959604),(169,11074052148),(170,10536878164),(172,131955824722032),(173,11437229051169969790983),(177,103366374359080),(178,262474118076930293647676858374),(179,100617059360808),(180,117653515960360),(181,100616522227752),(182,16979255381),(183,9298240004616753750180),(184,139100905914420),(185,940927521831035346569444827156),(187,9150449853405432553513),(189,15385597936115105923125),(190,14020088509751603200051),(191,1085491219616727126),(193,1860056473481887806),(195,118210385412150),(196,1013415477663924285),(197,513166913346796725143889849449263965683777),(198,11806425149670295044137),(200,6789194543930004275240),(201,8560118009300832780328),(204,8560118009300832550952),(205,8560118009300698333224),(206,314474553042879622396837797929),(207,113945944534685604750417968),(208,12282011700),(209,119861197504711),(210,1396149973036736519),(211,15100182558),(213,4686036011203080994878),(214,519972560685190730473846523740230540312606),(215,12819341489),(216,93091568025197764837515309),(217,123707272380446),(218,124826092403235885968449555),(219,11363685274753373151252),(220,4612231011161266962461),(221,797227852612673577),(222,118210855846020),(223,1153060604707446836),(224,76473413563726246045360213),(225,16710942784),(229,1139540462795194523),(232,1052364497245899770231578312751),(233,2398346975799809400854),(234,207262304419888),(235,74961333807841257200558175),(236,16107044928),(237,9445818463007429484711),(238,6789226075175448133672),(240,314471832295536067992506245140),(248,1044962121572483205),(251,136897520140373),(252,20106723629176317131498320186482860038),(253,117659958976566),(254,12281905236),(255,100059853537332),(260,132504104607784),(263,139102583390224),(264,309519165997544756919495245870),(270,8053899348),(276,17046683745),(277,103916265316404),(278,101715899752500),(281,103366442385460),(282,103366442254388),(284,103365100077108),(286,38388006895683748747452445),(291,16174915748),(292,5152356025789320103266586926432316),(293,101717106917416),(294,12416639028),(295,136353804320784),(296,12416639016),(297,93091752515155400356765716),(300,16711123029),(302,12415565864),(304,16711622708),(305,16711860310),(307,139104396099809),(308,16711622696),(310,100063679094838),(311,1032478867289171909012273487901),(312,864776898751397949),(328,3210026233041367851037),(330,139100906020916),(331,113945095885355379990126633),(332,132505111412776),(333,16175145000),(334,103366442246196),(336,4685968438514355142687),(337,139100905775156),(341,37783396443444094274281501),(350,117660696969302),(355,1139543211976663092),(361,828731056550584381),(365,33853944744784538091667500),(369,38387859380282902230523945),(370,38387859353240412939870237),(372,114852638899398224623665181),(373,115464222261430136812830767),(374,4686035980413466746918),(375,140754200363048),(376,4361032538129263103672664084357151),(383,136905372803112),(386,14020088513048594620445),(389,1908776),(391,123709488152735),(392,136905372737576),(393,139102583701558),(395,15101255815),(404,11806488200064608313361),(405,8264852983588434993207),(407,139104395993264),(408,16174915720),(412,15099740176),(415,14020088513050675093573),(418,127557107761288),(419,1085495068646211720),(421,421971238626495623837783361260723659489286),(424,1441187619047645213),(429,108202919607636519910367311),(432,25994340227052891329839108),(433,136354542321692),(434,8855446084306689687696),(435,633902075796053850299794063534),(438,933445176853336177676560818217),(439,89464347848994209547993124),(450,136353804714048),(465,38387859353256356462649382),(473,67402300461503032393654310),(475,139102583783488),(480,11843354688055209811990),(488,11437445230550093045801),(495,1139532215585316948),(501,138553499295900),(522,132506654711860),(532,136904768757953),(533,1441187618577842207),(534,6442696732),(536,119860593524820),(538,122060220457095),(551,287227781186231017645824933917),(553,2576165632589140860415081416417321),(554,13208765033582005379110),(555,81922609545268),(566,1693422187489140777),(584,4464634542225271103526),(586,1157564208629153856),(609,13503521126143398363182),(611,8486204891529061244949),(615,4685896368825353822246),(620,1157562001754292308),(626,37783433413493434687594525),(666,124826203083700328024465463),(667,1720444883154198590),(670,38388006841624609830600733),(673,14430101663),(678,136354475982934),(683,9482765964655509372982),(689,1148557009912398008),(690,1157564208629399648),(692,38388007003782237519675484),(710,1553778156534546436),(711,1787965337157812228),(717,3514711),(720,3547445),(721,3137845),(722,63473212974265539158703144723340951583),(725,15100182556),(728,139102583504926),(730,4686036011203080978492),(731,139104865665144),(732,981897982156128310),(737,28412044404934394966654998),(740,933445176853336168330711982121),(743,12952256540),(747,3449129),(748,11437373174605322436639),(749,3547433),(752,1783483730447679532),(753,16913186940),(756,14499618272979467206722),(763,314474553190377013793184473117),(764,3383607),(766,3137847),(771,136353804419100),(778,3547457),(779,2013495312),(786,14130777965446639697951),(787,15100018716),(788,314474552489409746191140593681),(789,3416405),(791,15099723792),(792,124825649627337669183201321),(793,139104327958615),(794,4685909879623765975069),(800,8620910540316525224013882622099503),(805,38388006981251042357248031),(806,3383655),(810,1441221704109490207),(812,38388006850631808145678353),(814,16980517028),(815,1157564208025936036),(816,11437553330685045162015),(818,139103255052384),(822,940931148534693700615275003949),(823,314474553190408538990240464925),(827,314470321470415540720478142508),(831,314471832996512338944708681748),(838,38387859407305049750503455),(839,138553565610012),(847,16175079557),(852,1135039063063503012),(855,139646433435735),(858,8191345273908451582099),(865,139652339056761),(868,136905304817776),(869,38387564200847577683779625),(871,117658214146076),(875,11437373174605322534943),(880,8855473070164419616798),(885,136347495702615),(886,126458199482470),(907,139103657705574),(909,4464634540573453697084),(912,12953510009),(913,38387859407305049750601759),(916,2535563671855448907461402672087084),(925,14093884496544365289527),(932,9482761497898112516288),(936,51177732271744540592822693277680771078),(948,138555176222816),(949,115457101795678796068085783),(951,139102583488540),(952,7896071240446439505981),(953,2576175539736011313440872974442549),(954,138546787590241),(962,36574286196931570010931217),(968,9371648620261259255829),(974,36574286156377732552253471),(980,126035018141778574823579701),(990,287228385649131817761157406740),(995,413521845775871021164353986589),(999,136347495694366),(1001,140754200363060),(1002,136901815337012),(1007,38388006954214600514904086),(1015,8855473069064907989020),(1022,1139540462795194525),(1035,8855473088856117289024),(1046,1441187618913443871),(1047,8855473083358559150134),(1049,15034138745),(1050,123159664599125),(1051,1720444885033271358),(1052,314473948506191866878059012134),(1053,11363577191111229612061),(1054,14093884498192760234015),(1055,3416445),(1058,314474552710793193074127724585),(1059,3383679),(1061,123709488226454),(1063,130300450308180),(1066,15237582609869884022815),(1069,1139543211976360020),(1073,2398355982999265452054),(1074,12952797214),(1077,123709420126236),(1082,123707943551006),(1083,136354542321694),(1084,36572293687334791633207316),(1086,35061247124809994111172644),(1089,314471831225602389870454898708),(1090,38387453524891682856165414),(1093,139104396050596),(1094,1085495068646228104),(1095,102763159193687218027266068),(1098,2398346975800010784799),(1103,314473646274736963220765335593),(1107,3416373),(1109,139653077254174),(1110,4686035992508765700127),(1112,15100182592),(1113,6443139136),(1114,123709420126272),(1116,10536878144),(1119,9150598436451156107305),(1124,11806488200064943972400),(1144,4685765761687045423142),(1145,136901613486132),(1146,136901613240372),(1147,11437553318590417354790),(1153,35061247124806145618976788),(1156,38387896201690914952200230),(1161,11363716799950899028004),(1163,1396149973036736550),(1165,11437553318590417379366),(1166,14020097521899197399100),(1168,38388006895662307465281567),(1172,37783433390988081605623868),(1174,3547447),(1177,1153045214430625887),(1179,1720444882952634419),(1188,2398355982998929981462),(1189,14093884496542821785631),(1190,17181909176),(1195,136904834941012),(1198,1720444885033402430),(1201,1441187619047546897),(1202,16912425077),(1203,140754468872380),(1204,1080990362929848404),(1212,115457101809195093984813111),(1213,11806479192864413949969),(1215,9297978754048064987190),(1216,9298194926832661831741),(1217,14093884498192089202719),(1218,136905372737720),(1229,118203875909655),(1243,38388006981251042357248055),(1251,89464348038150891925479460),(1288,11437553318590417379350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613037 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x14c41e189331211 0x28610a82b300b6 0x9c18880d300fd 0x2de04880050046) (w 0x1a9c1d2844d0abd 0x180449687a90b36 0x28c16086610bf6 0x57408b80950806)) (q (w 0x14c44c282550f02 0x1fc0528053071a 0x1407e80b7012e 0xbc01180270386) (w 0xbe04885150122 0xbfc17784d309b1 0x244188807f0752 0x27c0118027000a))) (q (q (w 0x1fc1fa802f0566 0x9c00280910622 0xea411480610046 0x14048831100fe) (w 0x21a04ac023004e 0x14269809112ae 0x1da2043c095005e 0x14043807f10b6)) (q (w 0xe0c05040978122 0x254040815d0fce 0x244043807f0afa 0xbc04b853b000a) (w 0x18a043c09100c2 0x204029805b072e 0x8c013808702da 0x1e4202dc095005e)))) (q (q (q (w 0x45c38587bd0242 0x14c141851300b6 0x21c1d4807f005e 0x1b4202dc023004e) (w 0x1bcc03280638242 0xbc4c2811704aa 0x9c04383a900fe 0x16c00280910046)) (q (w 0x1e6412a8984805f 0xea403f805b005e 0x9c0028091010e 0x1604885150046) (w 0x203a011c1a502c9 0x5f4111402f8e2e 0x1e6202dc0050a1a 0x7c4084081803e))) (q (q (w 0x24600f882a810f 0x1ec204ac01f0e15 0x7c4024097803e 0x28614d888a813f) (w 0x16e14581b700b5 0x1428682b30e35 0x14340d888c8814b 0x28205bc27f000a)) (q (w 0xa0c05240a1827e 0x1ae429186bc814b 0x33608386de8193 0x34e00f812b1009) (w 0x8e15980231235 0x1e1a06ac01f1049 0x7c3fb40e78a4a 0x34e069809681d3))))) (q (q (q (q (w 0x30c2ae84fd06b5 0x30e15981310e76 0x1ba2077c01f0fcd 0x168402d4101803e) (w 0x16e341883f0d16 0x31a084c5230f49 0x1a0c002850d00b6 0xb6a02dc68b0b42)) (q (w 0x1014453883f02e6 0x18341a183c7072e 0x1954494864b00e6 0xadc00285310a1a) (w 0x42e05b80c2818f 0x1faa093c2b712c5 0x1fa096c5250a4e 0x1394435413582fe))) (q (q (w 0x1e2409a87f70a62 0x7c3eb807f0fe2 0x4ee09680050a46 0xcba09ec13d0d69) (w 0xdc441880f03ce 0x4f436f84c70502 0x1e9400782f30812 0xcc43ed83470636)) (q (w 0x4ac18b80d9010a 0x1428680590706 0x21c3f5880b0f1a 0x116c002813b0ff2) (w 0x5c011413b825a 0x17e442381ed09ae 0xa042f6867f1106 0x14286883b0106)))) (q (q (q (w 0x22d4361886b002f 0x1fc3c4801f0fae 0x4ec002812d0fda 0x5c06640238a46) (w 0x4b43c68087100e 0x8c002813b0fb6 0x5c0958816802f 0x4ec26980230ff2)) (q (w 0xb9437e4017800a 0x45c36d87f70047 0x1e8400281210a3a 0x94a096c7eb0256) (w 0x168400382e500fa 0x24b415981a5042a 0x14286852b0d16 0x149c3c680cd0277))) (q (q (w 0x3360028087002e 0x1e9200bc0170259 0x148c00b80cd0256 0x1bea00bc07f002e) (w 0x48408b86cf0522 0x33600283ab0736 0x1fc00283ab01ce 0x5c1d588b3002e)) (q (w 0xe6c00286ed000a 0x1bc11140e7802e 0x1be002850d0442 0x182c01985f900f9) (w 0x17c43188f10206 0x1c28682810c6a 0xce1598005042a 0x20ca02fc3ad0009)))))) (q (q (q (q (q (w 0x1114073807d8842 0x1fa073c523000a 0xac357412d875a 0xe120a1c00501ce) (w 0x17c03f81fb019a 0x1fa066c0050a52 0x3340a2c05f0256 0x45c01886fa819b)) (q (w 0xeac1c28283028f 0x14294805f00fe 0x2ac06241498286 0x784319807b0d3e) (w 0xb9415b840308ba 0x45c36785b10502 0x17c33280590242 0x178c0178053076e))) (q (q (w 0x39c002850d0292 0x5140a180cd04a2 0x14286872280bf 0xf5c32540cd8506) (w 0x48408b86cf0dfa 0x143414183af0fd2 0x39c01587f70fae 0x1401e805f000a)) (q (w 0x8c367414380be 0x3ec09081c1022e 0x39c01587f71066 0x178c02f87d7000a) (w 0x1402f803d0286 0xf7c427854e8047 0x1b643f08275010a 0x1dc17880250fca)))) (q (q (q (w 0xe6c09d8131075e 0x211c345892d0c2a 0x14286852b0d02 0x1dd4002402b8046) (w 0x10c419b8676807b 0x1bec06882770a86 0xebc00386d900de 0x193434481d10216)) (q (w 0x2dc1cd813b042a 0x69450885a10c2a 0xacc29b868b125a 0x14342958681108e) (w 0xf401480050046 0x9b400280e70056 0xebc002402b800a 0x7c01587e7007b))) (q (q (w 0x2943c3402b800a 0x1f9a02fc005075e 0xac02f8077875e 0x1e7a015c005003e) (w 0x14015805f875e 0x33c076801a8057 0x48401685770536 0x212c06184b30d1e)) (q (w 0x185405b813b108e 0x193410a86410b42 0x284407f80990d12 0x2ec03f868b125a) (w 0x14286852b0d02 0x8c1cd802b002e 0xb62d587d88037 0x4ec320801b0002))))) (q (q (q (q (w 0x24b434482150566 0xac00b864d0d16 0x14ac34088470262 0x14011839b0a1a) (w 0x1417280628003 0xac000878b0366 0x6e31387a28003 0x1eac00d80a10ea1)) (q (w 0x1c16082f1034a 0x19043d787a70b42 0x19341cd8017042a 0x1a24345892d0d02) (w 0x14011850d0a56 0x43c087a310ea 0x48408040018056 0x20404b809f1076))) (q (q (w 0x1684000801b8fce 0x7c286852b0d16 0x10b2000c02b000a 0x2943c380cd0556) (w 0x5ec3d14063800a 0x401580630f3e 0x14286852b0d06 0x1a2c2d0802b0036)) (q (w 0x1400f850d0a56 0x2143fe84308003 0x1b6442787e10662 0x117401180590fca) (w 0xf43ed801b800a 0x96073802504ea 0x3442a183310861 0x1bec3f286d90fc2)))) (q (q (q (w 0x1422e8059075e 0x8c1cd8033004a 0x1c0408686de8057 0x39c01980250056) (w 0x9600080230736 0xa62015c68f1005 0xe0c19880cf0346 0x1a409086e30aee)) (q (w 0x5c22e80590056 0x8c1cd80050002 0x16341d8402b804a 0x26c08180830042) (w 0x22540e9887d02c2 0x1c286802b0502 0x9400b82b3042a 0x8600280230736))) (q (q (w 0x1a40d380830205 0x10b414080050a1a 0x12010c0250042 0x155c067402584da) (w 0x2142dc80250f16 0x20bc22e80590662 0x14010878d0f2e 0x86000802301ce)) (q (w 0x33a015c05f0009 0x3c01587a3092a 0x205c02c80850662 0x8c07380210f5e) (w 0x1ba010c001000a 0x112c3ef895d0b46 0xacc10a828302c2 0x1dcc17680330116))))))) (q (q (q (q (q (q (w 0x8c00f839b0a1a 0x14ec000800501ce 0x31c044402b8042 0x5c22e8283000e) (w 0x18e011839b000a 0x2254305844b0305 0xacc141806306a2 0x18e011839b002e)) (q (w 0x1a421684e5034d 0xac03180050a62 0x1b42015c0210002 0xa641798037027a) (w 0xc5c1c183470812 0x16e41d7878b01b2 0x16419880850f0e 0x39c011802b105e))) (q (q (w 0x84000845b000a 0x1b4c01e88b88057 0xac3c0879f09ca 0x8600280210a62) (w 0xdc04880150031 0xa64179813d0202 0xc5c1c183470812 0x3c01e809f01b2)) (q (w 0x3543f38331010a 0x204404b845d00b2 0x39c000845b0042 0x60028023003e) (w 0x245c0ec815701c9 0x4e416482c105e2 0x1434295868b125a 0x5602c8023000a)))) (q (q (q (w 0xa408a800501c6 0x66000800501ce 0x9d42e180eb0035 0xebc06289130132) (w 0x21e42fd807b114e 0x66c0ab813f122e 0x11740ec82090332 0x1409c82c90a1a)) (q (w 0xb0402c845b042a 0x14073802907f6 0xd9c0ed81988037 0x1b8425182090af2) (w 0x16408a801b0e12 0x4e4002801f01ce 0x66000801908b6 0x211c09b883d0b9d))) (q (q (w 0x6e3418681107e 0x8f40cc82090fdd 0xb0449083fb02ae 0x14ac22d82150272) (w 0x39c00d811f0a1a 0x16408a86fb000a 0x400c8005075e 0x1400f80768033)) (q (w 0x5443240198032 0x56011839b002e 0x66c0cc87c70fb1 0x116c09c80590256) (w 0x5c22e81d90412 0xb2400280230736 0x6e08a832a802f 0x47c09580170db9))))) (q (q (q (q (w 0x34c00a812b0036 0x416480050032 0x5e002826d002b 0x400b812b0f15) (w 0xebc36c4001802a 0xb940024015800a 0x8c2938000802f 0x6603b88048003)) (q (w 0xadc1d789630d6d 0x1407180050002 0x38c00b80148037 0x1a2c30a801b023a) (w 0x56002850d0a56 0x1435b806b0db1 0x44c08683af0002 0x1402f8015000a))) (q (q (w 0x7c00c401580fe 0x48400ac015000a 0x428680a88033 0x258c317401b800a) (w 0x1a2c30a8017056e 0x14000850d0a56 0x1ac0024021802a 0x1b1c19c80238002)) (q (w 0x8600c80150042 0xa0400d81290d89 0x1400f80210202 0x5408b8019002a) (w 0x14e413d826e8037 0x9040fc809b0696 0x1c10a82c102b6 0x14ac345892d0d06)))) (q (q (q (w 0x8600280010a1a 0x6436986f5030e 0x1e9c002801f0f62 0x5600a81170036) (w 0x148c00cc0290ff1 0x6e000800508c2 0x13406280110242 0x640024011816a)) (q (w 0x118422d81f10033 0xa600a8001000a 0x118c29180d91015 0xa4000800508c2) (w 0x4406280ad01ea 0x4002852902ee 0x113c0a74011802a 0x1af43ed82b703e6))) (q (q (w 0x148c38088110f1a 0x118400f850d00ae 0x4400d8001000a 0xcc36f4011802a) (w 0xe6c3fc88110f1a 0x4342918005003e 0x118400881170053 0x4600a8001000a)) (q (w 0x240a00dc01b0029 0x41c36f82b7042a 0x143438088110f1a 0x148c000800508c2) (w 0x1400f801b0842 0x46008807b002a 0x400284610051 0x4600a8011022e)))))) (q (q (q (q (q (w 0x4200cc4610031 0x5423081090a4e 0x1bfa008c001000a 0x27c3fc878b01ee) (w 0x38a00ac001000a 0x1a2c49683d10582 0x14000850d0a56 0xdbc489401b804a)) (q (w 0x204004815d0282 0xe6c00d881d012a 0x14ac34585a10bb6 0x14000850d003e) (w 0x8408f86de8013 0x1c04408878d100e 0x24b400880150012 0x143400f852b0d16))) (q (q (w 0x440958523000a 0x2439080108013 0x140008019000a 0x454008812b0a46) (w 0x1441980098022 0x2409a87f08023 0x20d400487d6802b 0x1dba00cc0050012)) (q (w 0x243fa80190242 0x24094820e8037 0x6445a801b0046 0x16a00cc0090fea) (w 0x1a2c30a82eb072e 0x1f5c14185b507aa 0x14342958681108e 0x108415e87a10032)))) (q (q (q (w 0x1400f80110d86 0x67c108401b8012 0x6b4156801b03ea 0x185442382eb019a) (w 0xf1c1ea868b0d02 0x1b0c12485b50a56 0x1e84141801f0fae 0x14340088421057a)) (q (w 0x1fb40028001000e 0x1e00c853b0012 0x1a008c005025a 0xce200cc005075a) (w 0x1f9c0168023002e 0x1c1d58421003e 0x22ca008c011000a 0x1c1d580110032))) (q (q (w 0x2403e4007800a 0x6ec1974011800a 0x54319869f00e2 0x178c017801100fe) (w 0x1c23084630012 0xe1200ac001000a 0x7ec361819d0256 0x14a400a801100fe)) (q (w 0x1c23084630012 0x1494002801f0002 0x400284610dda 0x37a000c009000e) (w 0xa544b3400587e2 0x40b440078002 0x4614388448013 0x41200ac4b5113d))))) (q (q (q (q (w 0x6bc01c40178002 0x5ac1258193017a 0xf4c00840198002 0x6e000825c8023) (w 0x414d814d1115 0x3406d812e8043 0x66c04e800f0092 0x148c02c8247007e)) (q (w 0xec14d814d010a 0x272006c4210002 0x32007c0f500a2 0x1084164803b07d6) (w 0x2400d80210002 0xd140368364801b 0x2f401f84350636 0xc2c02c800f0336))) (q (q (w 0x40a680f10a46 0x24006801b0842 0x14ac00281aa801b 0x1f6c002c2b308c2) (w 0x8e11483af0f0e 0x8a012c461138d 0x4ca011c52312ca 0xa1408e86c100ba)) (q (w 0x1f8c1e6881504f2 0xa642280110dca 0x1f8c3ca8829079a 0xc2918023101a) (w 0x8e000800d009e 0xfec1d380b10df5 0x114c17e83a307e2 0x1f6c159846102ba)))) (q (q (q (w 0xecc06f402b8fce 0xb6159846102ba 0xae29183af0055 0xcc40d1402f84da) (w 0x60449b804103ae 0x17e442385d711ee 0xca40f9860b0c1e 0xacc033811d0d82)) (q (w 0x1e2019c65d027e 0xc6c0de81a30396 0x128c02b83870662 0xfec1b0403788f6) (w 0x86c49b8043008a 0x211c2eb88f70302 0x182c30789490bf2 0xdc360832903e6))) (q (q (w 0x54c116822b0182 0x20340ae865d027e 0x441482b30a46 0xc011802f0f2a) (w 0xba011c51f001a 0xa4406402f803e 0x1f8c1e688290a46 0xa8c01940298a3e)) (q (w 0x148c406815d1052 0x6f2019c0010a3e 0xe1c13a831b053a 0xfec09784cf00ae) (w 0x4164842101fe 0x10c0228360806f 0x175c11f81810436 0x182c30789490bf2)))))))) (q (q (q (q (q (q (q (w 0x44c360832903e6 0x57401980370e0e 0x4fc0a982b3101a 0x147c32e88290a46) (w 0x423d8029009e 0x8c01780030f2a 0x8e210854d001a 0x20cc006801f0055)) (q (w 0x52014c26d0842 0x117c41c401588be 0x203425a801502ba 0x43c015c8210a46) (w 0xa43f98795001a 0x4c02f400d8046 0x4942aa823e8047 0x3401140298a02))) (q (q (w 0x4c3d640238002 0x36000800d0046 0x3600686eb075a 0x7dc00084d90fa5) (w 0x8e006852908fe 0x40a68059015d 0x443308616805f 0x24b4017815d0c52)) (q (w 0x2c3f389790d4e 0x23cc3e985190a2a 0x87406580610fc2 0x46000847f0a52) (w 0x98428c83a90015 0x400680230022 0x53432f82328017 0x98c08d83f50d96)))) (q (q (q (w 0x11fc3e985190ac6 0x13c294821d0002 0x4600088f30196 0x10842a985851299) (w 0x32c02a82c909a6 0x2c008853b11e6 0x2532008c001001a 0x413080238e92)) (q (w 0x3421082590a76 0xb24008800b09a6 0x14641db80228023 0x108400082610026) (w 0x34008800b09a6 0x146418980228023 0x23d400584d30842 0x440ff82c9001a))) (q (q (w 0x14c131400b8002 0xdb400287d6801b 0x13c4b284610a56 0x1e7c07782c70076) (w 0xec2002c0010026 0x25240398639073e 0x12f41e483d90bd2 0x79c0ab80a70cde)) (q (w 0x14c4138819b017a 0x3c02789650096 0xa6c12e802101e2 0x11143ee8003029a) (w 0x4c3cf80ef0566 0x2c3ec80050db2 0xacc0dc40118002 0x99c027402388c2))))) (q (q (q (q (w 0x4417184b30046 0x1f6407780050db2 0x4009879f0016 0x44798984800b) (w 0x3cc26482668023 0x10540278577000e 0x2c0aa40238002 0x148c0a387d6805f)) (q (w 0x1f6c011802f04e2 0x443f180ef000a 0x1f843ec80130f3e 0x8d2002c0010016) (w 0x411c40118002 0xbe000808c8047 0x6fa019c0010465 0x40b840378002))) (q (q (w 0xf6000808e8073 0x682021c0010fa9 0x40a840458002 0x136000804e8093) (w 0x932027c00108ad 0x413040518002 0x15e000809280ab 0x4a02dc0010299)) (q (w 0x407840138002 0xee000803a80bb 0x2fa02fc00102c5 0x40ff40618002) (w 0xc2c18b800e8003 0x18e02d801b00ba 0x2c00480210ffe 0x14029804d088a)))) (q (q (q (w 0xbc02480f28043 0x364003804983be 0x15dc033c32f04ce 0x14aa035c07f00d3) (w 0xb62858461005a 0x14029806b0269 0x362035c04d0016 0x12619782670092)) (q (w 0x4ac3d5802d02b1 0x8403587ff0fe2 0x8600280530016 0x4d428f80491009) (w 0x2c2b2800700a6 0x1260108005009a 0x35441285151041 0x1fa010c0210092))) (q (q (w 0x3c025803f111a 0x1114005801b00ba 0x1fa007c29b00b6 0x3e4362403f8016) (w 0xf601e811d012a 0xa1c4bd879d0671 0x1854016803d0dd2 0x1184287852b0d16)) (q (w 0xc6c2598454807b 0x6140f3804109e2 0x9d4011813f004a 0xf5c2b485410932) (w 0x25c29881210da6 0x176c41f864d007a 0x14ac34586830d02 0x4c0ae850f08c2)))))) (q (q (q (q (q (w 0x26da011c02f0706 0x1b94012c3d7050e 0x8c3d688290242 0x143c28f847b01b2) (w 0x223a011c5190026 0x16942c7833f003a 0xd405987290bc2 0x19b40da85050432)) (q (w 0x211c22688f7048a 0x24b42ed862b107e 0x172425f84bd0c2a 0xb8c34586830d02) (w 0xe1429585310566 0x118424883ab0d86 0x5742878529003e 0xbe3128982803b))) (q (q (w 0xb3201ac0551309 0x4843038287117e 0xac42ec85f90c16 0x57401a81170e0e) (w 0xc009801d004e 0x84007803f0046 0xd41c2403d800a 0x4c01f8023007a)) (q (w 0x3e0078021000a 0x2c3ff844500c5 0x11c35480328047 0x2201ec01b00b6) (w 0xf441083ab0046 0x3c010853b000a 0x7401688248047 0x7600987ab003e)))) (q (q (q (w 0x1fc401781170e09 0x208436482b30a32 0x1eac011815d003a 0x8400787ff0026) (w 0xe002800b0006 0x14c07d80690099 0x17406c400f809a 0x17da00ec05b0036)) (q (w 0x148c09086df1302 0xfc007850f0a76 0x21a010c0050006 0x42400180210a46) (w 0x17da010c0130006 0x143c09086cf0ee2 0xe1400f86c3001e 0xeac01085290026))) (q (q (w 0x92010c03f000a 0x20a41b180238a1e 0x146440687ad0a3a 0x19443b40258026) (w 0x1474414803b0c0e 0x37429a402f806a 0x100426180750cd2 0x1a44423883712ba)) (q (w 0x14f448e81e903de 0x48430383d7050e 0xe3428782b3005e 0x140078025004e) (w 0xc406851d1052 0x1eb4010803f006a 0xfc0098021006a 0xeac29187f0801f))))) (q (q (q (q (w 0x3c40585171042 0x3ca001c0050006 0x99c197803703be 0x2522002c577000e) (w 0x266c14b400783ce 0xa4423855b048a 0x1934345892d02ba 0x4ac37a400f8d02)) (q (w 0x1e9428b83848043 0x1e2c00e8792804b 0x1ac200ec0030016 0x44408e86f3024e) (w 0x1184295868b0c2a 0x142c00e85230f1a 0x1e2c28c87950f0e 0x19a014c0030016))) (q (q (w 0xc3c587930aae 0x25fc174402f8016 0xa4368802f009a 0x11842958683107e) (w 0x1e5428585230f1a 0xc00e87870a32 0x1e5200ec0030002 0x1e4c00e81fb006a)) (q (w 0x7600580030f16 0x1e6400f85150f29 0xfa001c003003a 0xb8a00ec52300c6) (w 0x1a32014c7db12d2 0x134c0fa80290a16 0x3c295402f88c6 0xbc3cf87a50a16)))) (q (q (q (w 0x7400184630582 0x322007c03f0256 0x1a2c30a89630232 0x142c016852b0e02) (w 0xe6c26982b30052 0xfc00e800308c6 0x18c43404029801e 0x12d4187852b05fa)) (q (w 0x1e7c3d280210a16 0xc231800f0052 0x3e01f812b003a 0xc26985190055) (w 0x14643d64021803a 0x3c01f812b0042 0x4c3cf400f8a46 0x55c05189488043))) (q (q (w 0x66c05e86fb03ce 0x6c02c82b3022e 0xc2c3eb805b0042 0xae1d580088053) (w 0xa6007803f0052 0x1104019857302dd 0x1f8c18582690a5e 0x8c303402d80b6)) (q (w 0xf400981210f5a 0x3c013816d00a6 0x134c01f8029005a 0x342db40238006) (w 0x17f436b400d8bc6 0xa627b84fb1296 0x1bec4b18113041d 0x182c340852b0052))))))) (q (q (q (q (q (w 0x1daa014c7d70566 0x258c3c283c109ee 0x215437d8113049e 0x22c41598029108e) (w 0x118c294803f0bc6 0x3c3eb80230006 0xacc0c4818c8053 0x1a2c01086150592)) (q (w 0xfc001802908da 0x7d40ea40218046 0x142c45a852b0566 0xc23180210756) (w 0x86011800f007e 0x12d422f88851161 0x181a014c21d02ba 0x340fa853d0242))) (q (q (w 0x3c01180210052 0x53a016c003007e 0x7d429e802d0a2e 0xa40068531002a) (w 0x84001803f0046 0x4c1c24015801e 0xbe00a800f005b 0x1e8401280e110e9)) (q (w 0x34017847f0852 0x8401f80230052 0x3e00a8003001e 0x2200ac0ef0fc5) (w 0x20fc1824009803a 0x1fca010c60d0a02 0x55c003402381d2 0xe1405e819b0562)))) (q (q (q (w 0x4c00d80590146 0x16c185839b10ee 0x3c00a83ab1002 0xf2003c0090016) (w 0x134c28c85150236 0x1e00780070006 0x1a2c30a842b1155 0x7c231850b0a56)) (q (w 0xc0fa800f002a 0x1fc007810f000e 0x25c3d640098016 0x6c00480228037) (w 0x74a004c00f0026 0xa1c051882d0042 0x181c43b801b80a6 0xe1400a83ab0242))) (q (q (w 0x1fc00980090736 0x1464004c00b001e 0x1ba402b80428027 0x204406b801b04ea) (w 0x3f43f388ab0a2e 0x14a4013800f0006 0x2c009807f0012 0x1e0048515000e)) (q (w 0x6cc23181f50d19 0x14643ca80810a16 0x7400087870006 0x2600580070f16) (w 0xc4c00184d30079 0x1c00481fb0f2a 0x196409186d08007 0x428a879900ca))))) (q (q (q (q (w 0x1e543c3800d0f12 0x1bcc001800903f6 0x45c3c54001800e 0x6000800b000e) (w 0x13c001c29b0031 0x18402f805b0fc2 0x3d2003c00104a2 0x94402d804500ba)) (q (w 0x149c00040098002 0x208400180088017 0x146c000805f00b6 0x4003800b0056) (w 0x12c0ee81908007 0x16c02280090156 0xe4000816704a2 0x14aa003c00100be))) (q (q (w 0x5422e89650316 0x1f5c3d987dd0fc6 0x429287db0016 0x146c00180070fca) (w 0x2c01540078002 0x6bc0c84007800e 0x24025816b0172 0x9d4128805b008a)) (q (w 0x1494406800300be 0x2c00387f30002 0x2c01680010a36 0x11c00c80088007) (w 0x402d805f0006 0xea441981fc8007 0x1fc000823b002e 0x143f040078016)))) (q (q (q (w 0x2c00b85e300a6 0x1600380010476 0x5402882d30061 0x411d800b002e) (w 0x9d402b8010800f 0x14403280310c0e 0x8ec0058017000e 0x1c1d5814b0002)) (q (w 0x8ec0058017000a 0x146c00040058002 0x14c4b44005800a 0x5c29288ad0542) (w 0x134c000823b0016 0xe001800503ea 0x5c00a83ab0295 0xc000823b0016))) (q (q (w 0x5a001c0010a36 0x16000823b0016 0x1e1d583a90f9d 0x1bec08b800b1065) (w 0x1a004c0030fc6 0x146c00280090006 0xe6c01640038002 0x428d80050006)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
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
  intro h28 h44 h64 h76 h80 h100 h106 h114 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2613037 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4138,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1217,Z2399,Z3578⟩,⟨Z476,Z1512,(R u114 Z2688 114),Z3858⟩,⟨Z740,(R Z1787 u36 36),(R u57 Z2925 57),Z3974⟩,⟨(R Z1010 u28 28),Z2051,Z3309,Z4050⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4162,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1310 u28 28),Z2435,Z3665⟩,⟨Z530,Z1544,(R Z2778 u50 50),Z3882⟩,⟨(R u80 (R u76 Z816 76) 80),(R u37 Z1875 37),(R u123 (R u121 Z3038 121) 123),Z3991⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u44 Z2179 44),Z3339,Z4069⟩⟩,⟨⟨Z141,(R (R Z1364 u28 28) u59 59),(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3756⟩,⟨(R u80 (R u76 Z602 76) 80),Z1572,Z2826,Z3915⟩,⟨Z894,(R u37 Z1911 37),(R Z3181 u64 64),Z4013⟩,⟨(R u85 Z1107 85),(R (R Z2325 u105 105) u125 125),Z3460,Z4090⟩⟩,⟨⟨Z291,(R u76 Z1436 76),Z2656,Z3814⟩,⟨(R Z666 u69 69),(R u80 Z1652 80),(R Z2883 u64 64),Z3956⟩,⟨Z956,(R u37 Z1974 37),(R Z3261 u125 125),Z4031⟩,⟨(R u85 Z1168 85),Z2369,Z3521,(R Z4120 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4149,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1226,Z2409,Z3613⟩,⟨(R Z481 u12 12),Z1517,(R u100 Z2692 100),Z3862⟩,⟨(R u80 Z751 80),(R u100 Z1800 100),(R u57 Z2947 57),Z3979⟩,⟨Z1016,Z2057,Z3317,Z4055⟩⟩,⟨⟨⟨Z87,Z4166,Z87,Z87⟩,(R Z1314 u28 28),(R u80 Z2470 80),Z3703⟩,⟨(R u76 Z539 76),Z1553,Z2793,Z3896⟩,⟨(R u80 (R u76 Z821 76) 80),(R u101 Z1891 101),Z3052,Z3997⟩,⟨(R u85 Z1065 85),(R u44 Z2224 44),Z3385,Z4074⟩⟩,⟨⟨(R u100 Z174 100),(R Z1388 u89 89),Z2598,Z3763⟩,⟨Z621,Z1606,Z2839,Z3941⟩,⟨Z920,(R u101 Z1934 101),(R (R Z3205 u122 122) u125 125),Z4017⟩,⟨Z1129,Z2339,Z3489,Z4096⟩⟩,⟨⟨Z309,(R u76 Z1440 76),(R (R Z2673 u36 36) u50 50),Z3820⟩,⟨Z671,(R u37 (R u1 Z1672 1) 37),Z2900,Z3960⟩,⟨Z968,(R u101 Z1996 101),Z3295,Z4035⟩,⟨Z1187,(R Z2377 u106 106),Z3540,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4153,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1231,Z2414,Z3617⟩,⟨(R u76 Z496 76),Z1530,(R u37 (R u21 Z2719 21) 37),Z3873⟩,⟨(R u80 Z807 80),(R u100 Z1850 100),(R u57 Z2953 57),Z3983⟩,⟨Z1036,Z2086,Z3322,Z4060⟩⟩,⟨⟨(R u1 Z101 1),(R Z1335 u89 89),(R u80 Z2481 80),Z3721⟩,⟨(R u76 Z545 76),Z1559,Z2803,Z3902⟩,⟨Z830,(R u101 Z1898 101),(R u57 Z3106 57),Z4003⟩,⟨(R u21 Z1077 21),(R u44 (R (R Z2245 u12 12) u36 36) 44),Z3427,Z4078⟩⟩,⟨⟨(R u76 Z181 76),(R u76 Z1428 76),(R Z2616 u59 59),Z3787⟩,⟨Z648,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2858,Z3945⟩,⟨(R u114 Z927 114),(R u101 Z1939 101),(R Z3210 u122 122),Z4021⟩,⟨(R u21 Z1141 21),Z2344,Z3500,Z4100⟩⟩,⟨⟨(R u1 Z411 1),(R u85 Z1475 85),(R u114 Z2677 114),Z3826⟩,⟨(R Z695 u16 16),(R u101 (R u65 Z1698 65) 101),Z2908,Z3964⟩,⟨Z984,Z2026,Z3301,Z4040⟩,⟨Z1197,Z2382,Z3566,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4158,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1248 57),Z2418,Z3644⟩,⟨Z512,Z1538,Z2753,Z3878⟩,⟨(R u80 Z812 80),(R (R u100 Z1868 100) u108 108),(R u123 (R u121 Z3028 121) 123),Z3987⟩,⟨Z1040,Z2142,Z3327,Z4064⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1339 u89 89) u122 122),(R u114 Z2586 114),Z3726⟩,⟨Z550,Z1565,Z2814,Z3908⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1907 37),(R u57 Z3118 57),Z4009⟩,⟨(R u21 Z1085 21),(R u37 Z2281 37),Z3449,Z4084⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R u76 Z1432 76),(R Z2643 u113 113),Z3797⟩,⟨Z657,(R u80 Z1635 80),Z2869,(R Z3950 u106 106)⟩,⟨Z941,(R u37 Z1961 37),(R (R Z3233 u59 59) u64 64),Z4027⟩,⟨Z1154,Z2349,Z3512,(R Z4115 u106 106)⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z1504,(R u114 Z2684 114),Z3832⟩,⟨Z704,(R u114 (R u100 Z1754 100) 114),(R u57 Z2916 57),Z3968⟩,⟨Z990,(R u100 Z2043 100),Z3305,Z4046⟩,⟨Z1202,Z2390,Z3572,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4139,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1219,Z2401,Z3579⟩,⟨Z478,Z1513,(R u114 (R u100 Z2689 100) 114),Z3859⟩,⟨(R Z747 u16 16),(R u100 Z1796 100),(R u57 Z2927 57),Z3976⟩,⟨(R Z1011 u28 28),(R u100 Z2054 100),Z3310,Z4051⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4163,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1311 u28 28),Z2437,Z3668⟩,⟨Z531,Z1545,(R u114 Z2790 114),Z3883⟩,⟨(R u80 Z818 80),(R u37 (R Z1888 u5 5) 37),(R u123 (R u121 Z3039 121) 123),Z3992⟩,⟨(R u85 Z1060 85),Z2188,Z3341,Z4070⟩⟩,⟨⟨Z147,(R (R Z1365 u28 28) u59 59),(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3758⟩,⟨(R u80 (R u76 Z603 76) 80),Z1573,Z2829,Z3916⟩,⟨Z897,(R u37 Z1913 37),Z3199,Z4014⟩,⟨(R u85 Z1109 85),Z2329,Z3465,Z4091⟩⟩,⟨⟨Z293,(R u76 Z1437 76),Z2665,Z3816⟩,⟨(R Z668 u69 69),Z1654,(R Z2884 u64 64),Z3957⟩,⟨Z957,(R u101 Z1985 101),Z3291,Z4032⟩,⟨(R u85 Z1170 85),Z2370,Z3522,(R Z4121 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4150,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1227,Z2411,Z3614⟩,⟨(R u76 Z486 76),Z1518,(R u100 Z2693 100),Z3864⟩,⟨Z776,(R u100 Z1801 100),(R u57 Z2949 57),Z3980⟩,⟨Z1021,Z2061,Z3318,Z4056⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4167,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1325,(R u80 Z2471 80),Z3708⟩,⟨(R u76 Z541 76),Z1554,Z2794,Z3897⟩,⟨(R u80 (R u76 Z822 76) 80),(R u101 Z1892 101),(R (R (R Z3074 u28 28) u59 59) u64 64),Z3998⟩,⟨(R u85 Z1068 85),(R u44 Z2226 44),Z3412,Z4075⟩⟩,⟨⟨(R u76 Z175 76),Z1422,Z2601,Z3767⟩,⟨Z622,Z1608,Z2840,Z3942⟩,⟨Z923,(R u101 Z1936 101),(R (R Z3206 u122 122) u125 125),Z4018⟩,⟨(R u21 Z1130 21),Z2340,Z3491,Z4097⟩⟩,⟨⟨(R Z323 u5 5),Z1442,(R u114 Z2674 114),Z3821⟩,⟨Z677,(R u37 (R u1 Z1677 1) 37),Z2901,Z3961⟩,⟨Z970,Z2011,Z3296,Z4036⟩,⟨Z1190,(R Z2378 u106 106),Z3546,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4155,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1232,Z2415,Z3618⟩,⟨(R u76 Z497 76),Z1532,(R u37 (R u21 Z2720 21) 37),Z3874⟩,⟨(R u80 (R u76 Z808 76) 80),(R u100 Z1851 100),(R u57 Z2956 57),Z3984⟩,⟨Z1037,(R u44 Z2118 44),Z3323,Z4061⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1336 u89 89) u122 122),(R Z2482 u108 108),Z3722⟩,⟨(R u76 Z546 76),Z1560,Z2806,Z3904⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1901 101),(R u57 Z3111 57),Z4004⟩,⟨(R u21 Z1078 21),(R u44 (R (R Z2247 u12 12) u36 36) 44),Z3428,(R Z4081 u106 106)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z1429,(R Z2618 u59 59),Z3789⟩,⟨Z650,(R (R Z1630 u16 16) u64 64),Z2859,Z3946⟩,⟨(R u114 Z929 114),(R u101 Z1941 101),Z3211,(R Z4023 u106 106)⟩,⟨(R u21 Z1142 21),Z2345,Z3505,Z4101⟩⟩,⟨⟨(R u65 Z434 65),(R u85 Z1481 85),Z2678,Z3828⟩,⟨(R Z697 u16 16),Z1712,Z2909,Z3965⟩,⟨Z985,Z2031,Z3302,Z4041⟩,⟨Z1199,Z2385,Z3568,Z4130⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4159,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u57 Z1251 57),Z2421,Z3651⟩,⟨Z524,Z1539,Z2767,Z3879⟩,⟨(R u80 Z813 80),(R (R u100 Z1869 100) u108 108),(R u123 (R u121 Z3029 121) 123),Z3988⟩,⟨Z1041,Z2170,Z3328,Z4065⟩⟩,⟨⟨(R u65 Z117 65),Z1341,(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3727⟩,⟨Z551,Z1566,Z2815,Z3909⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1908 37),Z3158,Z4010⟩,⟨(R u85 Z1103 85),(R u37 Z2290 37),Z3454,Z4085⟩⟩,⟨⟨Z258,Z1433,Z2647,Z3799⟩,⟨Z660,(R u80 Z1644 80),Z2875,Z3951⟩,⟨Z944,(R u37 Z1969 37),(R (R Z3234 u59 59) u64 64),Z4028⟩,⟨(R u85 Z1156 85),Z2358,Z3515,(R Z4117 u106 106)⟩⟩,⟨⟨Z459,Z1506,(R u114 (R u100 Z2685 100) 114),Z3833⟩,⟨(R u80 Z713 80),(R u114 Z1757 114),(R u57 Z2918 57),(R Z3970 u106 106)⟩,⟨Z993,Z2045,Z3306,Z4047⟩,⟨Z1203,Z2392,Z3574,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4140,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1221,Z2402,Z3589⟩,⟨Z479,Z1515,(R u100 Z2690 100),Z3860⟩,⟨(R Z748 u16 16),(R u100 Z1797 100),(R u57 Z2928 57),Z3977⟩,⟨(R Z1013 u28 28),(R u100 Z2055 100),Z3314,Z4052⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4164,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1312 u28 28),(R (R Z2459 u16 16) u64 64),Z3670⟩,⟨Z532,Z1547,(R u114 Z2791 114),Z3885⟩,⟨(R u80 Z819 80),(R u101 Z1889 101),(R u123 (R u121 Z3040 121) 123),(R Z3995 u106 106)⟩,⟨(R u85 Z1061 85),(R Z2196 u59 59),Z3351,Z4072⟩⟩,⟨⟨Z153,(R (R Z1366 u28 28) u59 59),Z2594,Z3759⟩,⟨(R (R u76 Z615 76) u108 108),Z1580,Z2837,Z3917⟩,⟨(R Z906 u50 50),(R u101 Z1932 101),Z3200,Z4015⟩,⟨(R u85 Z1111 85),Z2330,Z3467,Z4092⟩⟩,⟨⟨(R Z297 u69 69),Z1438,(R (R Z2668 u36 36) u50 50),Z3817⟩,⟨(R Z669 u69 69),Z1659,(R Z2885 u64 64),Z3958⟩,⟨Z959,(R u101 Z1986 101),Z3292,Z4033⟩,⟨(R u85 Z1171 85),Z2371,Z3524,(R Z4122 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4151,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1229,Z2412,Z3615⟩,⟨(R u76 Z488 76),Z1519,(R u37 (R u21 Z2710 21) 37),Z3866⟩,⟨(R u80 (R u76 Z804 76) 80),Z1817,(R u57 Z2950 57),Z3981⟩,⟨Z1022,(R u57 Z2067 57),Z3319,Z4058⟩⟩,⟨⟨(R u1 Z92 1),Z1328,Z2475,Z3713⟩,⟨(R u76 Z542 76),Z1557,Z2795,Z3899⟩,⟨(R u80 Z823 80),(R u101 Z1894 101),(R u123 Z3085 123),Z3999⟩,⟨(R u85 Z1069 85),(R u44 Z2229 44),Z3424,Z4076⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R u76 Z1423 76),Z2606,Z3784⟩,⟨(R Z643 u5 5),(R (R Z1627 u16 16) u28 28),Z2841,Z3943⟩,⟨(R u114 Z924 114),(R u101 Z1937 101),(R (R Z3207 u122 122) u125 125),Z4019⟩,⟨(R u21 Z1131 21),Z2341,Z3493,Z4098⟩⟩,⟨⟨(R u80 Z399 80),(R u21 Z1449 21),(R u114 Z2675 114),Z3823⟩,⟨Z678,(R u37 (R u1 Z1678 1) 37),Z2906,Z3962⟩,⟨Z971,Z2019,Z3297,Z4037⟩,⟨Z1191,(R Z2380 u106 106),Z3563,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4156,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u57 Z1239 57),Z2416,Z3619⟩,⟨(R u76 Z499 76),Z1533,(R u101 (R u85 Z2736 85) 101),Z3875⟩,⟨(R u80 (R u76 Z809 76) 80),(R (R u100 Z1865 100) u108 108),(R u123 (R u121 Z3026 121) 123),Z3985⟩,⟨Z1038,(R u44 Z2121 44),Z3325,Z4062⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1337 u89 89) u122 122),(R Z2511 u50 50),Z3724⟩,⟨(R u76 Z547 76),Z1562,Z2811,Z3905⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R Z1904 u69 69) 101),(R u57 Z3112 57),Z4006⟩,⟨(R u21 Z1080 21),Z2276,Z3441,(R Z4082 u106 106)⟩⟩,⟨⟨(R u76 Z184 76),(R u76 Z1430 76),(R Z2619 u59 59),Z3792⟩,⟨Z651,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2863,Z3947⟩,⟨Z930,Z1957,Z3226,Z4024⟩,⟨(R u21 Z1143 21),Z2346,Z3508,Z4102⟩⟩,⟨⟨(R u65 Z437 65),Z1500,(R u100 Z2679 100),Z3829⟩,⟨(R u80 Z698 80),(R u114 (R u100 Z1750 100) 114),Z2911,Z3966⟩,⟨Z988,(R Z2034 u36 36),Z3303,Z4043⟩,⟨Z1200,Z2388,Z3569,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4160,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1288,Z2426,Z3661⟩,⟨Z528,Z1541,Z2768,Z3880⟩,⟨(R u80 (R u76 Z814 76) 80),(R (R u100 Z1870 100) u108 108),(R u123 (R u121 Z3036 121) 123),Z3989⟩,⟨(R u21 Z1044 21),(R u44 Z2175 44),Z3331,Z4066⟩⟩,⟨⟨(R u65 Z128 65),(R Z1362 u28 28),(R (R u114 (R Z2589 u113 113) 114) u122 122),Z3729⟩,⟨Z555,Z1570,Z2823,Z3911⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1909 37),(R Z3179 u64 64),Z4011⟩,⟨(R u85 Z1104 85),(R u101 Z2304 101),Z3456,Z4086⟩⟩,⟨⟨Z261,(R u76 Z1434 76),Z2652,Z3800⟩,⟨Z663,(R u80 Z1646 80),(R Z2880 u64 64),Z3952⟩,⟨Z945,(R u37 Z1970 37),(R (R Z3236 u59 59) u64 64),Z4029⟩,⟨(R u85 Z1157 85),Z2359,Z3517,(R Z4118 u106 106)⟩⟩,⟨⟨Z465,Z1507,(R u114 Z2686 114),Z3835⟩,⟨Z722,Z1765,(R u57 Z2923 57),Z3971⟩,⟨Z996,(R u100 Z2048 100),Z3307,Z4048⟩,⟨Z1213,Z2394,Z3575,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4148,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1225,Z2404,Z3591⟩,⟨(R Z480 u12 12),Z1516,Z2691,Z3861⟩,⟨(R Z749 u16 16),(R u100 Z1799 100),(R (R u57 Z2929 57) u59 59),Z3978⟩,⟨(R Z1014 u28 28),(R u100 Z2056 100),Z3315,(R Z4054 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4165,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1313,(R u80 Z2465 80),Z3689⟩,⟨(R Z534 u12 12),Z1550,(R u114 Z2792 114),Z3886⟩,⟨(R u80 (R u76 Z820 76) 80),(R u101 Z1890 101),(R u123 (R u121 Z3041 121) 123),(R Z3996 u106 106)⟩,⟨(R u85 Z1064 85),(R (R Z2218 u105 105) u108 108),Z3352,Z4073⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R Z1367 u59 59),Z2595,Z3762⟩,⟨Z618,Z1584,Z2838,Z3940⟩,⟨(R Z908 u50 50),(R u101 Z1933 101),Z3204,Z4016⟩,⟨(R u85 Z1112 85),Z2335,Z3488,Z4095⟩⟩,⟨⟨Z308,(R u76 Z1439 76),(R Z2672 u36 36),Z3818⟩,⟨(R Z670 u69 69),(R u37 (R u1 Z1666 1) 37),Z2887,Z3959⟩,⟨Z967,(R u101 Z1987 101),Z3293,Z4034⟩,⟨Z1182,Z2375,Z3525,(R Z4123 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4152,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1230,Z2413,Z3616⟩,⟨Z491,Z1527,(R u37 (R u21 Z2716 21) 37),Z3868⟩,⟨(R u80 Z805 80),(R u100 Z1845 100),(R u57 Z2952 57),Z3982⟩,⟨Z1026,(R u57 Z2074 57),Z3321,Z4059⟩⟩,⟨⟨(R u1 Z99 1),Z1331,(R u80 Z2476 80),Z3716⟩,⟨(R u76 Z543 76),Z1558,(R u114 Z2797 114),Z3901⟩,⟨(R u80 Z827 80),(R u101 Z1896 101),(R (R Z3104 u108 108) u122 122),Z4000⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u44 Z2235 44),Z3425,Z4077⟩⟩,⟨⟨(R u100 Z177 100),(R u76 Z1426 76),(R Z2615 u59 59),Z3786⟩,⟨Z645,(R (R Z1628 u28 28) u64 64),Z2842,Z3944⟩,⟨(R u114 Z925 114),(R u101 Z1938 101),(R (R Z3209 u122 122) u125 125),Z4020⟩,⟨(R u21 Z1133 21),Z2342,Z3495,Z4099⟩⟩,⟨⟨(R u1 Z408 1),Z1470,(R u114 (R u100 Z2676 100) 114),Z3825⟩,⟨(R Z694 u16 16),(R u101 (R u65 Z1692 65) 101),Z2907,Z3963⟩,⟨Z972,Z2025,Z3298,(R Z4039 u106 106)⟩,⟨Z1193,(R Z2381 u106 106),Z3564,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4157,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1242 57),Z2417,Z3620⟩,⟨(R Z510 u106 106),Z1537,(R u101 (R u85 Z2742 85) 101),Z3876⟩,⟨(R u80 (R u76 Z810 76) 80),(R (R u100 Z1866 100) u108 108),(R u123 (R u121 Z3027 121) 123),Z3986⟩,⟨Z1039,(R u44 Z2130 44),Z3326,Z4063⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1338 u89 89) u122 122),(R u114 Z2580 114),Z3725⟩,⟨(R u76 Z548 76),Z1563,Z2812,(R Z3907 u106 106)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1905,(R u57 Z3117 57),Z4008⟩,⟨(R u21 Z1083 21),(R u37 Z2278 37),Z3446,Z4083⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1431,(R Z2620 u59 59),Z3793⟩,⟨Z654,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2866,Z3948⟩,⟨Z936,(R u37 Z1960 37),(R (R Z3232 u59 59) u64 64),Z4025⟩,⟨(R u21 Z1145 21),Z2348,Z3510,(R Z4114 u106 106)⟩⟩,⟨⟨(R u65 Z443 65),Z1501,(R u100 Z2683 100),Z3830⟩,⟨(R u80 Z700 80),(R u100 Z1751 100),(R u57 Z2915 57),Z3967⟩,⟨Z989,(R u100 Z2042 100),Z3304,Z4045⟩,⟨Z1201,Z2389,Z3570,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4161,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1309 u28 28),Z2432,Z3663⟩,⟨Z529,Z1543,(R Z2776 u50 50),Z3881⟩,⟨(R u80 (R u76 Z815 76) 80),(R u37 Z1873 37),(R u123 (R u121 Z3037 121) 123),Z3990⟩,⟨(R u21 Z1045 21),(R u44 Z2177 44),Z3337,(R Z4068 u106 106)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1363 u28 28) u59 59),(R u114 (R Z2590 u113 113) 114),Z3752⟩,⟨Z556,Z1571,Z2824,Z3913⟩,⟨Z883,(R u37 Z1910 37),(R Z3180 u64 64),Z4012⟩,⟨(R u85 Z1106 85),(R u101 Z2311 101),Z3458,Z4089⟩⟩,⟨⟨Z262,Z1435,Z2654,Z3810⟩,⟨(R Z665 u69 69),(R u80 Z1651 80),(R Z2881 u64 64),Z3954⟩,⟨Z954,(R u37 Z1972 37),(R Z3237 u59 59),Z4030⟩,⟨(R u85 Z1159 85),Z2365,Z3519,(R Z4119 u106 106)⟩⟩,⟨⟨Z469,Z1511,(R u114 (R u100 Z2687 100) 114),Z3854⟩,⟨Z724,Z1785,(R u57 Z2924 57),Z3972⟩,⟨Z1002,(R u100 Z2049 100),Z3308,Z4049⟩,⟨Z1215,Z2398,Z3577,Z4137⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
