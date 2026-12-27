import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2695053 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 7449485359) (lf 6376054863) (lf 3408183)) (node (lf 918828892453732493) (lf 16711606441) (lf 132506789404901) (lf 98965710602256)) (node (lf 10330320810210796666888) (lf 13490495621) (lf 974965) (lf 1597603)) (node (lf 55528357437477) (lf 14966972559) (lf 778303) (lf 16107044928))) (node (node (lf 9463472261) (lf 35737416572945) (lf 123709957996704) (lf 3490121)) (node (lf 7674638256168252850316) (lf 16845856923) (lf 132506789159081) (lf 10939990040)) (node (lf 120407194837147) (lf 127008023109831) (lf 2056419) (lf 16643981347)) (node (lf 56628540153895) (lf 132505178546321) (lf 8389533761) (lf 16107724912))) (node (node (lf 13355786375) (lf 3959873587) (lf 1062975421309026468) (lf 3539301)) (node (lf 29139004465157) (lf 35738356244535) (lf 132507057823917) (lf 86871887822876)) (node (lf 8191210140077751713934) (lf 128106595147973) (lf 974935) (lf 138549740404776)) (node (lf 1384489) (lf 1605780) (lf 3547567) (lf 131955757547606))) (node (node (lf 40134926082057) (lf 103915996881045) (lf 66527500755045) (lf 3449251)) (node (lf 30238247673863) (lf 1597507) (lf 1076488969238724782) (lf 10603749406)) (node (lf 123705863954585) (lf 14027432133) (lf 1024123) (lf 117659958689846)) (node (lf 1417261) (lf 66526963769431) (lf 3408169) (lf 136354877866086)))) (node (node (node (lf 1597573) (lf 12819243183) (lf 123710025162959) (lf 3522871)) (node (lf 96216999387271) (lf 16711590041) (lf 132506789404873) (lf 109960827043856)) (node (lf 10330573015638421454856) (lf 15369543813) (lf 974931) (lf 14362632278)) (node (lf 55528894341157) (lf 123709085573321) (lf 1024097) (lf 13423370312))) (node (node (lf 13221601413) (lf 132503030849705) (lf 15504023779) (lf 3342667)) (node (lf 10134659219) (lf 35738221977645) (lf 893035) (lf 10201071640)) (node (lf 981886983952621714) (lf 7896134315035445444742) (lf 1859763) (lf 98967321215016)) (node (lf 88859811084653856798556166) (lf 6107619411) (lf 14167657960940944228416) (lf 16913031292))) (node (node (lf 13356032135) (lf 12282388627) (lf 108203214782563847118798918) (lf 3457383)) (node (lf 10537345173) (lf 4362592303) (lf 139104127590605) (lf 10469507100)) (node (lf 18144022437905) (lf 936859236700815496) (lf 7986667575) (lf 13087703092)) (node (lf 10920940892388331929608) (lf 103366625961301253300994070) (lf 3375385) (lf 126458870415456))) (node (node (lf 110511187370119) (lf 11437260579116744491030) (lf 62129454243881) (lf 3187075)) (node (lf 47832447049751) (lf 811075) (lf 7584194641) (lf 131951999451166)) (node (lf 123705863905425) (lf 15906480269) (lf 16980598971) (lf 131953610063926)) (node (lf 90673421238059478307602444) (lf 66526426882073) (lf 3162411) (lf 16644923512)))) (node (node (node (lf 1335443) (lf 16040583343) (lf 122609976598687) (lf 3522881)) (node (lf 113811198713999) (lf 136351657033880) (lf 136905372803301) (lf 126453501706256)) (node (lf 88520954912905) (lf 47833655336967) (lf 1007667) (lf 15302156388)) (node (lf 125906229502117) (lf 132505178595473) (lf 991297) (lf 15033983072))) (node (node (lf 7231862348606289805445) (lf 132503030800529) (lf 107598678076773038304280612) (lf 3490135)) (node (lf 12013756563) (lf 68723570810909) (lf 1925347) (lf 117657945423896)) (node (lf 103914386186389) (lf 1646665) (lf 8389566565) (lf 13087604776)) (node (lf 127005338443943) (lf 1794259) (lf 3227907) (lf 126457259802696))) (node (node (lf 40133852209159) (lf 11363716799950764785700) (lf 128108608413863) (lf 3482023)) (node (lf 12147990677) (lf 4228309023) (lf 9298226494919463764140) (lf 126454307012636)) (node (lf 18143888220177) (lf 12175328519692063703106) (lf 16577781975) (lf 125356405981236)) (node (lf 8560081976655523119240) (lf 103367511432038389123694614) (lf 3522841) (lf 136354475212896))) (node (node (lf 110512261177481) (lf 11437512784544503480342) (lf 62129454227497) (lf 3441023)) (node (lf 100615985488019) (lf 1859779) (lf 132507057856721) (lf 11275624488)) (node (lf 319523) (lf 14027448519) (lf 139105067180221) (lf 1597504)) (node (lf 12684992677) (lf 16846151899) (lf 3522861) (lf 138555109113976)))) (node (node (node (lf 1409359877) (lf 35737416622121) (lf 6510223393) (lf 3342661)) (node (lf 97317584773257) (lf 12819341499) (lf 136904835899561) (lf 138548129792016)) (node (lf 17044376608787) (lf 113812943986823) (lf 111830139851395718072385586) (lf 1335403)) (node (lf 1368103) (lf 123709085556881) (lf 8389599345) (lf 15436636262))) (node (node (lf 2617434119) (lf 1466419) (lf 130307497435301) (lf 3375461)) (node (lf 29138736029715) (lf 139100905971869) (lf 68726792429645) (lf 10201423896)) (node (lf 88521357615247) (lf 99135754527523827993837576) (lf 991351) (lf 125355600674856)) (node (lf 127005875364007) (lf 1720516) (lf 3350935) (lf 123159664394326))) (node (node (lf 40133852209157) (lf 12148170901) (lf 9076843046387410583718) (lf 3539315)) (node (lf 30238247673875) (lf 35738356260913) (lf 132507192058063) (lf 92369580261406)) (node (lf 35736342700049) (lf 1794255) (lf 13872496543863466164312) (lf 138550545711156)) (node (lf 1532077) (lf 1108007568553951382) (lf 3522847) (lf 131956697071716))) (node (node (lf 7379454317793767399556) (lf 12282405033) (lf 66528037642313) (lf 83572547584016)) (node (lf 118209782210711) (lf 11953832472922519257092) (lf 1085498367919587504) (lf 12215148598)) (node (lf 1368227) (lf 14966972615) (lf 139105000063164) (lf 15301640256)) (node (lf 15906218125) (lf 1826911) (lf 3473717) (lf 15906218125))))) (node (node (node (node (lf 1106053) (lf 7449468967) (lf 6376054815) (lf 3424567)) (node (lf 918828892453707908) (lf 16711606425) (lf 136904835916005) (lf 100065222246416)) (node (lf 84628054144109948558278664) (lf 125907571875973) (lf 958547) (lf 13422362659)) (node (lf 29139809902597) (lf 8781650092566125265038) (lf 14093861976347205419070) (lf 16643981376))) (node (node (lf 10000343173) (lf 62126769446953) (lf 123709957996704) (lf 3539273)) (node (lf 7674638256168252850312) (lf 1548349) (lf 136904835670185) (lf 92369177608216)) (node (lf 837756402579759250) (lf 118211393151111) (lf 2056403) (lf 16644333688)) (node (lf 56627600613383) (lf 132506252353681) (lf 8389402689) (lf 16643981379))) (node (node (lf 13355835527) (lf 3691405331) (lf 1062977070777794724) (lf 3359079)) (node (lf 10268876947) (lf 4362592315) (lf 139104396091597) (lf 10469269532)) (node (lf 1318945) (lf 128107132035269) (lf 974903) (lf 100067638165556)) (node (lf 26940786663461) (lf 1761367) (lf 3383707) (lf 136353804124246))) (node (node (lf 79791760533807327459983364) (lf 846776247694688404) (lf 57731273498697) (lf 3473785)) (node (lf 47830433718279) (lf 565315) (lf 1974385) (lf 123155906297886)) (node (lf 123705863954577) (lf 15906513101) (lf 8389615675) (lf 123157516910646)) (node (lf 4094042157) (lf 53332287348761) (lf 3457321) (lf 138553901154406)))) (node (node (node (lf 1204359) (lf 11879702671) (lf 123710025162911) (lf 3375425)) (node (lf 113809185431687) (lf 16711491737) (lf 132506789404841) (lf 117657408552976)) (node (lf 10330573015638421438472) (lf 8412634141899923931268) (lf 974899) (lf 15033172003)) (node (lf 55528894275589) (lf 132505178595529) (lf 1024065) (lf 14362001475))) (node (node (lf 11074183301) (lf 132503030849681) (lf 8634112179769926238370) (lf 3359063)) (node (lf 10403094675) (lf 35738221977629) (lf 909419) (lf 10201096216)) (node (lf 85835946946058649289785356) (lf 8486430125394151096454) (lf 1126035161941164210) (lf 100066832859176)) (node (lf 88859811120685952352403462) (lf 5839151123) (lf 3162371) (lf 117661166649416))) (node (node (lf 7305658333200028598407) (lf 6863008549520194945170) (lf 108203214782563847118798886) (lf 3506535)) (node (lf 10268876933) (lf 4362592287) (lf 139104127590573) (lf 117658213859356)) (node (lf 35736342749209) (lf 1044945627757707400) (lf 16712130791) (lf 109963242962996)) (node (lf 10920940892388331913224) (lf 103367511432038939215151126) (lf 3408153) (lf 15033262176))) (node (node (lf 110512261111943) (lf 11437512784544503578662) (lf 66527500754985) (lf 3219847)) (node (lf 47832446984199) (lf 1614019) (lf 7584194609) (lf 136350046027806)) (node (lf 725166411895472272) (lf 1062963875027648652) (lf 16846119099) (lf 136351656640566)) (node (lf 11879686309) (lf 53332287234073) (lf 3244331) (lf 16913358972)))) (node (node (node (lf 1597587) (lf 16040452239) (lf 1008928926708908190) (lf 3547567)) (node (lf 113811198828687) (lf 136351522816152) (lf 132506789388489) (lf 9664552976)) (node (lf 10805780629) (lf 56630687883271) (lf 811091) (lf 15435874339)) (node (lf 125906229436549) (lf 123709085556937) (lf 925793) (lf 15301640259))) (node (node (lf 2617319431) (lf 797232803100295312) (lf 107598678058756990325784612) (lf 3539287)) (node (lf 14161240211) (lf 139100906021045) (lf 2056427) (lf 123155503644696)) (node (lf 103914654638229) (lf 40136939708425) (lf 8389566517) (lf 109962437656616)) (node (lf 127005875314855) (lf 1728659) (lf 3252619) (lf 131954818023496))) (node (node (lf 13745036271621) (lf 11363716799950764785684) (lf 9076870068535266394310) (lf 3359091)) (node (lf 12147925125) (lf 105015911309471) (lf 1957999) (lf 131951865233436)) (node (lf 35736342732825) (lf 1695949) (lf 16577781943) (lf 126455917625396)) (node (lf 10994736881380318609442) (lf 135804653068439) (lf 3244315) (lf 138553498501216))) (node (node (lf 110512261243017) (lf 93696104730988573316399126) (lf 66527500738633) (lf 3506559)) (node (lf 118209782145171) (lf 1613893) (lf 132507057856689) (lf 12080021539)) (node (lf 417827) (lf 14966989007) (lf 16980590828) (lf 13422362688)) (node (lf 11611185293) (lf 14967070875) (lf 3178801) (lf 11611185293)))) (node (node (node (lf 4630585349) (lf 26941189333009) (lf 123710025113761) (lf 3375433)) (node (lf 114910844690577) (lf 12685107355) (lf 128108474212521) (lf 85772107743256)) (node (lf 32437673631771) (lf 127008023060679) (lf 2056439) (lf 1925283)) (node (lf 30239724216359) (lf 132505178579089) (lf 8389599329) (lf 1925187))) (node (node (lf 4764917767) (lf 3691421747) (lf 1062977070778040516) (lf 3391845)) (node (lf 15944596496389) (lf 139100905906333) (lf 68726792429613) (lf 131951596797976)) (node (lf 105014166282395) (lf 99135754527527676485877768) (lf 8121147495) (lf 126455112319016)) (node (lf 6715398561535624495238) (lf 1720468) (lf 3416479) (lf 125358687682646))) (node (node (lf 22541666230281) (lf 12685058213) (lf 9076870068535266164902) (lf 3252619)) (node (lf 47830433718291) (lf 4362592317) (lf 132507192058031) (lf 98966650126366)) (node (lf 53330676293657) (lf 1794243) (lf 16712130793) (lf 12214337590)) (node (lf 1532079) (lf 1108003719927611542) (lf 3211559) (lf 136354743648356))) (node (node (lf 24740957921293) (lf 12282405017) (lf 66528037642281) (lf 86871082516496)) (node (lf 118209782145159) (lf 13758963909) (lf 1085498367919390896) (lf 524323)) (node (lf 1466531) (lf 16040714439) (lf 16980476092) (lf 15435874368)) (node (lf 1433647) (lf 6510338135) (lf 3506485) (lf 1433647))))) (node (node (node (node (lf 1204357) (lf 7449600047) (lf 123710025195735) (lf 3473719)) (node (lf 1171471) (lf 12148088985) (lf 128108608659625) (lf 9664200720)) (node (lf 10330573015638421454868) (lf 15369609413) (lf 958515) (lf 13423108168)) (node (lf 55528894308389) (lf 1712209) (lf 1024121) (lf 16912449600))) (node (node (lf 13221568645) (lf 62125695639569) (lf 15101198496) (lf 3244363)) (node (lf 7674638256168252833928) (lf 35738222026805) (lf 8855486620552901755048) (lf 98966247473176)) (node (lf 981871590655615122) (lf 127007486173319) (lf 2056371) (lf 16912449571)) (node (lf 56628540137479) (lf 8855378520966094717072) (lf 8121098337) (lf 16644595832))) (node (node (lf 11208417415) (lf 12282405043) (lf 1892455) (lf 3408231)) (node (lf 10537312403) (lf 35738356211743) (lf 139104396091565) (lf 10940022812)) (node (lf 18144022470681) (lf 128106595131529) (lf 7986798679) (lf 12080119860)) (node (lf 10920940892388331929636) (lf 48934106488855) (lf 3178761) (lf 138552827412566))) (node (node (lf 92918464454791) (lf 1499191) (lf 57731273498665) (lf 3506553)) (node (lf 47832447000599) (lf 581699) (lf 7584211053) (lf 125354929586206)) (node (lf 123705863938201) (lf 15906480325) (lf 8255135803) (lf 125356540198966)) (node (lf 7315267629) (lf 66526426882121) (lf 3506473) (lf 16108052592)))) (node (node (node (lf 1335431) (lf 16040468655) (lf 123710025097375) (lf 3408193)) (node (lf 96217938927759) (lf 100067639099544) (lf 136904835915977) (lf 123154966773776)) (node (lf 88520954929301) (lf 1630279) (lf 1007715) (lf 15033720928)) (node (lf 125905692598437) (lf 132506252353743) (lf 991345) (lf 14362894422))) (node (node (lf 13221666949) (lf 132503030833321) (lf 1876069) (lf 3408215)) (node (lf 12013707411) (lf 68723839311925) (lf 1941739) (lf 13087473688)) (node (lf 88521223397525) (lf 8486466154191170060422) (lf 8121131109) (lf 11274813480)) (node (lf 100617059377319) (lf 6107586579) (lf 3187075) (lf 123158724870216))) (node (node (lf 1122313) (lf 1482805) (lf 108203214755541699262988326) (lf 3539303)) (node (lf 12147957909) (lf 4228341815) (lf 8855504637150434525356) (lf 123155772080156)) (node (lf 53328528793625) (lf 1044949476249747592) (lf 16712130775) (lf 117659824472116)) (node (lf 11342766217) (lf 103367511405016791359471638) (lf 3473689) (lf 15772418144))) (node (node (lf 110511187370117) (lf 11437512784544503578646) (lf 57731273269289) (lf 3416479)) (node (lf 118208171548823) (lf 1630403) (lf 111225344864161882050265136) (lf 138549069316126)) (node (lf 1335331) (lf 1695823) (lf 1135045110511911098) (lf 138550679928886)) (node (lf 12685025453) (lf 66526426767385) (lf 3309867) (lf 136355548954736)))) (node (node (node (lf 873787397950718084) (lf 8781505959783715618958) (lf 1004422578034032798) (lf 3227973)) (node (lf 927837191354310790) (lf 1531963) (lf 132506789388457) (lf 131951059927056)) (node (lf 10268876937) (lf 118211393167559) (lf 811059) (lf 15436374118)) (node (lf 6641602578041397330052) (lf 132505178579145) (lf 925761) (lf 15302418532))) (node (node (lf 4764803079) (lf 1080961229026328744) (lf 107598678076773038304034852) (lf 3318163)) (node (lf 1220629) (lf 139100906021021) (lf 1941613) (lf 125354526933016)) (node (lf 86441664369572614550798358) (lf 99135754527527676485877828) (lf 7852564533) (lf 117659019165736)) (node (lf 127004935774343) (lf 14698602707) (lf 3293443) (lf 136352864600136))) (node (node (lf 22541129293829) (lf 11363716796102272647188) (lf 9076870068535266394278) (lf 3391859)) (node (lf 6641530511650192507012) (lf 105015642808479) (lf 7584211047) (lf 136349911810076)) (node (lf 53328528777241) (lf 1794253) (lf 16577650871) (lf 131953475846196)) (node (lf 1433773) (lf 1108007568553951430) (lf 3490077) (lf 126459138850916))) (node (node (lf 7379454317793297612932) (lf 12282290327) (lf 66527500738601) (lf 3539327)) (node (lf 100615985488007) (lf 55530505183301) (lf 132507057660081) (lf 12080930868)) (node (lf 811043) (lf 16040730831) (lf 139105000063164) (lf 14362001472)) (node (lf 15906218149) (lf 14698569883) (lf 3375413) (lf 15906218149)))) (node (node (node (lf 2483200005) (lf 35737416605737) (lf 15101313232) (lf 3408201)) (node (lf 7674566190327676371080) (lf 16845889723) (lf 136905372803273) (lf 86871619387416)) (node (lf 50029859676187) (lf 118210990497927) (lf 2023651) (lf 16107044899)) (node (lf 56628003282983) (lf 132506252353737) (lf 8389599297) (lf 1597547))) (node (node (lf 10134560903) (lf 3959857203) (lf 1062977070778040484) (lf 3457381)) (node (lf 29139004497941) (lf 851282596235411612) (lf 139104396091621) (lf 136349643374616)) (node (lf 122606352326811) (lf 99135754527527676485861384) (lf 8121147479) (lf 131952670539816)) (node (lf 8486285992611741450374) (lf 14094467220) (lf 3482023) (lf 126458199326806))) (node (node (lf 40133852274697) (lf 12685058197) (lf 9076870067985174806694) (lf 3375481)) (node (lf 30238650343447) (lf 4362592305) (lf 132507191861423) (lf 100066161770526)) (node (lf 88521357631633) (lf 1053962173398220994) (lf 16712122600) (lf 12214362166)) (node (lf 1532067) (lf 1108007568553853078) (lf 3309863) (lf 138553766936676))) (node (node (lf 112710479126669) (lf 16711606453) (lf 62129453998121) (lf 9663963152)) (node (lf 6715326495144419672198) (lf 125907840344261) (lf 1085498367650955440) (lf 1335360)) (node (lf 1859747) (lf 13893165199) (lf 909407) (lf 876608)) (node (lf 3288719399) (lf 53332690001951) (lf 3522869) (lf 3288719399))))) (node (node (node (node (lf 1335429) (lf 11879702695) (lf 123710025195679) (lf 3506487)) (node (lf 9961593105863934074886) (lf 16711590057) (lf 136905372803303) (lf 9664225296)) (node (lf 10330573011789929414664) (lf 13758931077) (lf 1007735) (lf 14362001443)) (node (lf 55528088969221) (lf 62128917192777) (lf 1024113) (lf 13422362691))) (node (node (lf 11074117765) (lf 91882494649641645491191824) (lf 6913040483) (lf 3293515)) (node (lf 1543675923) (lf 33539064504349) (lf 9150634525732254580904) (lf 100065759117336)) (node (lf 981886983818403986) (lf 127008023044231) (lf 1859795) (lf 16912769148)) (node (lf 88858040197222780681601030) (lf 1728595) (lf 7584096321) (lf 16912449603))) (node (node (lf 13355901063) (lf 12550856883) (lf 57731273252903) (lf 3424615)) (node (lf 12147925139) (lf 4362592311) (lf 132507057627309) (lf 100066027552796)) (node (lf 35736342749213) (lf 1044949476249747652) (lf 7986798647) (lf 12080144436)) (node (lf 10920940888539839889416) (lf 103367511432038939215151174) (lf 3293455) (lf 125359358771296))) (node (node (lf 110510650499207) (lf 34638307581975) (lf 62129454243913) (lf 3539321)) (node (lf 47832446984211) (lf 680003) (lf 7584210993) (lf 126454441230366)) (node (lf 123705863938193) (lf 13758931085) (lf 16980599003) (lf 126456051843126)) (node (lf 7315365933) (lf 48934106505241) (lf 3522857) (lf 16643981419)))) (node (node (node (lf 1597575) (lf 16040452263) (lf 122610245099679) (lf 3506497)) (node (lf 113810124972175) (lf 136351657132184) (lf 136904835915945) (lf 125353990062096)) (node (lf 10805780631) (lf 56630687899719) (lf 1007699) (lf 15301640227)) (node (lf 125905424130181) (lf 123709085573265) (lf 991329) (lf 15033172035))) (node (node (lf 13221798021) (lf 132503030833297) (lf 107598678076773038304280644) (lf 3473751)) (node (lf 14161191059) (lf 33538661785629) (lf 1958123) (lf 109961363914776)) (node (lf 103914654638235) (lf 8486466157489704943750) (lf 8121131061) (lf 11274838056)) (node (lf 96218610196615) (lf 1761491) (lf 3195139) (lf 125357748158536))) (node (node (lf 22541666164743) (lf 11363464594523139899412) (lf 108203214782563847118569510) (lf 3375473)) (node (lf 10537312389) (lf 4228309039) (lf 9298240007368015970476) (lf 125354795368476)) (node (lf 53330676293663) (lf 1044949476249731208) (lf 16712130743) (lf 123157382692916)) (node (lf 11879653513) (lf 103367511432038939215052822) (lf 3490073) (lf 131956428636256))) (node (node (lf 110512261111941) (lf 11437512780695877238806) (lf 62129454227529) (lf 3383707)) (node (lf 118207768879239) (lf 1728707) (lf 132507192107217) (lf 11274616867)) (node (lf 303139) (lf 7449731143) (lf 2072701) (lf 548928)) (node (lf 15906250925) (lf 14967070931) (lf 3326251) (lf 138554572243056)))) (node (node (node (lf 1089541) (lf 1450033) (lf 1843297) (lf 3293509)) (node (lf 1187857) (lf 4228358203) (lf 136904835899593) (lf 136349106503696)) (node (lf 1269787) (lf 127007486189767) (lf 679987) (lf 1925155)) (node (lf 8412526040113556504708) (lf 132506252353741) (lf 794689) (lf 15435874371))) (node (node (lf 2617368583) (lf 1080961229026328720) (lf 130307766132933) (lf 3514795)) (node (lf 15944596496403) (lf 139100905971885) (lf 68727060930661) (lf 126454038577176)) (node (lf 86441664369572614550765582) (lf 99135754491495030974873608) (lf 2023543) (lf 123156577386536)) (node (lf 100617059360903) (lf 14430134419) (lf 3326211) (lf 138551887888456))) (node (node (lf 22541666164741) (lf 11363716799950764670996) (lf 8781695141208057757862) (lf 3473779)) (node (lf 1237015) (lf 105015844126878) (lf 7449927759) (lf 138548935098396)) (node (lf 53330676293661) (lf 1695939) (lf 2039929) (lf 136351522422836)) (node (lf 1417379) (lf 999917328870719638) (lf 3359007) (lf 15772450916))) (node (node (lf 7379454317793767399558) (lf 9076653868811560468630) (lf 57731139051561) (lf 3211649)) (node (lf 118208171532423) (lf 55530236715013) (lf 1085498367919587536) (lf 12214255651)) (node (lf 1351843) (lf 14027448463) (lf 16980590780) (lf 15033172032)) (node (lf 15906349229) (lf 1126021967331868826) (lf 3391797) (lf 15906349229)))) (node (node (node (lf 4630683653) (lf 26941055115281) (lf 15101313184) (lf 3457353)) (node (lf 7674638247921714299016) (lf 12550824091) (lf 136905372803241) (lf 10200834072)) (node (lf 10404369013426501148690) (lf 127007083520135) (lf 2023635) (lf 16107462768)) (node (lf 30239321546759) (lf 123709085524113) (lf 8389533793) (lf 16107044931))) (node (node (lf 11208302727) (lf 3557187603) (lf 1044961022799544484) (lf 3506533)) (node (lf 29138736029701) (lf 1564735) (lf 132507057823949) (lf 138548666662936)) (node (lf 122606218076311) (lf 114912455614661) (lf 974951) (lf 136350717116456)) (node (lf 8486322024707295297670) (lf 14094467220) (lf 3514795) (lf 15772336214))) (node (node (lf 40134926016521) (lf 12148056213) (lf 1908841) (lf 3408249)) (node (lf 47830836387863) (lf 11806208975238779502624) (lf 1080995317913600174) (lf 10603724830)) (node (lf 123705863954589) (lf 7315497029) (lf 2056315) (lf 13087719478)) (node (lf 1053944579064430754) (lf 53332287348809) (lf 3375401) (lf 131956831289446))) (node (node (lf 774704907479523460) (lf 12282306713) (lf 66527500509225) (lf 92368640737296)) (node (lf 1253401) (lf 15369576645) (lf 1085497268139327664) (lf 1335363)) (node (lf 29140078370853) (lf 16040845519) (lf 909375) (lf 1925184)) (node (lf 4228259887) (lf 6376087639) (lf 3359031) (lf 4228259887))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fce18783df078d 0xf2231dc66d0c75 0x18ac1e4c3cf0a12 0x4241e7c5c90b86) (w 0xff61fe83e30a13 0x186c315c66f0c55 0x113428a826e8feb 0x16f42df86490c0e)) (q (w 0x6841e4862f0c62 0x16f62a4830f08da 0x17243fbc66f0bfd 0x20c045809e8ff3) (w 0xb4185408b86ba 0x15cc1dc83bb097a 0x48a3fdc3b10ace 0x17223fec12d0156))) (q (q (w 0xf2a3ffc3cb0c56 0xeea400c50b0a2e 0x20162b988038a46 0x201e074823b04d9) (w 0xf5e1eb851f07b9 0xef21eec409062a 0x94a404c0d30602 0x140c155880b817a)) (q (w 0xa2c396480d8a2e 0x146c2b9480f8f06 0x204e21384489023 0x107240ac0cd0775) (w 0x194c28c4817873a 0xa2439f46538b86 0x12342ae4819850a 0x18ba40ec54b1037)))) (q (q (q (w 0x17d240fc6490ca2 0x126c21d48218fee 0x1cb413f875a9047 0x17dc12a48258d52) (w 0xc6c1ed45bb8b76 0x203e40786a8904f 0xee2414c40b07b1 0xa2c3ab482b85f6)) (q (w 0xf5a40cc8190e52 0xe741a6482d863a 0x20c63fb860a905f 0x10922ffc5ff04d5) (w 0x14141274833873a 0x19bc327424f84ae 0x12f42bd42578c86 0x16fe2df85d48c9f))) (q (q (w 0x189a2eac0cd0ea9 0x74c1a885ed0c6a 0x20d606380148c4f 0x17be0e985b90bdd) (w 0x10ca41bc3af0775 0xae42bb48398a2a 0x20ee2b481de8573 0x20f61a583610699)) (q (w 0x5241fc66d0bed 0x1daa3d2c7230f4a 0x15ea13fc27f0516 0x18dc2fd48418986) (w 0x211618e83da9087 0x211e0d9855308b5 0x15ea424c597101d 0x19bc321484b896a))))) (q (q (q (q (w 0x213e2b383f6909b 0x1f422f6c5ed03a5 0x13da428c7370516 0x8b427f485386ca) (w 0x34c41a4855898a 0x215e1d783d8906b 0x1a96352827d0d4d 0x1a9414182890e85)) (q (w 0x1d0e163826a8d4b 0x114442cc54b0ab9 0x17dc33685e088a3 0x11c412881c510b7) (w 0x18ca42ec1850446 0x217e30483d10b82 0x1a72430c2ff087d 0x1984301414f829e))) (q (q (w 0x17c33c46038ce2 0x17ac32d85b090c7 0xadc0ef48658002 0x8ec12842b38566) (w 0x21a609083f690cf 0x150c435c23b04d5 0xad415d81de90db 0x21c60c2843290df)) (q (w 0x14aa2dbc5b90b6d 0x18dc31845b9848e 0x712439c6070c63 0x21de2388875830a) (w 0x10ca436c2c710d9 0x13da43cc18508ee 0xf2243dc4fd03de 0x1524403487d90e6)))) (q (q (q (w 0x13dc43d84d0900f 0x21ce439826e90f7 0x18821fec0df07f9 0x17042e846218c6e) (w 0x21fe06b81088ba3 0x16c62d985b10001 0xce22d9c5c30bfd 0x179a2e1c06108ee)) (q (w 0x170430445e78b82 0x18260d881de8bff 0x1841c3847d0675 0x17062e085fc9103) (w 0x74a2fec86503a5 0x18419c45eb8bd6 0x1896312835090cb 0x17de2fb866d0b95))) (q (q (w 0x18ec30e48838216 0x21de1118876910b 0x1d0a443c63b0bc1 0x194430f47438a86) (w 0x92a444c5cd0c3f 0x132c21e40b18162 0x150c06e82708497 0x56c0aa86c89117)) (q (w 0x16b42d58000911b 0x16b6168888a8b57 0x17342f1c6510bc5 0x21ce43983cc911f) (w 0x9a20a6c14d07f9 0xaf2134c2710a16 0x164c3c0427183ee 0x224605a83ba87fb)))))) (q (q (q (q (q (w 0x71a449c309087d 0x94a44ac18508ee 0x210e28085cf1086 0xf0244bc8890211) (w 0x2d41df48998612 0x227603088949137 0x227e1d982490a55 0x21ca450c66f0bbd)) (q (w 0xa7c29548738a92 0x208412948a38542 0x229e17983c0914b 0xef2454c5e70389) (w 0x145421848ab875e 0x100c1e448ad84aa 0x1122457c3e7061e 0xb5a458c3cd0a26))) (q (q (w 0x1162459c1d503b2 0x22d62a584830852 0xf6a45bc40907a9 0x22e62aa80f3076e) (w 0x49a45dc3af07b5 0x16c34448bd8762 0xdec26f468980c2 0x23064428338917f)) (q (w 0x20d2461c5130899 0x1fd419c483585da 0x231e28983d0918b 0x18bc139851707a1) (w 0x144413948c98c0a 0x194433886050b06 0x9ce32386490cc2 0xb4407484031191)))) (q (q (q (w 0x19861c984248c8f 0x15d231fc6370c7d 0x19443244671896a 0x23261c684228c93) (w 0x108a465c40b0845 0x107a466c38d0812 0x228432148cf880a 0x22861c284248c87)) (q (w 0x85231ec6510c79 0x12f42ba4651811a 0x1f0418787b291a3 0x235606683bc91a7) (w 0x1f822dbc5b70001 0x10141eb48d78342 0x236e14c82d691b3 0x1fb246ec58b0f05))) (q (q (w 0x109c22548df8b2a 0x16362c6878091c3 0x1a5611182210d29 0x1132308c6130c21) (w 0x151418788e3884e 0x1a6411287ee91cb 0xe74244834c91cf 0x18fe31f85ce91d3)) (q (w 0xf1a475c3e70f69 0x8943c048ed861e 0x184c2ec48ef8d0a 0x23c621b85728bb3) (w 0x110218fc31f11d1 0x15b2474c5730a42 0x12bc270456d8966 0xcbe176832e89c3))))) (q (q (q (q (w 0x10aa195c2ed0655 0xbb4194442b85e2 0xc2e175830a8653 0x6fa0ddc1790375) (w 0x5e40de41bf82f2 0xcb6176832c837b 0x133226fc4af09bd 0x12b426744cd895a)) (q (w 0x134625684d0899f 0x65a0cac1770329 0x15342ae419782ee 0x2c614f80b091e7) (w 0x69a14fc4af117d 0x5c40d541a782e2 0x6a60b881a88357 0x239217cc2e305f1))) (q (q (w 0x15143f944af88c6 0x21e629a88788fe7 0x22ba440c3eb1101 0x150c32348af81be) (w 0x9ce2a182728c8f 0x22a1adc35b0ff5 0x16d4000408b801e 0x62d780008b6b)) (q (w 0x7a20e9c5e903a5 0x18a41a841e98be2 0x16be32a851886a3 0x14622f4c6590a31) (w 0x19bc2eb45198cae 0x16be33685ae8baf 0x7a22e7c6370b9d 0x19a40e941e98c26)))) (q (q (q (w 0x6335800083a7 0x171a2f8c65b0c29 0x18d430b45c78c6a 0x16d631a85b48c27) (w 0x521abc3570029 0xbac00a42ef85de 0x18563ce801485d7 0x52170c2e10029)) (q (w 0xbc400a42ed85da 0x185e398801485e3 0x52314c7950029 0x1dc400a46358f12) (w 0x19563d480148c6f 0x5232bc7a10029 0x1d7c00a46598f1a 0x19a63cc80148cb7))) (q (q (w 0x52335c6ad0029 0x1d2400a466d8f22 0x4e009835c802b 0xd72337c70106b9) (w 0x3c1ae40098012 0xd7638d866e801f 0x2c2215c17d0855 0x1c6430a40b182f6)) (q (w 0xb8637f82e08c2b 0x185a178c17d05e1 0x1c4431446178de2 0x18d638286348c53) (w 0x195231bc6fd0c6d 0x1c7c32b46558e4e 0x196638486588caf 0x19a232dc6f90cb5))))))) (q (q (q (q (q (q (w 0x1a8433546698e2a 0x19b6386866c8cd7 0xd6a00ac6f50029 0x14d442e435b86aa) (w 0x22e001808a8cdf 0xb7a356c1851159 0x1be616288071062 0x94221ac1850869)) (q (w 0xc7a380c1851072 0xc04177431f80d2 0x1c161dd83c10766 0x1c6611f823d0bf9) (w 0x60e12782530306 0xe7424982ff069d 0x20fc31d87008e37 0x4c3d247018a6a))) (q (q (w 0x1cc63f48009001e 0x1d2616280e904d9 0x1d7e0d9855308b1 0x15da3b8c5ff04d9) (w 0x148c3c4c4cd03ee 0x20141dd83c106ca 0x1e4616888068f1b 0x1e561ce84a10699)) (q (w 0x1e663a5830f0ea5 0xf241d583110b61 0x1e242b9479d8796 0x1e861c6841c8f13) (w 0x1ea6296852f0ea1 0x201a37cc2ab0df1 0x10c23f4c23b114a 0xefa3fdc5f90c7a)))) (q (q (q (w 0x7bc41d483185e6 0x17f241dc57b0aee 0x16c242ec19d0346 0x68422540d981b2) (w 0x2382456c42709aa 0x5bc0e248bf8342 0x145c13648e582e2 0x23de2b4857691eb)) (q (w 0xeea47cc3670105 0x23f61d788fb81a2 0x109c47fc1a10899 0x22b62a188ac9203) (w 0x16d2481c0d30775 0x4c31b4905816e 0x9ba483c009001e 0x1354224419f833e))) (q (q (w 0x10c43874909884e 0x362485c16f02ea 0x3dc41640d981c2 0x20b6179889a81c3) (w 0x1b2244dc5d90269 0x2112486c3af11f6 0x914148484581ee 0x74c2f9426384c6)) (q (w 0x16dc30c41d3844e 0xb54328422785f2 0x155407c88568be7 0x194628a844c81f3) (w 0x243e0b8816f038d 0x238201dc03b0899 0xea100c20103fa 0x174433340398072))))) (q (q (q (q (w 0x24462ac81090077 0x71a489c427085d 0x2d441b491580c2 0x14ee29d88e2922f) (w 0x42a471c0610675 0x740e3491980c2 0x4c0078628803b 0x15c0e5491b8012)) (q (w 0x178c0e44057830e 0x42c44781ca923b 0x241e3bf8906911f 0x24360aa815b1219) (w 0x198e2ac86490cc5 0x115248fc01305d9 0x1962490c4db0372 0x1efc0098009001e))) (q (q (w 0x248e04a809e8f7f 0x155418e80fb07b5 0x249e06383ba924b 0x163c494c5970f05) (w 0x235e22e88d69257 0x722496c547117d 0x187c19e492f8c86 0x148c1dc49318b9a)) (q (w 0x24d617b83389267 0x113249bc1a1038d 0x109c23288bf06de 0x16b21b7c1a10a8e) (w 0x77a45fc1090ff2 0x15a422c8453041e 0x15ec2bb84c50a42 0x22fe06e88be9273)))) (q (q (q (w 0x1cc249dc4d30b05 0x1fc249ec38b072a 0xebc415493f8b12 0x250e2b485749283) (w 0x1844a2c5970ee5 0x18fe31f810a928f 0x3f24a4c4db08b5 0x249c1ec83d5008e)) (q (w 0xce24a5c54d075e 0x34c30f83bd05e6 0xc3408482ed0b9a 0xf641ea80d701ee) (w 0x25362a683af124e 0x1d6a4a7c0090615 0x24ac13e89518b2e 0x25562ff864c92a7))) (q (q (w 0x1fe608487f904d1 0x1dcc23b894d1295 0x3fc2cb87790dfa 0x254c13289471256) (w 0x16ce2d985de9297 0xee24a6c0dd0ff1 0x25661798957875e 0x15ea4adc45f11e5)) (q (w 0x241c1dd84c304ba 0x22fc36f840f0822 0x1e14243877b0342 0x165c1d7858911e6) (w 0x252c4a989471256 0x251e162894c917f 0x252e2078411120d 0x151c0d0892f0899)))))) (q (q (q (q (q (w 0x402497c465084e 0x2576303894d8b9e 0x22fe45f83eb1289 0x22fc4afc5970f01) (w 0x258612e8576917f 0x22fe4868593117d 0x243618a831d123d 0x195a48fc54711fd)) (q (w 0x258e3f28013001e 0x6ea4b2c3af1011 0x259e22c8453041e 0x10aa1d0c3a10699) (w 0x31c1de44b18962 0xc741a082ed12d3 0x1fba1a0c965075e 0x1e024b2c5a70b46))) (q (q (w 0x25964b287850b3e 0x1b7a338c2a30ce1 0x19344a585ff0b5a 0xd040d088ad07aa) (w 0x1de437e87810ef6 0x117c1d7882b0b2e 0x157424e848d12a6 0xd0649588bf0a9a)) (q (w 0x1dd243fc5d110fd 0xeea1a0c3410b2e 0x147c45fc57704ba 0x9b24a5c55d0a36) (w 0xc2a4a9c0dd058a 0x694137496b86ca 0x17b42f585b501b2 0xb8c19a878692db)))) (q (q (q (w 0xb14134496f85ca 0x151c4b6497181ba 0x114c228845492db 0xa7614e856c88a3) (w 0x28405180210105 0x2861bc832e8043 0x1cb24b9c5950e79 0x12f42b949758b16)) (q (w 0x25e62c5874092ef 0x10ba4bdc29b024d 0xbba4bec427096a 0xde4195406980d2) (w 0xedc4bfc3db07b2 0x10a421e49818a9a 0x26161c284fa9307 0x11224c3c30f0791))) (q (q (w 0x15ca4c4c3c9103e 0x207c226498b8a4a 0x26162698984931b 0xeea4c7c2f30771) (w 0xbfc1dc49918152 0x18ac42688b09327 0x26561ce84fe9163 0x9aa4cbc3890839)) (q (w 0xf324ccc17102e6 0x10a4295499b81ca 0xee401683ba933b 0x268605e8104933f) (w 0xa1c08480610e5d 0xeec05582e09347 0x1cba1fac3f5133e 0x121c24f879711fe))))) (q (q (q (q (w 0x117c19a83870f3e 0x187c17482e305ca 0x58420f43878c92 0x33c18083c0934b) (w 0x26a61d18420934f 0x18ca229c31708a5 0xc244a7489b9136 0xb9444d83d09357)) (q (w 0x16443b7489b85ce 0x4c00482e0935b 0xf6a4d8c38d135f 0x7d40ca49b38aa2) (w 0x209e2a88826936b 0x23fe17482e511fd 0xef24d8c3971361 0x200c2bb49b785fe))) (q (q (w 0x2ac06782e09373 0x1dc63b886329377 0xf0420683631355 0x26ec20f84250e0a) (w 0xa6c094812702be 0x267c29185770ae6 0x1bfe170879b0dfe 0x1bfe37f85970f1d)) (q (w 0x21c617482e310e1 0x194a454c8a90c81 0xba4173855f0a86 0x1dbc1fa86fe9357) (w 0x1bfe2e0864087eb 0xde41ed49bb84aa 0x15341ec49bd87b2 0x2ac05983ba937f)))) (q (q (q (w 0x194c2fa82529383 0x8ec06e826c8ca7 0x27162f081ca9387 0x14621fac9c107e9) (w 0x162c3b74387870e 0x151c23688fe8a33 0x26c63cd89b09383 0x1e9a4e3c61f0671)) (q (w 0x1dbc1fa89c98b16 0x272e243855c87eb 0x100c44d49cd8a96 0x120c42c489b85a2) (w 0x274628c87a6939f 0x1e9a4e9c0e507a1 0xb944e949d58b0e 0xb444e149d385ce))) (q (q (w 0x21c40c289ba93af 0x26ee1d783d490e3 0x27661ea804707b1 0x4a24edc5950edd) (w 0x1234422842b1146 0x27641f9800b092e 0x10ac45148458a9a 0x3241dc8127060a)) (q (w 0xc9c191800f106e 0xfcc00580ef07b6 0xc8e2a683af13b2 0x14ac1f5855f070d) (w 0x2c43c7823b0a6a 0x4a447d840b0e8e 0x1e4c21588a3024e 0x2c3ae82e905ce)))))))) (q (q (q (q (q (q (q (w 0x1e1c2a689d907e6 0xc8c35583af108a 0x1b82058c79b07ea 0x22043c7840b0b5a) (w 0x193432585ff0c42 0x1e7c39788ff0342 0x1e5c05884910932 0x276422f875d05ca)) (q (w 0xebc42287870a9a 0x1e6c1fa83230d56 0xee41b284cc8163 0x76414d82a10af2) (w 0x120c1ed813f0252 0xfcc0588327090e 0xfd400583af13b2 0x2762058c9d10a9a))) (q (q (w 0x23ca094c54d075e 0xed400740b18162 0x20f41ed83d706e6 0xfc022854d069a) (w 0x11602283da807f 0x2c63ae85430161 0xf9c19c87f51335 0x1cbc355847d00c2)) (q (w 0xb9c17282870512 0x15da09fc54905c6 0x26ac12881d98546 0x21e432086390b82) (w 0x1cbc3c98535030a 0xb8c2ae848f0906 0x275411d854b05d2 0x107a150c13f0e8e)))) (q (q (q (w 0x272c3cf432382be 0x1d7440e87870542 0xa862a580b10f16 0x124409fc13f0f3d) (w 0x96c21e43879296 0x15ec068897a8857 0x4b409247f5900a 0x107421283c1081a)) (q (w 0x130c278830b001e 0xc005835b0fea 0x1e6c1c3894b027e 0x15ca092c78f0662) (w 0x4b628d830b06ca 0x15dc316855f0b5d 0x3541f381311336 0x129429a828b0d56))) (q (q (w 0xba417382e50f26 0x1d1c11d85490662 0x132414d857a827f 0x10341f9800f024e) (w 0x1aac37089a50192 0x17fc13780e501d2 0x1cbc0d088ff0c9a 0x2c3cd813f0932)) (q (w 0x1d1c11d85490006 0x1e7c233878f024a 0xfcc4d2413f8f2e 0x4c4093812301aa) (w 0x157428d85770536 0x494001800b027e 0x10dc2ae413f8f1e 0xe1e40283c10a3e))))) (q (q (q (q (w 0x4fc2afc3bb0f1a 0x12f4261830a827f 0x20f640283c10feb 0x35428d81310aed) (w 0x1cbc24f828b0aba 0x1e4c231853510e2 0xcc441e80b50e8e 0xa6c0988126908b)) (q (w 0xd6c41e88450c9e 0xcc4001800b027e 0x1e5c09287470476 0x49e02e8108824b) (w 0x10941f983730829 0x4944e84131883e 0x50c44d41258f16 0x1e3c2a481170262))) (q (q (w 0x45e3c586e101d2 0x1072098c49d1295 0x4f61ce8425027a 0x4f409fc5950f3d) (w 0x1e3c0928787022e 0x1d741fa80b10542 0x165c3b740b18ede 0x94a058c0b1022f)) (q (w 0x94a092c23b0a66 0x3241dd413d816a 0xd3a1f9c3af0543 0x11fc2ac43f58716) (w 0x21164d687a2907b 0x102c07040b18162 0x21c611d825281c3 0x26c2440c3af1325)))) (q (q (q (w 0xebc40a489b801e 0x33417f83c09147 0x25ee1d983ba91f7 0x26ba4d2c3af104d) (w 0x12f44a149ab801e 0xe343cd889a9287 0x1e6e3cd89aa9137 0x1e6a4d5c3b3136d)) (q (w 0xbb24d7c4050812 0x16bc30049b193b2 0x3a442f87908b5f 0x274629185729397) (w 0xd841b189d58772 0x1e6c1d8884e93bb 0x58420a49df93ba 0x278e089883693c3))) (q (q (w 0x10742128161082a 0x24224f2c35506a6 0x1e4c3cf86050c92 0x126424f89c30f2e) (w 0x1574370845f091e 0x150c172854d0816 0x3943b84909858e 0x270e11d877193a6)) (q (w 0x270c3c589090519 0x1aac1268543058e 0xfe43ae89ad0f46 0x24264f2841d0ede) (w 0x23fc3cb8487027d 0x254c39786050c92 0x1574370828708be 0x1dc43c5854d0816)))))) (q (q (q (q (q (w 0x1dbc1fc8543058e 0x1e1a3b8c9e50d56 0x2d41e082fb1346 0x23fc3cb49a3820a) (w 0x147c2ae881d08be 0xa1c17d872f0772 0x50c4d183e70f0e 0x18bc2e88649084a)) (q (w 0x1aac4e980e50c66 0x15ec4e442fb93ca 0xebc12e83b906ca 0x1dbc17d878b106e) (w 0xbee1fc87710a16 0x121c3c389c10f2d 0xbec20e4771893a 0x1e8c3ae89090e8e))) (q (q (w 0xb1c13642fb935a 0x272c37048ff8476 0xb9c17284071213 0x103448449a387f2) (w 0xb9c17289a30f36 0x24264d7878b07f2 0x18cc2ff82c704d1 0x1dbc0d080e513a6)) (q (w 0xa1c144872f0d56 0x26bc3c589090e8e 0x1e5c20e854707f2 0xbec4ed879f139a) (w 0xbee3ae89ad0f46 0x22d422e85210f11 0x7244e081990f2e 0x188c30d85e7109a)))) (q (q (q (w 0x1a1c112805f066e 0xdd41b8879f0f0e 0x1e6c44d8389071e 0xcde1c282e305ca) (w 0x117c19b835913bd 0xbec058875d0aba 0x26b43d185190f4e 0x270412b84ec866f)) (q (w 0x1a1c23e822509aa 0xe241c7879f0f0e 0xfdc25a879b1136 0xe14058875d0ae6) (w 0x146c28f854b0f2e 0x1e8c28c87a7066e 0x1e7a12bc2fb135a 0x117c3b8842f09ca))) (q (q (w 0x152c4ce855d0f26 0x141428887970b06 0x9a413681a10472 0x17fc31d86490ce6) (w 0x18cc316862f0c62 0x1b8407482d107a2 0x15241f783f1080e 0x26bc1b9878b0f36)) (q (w 0xb9c172825707f2 0x1e8c3ae82e905c6 0x1d1a12bc2fb135a 0xb8e2a482871346) (w 0x26b43d1849f0ab9 0x4fe09f876e85cf 0xb9e12b872f05ce 0x25bc1f3828b0d55))))) (q (q (q (q (w 0x119c224864b0c42 0x14dc17482e50662 0x1e5c26a854d0f16 0xfdc3cd42e58a96) (w 0x2c417287870712 0x95c39782fb070a 0x1e8c173851f0a36 0xfdc44d42e5935a)) (q (w 0xbec05882e50f3e 0x2c6173851f0a36 0x2c41b982e30f35 0x1cbc173854d0f16) (w 0x26b43d1875d04ae 0xe5c09f40b185f6 0x942058c2fb0162 0xfc22c413f855a))) (q (q (w 0x123418d854d12ce 0x1274479403f8852 0x2c408b878e84af 0xe6c03e80a48163) (w 0x13fc1ba84f880fb 0xb8e17f8346822f 0x129a172c4dd09f1 0xcac1ea42e78382)) (q (w 0xbee1da83d885d3 0x149c21f89b50875 0xdd61ce834e866f 0x9da1f7c0c31355) (w 0xa0c05844ed8aaa 0x88416f4511908a 0x1e0c2d087f08a33 0x39440746738fda)))) (q (q (q (w 0x200413746e18eb6 0xdec020832e8e5f 0x16e23a3c347069e 0xbc0ca45b98aa6) (w 0x10f421d81f10ebb 0x193c2b985210ee3 0x80c0d34787897a 0x1d7a101c449089a)) (q (w 0x56c0a7478b8852 0xe241c9800e829f 0x1e5e29785588f27 0x15243cdc80104d9) (w 0x1e7e31587f701ca 0x1e9e3f2800912c5 0x94a3f2c1451341 0x12143c547198e32))) (q (q (w 0x151c40d87128f17 0x206e13e86f70a6e 0x177c422c7f70e85 0x1c7411188e51137) (w 0x5cc0b8845f093a 0x1c741d0867c9213 0x22b4110804d061a 0x192447281c7089a)) (q (w 0x1d0c23286050bc6 0x24242ae854b0e26 0x5bc0b981711036 0x9f437b86fb02ea) (w 0x23921d0c2870dde 0xc3c111844d0c86 0x120c24887130e3a 0x206e0ba817108be))))))) (q (q (q (q (q (q (w 0x14cc0b78173027d 0x41401d8558827f 0x12bc40f83c88077 0x190c225481f861e) (w 0x184187814c92c7 0x1514187844c829b 0x242a4b7c17502e2 0x14c425b88e5110e)) (q (w 0x120c377870f0446 0x112a25bc45f091e 0x5c448a488789aa 0x1614390491582de) (w 0x268e2c88720933b 0x163c38549ab84fa 0x26be2c886fa935b 0x1bea4dac5850e49))) (q (q (w 0x88c47249ab9356 0x12f44c149c188f6 0x5cc0b887429387 0x1c0c24e871c9393) (w 0x5cc0b8889a9397 0x276e1d1842493a7 0x88433e89df82d2 0x274c4e088e50e3a)) (q (w 0x136c4a181de8cfb 0x10f427b825b0322 0x1c3c1ce8429097a 0x11d438e87030e26) (w 0x117c23d847f08d6 0x1c8437786fb0cfa 0x1c5c0b68289050a 0x1c4a0b6c9ab0dee)))) (q (q (q (w 0x1bbc381846d10b2 0x26bc390845f050e 0x2706234871c8cfb 0x146c2a588d10e26) (w 0x19f41d0855d0e1e 0x1c8422f82870dde 0x12f44e0467d935e 0x14742a5843d0e26)) (q (w 0x1bbc1d0855d0e1e 0x117c33e825b050e 0x1c3a4e0c9af0e42 0x11dc389871d1386) (w 0x2704381846d08fa 0xa1c377867d04b6 0x19f64d7872108be 0x27064d7894b0e41))) (q (q (w 0x26bc39089090df5 0x24264d586f71382 0x177c3fb81730e85 0x24243818061038e) (w 0x1a7c0b781710cfa 0x5b64d586f702da 0x1bea33ec0e504dd 0xa1c377416d82da)) (q (w 0x5b64d7872102da 0x2d42ae851f136d 0x9bc30385cf020a 0x5cc0b883e301ca) (w 0xa2434f86fb02b6 0xe8438787130a8e 0x26ac37b816d0e16 0x242647987068743))))) (q (q (q (q (w 0x226c0e343a18742 0xe84381846d00c2 0x5bc0b981710e26 0x1bbc37d82890d3e) (w 0xe864d586f7050e 0xe820c8c1910495 0x139c22543a190b2 0x123424e87130e3a)) (q (w 0x71c47280610e06 0x9bc30285e30c92 0x5bc0b9817101ca 0x117c14386ef02ea) (w 0x26ac37b85490742 0x1234144869e891b 0x12442d3871c891b 0xa2434f86fb0682))) (q (q (w 0xa1c37783a1091a 0xf2a1d0c16d0e16 0x5b44d6448d8a06 0x1bea0b6c3a10e42) (w 0xe860b687250b46 0x121c37d84b70e39 0x14dc2a387130aba 0x5b439289ab0dee)) (q (w 0x5cc0b88844896f 0x18411189ca89cf 0x177c0e3884591ca 0x5c42ae845f09ce) (w 0x15344d586f702de 0x1a7c37d82870dde 0x258c48744e78512 0x1bbc389806109aa)))) (q (q (q (w 0x5d40b884990906 0x97c4db489b88be 0x1194381870f10c2 0x20bc381496388da) (w 0x243c4b7830d009a 0x165438e8963089a 0x147428f854b0e26 0xa1c37781750aba)) (q (w 0x181432485e30df6 0xa2434f80e504de 0x1bdc25b84e70e0e 0x20be0b981711356) (w 0x20bc22f8845121d 0x39413786050bc6 0xa2437786fb0d3e 0x1bdc0b98171050e))) (q (q (w 0x139c38384b71356 0x12dc1d0870a896f 0x1c840b689b48743 0x6c44a4416d8742) (w 0x5b409f86f28363 0xe864188432827f 0x4fe41f813f0df5 0x117c24e89150e05)) (q (w 0x1bbc2d0871d0aba 0x167439082810a9e 0x12de09f85e10df6 0x5c425b867d0ded) (w 0x12de09f860102e6 0x1bcc273c86d0df5 0x4fc30086f702da 0xa0c4ce413f82e2)))))) (q (q (q (q (q (w 0x4fe25b869f027e 0x1c0a25bc2a31095 0x1fdc273467d9036 0xa8c05a824f0bea) (w 0x153c2bb83bb0dee 0x5c42ae851b0a3e 0x1c940b686f302de 0x148c1df44e7827e)) (q (w 0x2d445345798af2 0x139c24b867c8e17 0x2d42dd85e08cfb 0x5c438e878d10ee) (w 0x1c3c29a816f02e6 0x12ba2ddc16d0de6 0x1c0c38989150c86 0x1c3c2dd849d090e))) (q (q (w 0x4fc39281710cfa 0xa0c34f84e708be 0x12d417985788b77 0x242c21980b50546) (w 0x170431d825504a2 0x14d4257864d0c8a 0x123c381870f0e26 0x5cc0b884a30932)) (q (w 0x5b4379817502de 0x139c22f813f0e4a 0x1bbc2dd86fa8af3 0xa2c34f45bb8af2) (w 0x94416c86fa8e43 0x179c2e0899911ca 0x1bcc0b781730bfe 0x16ec37b845f02da)))) (q (q (q (w 0xb662bc86ef09ce 0x206e2fa87f710d9 0x15d415186fb04a2 0x1bdc0b981710a46) (w 0x12d409f87250b76 0x5d416c86410862 0x14d4273845f02de 0x1bea09fc16d0de6)) (q (w 0x9542fa87f71392 0xbcc09f83bd016a 0x5cc16c86410866 0x16ec37b817502de) (w 0x1bcc29a84e708be 0x19f437d413f82da 0x15e4377813f0e1e 0xb661b98424827f))) (q (q (w 0x150437d813f1345 0x11342a386f6827f 0x10cc34f83330506 0x178c31e81c7122a) (w 0x5c42fa85f9109a 0x1bcc29a817502de 0x224412a437382da 0x1c0c389853506e6)) (q (w 0x124424e84870e1e 0x5bc0b988f308be 0x1c1c1d7816d0de6 0x127c4794373827e) (w 0x1c1c1b986ef077b 0x245c3834373827e 0x226c38144e7827e 0x140429a870f092e))))) (q (q (q (q (w 0x5cc47984e704aa 0x1c7409f870702de 0x139e0b686f306e6 0xdcc38e82230df5) (w 0x139c2fc85e311ca 0xfc13a88b489cf 0x1c0c38989a50636 0x11c423e84690e1e)) (q (w 0x1c1c38b81c109ce 0xfe1b9871d027e 0x9d609f895b0e0d 0x10ca18dc13f1211) (w 0x112c322863b131e 0x1c4c29a84d50a7e 0xc6c24c848f0e1e 0x5c401f86ef04ea))) (q (q (w 0x5b4379817502de 0x1c1c1d783730e3a 0x9d6390803f827e 0x9443898501110d) (w 0x1c3c42685f90906 0x239433785df0bc6 0x1bbc37d82230556 0x5c415086c304ea)) (q (w 0x1bcc0ba816f02e6 0xebc1b9871d02da 0xfc34f813f0e0e 0x4fc38388f308be) (w 0x13fa01fc6fb1346 0x1aaa09fc4c3072e 0xebc4df416d8a22 0x5c6230853a82df)))) (q (q (q (w 0x20a20b9c54b08a1 0x122c0d841758a9a 0x9d623488ac8363 0x10d218dc5490e91) (w 0x51c37c43738a6a 0x11460058980886b 0x22c2230c5491335 0x14d435644e78a8a)) (q (w 0x14462a4872e8a03 0x1de03b800300f1 0x1e622b851d08b5 0x249a22bc4651259) (w 0x12443c3445b8766 0x61429a84328a77 0x2ec4824579884e 0x200c15c45bb807e))) (q (q (w 0x218c35742b981a2 0xe42fe466f8d12 0x9440ff8297014e 0x21ac13781c504aa) (w 0x8ec2ff85e70b82 0x7fe01f81a10a8e 0x7fc0e281e304a1 0x68411d85e70b82)) (q (w 0x8142d981c483ff 0x6842a384650402 0x29c2da420188ae 0x10cc137801f0072) (w 0x20fc31d87f704aa 0x8ec29a85e10bbe 0x151c21382650162 0xfc0d08465030a))))))))) (q (q (q (q (q (q (q (q (w 0x7fc00c82548073 0x994058823b0b82 0xccc1af82f8814f 0x190421984310036) (w 0x184c01c81c7014e 0x119422685350bda 0x80421385470342 0x115c25581850476)) (q (w 0xeb42f44039807e 0x17c417c41ff8aca 0x89a100c35f0c4a 0x79401c820103fe) (w 0x10cc218833306be 0x2c429a80a70c82 0x115c255836f04ca 0x11340e38035038a))) (q (q (w 0x109c2a381a108ca 0x62c12a40a7807e 0x68c02781c683ff 0x8161b2857a8403) (w 0xee4069825d0616 0x89e3ba83af0776 0x188420e83850675 0x12bc2de864b07f2)) (q (w 0x18418781a101ca 0xcce13e875a852f 0x3941994297852e 0x1ddc44683fb0a12) (w 0x1de422f82b9052e 0x1dec2488227061e 0x12743b98061090e 0xf9c354849f0e5a)))) (q (q (q (w 0x1dcc11382890d52 0x89e4a58491093a 0xa5e3fb862b0a21 0xcce1d580db0799) (w 0xd7e2a2830f07ce 0x14d412a86ff0865 0x14f42a287e086df 0x11261878448875b)) (q (w 0x39408344ab884e 0x15963eb891a8a23 0x16ce26282b70af5 0x16f62a2830f0799) (w 0x39e073824304dd 0x1fba2f4c30b077d 0x107a2cdc59b0b4a 0xe5c21042d985b2))) (q (q (w 0x17c631d85008b4b 0x17f616880e904d1 0xfc1ff84010c4d 0x100629383be87ff) (w 0x184e06f814b0211 0x21720c1c03f0305 0xfc2d54625807e 0x601f80008b57)) (q (w 0x16c22dbc03f0b6d 0xfc2da45b1807e 0x17b601f85ec8b6b 0x17aa2f7c03f0bdd) (w 0xfc3ce45eb807e 0x74e01f81d28c4f 0x25b206cc03f01b1 0xfc38c467d807e))))) (q (q (q (q (w 0x16d42ee81a8807f 0x1a7e24588468353 0x1aae2da85dd034d 0x123c25188d30fbd) (w 0x121422a46ad893e 0x1cd2361c4290366 0x1712377c7bb030a 0x165c3e745ab8b56)) (q (w 0x3c33645c58b2a 0x1bce3e680130012 0x112a1a8c5b706a1 0x16de426826f0a2a) (w 0xedc2aa80f307b1 0x9560c28254876f 0x182603c81790c11 0x22f237bc8c1085d))) (q (q (w 0x76c15e40b38166 0xc9c22c46f983aa 0x2020dac551036a 0x32c1e0408183f2) (w 0x8c1a446fb8602 0xefa1a4c3010782 0x394136470381a6 0x1b0a383c23b0a92)) (q (w 0x104194470f8aa6 0x1c5e0c281ca8e27 0x222a38cc1a110d5 0xebc174471d8342) (w 0x15ca174c54d0252 0x12b63f584b3095a 0x94416681e70071 0x20fc29f823b0e32)))) (q (q (q (w 0x10c42ef884d0fee 0x109c0c285e10c76 0x22a421841e788ca 0x1c860f381c48967) (w 0x722392c0e50791 0x145c230472f80b6 0x1d7421d474984de 0x2ac176475d887a)) (q (w 0x23d4230402d805a 0x18ac33385ff01ca 0xebc4cf47878cba 0x1dfc2c584ac8f3b) (w 0x61429a8720895b 0x1892390c4650342 0x15723bfc23d047e 0x16ac03147cd8a9e))) (q (q (w 0x9ae328826a80c7 0x1122d5c0610395 0x190c47040458092 0xc2c1dc404990ea) (w 0x61429a82508ca3 0x10e021832a8faf 0x1c9206cc0d90bd5 0x8740e5472587f6)) (q (w 0xc4c0b847eb8302 0x18419e41718346 0xd401987489007 0xb0c2f6403381ca) (w 0x33c44c40358592 0x112e286844a8593 0x13e02780e3020d 0x71c0e581fd0355)))))) (q (q (q (q (q (w 0x614155824e8357 0xaa40c4824e8a1b 0x7600c801c8313 0x1e1210dc21b0bd5) (w 0x20ca154c5910b0a 0x87c10d474982ca 0x7f403181c68437 0x5b42d885eb0436)) (q (w 0x18e0b68625038a 0x5fe0bf82af049d 0x10ea0e2c1a1089d 0x147421d41fd8a42) (w 0x19e611086788437 0x652414c4810875 0x10a4414482f8996 0x77e25681de9053))) (q (q (w 0x21ba045c4ad0115 0x12b443d4831895a 0xace25682b2908b 0x20ea004c4ad0011) (w 0x12b4007483b895a 0x4e2568012801f 0x253a423c4ad1271 0x12b4486484b895a)) (q (w 0x1e4e256879290bb 0x52256c4ad0c11 0x136c2f946098012 0x19522f9c1b90456) (w 0x3c33448638026 0x1822436c0090026 0x10f2304c013001e 0x21be24a818d0982)))) (q (q (q (w 0x21d600480130c2d 0x218a43bc4270861 0x1e52431c009001e 0x109c219407380e6) (w 0x221e250899490f7 0x222e114822d03bd 0x1b7a44cc0df0fc9 0x51401d489b82be)) (q (w 0x22a629e88a781be 0x77a456c1650d91 0x15ea169c2d505a6 0x128427e48b183e2) (w 0x3c43a48b5873a 0x22f625a843090eb 0x154c3c5829f0d85 0x101c2068608853f))) (q (q (w 0x1e2e27780788d87 0xf1e18788c5078d 0x25dc24a84bd03f9 0x3d407887a483fb) (w 0x230630e833881e3 0x1152469c18d0495 0x263423048e189b6 0x23d6206873091cb)) (q (w 0x10f2482c40d1191 0xf1a484c4bd092a 0x278420e43c787f2 0xd4c1aa8363084a) (w 0x1182485c7890ae6 0xc0cb490d861a 0x1cc426e88b4921f 0x159c261888b03be))))) (q (q (q (q (w 0x1c8c2bb857b0ad2 0x2456250839d10aa 0x422230c8c508c1 0x161c3e748c59262) (w 0xe4c398491b8fa6 0x17fc38349278712 0x24c618789c6925b 0x109249cc2d504ed)) (q (w 0x52c0824949872e 0x15142a487669297 0x20c444582e4929f 0x222c08b42b5856a) (w 0x125425e82b51286 0x91c47081de822f 0x154c16982770a52 0x14a61418766856b))) (q (q (w 0x252a3b3c2810161 0x242438f48e181be 0x2134053490982ee 0x121c24887d49297) (w 0x18e42f3894a92b7 0x109c0c284310c82 0xa8c127494b8476 0x5fe0bf818292c7)) (q (w 0x60e12784b70a01 0x1122280c4970ab9 0x136403c44498a8a 0x25be113874492db) (w 0x1e24c0c4d909f9 0x20bc21f498d840e 0x64c21f482f8876 0x3c31a41938606)))) (q (q (q (w 0x93a181c0130012 0x136448345f78bee 0x81446884f90ace 0x1d7421d81f103d6) (w 0x1dec25e8429087a 0x11ec23587790f02 0x7ae22f81c108ea 0x26020f8c31712d9)) (q (w 0x130c27f447b8716 0x136c1c584f68ebb 0x250c2b381df120e 0x250e25e86fd11a2) (w 0x13dc27c833f1319 0xbf44a182b309b6 0x1dec21481910876 0x1bf423f846b0ee6))) (q (q (w 0x211a0c8c4bd08be 0x1c8c2b38731062e 0x13140ef433f8a36 0x15a4490857b08d7) (w 0xca227cc5770a42 0x241403c82b501ea 0xad6418815f0372 0x21da229c4d908a5)) (q (w 0x1dc4468484788ca 0x124425e851b0a3a 0x21de0a986cc8ee3 0xad2294c5290d6d) (w 0xad641882bb09b6 0x1eca35bc4811305 0x1fec12848d1903a 0x10723fdc2a3096a))))))) (q (q (q (q (q (q (w 0x25b61c48943881a 0x260602d8159111d 0x1e224c1c4c90ae5 0x1514476498d86c6) (w 0xa6614c82bc91db 0x24e24c6c98d0ae5 0x22c412549398372 0x1e7c2e4424b8996)) (q (w 0x22c62a989388997 0x20247cc02911f1 0x12240f8408186d2 0x15e6232857883e3) (w 0x232a073c54901cd 0x150c47f493982be 0x24260be890891ff 0x2482438c52f10e1))) (q (q (w 0x122422949218aa6 0x7fe29a81fe88a7 0x20f2255c5450955 0x151c38c483d8a5e) (w 0x7162a381c48e33 0x1e1a392c3e30e49 0x15144c447878a92 0x12623280489313)) (q (w 0x22a2019c5490065 0x11944a548a9817a 0x6460c881ea9297 0x12aa053c185014d) (w 0x14d40f344ab88c6 0x22a61f488a883cf 0x14424a5c5351295 0x146c2ae451180c2)))) (q (q (q (w 0x266e203841c9333 0x267623e846d0fbd 0x15dc2bd856908d5 0x174085446b9062) (w 0x208641087189347 0x269642685e3014d 0x191413783c50389 0x11324d5c1a10c02)) (q (w 0x18043228269078a 0x149413b43c58a8a 0x101c47a45258a36 0x246648c873e91eb) (w 0x412226c9550899 0x81c0dd49ad82a6 0xc7c24481f108f6 0xc4e18983d08377))) (q (q (w 0x1a6a18fc2ab0da9 0x21ca0abc15702b6 0x3942a488e50a2a 0x239642387e082b7) (w 0x109420f839711e9 0x23d421049af82c2 0x192413549b582be 0x9ae319862f0bfe)) (q (w 0x107a4dfc5d1024d 0x23dc0ef49c1880e 0x14842bb48f78566 0x12242ae87229387) (w 0x238406f87fe938f 0x272e2ae87b49393 0x13e40c2883f12c5 0x246439f87db0b96))))) (q (q (q (q (w 0x1d5a4b1c5530aba 0x258e2a989630aba 0x11aa15ac2b509f1 0x1b8c34686cd0be6) (w 0x1bac15a86d48be7 0x5640a985f30aba 0x272c4b185530296 0x60a15ac5530786)) (q (w 0x60e0c2883f0c76 0x36c2f9c7ff0209 0xf3c08247ff8756 0x93c0c5803e879f) (w 0x17c201fc5350312 0x27042b24189907e 0x109416c86e513ba 0x1b0a2b2c1430296))) (q (q (w 0x109420f86db13ba 0x25ea2f8c1430296 0xbdc40146c3818a 0x176c2128001070a) (w 0x41c0d5814301b6 0x178430e804f0216 0x1840c281830b96 0x1ddc3b9877907ce)) (q (w 0x171c2ee404f8ede 0x224c01583c0820f 0xc14220402b8612 0x3541dd41ab8992) (w 0x159c41587308b8f 0xec449345db8a46 0xc04037899f069e 0x10a40c7889280df)))) (q (q (q (w 0xbc4176875e831f 0xa9c15785ec8603 0x7fc17b88388ebf 0xd84185418b8316) (w 0x130c4e8882a9007 0x95629a82549073 0x3942e487f711fd 0x249e31385ea9127)) (q (w 0x1e24b1c81d0f59 0x13d427781d10e26 0x13d624584211192 0xca2389c89b0d91) (w 0x1e2c46484f5121e 0x23aa3c5c48b0842 0x59c4d4489b87d2 0x3c00982ea91d7))) (q (q (w 0x243e184830506ba 0x212c00982ef077d 0x212e1ae800f0012 0x6e60bc81b908d5) (w 0x14602883110a11 0xc462b383b110d1 0x49a434c9cf0f19 0x2734434412782b2)) (q (w 0xb3c0cd886a90d3 0x15cc12382708337 0x91e29282770aee 0x67a138c5030fd1) (w 0xbac1dc40eb81d6 0x24009835d05de 0xd6c1cb819f801e 0x1fa6419842505b2)))))) (q (q (q (q (q (w 0x20b60c1882d0e01 0x12f43e381850861 0x1c2c1274431896a 0x148c32847018e02) (w 0x120c212890b13ba 0x157440e80cb0226 0x1c2e4e6854b10d2 0x1f5a42dc85b049d)) (q (w 0x273446848698476 0xf842cb85930f06 0x15fc1e248d187be 0x109c3eb883f1356) (w 0x242e0d0823b08ca 0x7a2494c3e11251 0x17141fe41e980f6 0x211a4d5c41712f7))) (q (q (w 0x15d432284b50c76 0xabc15382a30072 0x1b2429a81851216 0xa843bd875b0ef2) (w 0x14dc28f851b0d52 0x1dc42cb855d0a9e 0x12742ae88490382 0x9341f083e31356)) (q (w 0xf7c4a2892911a2 0xf86144874487bf 0xf8229bc5930d75 0xa243a545758b2e) (w 0x21262cb86a88ee3 0xf8c1ef89290aea 0x12427284b287bf 0xf8e21381850a6a)))) (q (q (q (w 0x29a272c3b10771 0x178c32482550182 0x8ec3008605107e 0x172c41f880c8aeb) (w 0x226605e88991392 0x20fc315848d04a5 0x2f408285cb0b92 0x123611d80e502aa)) (q (w 0xf2c400850304a5 0x172c2e4883f0c56 0x37c05e87e504a7 0x94e12981049003) (w 0x18ac0bf85030fe5 0x42c2e585c9107e 0x5560aa80bd00c2 0xb44074887d100d))) (q (q (w 0xe9c28983a082ff 0x3a443e831a8743 0x14b401d431b8476 0x17fc315879a8fe7) (w 0x14f42ac86670cba 0x617b80008f37 0x13ea43ec0410115 0x1b1a468c4c503da)) (q (w 0x1392363c75b0556 0x210a485c55d086e 0x94e12981050a16 0x3c17780d5077d) (w 0x243c1ae80130012 0x25ac1dc44c98992 0x952285c573133e 0x19042f385c1003a))))) (q (q (q (q (w 0x11940c2894b108e 0x210e0d0823b0a6a 0x16c2494c49d0ab9 0xb342f581d300aa) (w 0x39c075819b03ca 0x15d4421886b038e 0x6840f3872108ca 0x994058823b0a92)) (q (w 0x165c3964055830a 0x210c33887d681d7 0x165c3bc419b8476 0x7962cb877a83a7) (w 0x170438c82db0fad 0x201216dc23b0bfe 0x165c02a86c90192 0x254442184a9096a))) (q (q (w 0x74a02ac92b0506 0x27340f280550a76 0x15607584e31256 0x154254c2650519) (w 0x1aa40a687728ce3 0x15da0a6c5970dbe 0x149411c898b0ff6 0x22523fdc53504ee)) (q (w 0x62a321c4af0c86 0x172c2da883f0c76 0x5543ff810b0ebe 0x1514364888d017a) (w 0x1dbc3be84650a6a 0x184321819d0346 0x62e30f88e282ab 0x14241e484190c5e)))) (q (q (q (w 0x11ac16a87fb01ae 0x184321819902aa 0x1bf43548773061e 0xf7c0a6859707f6) (w 0x614495854f1252 0x15720a6c465084e 0x5340e981558922 0x19c44a8854f01d6)) (q (w 0x42a02ac0551256 0xaac05e814d8bee 0x7964e681e48833 0x1d1202ac92b00aa) (w 0x15602a85f78b2e 0x19c628d851f0a15 0x24b219dc8970675 0x1c944c486330afe))) (q (q (w 0xfec2138463061e 0xb3c33e475f81ca 0x20fc3fb879f03fe 0xabc15385cb0b92) (w 0x2f424681050ffe 0x8ec2a486c9111a 0x7fe072877d07f6 0x65c0d7806b03a1)) (q (w 0x267c0ea82290c6e 0x147c0ff846b0d86 0x1aa43af87730aba 0x127c0e985970dfa) (w 0xa041ef89510ece 0x65e49580550516 0x74e17f821b1251 0x7fe364888d1341)))))))) (q (q (q (q (q (q (q (w 0x25dc0fe8567121d 0x7fc10dc11703fb 0xc3c39286330ba2 0x165c354877301ca) (w 0x65c25e890903a6 0xf7c4a8849f09c6 0x24ac02a828b0502 0x1562fb892b03ca)) (q (w 0x68442184eb07c5 0x9bc289844c832f 0x13ac0c441d390e6 0x7962b387a68313) (w 0x25ea0c5c18b0b99 0x1aaa02ac41700aa 0x14241e780590172 0xb7448e405180a2))) (q (q (w 0x2e608487f90b9a 0x56e0ad851703a5 0x165c2c982270f01 0xdca02ac0551256) (w 0x148c25a83bf05e6 0x74e15185770af6 0xb641ad839710e9 0x15ca0ffc833084a)) (q (w 0x1f5c2918515117a 0x74c0c2863b105a 0x74e31d8183016a 0x74a153c4031001) (w 0xabe333865f0b82 0x2d41b986ff049d 0x15cc1dd82f3096a 0x6142b383b109ca)))) (q (q (q (w 0xf7e2c8877685bb 0xfee02a83e38fa2 0x1fa4226c1130775 0xdfc468448d8526) (w 0x18c10f81e889d7 0x93c0b8823f0182 0x179c2e0884d0fae 0x1dec42386410c72)) (q (w 0x13ec27e84b50912 0x234415e8233052a 0x1be420a868506fe 0x205c0b08169115a) (w 0x1dcc3f4839d0e92 0x15641f483e50d52 0x7ac16e8185055e 0x1644396877d0ef2))) (q (q (w 0x14f415183fb0786 0x16443a240638f52 0x1232031c0630183 0x74a0b8c3fb0762) (w 0x14620e9c535107e 0x50c37586970596 0x7a63f489af02d2 0xa8c0e9860d0526)) (q (w 0x87e3c187570e7e 0xd3410380990465 0x20cc0f8831708f6 0x11dc23287b50fc2) (w 0x1cc41c6821f08be 0xfec26184c502e2 0x136c25340998e7e 0x72c10b84fb09fe))))) (q (q (q (q (w 0x5c639f87b500c2 0x159c39883970bb6 0x4cc40241f18ae6 0xe340b88833043f) (w 0x1c8c15e81df03e2 0x17842b98569030a 0x74c30681e90d7a 0x1cfc3c187570fb6)) (q (w 0x226c48c41718546 0x13ac2ed41f18f6a 0x54c0f8839d102e 0x5c415d86d5017a) (w 0x18342e581e90d7a 0x1d5c39f82a303a6 0x5c62b987830fb6 0x1ed43f084530bb5))) (q (q (w 0x14840b8847708ca 0x1f6c04c85730a36 0x18e1fd80630e7e 0x1e4402581b70eb5) (w 0x43408886df06ae 0x10341c083790186 0xb641dd899f0d52 0x156430083e9083a)) (q (w 0x77c1c682af03a6 0x1bf43bc890703d6 0x1ea42c887450e5a 0xa8418f81e88097) (w 0x114c31e88e48133 0x54c12781f10bf2 0x61429a82ab017a 0x184309410d8e7e)))) (q (q (q (w 0x402088c7b51136 0x59c05a869700b6 0x37c08888330776 0x1b544da86eb0296) (w 0x172c04c86bd021a 0x2661c6873f0c1a 0x11dc3f0833f0f69 0x18ec0e9884708be)) (q (w 0x1cc429a81850132 0x1cfc3ab87db0f06 0x148c2b485670096 0x12d426184c50a36) (w 0x15ec2bb89c30a82 0x1232025c3fb00c6 0xfec02589770a46 0x18e0d084ae8097))) (q (q (w 0x3a420182d10f35 0x4361f488a68133 0x5c620181450be5 0x684217863b0789) (w 0x1dcc0dd877b084e 0x241c168809907ca 0xbcc1b284b50dbe 0xf0440281610762)) (q (w 0x11d406687e9102a 0x1cb43bc86a90a5a 0xfec02582650b22 0x1aa413d875a8377) (w 0x6ee02581bb0b22 0x7ae049840d0281 0x1b7a14ac0ff0521 0x100c18683830126)))))) (q (q (q (q (q (w 0xabe1e583cd07f2 0x37c36f82d303d5 0xe3426e82af01ae 0x2cc2b984c3120e) (w 0x1bf429183a70762 0x14944b042af83b6 0x6dc07a82d30577 0x34c08686370dbe)) (q (w 0xabc1dd80b5018e 0x156432e862b052a 0x1b2423a88f70a5a 0x164439686fd0ef2) (w 0xae429e81bb07d2 0x3d602583fb0b66 0x3a4134819911ad 0x43413d876a821b))) (q (q (w 0x13743fb841d06f2 0x7a4398860b071a 0xec415184c30596 0x2014375851f0a4e) (w 0x3344d788151372 0x16cc39188f70e7e 0x19c044809e821b 0x20ac47a816b0456)) (q (w 0x6ee1ce83b911f2 0x7a61158067013d 0x9ee3c1810d0521 0x189c3f5811b0bd5) (w 0x175c31585e3026a 0x37c08885c90b9a 0x1f9c3d184030596 0x1ed4030847702a6)))) (q (q (q (w 0x160416189268223 0x1fac34b822105be 0x18ac2f1860f02c6 0x17242e685cf0842) (w 0x1e8c4628109070a 0x46e03084770fce 0x23b40e185030741 0x12ac01a857d05be)) (q (w 0x18ac42687eb095e 0x186c30885e70c76 0xc3c2e186230c3a 0x38c45885b50fc2) (w 0x23d408d80d701b6 0x98c15181110dd6 0x1e8c1858017005e 0x1e0c0a981fb0fce))) (q (q (w 0x1f6c23b82f3048a 0x1af439f87b500c2 0x13447c809e805f 0xf040b58381042e) (w 0x20cc40b82df0c26 0x18cc08886110ba2 0x37c0b883cb0176 0x54c37584030596)) (q (w 0xe3436a87830d7a 0x1dc12d8030806b 0x58c01780f10102 0xb4c482881703d6) (w 0x1f6c39f803511ea 0x4342a081fb0daa 0x2cc1d3827b0f06 0x15dc15181db0572))))) (q (q (q (q (w 0x148c2b984c30e62 0x1c8c47b83bb0762 0x12c1fd85b301ea 0x5ac1c081e8805f) (w 0x1074382896d11f2 0xbc44d83c105b2 0x15cc2618731071a 0xae41dd85230762)) (q (w 0x1af42d9872311ee 0x12c1fd8783021a 0xbdc219402f81ea 0x1ed40888477030e) (w 0x20cc0dd88168063 0x140c2898030806b 0xaea018c0df02e2 0x1de39182d301e2))) (q (q (w 0x172c31d889b0061 0xc60a9873f03e2 0x19c2b984c30115 0x5ac29183b10456) (w 0xc41ce8833006a 0x1e940db80770dd6 0xbc05a80c701a6 0x43435e854104f6)) (q (w 0x1e0c36a88f703f6 0xae407a87230fb6 0xbe02583fb0b66 0xce4292887f0c45) (w 0x544018c30f0522 0x82424086850ef6 0x13ec27b82070456 0xbcc487838d09ba)))) (q (q (q (w 0x264c3b98061077e 0x148c40a86a90e5a 0x1034115816a80cf 0x137416c841d09f6) (w 0x9840d58907071a 0x1aa447b83e900ce 0x1cb437e86c90322 0x12f42d982b90b22)) (q (w 0x205432785670a42 0x12c01789770a46 0xc43f0406787f6 0x81c104845f0902) (w 0xe3426e84fb09ee 0x226c1df82f3121e 0x1cfc4c987b500c2 0xc629188150d7a))) (q (q (w 0x1f84179845f1261 0x1adc474843d0b9a 0xc405a826103e2 0x23dc0a9889b00c2) (w 0x1e0c36a86bd0f6a 0x264c03387230e7e 0x14842918567102a 0xbc25e89770c9e)) (q (w 0x12c15c83fb0b66 0xfa429e82a6805f 0x222c17281de8063 0x12f4290856911a6) (w 0x198c255404b892a 0xfa41f286ae80cf 0x206201817e80ef 0xd6c40284c31095))))))) (q (q (q (q (q (q (w 0x2ce1cb841c8117 0x37c12940db882a 0x3c615180b501c7 0x48c00280c70bd1) (w 0x3d6066808a800b 0x145421381a904dd 0xcc1df82f3085e 0x42405a80bb016e)) (q (w 0x17442ff80e50076 0x18ac32f863b0cce 0x14b429e85590cba 0xd6c06d89068067) (w 0x1b2201dc7e902c2 0x1b7c05e84070622 0x199c2e0809910e2 0x6c205bc53d0f2e))) (q (q (w 0xc3423580bb8aa6 0x36e1e486c90ef6 0x1b7c06f8031115e 0xf9437e83f9080e) (w 0xc62b385770546 0x1e2c36f88af0ef5 0xaf40d68121025e 0xc41fb829b03be)) (q (w 0x131415180b70eb6 0x159c1d885730aee 0x18ac29686fd0786 0x1d141f287970cba) (w 0x14f43bc877308e6 0x134c255877a8063 0x222c09f84fb0916 0x130c1cb85730ad2)))) (q (q (q (w 0x19744268031120e 0x11cc01d86a90f2e 0x14f41e1877307ca 0xc63a287790dfa) (w 0x58420a83b10899 0xeec07886de8077 0x159c1d8899b0aee 0x2dc41c8906816f)) (q (w 0xfe401d86a907d2 0xe7441988170286 0xc61e187450062 0x26405bc2790eb5) (w 0x1de43b984730a5a 0x5444d4868481e3 0xcc05b410d8286 0x3c436f8407021a))) (q (q (w 0x159c1d88573096a 0xae4364876f0382 0x16cc37e88f703f6 0xce3bc877308e6) (w 0x122c26980670ef5 0x130c1cb813f09f6 0x1dc2398033120e 0x14f407a87730d52)) (q (w 0x23dc11487790a5a 0xce01885b30dfa 0x241c2b383b1117d 0x8a401984a1027e) (w 0x1bf401885b311ee 0x21f419640318b22 0xcb41c140338706 0x1de418816a80cf))))) (q (q (q (q (w 0x1cc11482311076 0x267c32840b7916a 0x1b7c04c882481e3 0x70407f87e902c2) (w 0x1dcc23983e50a5a 0x1a7c3bd40f58ef2 0x1b7c04c88af0eb6 0x18ac206837f06f2)) (q (w 0x14f41f287970cba 0x37c06d875a821b 0x100c04c88af1152 0x1e5c32e862b0dfa) (w 0x1a1204cc53d07ca 0x1c4c0b180bd1346 0x23240a180990dbe 0x1e5c33385d1021a))) (q (q (w 0x14f43a280f50d52 0x1dcc23983e50a5a 0x4641a840998ef2 0xbdc17a8037023a) (w 0x15fc2178137026a 0x207c4c485d90c76 0x37c0a286330c5a 0xc3c2138403115e)) (q (w 0x1d6c3c3855881b7 0x6bc10a82bf05a6 0x10340498383065a 0x1dec18780db0dbe) (w 0x13ec27e84b50916 0x1b24354822909ba 0xae42d9828511ee 0x1dcc1f284730132)))) (q (q (q (w 0xe341b6853d0786 0x14b43b7877d0dfa 0x26601885910ef2 0x25b41bf8379016d) (w 0x1bf404c8833102e 0x1cc2018c0310b22 0x26bc1ad84150166 0xf0c1ad84148133)) (q (w 0x394292876a816f 0x844107898901ae 0x1f842708427061e 0x13fc269845f0916) (w 0x15cc2b4888b09f6 0x2dc47a84c3072e 0x1ed43ed872307f2 0xf0c04c86bd1136))) (q (q (w 0x1f8405d876a816f 0x1724186830f0f3e 0x1a5c02e86130a12 0x226436a846b11d6) (w 0x52c20182cb01be 0x131415e40bb8e46 0xfdc2b985770536 0x138207ac5670762)) (q (w 0x77c42a88d10916 0x15ec2b986f90ad2 0x3d439884c3072e 0x169439840f58e46) (w 0x1bac07a831102be 0x1e0c3ab80b70176 0x1af444d85410f6a 0x40a05dc3c30132)))))) (q (q (q (w 0x1a5c2ee805d0b76 0xdc4a98021034e 0x36c09b8505010a 0x135c2ff85d10bb2) (w 0x22bc40f89890c66 0x122c3f08427061e 0x1f9c3d181c108be 0x37c16586d502a6)) (q (w 0x21618789888043 0xbc1fd8031016d 0xec400283f6816f 0x212002c7310ace) (w 0x122c26987e1084e 0xe5c09f84fb08be 0x100c06f80050986 0x226c3da87db0dd6))) (q (q (w 0x23dc11481db0572 0xcea002c5b30e46 0x9e402e876b01ca 0x2161c283a30d2e) (w 0x1dac07282c70ff1 0x85402e8199035a 0x58c09c813b0d2e 0xc3c25687e081eb)) (q (w 0x96c27a4103861a 0x1fe423181990fc2 0x40c07282c7010a 0x1a5c13c805d0ed6) (w 0x3d421089a909e2 0x76c44d87b50786 0x16cc39188f70452 0x10b))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,118780688348240916122845190),(2,189339732056224640738277246513894940410705345621188633),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,810728206269186100),(14,10920940888539839766533),(16,3764367525683638966618125579943694209253446347155802968710744773550137904324017381401),(21,127558718603397),(22,7342691439533838475398),(23,1139547061341192279),(24,76473450448213244745031767),(25,178113755080310616551999765008448479196406872653570190),(26,337600155543006132739444113629416571068536),(28,886396201694690895436865437737),(29,8302039253547771764889),(31,51177428023221085793878941840464576518),(33,1035941177416278159),(34,1108003719927357575),(36,292187098531873319065309487142),(37,76473819441643715665666210),(39,23112537197490710454873366522767921937258652049428),(40,70347190030648805832663820449083364340058661591392278),(42,16979337303),(43,89464348029139843910148101),(49,108202661339699891323461673),(51,4827783005190447967763901656973446),(52,63778253305456582278062212),(55,74961961118777638483173496),(57,8892344063958369771673),(59,626454788043575819639310188688),(60,1071984270166769830),(62,72845344589573134576918664),(64,3247018808627060711455),(66,6985403160452334855998605900151991468141262729929172244769603775830949913),(69,9335137994165381038228),(76,5132063720829440796373164993224824),(80,1035950524204638342),(83,7261835529744121302002566739337220),(88,1491011),(89,132506252460237),(91,626472622171576112960205553751),(92,17281748958197857044670104453683265544),(93,344406966280484340564640139016611956719703),(96,12080586804),(108,2150098843603716468584700197396484),(109,86811371562490039815272448364004759474598296267497497),(112,1013428127148531847),(113,1906764406486521671394828080062484),(115,1396163716931960851),(117,11275083816),(120,125358420099272),(122,12455228947143146051719281976585371907737909172055186621071385),(124,122060220588191),(131,2416911),(139,76473450452706948768088221),(146,11363757332347545362452),(147,84628054328779523714367505),(148,136904097587335),(150,9335165015762742583428),(152,1139547611097276597),(158,11363865449525263376434),(159,9335137996365679403184),(166,217895582757038166813528195080),(167,711652310518341665),(170,136905708413157),(171,702645111263600673),(173,19608222563468536569923854162829975574),(182,548888),(183,136904097587350),(185,1121527164670107874),(186,9187491976835109216406),(193,126039851215756278637076500),(196,1032476148755788922574353014804),(197,695753737396680979931793268761),(199,1044962122512277637),(201,8560320698774204096645),(202,810742502202318980),(203,292188005263140551772613287977),(205,762647537981720837778584281129),(207,14631420108),(218,8560329705974398263431),(220,9335137995813104705693),(222,1035923583082487942),(223,1035927981531652230),(226,108202919607636518030991401),(233,15385724025360873857065),(236,16980590653),(239,102266259734690),(242,9335183036758724542576),(243,10957829906074121445417),(245,68009715161149553970987158),(254,1139543212245500073),(255,9335137992513563131944),(256,89464348038143194538647559),(257,59488916131983744046680402108340305926),(258,139101979844796),(269,9335137994712653512861),(271,1139540460781707421),(275,1139547611097112640),(291,626472015826895724501827551382),(293,1139538264443338925),(295,1387141674136010772),(297,1906764406486521671394827677384724),(298,11363649242107862130708),(299,136905372655817),(308,1396149973036613654),(309,849262534098836176721727119398),(312,215426654334079682745576185876),(313,108505151017481638055821334),(314,13208377720165559099433),(319,92919001186358),(331,124825059259460919339827222),(332,860291444757594268),(334,138555311210687),(335,8855477612800871088297),(336,14094147737),(340,2064505),(345,1139514621721690274),(346,104090266925040845160638392907071461823750789356811767847055466516),(348,16980025501),(356,15369216133),(361,860288145685758111),(364,15101190304),(365,130870020457462092513321001),(368,80273342496835),(369,1044961021591625926),(371,9150634525732254580777),(372,9187514498681872695496),(373,887298196832829572),(374,896305396087570564),(375,950348591616016516),(376,124804368744580),(380,1459208065542299652),(381,1108007568822427798),(384,574474000446768720772995268740),(385,981897982156275784),(389,1026932878649892996),(392,1139532766213562525),(393,846786653983331404975054176263),(397,232759326963731770060076130335),(401,123709957595293),(404,963883583378350214),(405,1035941177416278150),(406,1035945575462789254),(407,1035945575865442438),(409,103367511405016790553796627),(411,70126147096801536703266948),(416,8412530502476195242009),(420,114362699792517),(429,139104395944136),(430,119860593524899),(431,12618036865012607426579),(439,257522057164172478927826354196),(441,107598382910851808959569961),(442,8892375602350102446216),(451,1139547610292052116),(470,136354877857879),(475,122060220588179),(478,136905372655785),(483,37054623964360422112536636686571438088),(484,12617996333166656798742),(487,232759326963731751916120752148),(491,122060220711062),(494,1013428127551529110),(495,15033376864),(496,136899465838644),(497,16644833376),(503,125907571515539),(505,14429692057),(506,8892375592454497796232),(509,139104865747031),(510,16106922048),(511,262472003526792244406432153644),(512,15235317908),(524,217897093914312685100265054216),(533,8707908163813707849909),(536,484604132219430635699125877775287202521129),(538,26296534901074886576562205),(548,108202919607636519910301769),(549,108203399286036679835312166),(550,14094180505),(552,9187514494832574906515),(555,13208364209366676987945),(557,1482899),(560,17281749012675380203244990994883747848),(565,1139543208554152093),(596,98967322034231),(597,13208364209366677250121),(599,13208332683068834390054),(600,15436906723),(601,2353026940507877404979661744947236),(603,16979435581),(612,626469297182805269617078141080),(613,84930507212178157044424729),(614,1080994217999302828),(615,1135039063399170220),(616,1135037413527748780),(623,131957436039342),(624,131407076245678),(626,1794244),(627,1022571721747150195846537592854),(630,7932955736241568268438),(636,626472017708684324440966095010),(640,136905708314825),(644,232759326963731751916120752136),(645,1139548159980749000),(646,93091014645392451370721300),(648,693273021577906737622934560788),(660,1121522757897994264),(667,131951596675096),(669,9335174030110768922792),(687,139104932987028),(690,76472970819287802957799449),(694,138555311210682),(698,93997782959210404992327709),(700,13134545706772720951337),(710,16107118656),(717,138554572218465),(725,89464347903039054343864345),(726,1396146123605008409),(727,93998484012079937745469490),(728,1787965337157812228),(729,139104395632813),(730,1823994134176776196),(731,8377402724799867251619418779992086),(732,9224412492627606724791),(734,103366958002694580072947734),(735,3514653),(736,3547445),(737,812119194395110487953636663321),(738,16107962433),(739,7748443244663047078020),(743,3514649),(744,3547417),(746,1080948033208582196),(748,3547423),(749,9335183041156771029112),(753,3481897),(755,3547433),(758,1819512527466643500),(759,1842030525603495980),(760,76472859936142135142916121),(763,12080390196),(766,1396163716931960863),(767,3547447),(769,3137847),(772,981897982156111924),(777,84628054391829918900232200),(778,80273342496875),(779,756685010740740136),(783,3481929),(784,3514697),(786,2150190453584585897409895756611588),(788,1026900988382969956),(789,3383639),(792,3514711),(794,900800198816596040),(795,80273342496832),(797,3416421),(798,3481957),(799,13171371602989692387336),(801,255046176679795866753950859272),(803,15643230826159879274527),(804,3481959),(807,139104396026044),(809,2474746160557239841457292339200020),(810,1134987379439861884),(811,1080944183911415920),(812,963850593599782998),(813,819735405523927094),(816,123708817088672),(820,1035908187637710950),(821,684627416702812184),(822,1008886589873487968),(823,900803498021822473),(824,139104798671048),(825,138555110064248),(828,5608458752491461615640),(830,3456759802610970293228846808983953707041439748),(836,900799093062967305),(842,1080943079768596521),(850,136892821962776),(854,9187528005079620517959),(865,1286291),(867,819740898182479925),(880,6715155322618612350999),(887,8412679160296561352741),(889,1008926177124515936),(891,19275996696640531701773550594036367368),(892,103915929854108),(893,13490135173),(896,1032535083889495139595179073572),(897,115461875736709),(899,11437373172956055117849),(901,9335174024612942626969),(903,1071983720276615337),(905,1013398431139610652),(907,89464348029142593159110664),(908,11437445230550093045801),(909,1085493419378811016),(910,93695551328666361425813529),(912,3800484172986658979881),(919,89464347790445215167488017),(920,1117012568181407864),(929,1396151622304153638),(931,72241878047169870420320452),(942,9335137996364538552496),(952,1121506268646277172),(959,2150190453584401461496005454520324),(964,1139548160786202828),(966,139104328908948),(969,1013429776953188487),(970,8892344063958369771656),(971,13872496543862660726837),(972,8486403092793753395252),(974,1761413),(976,132506252460239),(978,1116972980930379896),(979,1080983771162443888),(991,981902380337037398),(998,16712007863),(1003,11363649245956354228265),(1010,84628054238688839737745430),(1012,139104395993248),(1013,89464348029149190027550728),(1017,2454463747326921419660102543261716),(1018,9335137999112780685444),(1019,3383607),(1020,217896187293743957622208512008),(1022,837758051981418645),(1025,1026935627428962436),(1026,16980476052),(1027,11437373172956055117855),(1028,115462211281029),(1029,93091568025196665124397081),(1030,11363568183911840456729),(1031,65974992961560),(1032,16980566252),(1033,108203214782563847118823494),(1034,14094344345),(1035,132506252460233),(1036,84120693014568),(1037,1391648022676807718),(1038,16711999689),(1039,255046176938117856474140295190),(1040,11400551742402673942569),(1041,8707894651363880632489),(1043,1040449725517078678),(1044,1085497268072390852),(1045,14094541001),(1046,1032518465070198715409792147497),(1047,626467786025566774630070681732),(1049,132506252288160),(1050,896315842521899142),(1051,1761428),(1054,113643491687314119574593577),(1055,3416373),(1056,139104395829436),(1057,3984960646211910934569),(1058,76171219038349435975893196),(1059,107598678076772488547999780),(1060,10201341976),(1062,3383655),(1063,1139532766213980314),(1064,1008890437224366120),(1065,8892402627796627202245),(1066,9335137996364538290345),(1067,135254830145686),(1068,16712007911),(1069,1337602078234935316),(1070,65894390187793823386845316),(1071,93998336330025013019721750),(1072,1044961022799585444),(1073,1135026966690889852),(1074,812120101089475198925517692953),(1075,11363716799950899028004),(1076,11363649245956488470569),(1077,11437512784544503603238),(1078,1035947774888738918),(1079,1085493419445690537),(1082,981897982156013608),(1083,8264843959344669401113),(1084,107598124629397786098835497),(1085,107598678058758090038738980),(1088,15369691337),(1089,11400484171913575432200),(1090,2924873),(1091,8892393616748611764393),(1092,2695449),(1094,85768416796697),(1095,2109588490735310581555671108583432),(1096,1720341),(1097,10367462018330168565785),(1098,89464237222577360865640456),(1100,2393557092557860819271238910451737),(1101,1117002664724062233),(1102,89464237222577360865640473),(1103,1126035161940942995),(1104,15100805201),(1105,14429888665),(1106,11474397264393022095380),(1109,14430011540),(1111,12618036865012607475737),(1113,12819210398),(1114,8892402623947866505385),(1115,9076811512392852299974),(1116,118210789040275),(1117,135254360244374),(1119,139104999850165),(1120,125732122559045669837373448),(1121,108203214755541698256355366),(1122,2109588500407897874208609993408520),(1123,103367511454560235886788630),(1124,1085491220154278048),(1125,1013428127618302111),(1126,1085491219684516000),(1127,123709756727456),(1128,9335137999663073304749),(1130,115461875736729),(1132,1013430327111630998),(1133,105016045453470),(1134,16644022392),(1135,136355548954689),(1136,84628054391829918900232212),(1137,812120101089506725772310945817),(1139,9298239956233342033961),(1142,103366958029716727928602697),(1143,1080943079701487657),(1144,1139548160316448965),(1145,16712007895),(1146,9150598493085333971064),(1147,1139510223205400738),(1148,108313439338637),(1149,125907571744921),(1150,14429888669),(1151,1396151622304178198),(1152,886400735277397602011667947561),(1153,14094344325),(1155,119860593524800),(1156,1139536611148849264),(1157,1121531563052146907),(1158,103370499777556732306710553),(1159,125908712800453),(1160,2454463750953809558968432324689928),(1161,107598678076773038438522948),(1162,626472622171562590065487323256),(1163,1761301),(1165,138554573062240),(1167,108202698242201285109932073),(1168,8892375605650314944687),(1169,4219251282054889266484086431613062),(1170,968389382095954055),(1172,136905708413129),(1173,2031713),(1175,31133566412661804285370376),(1177,2056388),(1178,812120101569158100485777981445),(1179,89464348038150891455676424),(1180,1013428127618293917),(1181,14094388899703167893566),(1182,9150670547930928717944),(1183,138555109081185),(1184,14430085321),(1185,123709018464415),(1187,217897093988108668594492219400),(1188,132506252320928),(1189,32644797613767974375989252),(1190,15827450544176243048456),(1191,126456051982423),(1193,93696104744499372198453273),(1194,2941239),(1195,1761476),(1196,1761349),(1197,1121528814003601508),(1198,11474018942780788867080),(1199,16107044961),(1201,1121523315841433672),(1202,16913399905),(1203,609136625549358428175966994566),(1204,115461875736723),(1205,1067478469435760772),(1206,123708951306399),(1207,1139547611096154164),(1208,11437274089914821238809),(1209,131952670154792),(1210,11275313192),(1211,139105000104165),(1212,138549739921448),(1214,107603142224867673168977988),(1215,74357424376962982666748038),(1216,2109588495873503591855074194915345),(1217,139105000005837),(1218,1085497264380436561),(1219,103366958029716727928528918),(1221,16980476083),(1222,1139548160786202833),(1223,1720389),(1224,14094098579),(1225,15369650377),(1226,8892393620598513279152),(1227,123709957988553),(1228,16846364904),(1230,1080990361453142057),(1231,1720453),(1234,8621046651157975999391358970568708),(1235,13490167941),(1237,1966177),(1238,84628054292730935486103572),(1240,609133602644441524198700105860),(1241,1040449725517054102),(1243,125908175888532),(1245,135254830145734),(1246,1108003719927685270),(1247,130869466929020947705020433),(1248,123709756276895),(1250,15348159470078624301064),(1251,9076883578782378909816),(1252,2393557092557860895839029645484052),(1254,16712081639),(1255,16711999717),(1258,16980476100),(1259,11437512780696078508057),(1260,1108007568553951367),(1261,132506251952273),(1262,16980254925),(1263,132506251894929),(1265,14429724825)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695053,get4 s2695053 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695053 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a5c07289bf0c99 0x1dac21384630892 0x108413c87e102c6 0x21426984ef09b6) (w 0xec41fb85730aee 0x23dc44d87b50ace 0x1b540a985b30e46 0x1c0c03f40858572)) (q (w 0x188419c82f306d6 0xc3c224805d0c96 0x58c3f08697084e 0x117c245852309a6) (w 0x4fc2b984fb0842 0x21439884c3072e 0x23dc11480b7000a 0x226c05d82b90b66))) (q (q (w 0xf0c3da80990d7a 0xc43c187db0e46 0x248a002c02f07f6 0x5ac005823100e2) (w 0xe7401d86f901aa 0xd43d2403b8266 0xec47b8815018e 0xec41dd81330106)) (q (w 0x15cc261873111ea 0x205c2ed806f10aa 0xe7441989150942 0xc439183c3000a) (w 0x9fa002c02f07f6 0xd627e8217086a 0x1be074885f11fd 0x122c3f0830f04fe)))) (q (q (q (w 0x3c436a83a7006a 0x1ed43c187e902ca 0xc6c02840358eae 0x122c3f0830f103e) (w 0x11ac0fd822909fa 0x37c0a588990daa 0x1bac01a86bd1136 0x7041fc840d06fe)) (q (w 0xd4c3c187db0f46 0x15043ab87b5071a 0x15f440940358e46 0x146231830f11da) (w 0x141c680350839 0xd601783fb0062 0xdc04381070405 0x192404b8953026e))) (q (q (w 0x18bc0b585ff0bb2 0x8440f85050c66 0xb2c06f80db115e 0x7041fc840d0dd6) (w 0xdb41a987e70f46 0x1e0c36a8153071a 0x109c1d6845f0d7a 0x8624587e1061e)) (q (w 0xd641a980910065 0x17242be84e68067 0x1dac07281090a12 0xcb402381eb05a6) (w 0x17404980f50706 0x2324019869702d6 0x12d43f0830f0042 0x13f427d845f0916))))) (q (q (q (q (w 0x8a426e81531136 0x23dc36a86bd03f6 0xd415c85b3050a 0x1f6c39183c30f6a) (w 0xe3401780310f06 0x1da010c3fb000a 0x22d403982290462 0x205c4b6837f06f2)) (q (w 0x140108833122a 0xfec01780310e46 0x25dc02581fc800b 0xbc00280219212) (w 0x3940ad400589c6 0x1e22017c1a1061e 0x16442c6403183ca 0x35201ac0050067))) (q (q (w 0x13342bd40378152 0x12e1c9841c808f 0x1e0a039c8a50e0d 0xd403bc7ed0b2a) (w 0x27343e44005800a 0xb6c3268062806b 0xa244e6874f0f92 0x21602a8737000a)) (q (w 0x9b403c85171219 0x1fdc315848709b6 0x6640d085c90f92 0x1b340a980b90212) (w 0x12a415c85b311ee 0x1acc1f380e500c2 0x1cdc2e282c7010a 0x1ddc3e3870d000a)))) (q (q (q (w 0xf22042c54900aa 0x192418784ab0afa 0xd430386310c0a 0xf9c002874f0e0e) (w 0xb1c02a86b301ca 0x1ddc3e38287006b 0x1eb400280850516 0x145c028408580aa)) (q (w 0x1704315884d0fae 0x10c415186410c72 0x150402a85730aee 0x2612043c4270a6a) (w 0x72c47184ab042e 0x20b42f0861d0c8a 0x1841f382a30ae2 0x246291830f030a))) (q (q (w 0x14405a851704a9 0x1704315884d077e 0x1bdc320863905e6 0x2442bd84b50862) (w 0x109c18780870a46 0x150403083e700aa 0xbcc46040878a6a 0x149c200830d105a)) (q (w 0x6e426d892100f2 0x2f415186cd08d6 0x121c15a84f9016a 0x155c3a780870f92) (w 0x1841f3854f0e1a 0x1cdc3d682830d66 0x171404287630502 0x15400287c70eee)))))) (q (q (q (q (q (w 0x1714042876304fa 0x1e602a8777000a 0x54c05e88930209 0x61420c408581ca) (w 0x17143bb408782a6 0x14ec290842a8123 0x124425e89770c9e 0x25e00280790127)) (q (w 0x21604282870e9d 0x45c35986cd07ce 0xa040fe828b0ec6 0x1c340028777012e) (w 0x1e603c80550f5a 0x1e42e280550eed 0x1ddc40d819a80f3 0x65c3e789290a36))) (q (q (w 0x1cdc3b1874f0342 0x25e14582830512 0x1ddc25481310b89 0x20743e48545012e) (w 0x15400280790f8e 0x153c49485c48133 0x1e43bb80990ec6 0x4f204cc055000a)) (q (w 0x2de2bb83bb0546 0x8ec47f8601107e 0x147c05cc0e50a6a 0x15743b1874f0a36) (w 0x2642518281050e 0x1f1c04b86b30eee 0x1e440e87c90a8a 0x24204bc055000a)))) (q (q (q (w 0x147404cc43b097a 0x25c17f84970aba 0x1e6002805500f2 0xa1c3b180350eed) (w 0x1f3c39b82810516 0x1402a846f08ee 0x27343e7403580f2 0x1cdc236847d0f92)) (q (w 0x1714386821a812f 0x21436640bb812e 0x1acc1f387770176 0x25c14087630516) (w 0x1402a80350f8e 0x2e43bb403580f2 0x214414386b30e9e 0x146c2ab84650e6e))) (q (q (w 0x15742a787630a3e 0xbfc04c408588be 0x1f2428e80850f8e 0xd43d689630aba) (w 0x1402a807908be 0x74c3228062806b 0x155c40787450ee6 0x216141875a80f3)) (q (w 0x89c03c40978d52 0x1e604b89cd0ef6 0x1e4252870b0d51 0x1e6338855d0786) (w 0x170a04cc52301e1 0xc3c1af82010002 0x178430e862d0cee 0x27340e985a90ef6))))) (q (q (q (q (w 0x155c02a856f09c6 0xf9c0c2876f000a 0x111405a804e8003 0x99400084a50f1a) (w 0x1cb43a28773051a 0x3fc338855d00aa 0x6002803500f2 0x15ec2bb896b1265)) (q (w 0x15612e80d3009f 0x1400082270f1a 0x252c03786d88003 0x192432340798a92) (w 0x1ca436d81a100c6 0x1d2a031c30f00f2 0x18e03187331086 0x1b4403cc2210869))) (q (q (w 0x1cec3a986e70d22 0x107400b83f900c6 0xe9c1c684b512d6 0xeec04588050782) (w 0x5840b481650226 0x2734132828d0fd2 0x88430682de80c7 0x1b7434181d30596)) (q (w 0x5a40b2872b0d8e 0x1fa4141814302c2 0xe0404f86788173 0x94014857f05be) (w 0x25ac0ec841d0286 0x148c1c682d909e6 0xeec04588050782 0x93a05dc6710aba)))) (q (q (q (w 0x190429185c103b2 0x12d4261884701e2 0x15e206dc1850a6a 0xee42fc82f30c7a) (w 0xa8c291803f01eb 0x2d406d857b0ae6 0x12ac0ce81a30176 0x74c3068645095e)) (q (w 0x2e435186b90d5e 0x273403186a50a52 0x5b40008005006a 0x18e2ca86ba807f) (w 0xf0c01f84a50e16 0x1401a86710aba 0x27c33f403f8002 0x94014838100ba))) (q (q (w 0xbcc4b5841d0dee 0xf041c684b509e6 0x2e6399808b100a 0xfe420689c90db1) (w 0x3c443a841d074e 0xf9c1ad84c309e2 0x138427d40bb8e66 0xaf41a989dd03da)) (q (w 0x148c2b486f901e2 0x2ec2bd85730266 0xf9c18780b9016a 0x109c2a281ff0e66) (w 0x1a1c34986248173 0x8f411f82210177 0x9443f581cb038e 0x190404f85c10cde))))))) (q (q (q (q (q (q (w 0x9401482a30702 0x15dc20e8847002e 0xe3425a84f312d6 0x22c40283c10a46) (w 0x14d4338855d0776 0x5e0e985e1030a 0xa8c29180f5049d 0x2d406d857b0ae6)) (q (w 0x157405c8185002e 0x14d44e680ff0ce2 0x57c4ed8690802f 0x184c0e586e70442) (w 0x21c2e585e10da2 0xf9c030818503a6 0x273400b87b10e76 0xbcc1e3841c802f))) (q (q (w 0x22c1e083a7071a 0x263a014c5450776 0x187c02885c3074e 0x17242e6862b109a) (w 0x151401480b50216 0x1d4c3cc83e700c2 0x5c394874b0be2 0xd4000803f139a)) (q (w 0x19bc0e54017800a 0x58c20a40518d2a 0xd4c4ee841d084a 0x2e628580f10ace) (w 0x8d400180231245 0x58c0b386f901aa 0x7dc1b48353084a 0x15dc2b98789131a)))) (q (q (q (w 0x1e3405c85230766 0x60c2f080508047 0x14607f8973030a 0x14405cc5950ea9) (w 0x5c3c680b50046 0xd41e1803f01fe 0xe344a140018002 0x8e1c0809e802f)) (q (w 0x23e420e816b004a 0xb6400b84f312d6 0x22c40283c1071a 0x1543c6803f8b66) (w 0x157400082b90512 0x600280350ce2 0x1b9434780790d9d 0x5840b481650eca))) (q (q (w 0x23b2028c7e90506 0x10741dc83f9074e 0x238c19c838505e6 0x17242e6862b0c3e) (w 0x18401480b50216 0x14435a856507ce 0x256c18787510ef2 0xa63d786710aba)) (q (w 0xae41448055007d 0x1ce4338855d0052 0x1f642ca87788053 0x1401a80010052) (w 0x26344ee80988003 0xf9c18783ce8053 0x1aa437087730ef6 0x1462ca8768807f))))) (q (q (q (q (w 0x1ab2045c5950f65 0x22c1f383cf0b2a 0xfc031805101ca 0x107421283f90286) (w 0x123c3c680b50052 0x704140828b093e 0xf0c338855d0002 0x600280350aae)) (q (w 0xfe248899912ed 0x71206dc3870775 0x135407482d104e6 0x68418784070dbe) (w 0x1d6c3b9877b120e 0x3d61fc87810e5a 0x1ba4187827100dd 0x1be2ca82c70fbe))) (q (q (w 0x101c03785950ba9 0x15dc41782a3121e 0x146c28e80510116 0x32c05a803f0aba) (w 0xb644e78283129e 0x36c089841f07f2 0x15ca037c035000a 0x1e9a081c5671216)) (q (w 0x1bc2ad81030b2a 0x109416c89dd01ea 0x273c1418113083e 0xd400080db007e) (w 0x23c4272406f800a 0x10dc49940f58ace 0x2752081c57b0aee 0x1b7a083c90f0992)))) (q (q (q (w 0xb64206814301c6 0x148c4c140e387f2 0x42648789070772 0x107408583850315) (w 0x42416c80e30286 0x157407a81030546 0x153c1f38061061e 0x1cb43b987450ef6)) (q (w 0x2d44e7828d0d52 0xd7417740e381b6 0x148c4c1800f0213 0x41c1dc86c30592) (w 0x16543744107921e 0xf241298798821b 0x1724315810d01be 0x25cc1f380610216))) (q (q (w 0xfe420680630116 0x45e2ca87de8223 0x173430f88e3061e 0x25cc1f380610216) (w 0x10741c280630116 0x41c16c81430222 0x157407a81030546 0x1bc071828d0a9e)) (q (w 0x36c05a803f139e 0x1be00280350002 0x38e2bb81031331 0x41419a81431141) (w 0x135427385c90c36 0x1dec37083e7061e 0x3d63c086a90ee6 0x40e16284cb11c1)))))) (q (q (q (q (q (w 0x4342068407121d 0x8da081c3f90206 0x1340df81d10136 0x1be406a88c50016) (w 0x10740a18133070a 0x3941f38103083e 0x3d403180510116 0x92c1dc82f30872)) (q (w 0x147428f85730056 0xa04145855d0a36 0x97403781c10932 0xfc06d80b501c6) (w 0xd42ab8001139e 0x11a43d84001800a 0x1cea037c99d0f66 0x1bc39e873308ce))) (q (q (w 0x1dcc233877a8137 0x5040b540db8f02 0x213c083838f06ee 0x35414c80ab0152) (w 0x40c20f841d0266 0x18c028808b07ce 0x2d404d828b01b6 0x92c1dd88bf0772)) (q (w 0x19c44bb85770056 0x146c28e851f0a9e 0x422f88590aba 0xa32000c005006a) (w 0x22fc3c488330226 0x147c2a783bb1056 0xd0c49940518a36 0x26e33084250f12)))) (q (q (q (w 0x614112805b1389 0x25cc39640ab8306 0xc197834881b7 0x227c099835301aa) (w 0x38e25885770f12 0x91a031c0630d51 0x11a07ac1bd05ae 0x25b407a81d50df2)) (q (w 0x35400580a90026 0x2ac34240478f1a 0x2ae3bc87450f02 0x8f411f805b0175) (w 0xdbc259810100ae 0x14d40c285cb0bc2 0x1f6202bc183084e 0x15c08b405b8b2a))) (q (q (w 0x1a5406f805b0172 0x13340f080ab021a 0x59c0af857b096a 0x267c17980470266) (w 0x15a42b3882b0772 0xf0c20d80e30a46 0x36c1468143016a 0x26c089881d00c6)) (q (w 0x144494878d0aba 0x11e0028001006a 0xc41cf85950155 0x11c4cb804b083a) (w 0x44c05a80db00c6 0x24a43c6855d0136 0x1401a800100a2 0xe0404f816a8063))))) (q (q (q (q (w 0xbac007896d008f 0x75c0f781f9083a 0xee42668343068a 0x15dc29185671056) (w 0x31c12e80d30af6 0x26c08980310572 0x144494878d0aba 0x117c00280350002)) (q (w 0xd400280510aba 0x1c401140318002 0xe740b5803b0462 0x101c00940238266) (w 0x354041802312da 0x1e2441988170266 0xeec415899f03ee 0x146c28f85770ae6))) (q (q (w 0xa2c25182870aba 0x1401a83c30062 0x147c28040238002 0x600080231326) (w 0x15240174005800a 0x66a011c46d07ce 0x8ac0ef402f9042 0xd649985768063)) (q (w 0xf2201dc49b10c1 0x1463158297088e 0x219202bc00905dd 0x32c19b405b861e) (w 0x20e07288fe80c7 0x26e1a78041068d 0x8202cc0591269 0x99c227402189c6)))) (q (q (q (w 0xee2055c84d09ce 0x1eda031c3c100c6 0x2ee3e987dd0e36 0xf641ed84110655) (w 0x3d62a189d681c7 0xd541ac835b0749 0xe744c9898c8207 0x10741d885670206)) (q (w 0x48a081c41f02c6 0xa6c3fe410583ba 0x159c1d883bb07ee 0x40c20f85670aee) (w 0x5ec0be852a8207 0x5640a5867a821b 0x1b7c0a486848223 0x4408241118222))) (q (q (w 0x45e2028102820b 0x171a08cc31507a9 0x26c208dc3af0f3a 0x41c20489bb076e) (w 0x41e2aa83af0f3a 0x24fa08cc4090231 0x167c3e8411d800a 0xf843ab41218fe2)) (q (w 0x4be48783b88247 0x4c617682ef07a9 0x1ca09ac483087d 0x20342de40738476) (w 0x172c2e4883f0c56 0x4de1f380bd135a 0x1c7a09cc0050e99 0x162c31b413b8b42)))))))) (q (q (q (q (q (q (q (w 0x4f600680070022 0x23ca0a0c5950e3d 0xa0c32d4159892e 0x34003801102b7) (w 0xb1c410886682bf 0x148c15086c482db 0x18a438c802f0aea 0x23cc4e684910cd2)) (q (w 0x5414586170282 0xb1c09e87270512 0x1c008863702be 0x192401c402f801a) (w 0x5b4302821d054a 0x185c0c287190e42 0x1c00885350516 0x18dc0af82c7001a))) (q (q (w 0x1c0068289002a 0x152c4e341418022 0x136419487150e46 0x152c243845908aa) (w 0x5f40bc81410e2a 0x5060068723005e 0x10f425e858b0e4d 0x5dc0a087110922)) (q (w 0x34391863702fa 0x1c9a0a0c011000e 0x50409d815f800a 0x1a84391802f0e12) (w 0x3400380110c6e 0x4ee2c88636805f 0x5b6008800d000e 0x124c430402f805e)))) (q (q (q (w 0xcaa0b8c17d02ee 0xd642b6417786e2 0x7742a682e9021a 0x26942fc4179875e) (w 0x15b20bdc23b0bea 0x4340ee8179080a 0x1092086c54d075e 0x18da0bcc2050266)) (q (w 0x1c008817d8b2a 0x4cc027417f801a 0x1e3401480d5084a 0x3e620580f8809f) (w 0x27620c5c40913b1 0x143f84191880a 0x19ca0cdc58b032f 0x240be419d800a))) (q (q (w 0x1e4c00981a38f4e 0x101409741a78726 0x24da097c3af0812 0xc8445b41a980c2) (w 0x109c1b741ab8aa2 0x6be1d98968835b 0x13a0d6c1850359 0x23cc24f848f08a2)) (q (w 0x6c63ce828f051a 0x27c13b81cd00e9 0x7b4459800b012a 0xaf408d86f902d6) (w 0x262c21285690266 0x25ac1dd85730af6 0xd9c1b083530f3a 0xf64205895701e2))))) (q (q (q (q (w 0x1d61d781b10aaa 0x4d20d8c40505f5 0x124447941358852 0x6ee06483c08373) (w 0x9ac32488c307a1 0x1d040d0846d0c8e 0xc3c07484030a82 0x6fe2ca87ee837b)) (q (w 0xb8a02dc3e700b5 0xc5400441c3892e 0xc141e041c590ba 0x48e2ab81228397) (w 0x73624887550b2a 0x1074087837107ad 0x1d120e8c40905b2 0x143ac41d38b16))) (q (q (w 0x15343a681d303af 0x1a920e6c1cd0aba 0x1e643a5805f125e 0x3fc243849d0ea6) (w 0xa2c39481cd0ea2 0xeec3a6851f0aba 0x8843f48113106e 0x206409189df0d02)) (q (w 0x48e2ab81d30eb2 0x26344ee85670c11 0x157c089842505b2 0x48c0e98759039a) (w 0x39c1d585ae8247 0x24a405c40e78486 0x1d143a5828d0a9e 0x48c2cb874e8173)))) (q (q (q (w 0x75e0eb874c839b 0x2e605c81cd0e89 0x1d2c05c84a311e5 0x1d7205cc7590272) (w 0xc06a41cd8736 0x114419583bb03b3 0xebc2a683db137a 0x78601b83ba83bb)) (q (w 0xa3407d80f30029 0x143a680750f3a 0x48c05c83310382 0x10b43ac85f70e9e) (w 0x13c0628036802b 0x13e3ce80750abe 0x13a03ac1631195 0x48c3ac8331077a))) (q (q (w 0x2e421685f70e9e 0x1d6409c80150e52 0x45c083828c802b 0x75c2a6855d0932) (w 0x1d6437a80150ea2 0x562fb874f0246 0x1cba05cc1670849 0xfc42954107844a)) (q (w 0x2b605480ad07b2 0x48e48784bf1051 0xba209cc54d1375 0x1a20ebc359080a) (w 0x12140da406980da 0xc9c4d9406d8852 0x560e98014836b 0x4a40b780a905d9)))))) (q (q (q (q (q (w 0x3043ab41398272 0x2c0ec4015802a 0xee401683f68183 0x267c09c8836805b) (w 0xa2c35f41d3875e 0x2f436541d98e82 0x6c17c41e58d62 0x2ee05d87ee83d3)) (q (w 0x1f120f5c40710c5 0x16143d241ed886a 0x5f60be865683df 0x1f0a0bfc17f0e3d) (w 0x1b020cec033033a 0x1a5447741f18296 0x1f3c2cc87d283ef 0x4843f641f98b36))) (q (q (w 0x5b40a0817e8243 0x5c60b8817e8283 0x6420bfc485031d 0x11b402d418f876a) (w 0x29e11d80a680b7 0x6a20c8c54704d5 0x152407341a988da 0x6b623281ac81cf)) (q (w 0x2aa0fdc2211301 0xf9c23040ab8a8e 0x274105809483fb 0x214c4224095814a) (w 0x1cb423f8772814b 0x14cc158880a83ff 0x6c00c836e8403 0x79c43381c702f6)))) (q (q (q (w 0x614213823b0342 0x80e205841e8033 0x5e2103c0050f79 0x20dc204886d13ba) (w 0x45c38a895703a6 0x16443bd4179840e 0x13b20bcc1790fc2 0xe5c0df420781f6)) (q (w 0x5844e082d910c6 0xebc0f642098f0a 0x239c0dd83b90dae 0x6ee1cb839906c2) (w 0x8843f789db0d31 0x32436b84350b2a 0xec420283bb0f8a 0x76420f82d910c6))) (q (q (w 0xa243ac878501fe 0x7b637682830eda 0x5bc34c80790f89 0x43c0b4841b0dae) (w 0x1bb40dd81ed02ca 0x3fc0ec82830eda 0x1e614487590f0a 0x3d43e2840b0dd9)) (q (w 0x754270410f8106 0x2114443837f09a2 0x27343ca81c3039e 0x157428f882b073a) (w 0x24ec05241bb893e 0xf441ba871b0a1e 0x6ec18680a10082 0x181c31883f9073a))))) (q (q (q (q (w 0x27341e185ff0cea 0xf9c4c341c3893e 0x27343f181c30f6e 0x39416385950fde) (w 0x181c31883f90a86 0x99415487f1051a 0x43e35f8759021e 0x1bb20e1c94d0bf5)) (q (w 0xef40df417582ea 0x1e120f6c7410f0a 0xc8c376420b8b2a 0x83e09b88af0dae) (w 0x18c410788170f6d 0x1f8c08780830c0e 0x1d643c2828b10b2 0x7b43e280e5050e))) (q (q (w 0x127c140876d03b2 0x43e3a0820b0fde 0x7663f189cd037d 0x43c0e086ed037a) (w 0x11dc38b41bd858e 0x584104842483db 0x7620dec1bd0413 0x43c0de86bf0046)) (q (w 0x7660b08202837b 0xa0c3b681bd0f09 0x2ec08a89b6841f 0x7205dc7b70fba) (w 0x2ec12a80a708ca 0x16543f789290a3e 0x192440e87e30342 0x1804302883f0bc6)))) (q (q (q (w 0x1f1410788070f6e 0xb443c2810f082e 0x1db411d82090dda 0x7614487590506) (w 0x1e441b81130849 0x5d200ec01d0412 0x7435f80d701ba 0x95c0eb886280f3)) (q (w 0x1fbc4e68949119a 0x6f441987b68177 0x16543f780bb0f8a 0x173c4488100822b) (w 0x1f8c0d082690c0e 0x1e42ca87ef139a 0xb1c0de87c5075e 0x43c03081150286))) (q (q (w 0x211203cc01d0d7e 0x456216845709a6 0x192408a89930fb9 0x68441582690c0a) (w 0xe743f1851f058e 0x1fbc4e68929093a 0x1edc35f80e50b2a 0x456087801d00f2)) (q (w 0x4543e28257037d 0x29a03cc0790f6e 0x180441f8255017e 0x2fe30286490bc6) (w 0x1db203cc0790f09 0xcf208ac07904fa 0xf04179837309d2 0x17842f2863b0c42))))))) (q (q (q (q (q (q (w 0x88c08a875903da 0x11dc00e86bf00c2 0x2d43db810f0fba 0x21e4442805a822b) (w 0x20dc1e087c505e6 0x9f43f18759084e 0x1afc08787ef139a 0x1edc03c876d003a)) (q (w 0x45402dc0b50fba 0xe640f541158f0a 0x109420f82d90dda 0x7ec0a1814b0d32) (w 0x9f43ac8185111e 0x11dc00e86bf00c2 0x1e143db810f0fba 0x45608a80790eda))) (q (q (w 0x5d63c2810f0446 0x1a6436b816713b5 0x4543ac8221010e 0x1840ba87ef04fa) (w 0x7435f810f0f6e 0x1e43b687850fba 0x143406b81c2822b 0x1edc03086d703ba)) (q (w 0x5d63ac87dd0d7e 0x88432085e703d9 0x59c179869910f2 0x1d6421381750772) (w 0x2ec4e6827d0fc6 0x43c03087ef00b6 0x1bb40a583af0fba 0x4541f387c501f2)))) (q (q (q (w 0x1e43b687850f6e 0x1e142ca801d0d7e 0x82c0aa87ee803b 0x1e43b6854f003a) (w 0x153c49487ee803b 0x82c00e80790eda 0x16e1d88992803b 0x1260d085470091)) (q (w 0x1fc203cc5970f09 0x1e43e9801d0552 0x43e18383c08177 0xc208ac3990849) (w 0x5244884031845e 0xdf4021414980ba 0x5d61ae81c48087 0x1dd20dec5890f71))) (q (q (w 0x62c00741bf8b22 0xebc078418b831e 0x9240798276831f 0x12142a9806d0602) (w 0x754437829e80db 0x48c48341dd8852 0xec42b585b88247 0x1bf414f81df0246)) (q (w 0x1e0a0eec1dd0852 0x1dd414080050552 0xdec0ee821100da 0x1b637e817f0e1e) (w 0x5f20bfc1b502f9 0xebc1dd879d0186 0x7ae07781b483bb 0x7ee22d899f0c6d))))) (q (q (q (q (w 0x1db2104c2890029 0x2fc38c420b800a 0xb4403940bf8476 0x84618c8346841f) (w 0x85607d80f302f9 0x3cc45c81b10389 0x101440b40f38aaa 0xebc08c835d038b)) (q (w 0x89600287ba8437 0x1dda113c01d0fa5 0x123c42c422f8b16 0x8de2c38768846b) (w 0x63c4ab825d0409 0x172a0c7c7610abe 0x626085888f0312 0x2074002818f0519))) (q (q (w 0x1db407f89cf046a 0x1684105418f846e 0x772105c7690eb6 0x77211bc3af036a) (w 0x82c3b0823701de 0x13a0c7c18f0d4e 0x77613e881d0506 0x60c11185e10b55)) (q (w 0x1eec35886ef0f56 0x540ee87350eea 0x1413e845f016a 0xa0c40e855d0abe) (w 0x273c2a58587003a 0x1f020c1c235031e 0x1c020eec00503ba 0x1e02105c185107e)))) (q (q (q (w 0x77400e82238b16 0x60e0c789cf0306 0x267c0bfc21502fd 0x21c36941dd8d86) (w 0xeec1f58061018a 0x8540bf88270f66 0x1e043ec83af0f3a 0x856002896482ff)) (q (w 0xa0c35d817f0f82 0x1f3c39e827d002a 0x60c0c78235139e 0x169c10a877482ff) (w 0xa0c29b421582fe 0xebc0ee4237831e 0xfac030818883bb 0x1b243b98185017a))) (q (q (w 0x169c446872d0ef2 0x774479881d08be 0x540bf8235139e 0x8dc10a818f04fa) (w 0x626441825482ff 0x1f4a0c7c3410029 0x5fc04841dd800a 0x520bfc9cd0306)) (q (w 0x3141dd418384fa 0x26aa10ac99f0c6e 0xf9c2884237939a 0x273c02a828c847b) (w 0x5fc132881d0abe 0x168435f4055939a 0x1aa44e686bb00aa 0x161c3c04235846a)))))) (q (q (q (q (q (w 0x89a121c9cd047f 0xfcc36642458b42 0x1ddc4e685c48497 0x946089855e849f) (w 0xa612880290849 0x9464e789cd103a 0x944129c58b044d 0x90c12dc235049e)) (q (w 0x90c12887848487 0x26ac11a824f04b6 0x16243c24235939a 0x33606680148487) (w 0x15a112c2250fb9 0x15e1c983890f26 0x5f2084c0090211 0x11dc0fe424f939a))) (q (q (w 0x1eb43dc87c700c2 0xd0439a41fd8e6e 0x5cc24389aa84a3 0xbcc184837b03fa) (w 0x149c1d783c10652 0x93c48180d3074e 0xa1c11a817f061a 0x9143e7417388b6)) (q (w 0x96e4b2824f8eee 0x149c4b384870abe 0x9942a5890301a6 0x9860b9828702fe) (w 0xbc40be848712cd 0x9942a5817304c2 0x5ce22d828702fe 0x1ddc3dc800504a5)))) (q (q (q (w 0xebc11bc23704c3 0x1174022823684c7 0x8142b681db09be 0xc2c295835306aa) (w 0xeec1dc825904ba 0x121c0b9800304c6 0x9420edc54b0906 0x96a11bc965000a)) (q (w 0xee418583650ae6 0x120c0ed85210a4e 0x76e0b98003090e 0x4d61e0825f0269) (w 0x4d20edc1db10b1 0x121c11b4135921e 0xbcc0fe825190b2 0xc34143823502fe))) (q (q (w 0xec409a83a7064e 0x7f60b981db064a 0x97411b8035049d 0xc9c1438235090e) (w 0x76c19283b1026a 0x21640fe83c102e6 0xf9c44485c2826b 0x1eb43dc87c7047a)) (q (w 0x8d40bf82510e6e 0x76c193830d050e 0x2d41dc82f302e6 0x4d64e781350776) (w 0x27340b9c58b047d 0x8d407f8055044e 0x207409a8417050e 0x105c1224055802a))))) (q (q (q (q (w 0x4c00781a2826b 0x4560b381148347 0x520edc2b90029 0x3c08440d181a2) (w 0x62603081888213 0x99442c848f0519 0x93411a80ff02fe 0x16243bb405580aa)) (q (w 0x1e4113417f8b16 0x8d62c5877283fb 0x7211bc2870029 0x8f600e82230b0e) (w 0x1e2211fc08b0ee5 0x146c28f89931056 0x8f411f84a30aba 0x22d420684e0847b))) (q (q (w 0x1e5403881cf02d6 0x4cc06086f90142 0x147c1dd85771066 0x154479855d0a36) (w 0x1c6143849f0516 0x8340ea84d11329 0x2940e7837483ab 0x1382052c39d09fa)) (q (w 0x1ac38d80a503aa 0x147c05083791056 0x1c42ae88f30376 0x1c611e849f00aa) (w 0x162c11380210ce1 0x1dcc24f84170aba 0x72038c23d00e2 0xe3404540a18b16)))) (q (q (q (w 0x40c20e89dd0606 0x105c3b98235044e 0x205c0b9408b80e2 0x68a052c0710116) (w 0x40c0258997102e 0x1c420b80a5044e 0x252443a404b8116 0xbfc0314071919a)) (q (w 0x22e47e801480c7 0x4cc08d81e108a1 0x2504102894904ba 0x74c204887501b6) (w 0x255c3ce83bb022e 0x1bc41d789750e82 0x10243d040a580aa 0x1cd400289788207))) (q (q (w 0x278c03841a38e5a 0x25d43a0811701b6 0x1cfa038c1a3014a 0x1c639680710b22) (w 0x1c603880eb0e6d 0x352052c0cb021d 0x31c00a40cb849a 0x35612e8014818f)) (q (w 0x52069c0d30029 0x93414940db84be 0x43e126828c81d7 0x520cac24d0329) (w 0x235400a41a3856e 0x73e15980148377 0x520e9c45b0029 0x23ec00a41d59012))))))))) (q (q (q (q (q (q (q (q (w 0x8fe4518014847b 0xcda122c24d0a75 0x16cc00a424f849a 0x96641a801484a3) (w 0x5212dc24d0df1 0x93412341938326 0x9761268298848f 0x46a01bc24d006d)) (q (w 0x6bc00a411b849a 0x78612681e0835f 0x302027c24d009d 0x7ec00a40c1849a) (w 0x18e1268062802b 0x69a0fdc6710ab9 0x141c22541a78712 0x97e3fb871c849b))) (q (q (w 0x3ce008894101e5 0x107a131c58b0fe1 0x99e20e839f02d6 0x269c37d8009080a) (w 0xebc2aa811901f2 0x86c17540099282 0x1554004817d12ae 0x250407983af124a)) (q (w 0x4401680128013 0xdc06583dd07ae 0x25041d7851b133e 0x3ce40b817c805b) (w 0x3f40d8817507b5 0xfda07cc1190316 0xf74082835d080a 0x3e428d80fd05d6)))) (q (q (q (w 0xf7446c800e81fb 0xf4c1334105863a 0x267c1dc80fd020a 0x250400483af01f2) (w 0x101401682fa81fb 0x74c05483dd0026 0x3ca005c9410016 0x102c07083af133e)) (q (w 0x412005c00b01fa 0xbc1dc82eb01de 0xebc07f86fb0186 0xcc03b40139282) (w 0x4141e988170a9a 0x4ec3d2402d9282 0x3144d3854d005a 0x24e2016c0130016))) (q (q (w 0x62c07c817d073a 0x2c4d380c5005a 0x250400483af0026 0x1f8a004c3af0776) (w 0x1fd44ab400b8b16 0x4e004857b0f3a 0x4c2016c0090eed 0x276442b86fd1322)) (q (w 0x2a63ce8551075e 0x199431089590671 0x1cb40ff8061107a 0x14e4004877307da) (w 0xf6c18680550f06 0x3162a883af01ae 0x161412e857b0f09 0x9dc04a88b302ce))))) (q (q (q (q (w 0x13402e82490d0a 0x200c1b3833905da 0x255c179830712d6 0x11cc3cb86650c42) (w 0x3140d9806d0ef2 0xf6c0da875b061a 0x154437e80d701ba 0x1b7c004877307da)) (q (w 0x6ac20289070816 0x1543c18539075e 0x1f9408a86c8809b 0x52433386850ba2) (w 0x243b983ed0f2e 0x241c29c840b0dbe 0x14bc1d781ab080a 0x13602680550f06))) (q (q (w 0x11e43bc81230f01 0x17602a878308e6 0x243b98405009a 0x1fca026c3af0356) (w 0x35c3bc80b5028a 0x6d448783bb0d92 0x13400a83b90116 0x101436f853900ba)) (q (w 0xfb41d781ab0816 0x1543c180090ee6 0x124c21d40158152 0x1f02026c2fd097e) (w 0x15ec3e2405d8b2a 0x15e2036c2a3055a 0x178c31e81c70036 0x1b443485f902f6)))) (q (q (q (w 0x11940d08843096a 0x6c14187608037 0x1543de87350dde 0x8243e1828b0f76) (w 0x17200dc7750f86 0x162c3e2406d848a 0x6c3ba820900da 0x6e3e1828b0f86)) (q (w 0x29a036c5970f71 0x8ec12a8579003e 0x25600281be803f 0xd3c24b84930339) (w 0xebc1f7806905fe 0x124c09040a782e2 0x29c02b8063092e 0x2a60b883ef0762))) (q (q (w 0x63449e8363099d 0xbfc01d828b1046 0x2a405383b10a4e 0x18c24981f88077) (w 0xec40b880a700ae 0x42201dc03b07de 0x208c1a5836306e2 0xec429382ff0936)) (q (w 0x29c1f7817100d2 0x18e002801a80af 0x15c01d83af012a 0x32a01dc993047a) (w 0xf0429383b30056 0x124c01d82ff0772 0x1ac1fa800e8057 0xec412782ef009a)))))) (q (q (q (q (q (w 0xee416486c30a4e 0xac24982ff02e2 0x3c1c582108057 0x5c417783b8801f) (w 0x13617f802b035e 0x3e00783950135 0x15e0c9852703a9 0x15c17f800f0099)) (q (w 0x3e02d84930056 0xae1d983b10211 0x1cc2026c05503ad 0x127c02e4057880a) (w 0x81404c405b83f6 0x1f0a01ac0350aee 0x6fc3ba833100b6 0x5c023405b800a))) (q (q (w 0x1efc0128425083a 0xd944b584f309e2 0xd6c1e0880511f2 0x12940ed81a301aa) (w 0x1540fd8035021e 0xcc413280050f86 0x25400bc06300b6 0x1762c586be808f)) (q (w 0x3ec0db82d509d9 0x127400b87aa80c7 0x15da00bc5570922 0x146c28f83bb01aa) (w 0x1ef43dd80bf0aba 0x6c358801700aa 0x1dd416380930aae 0x8402d40178382)))) (q (q (q (w 0x5e00b80710096 0x8600b87cd0ec1 0x40406b88db048d 0x96c0f2814302c6) (w 0x1a2c1d180b913b6 0x22540f681990442 0xa8c10585cb0bc2 0x1eac0308183006a)) (q (w 0x117c248849d0f76 0x153c03887750042 0x1ac400b87610502 0x1dd403685570036) (w 0x1f042ca8774802f 0x255448f4017802e 0x61442d81ec8043 0x104420786f28097))) (q (q (w 0x54c0a3869c80b7 0x1a40f8869a80d3 0x1b8c0a586b280d3 0x21dc359406b829e) (w 0x154086406d82ae 0x1e940b682ea8127 0x7ba04ac17d0372 0x24175856f0126)) (q (w 0x50408d80d48127 0xd441b89490266 0x25418580930e4e 0x24e175817d0012) (w 0x19640af813d05d5 0x1bf2049c2eb0126 0x24c33682eb0b2e 0x196204ac9570127))))) (q (q (q (q (w 0x26632a8095000a 0x5a04dc39d034d 0x4404c40a7800a 0x2e62c7811c8153) (w 0xba202dc40b00b5 0x2bc05640bf80aa 0x662328018815b 0x1c2027c009009d)) (q (w 0x127c03840af8516 0x3861168070818b 0x1c2077c49900e1 0x122c03840f3892a) (w 0x3f6140807081f3 0x1c2082c23100e1 0x19403841098452 0x1c611b807080cb))) (q (q (w 0x8ca086c1c10329 0x70425241158382 0x3ae0e080ea8233 0x432087c1c1021d) (w 0x46e21d843f03ea 0xee3bc803b0ee5 0x1e9208ec59d0f49 0x1c62090c13b015e)) (q (w 0x1fdc42680390582 0x21a442185f50976 0x196c08d82ad0c52 0x24c04c82830412) (w 0x18dc02a866905e2 0xe6090813b0f4a 0xbc17780930375 0x640ad402f81fe)))) (q (q (q (w 0x18a429880550cd2 0xab40be80390922 0x18dc090802f0132 0x23ca017c13b0f4a) (w 0x158c3294039818a 0xccc02c877f0c4a 0x190c213861d0c5a 0x12c10e83e7061e)) (q (w 0x18d431480610416 0x24a422f8491018a 0x147c1d385450aba 0xb8402a83b90cd2) (w 0x1964299817d0c2a 0x18dc04c82ad012a 0xf0405a802f0cd6 0x26431b811d0126))) (q (q (w 0x18dc2c58098805f 0x16602a877a8097 0x24e070810903bd 0x110a02bc40900ad) (w 0x43204ac4bf060a 0x11041b581f3004e 0x1dea013c397097e 0x192400f4015802a)) (q (w 0x42605382268133 0x68406e895d12e1 0x46e26384fa821b 0x262010c0210e31) (w 0x18140f3883f0c76 0x124438c87c70c02 0xb1c05388f30412 0x1f243bb82830ec6))))))) (q (q (q (q (q (q (w 0x1f4c3bb85c500aa 0x1f4405783df0fa2 0x36204cc17f07be 0x9a40d48241030e) (w 0x19342ff85e70e86 0x24bc48f8219043a 0x11b403082c7084e 0x124404a40d98342)) (q (w 0x22ec18680d90f8e 0x434371805b01ee 0x4e4068804b00da 0x2d406d80d3018e) (w 0x1ddc3e5870d0f1e 0x1f241f387b90a9a 0x1f44038806100aa 0x1f1a04ac6b307da))) (q (q (w 0xeea068c54d02aa 0xebc0c18763012a 0xfb43e883e70f72 0x25604886b30f5a) (w 0x3663bb82570b89 0x25604c809504c2 0x1ddc04a85910fa1 0x164406c87d0812b)) (q (w 0x9843e840d98eee 0x1acc06c87b907d2 0x43c06240d98132 0x25413280db91e6) (w 0xfb43e883e70f72 0x26435980d90f5a 0x11ac4c5806281ef 0xc2c1b280c10826)))) (q (q (q (w 0x4a41dc83bb137a 0xebc2a6800301f6 0xe1ad88f30922 0x20dc36180cf0095) (w 0x18f44ac887880c7 0x1b3405e850d0bf2 0x1f1c213800300c6 0x1f4c4798491018a)) (q (w 0x1c3407b8763045e 0xf9c3dc8777012a 0xfb43e880550f92 0x26435980d90f5a) (w 0x2661d7897e812b 0x2563bb80950b89 0x38c020c0411175 0x33e2a68055075e))) (q (q (w 0x77201ec03d0081 0x340544041845e 0x3e427040a9800e 0x163c1ef40d989f6) (w 0x234408a84fa81c7 0xb9c04940f789c2 0x27a049c4f709f6 0x74c0b5804b007a)) (q (w 0x84c12d820d047e 0x4cc2b4809309c2 0xd9c40885730816 0x25ac40180b31292) (w 0x4c081890f01e2 0x15bc05485570066 0x1e740048837075e 0x140df811712ae))))) (q (q (q (q (w 0x30c017403381c6 0x1aa4017c23f03d6 0xcc2228591002a 0x6fc3ce8837075e) (w 0x13fa00ac0e3000a 0x9c07984c101c2 0xdac066852700fe 0x243c0e584bf0772)) (q (w 0x5941cb80a513be 0x5415440279292 0xce1c6819e802b 0x67a03fc3970235) (w 0x29646688cf1292 0x2a64e0840d033d 0x67a020c0410f71 0x34025408f811e))) (q (q (w 0x92a003c011000e 0x23c051400d8556 0x67a008c15d00fa 0x41403e80110722) (w 0xebc017401182ba 0x67c25880ac805f 0x2644de89411102 0xebc01b80c10196)) (q (w 0x95c0018062806f 0x267c01b4003800e 0x153402a83af106e 0x2940998012806f) (w 0x1f63e38063906e 0x1572047c1790f91 0x13204cc54d01de 0xe640cf40a3838a)))) (q (q (q (w 0x47c09540ad871e 0x1384018807e8183 0x96c07b856903be 0x130c1cb88410ae6) (w 0x45c02a8103033e 0x243c0144031800e 0x74408b89570012 0x107c1cb80568053)) (q (w 0x36409f407f884a 0x3ac052816b020a 0xe5c261884104b6 0x15c13185950fda) (w 0x67a061c4090816 0x2ce05981170206 0xbc2b484e10125 0x20dc3ce80270ae6))) (q (q (w 0x106c20284090012 0x2cc02b84c300fe 0x15c420825b000e 0x36a013c8df0166) (w 0x12dc00c402f8006 0x18fa00cc5351086 0xc202bc57900c2 0xe442084c3043e)) (q (w 0x28c0cf8397084a 0x643bc407f8206 0x72402f87728033 0x1de430285e302b2) (w 0x68402482d110d6 0x12626a84690a7e 0x17e34281f70dbe 0x492049c92b0fa1)))))) (q (q (q (q (q (w 0x28e15880bd0386 0x962065c007039d 0x1c23540d9800e 0x1e003813881c3) (w 0x1e740f080c307b1 0x30e3c18093075e 0x1dc049812f0165 0x3ae46e87f081c7)) (q (w 0x4b44ab40ef81c6 0x3bc07580c30f3a 0x24c03180ea8187 0x24c00480c300ee) (w 0x1e0c131802700ef 0x1da013c92b0fa2 0x1572013c02707e6 0x13c04840778232))) (q (q (w 0x13e4d580270132 0x26ac0138173044d 0x4bc003404f809e 0xebc04883bb0f3a) (w 0x1dc01380079356 0x9c02a804f0a9a 0x1de01380af009f 0x122048c9ab0121)) (q (w 0x17a024c68503ee 0x1543bd816102d2 0x108c056804880bf 0x19d4126858307f2) (w 0x1c6430285ff0c92 0x17c10186df05a2 0x1354141875b0342 0x154037877b0a7e)))) (q (q (q (w 0xa409a4049809a 0x9c02780770092 0x257c3e740498122 0x162c01487ee80bf) (w 0x17c013804f0f02 0xff401640298092 0x1262cb802d8052 0x1f3a016c5950059)) (q (w 0x124014802d0012 0xb601380390053 0x17343bf85e31139 0x42c0c482f703c6) (w 0x61402b814d111e 0x223405e804980c2 0x11b43be876f0d92 0xbc121404f87d6))) (q (q (w 0x1dec0148779009e 0x1aa420b802d00aa 0x9c0dc80270ee6 0xa74103402f8052) (w 0x6b402282390a56 0xdc1dc82f3042a 0xebc087807f122e 0x1340dc84b10ef2)) (q (w 0x1543bd802f0eee 0xb401480270a9a 0x1b42017c597005b 0x1163ea808f010e) (w 0x1b32026c07d006d 0xe01480270006 0xc01bc063006d 0xa406d804d010e))))) (q (q (q (q (w 0x18c0184003804e 0xa40138003012a 0xe013806104a6 0xc3d6803704a5) (w 0x9c01480390372 0x172001c02f005a 0xc01786b3006e 0x95c0138029005a)) (q (w 0x62001c0270052 0x1543bd88f30922 0x6605780850486 0xd9c12d809d01ed) (w 0x277408983b90af6 0xeec06480550986 0x662cb8018805b 0x16c021802d04a5))) (q (q (w 0x5bc45d80cf137a 0x3b42a68055075e 0x640ec8777015e 0xebc22680a4805b) (w 0x20fc43480d0805f 0x343b187190c02 0x1b8c3bb82830596 0x2bc02a802f0f92)) (q (w 0xc12b8019005a 0x1f0a001c0270052 0x66001800d832e 0x15fc2c080510155) (w 0xac410080730bea 0x9e11d8533017a 0x663c1858b0031 0x29a014c19b0f05)))) (q (q (q (w 0x246a016c0190006 0x422017c02d12ca 0xc3ba40318006 0xc620b8030806f) (w 0x6201cc019005e 0x6c35840318062 0xbc2c380308037 0x10e00b87c4805f)) (q (w 0x88a026c02d0f09 0x10a017c039005e 0x252405440398b16 0x6401c8036809f) (w 0x29c3b640378006 0x13201cc0190006 0x13c20f405182fe 0x15e36f8713009f))) (q (q (w 0xf9c1878081004e 0x174c03d80c0804f 0x28c02985b10cfa 0x1fdc15880bd02a2) (w 0x8042fd85bf0bea 0x58c41940538476 0x9bc0d280530d0a 0xb3c1d483ab0fee)) (q (w 0x194c2fa86df059a 0xac4100820f00e6 0x1df43b78533017a 0x14e11d85610a8a) (w 0xb4407a86030b05 0x134c02980570806 0x20ac3bc8845084e 0x9c3b9839d001e)))))))) (q (q (q (q (q (q (w 0x153c370875b0ac2 0x1dec2ae85450a3e 0x154026856f00a2 0x6401780c5006e) (w 0x13741c88066804f 0x440cf808d00ca 0x4140e6831101c2 0x1b8c34683f9044e)) (q (w 0x49c1e4858b0d9a 0xcc41878137115e 0x39401780c50006 0x25402a87c90b9e) (w 0x20c30386310b2e 0x4600c8027006e 0x147c29a80b704a5 0x3c49487c70a36))) (q (q (w 0x20fc2cb80110f5a 0xbc00c80830c02 0x4601b823b004e 0x443b185a30072) (w 0x162c0134011804e 0x9c0188010804f 0x9e01682528023 0x4600c80fd0021)) (q (w 0x43a018c0590031 0xc201cc01101fe 0x114005404d8b2e 0xc4026855d0922) (w 0xbc02a83e700c2 0xe42a78011006e 0x24a43d8400b8032 0x153c01780550016)))) (q (q (q (w 0x90a005c0190072 0x100c284402d805a 0x12405e805701be 0xc3c236806107ce) (w 0x442018c77d0ede 0xc40a1804f13b6 0x1ddc2ae84910ef2 0x4401b802f005a)) (q (w 0x2c00c80390a9e 0x461cd819e8017 0x165c018c0270031 0x24a43b9400b8016) (w 0xbc00580390a9e 0x9c2cb800b8032 0x1b22005c0190016 0x165c0164027828a))) (q (q (w 0xe60b0804e806f 0xb440108191118d 0x3a40d085450806 0x11600586a88043) (w 0x82024c019015e 0x7c01d830f08da 0x20fc31d85e30c92 0x1b7c2fe86010c0a)) (q (w 0x6c04b80390342 0xbc00c804500b2 0xc005802d0082 0xfc02340038092) (w 0xdc01880028017 0x6620580b28007 0x1eca00fc3970065 0x5400140218012))))) (q (q (q (q (w 0x8fa016c2090007 0x54071402f8006 0x6e400340318176 0x5400640078062) (w 0x29c0fe800d800e 0x162c003c007001a 0xc600a8782801b 0x843e04033801a)) (q (w 0xde0dc80328043 0xe600180710065 0xde00680370ee9 0xde01b8173000d) (w 0x1dea01dc7f70b6d 0x82435440238046 0xe401180030066 0xcc02a800f0ee6))) (q (q (w 0x1e042c38006801f 0x1d6c0068037001e 0x60c0194007801a 0x31a003c003000e) (w 0xc06a400d8006 0xce00180d2801f 0x32a01bc0030305 0xc0c740398006)) (q (w 0x1060018250807f 0x25ba022c00303b5 0xc06c40478006 0x136001808a8093) (w 0x332027c0030ee1 0xc03840518006 0x1b8c03589468007 0x1ed2029c09501fe)))) (q (q (q (w 0x1fc2027c6af009e 0xe440084057844e 0x24ac1f14011813e 0x34019804a80b3) (w 0xce0018058801b 0x2122021c1bd0085 0xcc02c802d007e 0xb402c403f800e)) (q (w 0x130c007857a8097 0xebc0b7805b0776 0x18402987f901ae 0x162c3e982570f5a) (w 0x1f3c04a82c70342 0x1b402c80550f92 0x1ddc02586b3009a 0x1d8a019c033007e))) (q (q (w 0x16401f8033006e 0xcc27185c48067 0x164021803f0eee 0xca01fc0b90067) (w 0x162401f80790002 0xfe00785768003 0x14435d89290a36 0x12e00382248087)) (q (w 0xca028c58b0eb5 0x60bf800103ba 0xce41b800f0025 0x1c00087bb0fb2) (w 0x12a029c0070fba 0x1de2025c0530786 0x12e003804b0b16 0x1af405080330001)))))) (q (q (q (q (w 0x5400d802f0d76 0xb43c1401b8002 0x6e00d80150d52 0x42010c3310041) (w 0x204401e80890456 0x25ac1b3800d02d6 0x20dc05280f10072 0xebc009879d12ae)) (q (w 0x1e0a006c007022e 0x18c0064013808e 0x3fc004841700ae 0x105c02b80190002) (w 0x2600a801b0002 0x15c00480170f85 0x2600a8001082e 0x543c1800d8b16))) (q (q (w 0x172412f877a802f 0x37416881010b16 0x642c586de8033 0xeec05a823500c2) (w 0xc004801b075e 0x6600b805504ae 0x6403480270dbd 0x6600d80ff009a)) (q (w 0x85c31d897d09f5 0x1dec480892f0c8a 0x5dc45582f30b16 0x2fc186837b0092) (w 0x150c29889bb0252 0xc12b854d00aa 0x102c20f81630d12 0x5c12b80030032)))) (q (q (q (w 0x2400d804b0002 0x5c01b80508033 0x5a004c0190012 0x26004845f11e6) (w 0x26004800d0ee9 0x2400a80030fd9 0x15740108118801b 0x1c02a87c10a9a)) (q (w 0x543f68001001a 0x1402b40098012 0x162c002c001082e 0x21ea006c009002a) (w 0x16d40c381c703d2 0x5e2f785ed0c32 0x6600a80290011 0x10c1dd401b8006))) (q (w 0x64494851f0142 0x2c05040218002 0x84027802d0d4e 0x642ab80090786) (w 0xb4354400b8002 0x5c00b0032 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,224),(1,2039848),(2,8322482263),(3,229),(4,917590),(5,132503365877784),(6,917569),(7,1548437),(8,72845824204910803681378440),(9,139104395132992),(10,121),(11,146464770489653992491383941953706779610274983100651174343288700934),(12,2031728),(13,917544),(14,138555177050236),(15,132506252427473),(17,69516444690107963869044761),(21,14161658060),(22,2039961),(24,2031680),(26,139103523373244),(27,2039991),(29,1022574139820154865833218457622),(31,16980590741),(32,16980517037),(34,2072733),(37,917604),(42,2040039),(43,138546787582048),(58,1013428127618293905),(77,123709689569481),(80,138555177050177),(88,1491011),(115,36876517584271886373928979),(131,89464680084040121072164881),(139,139103322202327),(140,8855486620552901754921),(253,1139547610493518024),(308,1396149973036613654),(314,13208377720165559099433),(389,1026932878649892996),(393,846786653983331404975054176263),(429,139104395944136),(511,262472003526792244406432153644),(555,13208364209366676987945),(726,1396146123605008409),(755,3547433),(767,3547447),(792,3514711),(931,72241878047169870420320452),(1026,16980476052),(1045,14094541001),(1058,76171219038349435975893196),(1085,107598678058758090038738980),(1148,108313439338637),(1161,107598678076773038438522948),(1172,136905708413129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695053 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0x147c050803f0775 0x400c89290a36 0x94008816a8043 0xc2c47c840d0702) (w 0xf0426184f30056 0x109420e88050776 0x7ec020801f001e 0x1c022835b006a)) (q (w 0x400c80210142 0x5a007c00b01fe 0xb3428b83ff0626 0x9bc0c084b9059e) (w 0x18c443d891304d2 0x192c2ef86390bfe 0x115c01d82f30c9a 0x14c407384d30e8e))) (q (q (w 0x68407288450ac2 0x20ac00e842708ca 0x147c009877b0eb6 0xe7424e89290efa) (w 0x15041e1804b0662 0x6c2ab80550012 0x64007800b0162 0x8a008c0070002)) (q (w 0x443b9875b00aa 0x2c00d80190012 0x2600c8037001e 0x26004800d0f01) (w 0x1c3bc400b8b2a 0xc0058030801b 0x1b7c03a86848007 0x17fc2f385ad020e)))) (q (q (w 0x9d40d0809b0c9a 0x1d6c3bd86a90232 0x153401681170aba 0x5402b878300aa) (w 0x11c43ba84e3082e 0x2c00680090006 0x1e0a000c0070002 0x2c0008015006e)) (w 0x5400280090b0e 0x90b0e 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h63 h64 h92 h96 h106 h108 h110 h122 h127
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695053 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1133 21),(R u63 Z2399 63),Z3574⟩,⟨(R Z297 u69 69),(R u92 Z1429 92),Z2674,Z3901⟩,⟨(R Z586 u28 28),(R u106 Z1753 106),(R u57 Z2914 57),Z3992⟩,⟨Z896,(R u101 Z1999 101),(R u64 (R u63 Z3221 63) 64),(R Z4075 u96 96)⟩⟩,⟨⟨(R u65 Z62 65),Z1199,(R (R Z2485 u110 110) u128 128),Z3658⟩,⟨Z403,(R u85 Z1493 85),Z2692,Z3921⟩,⟨Z648,Z1808,(R u121 Z2939 121),Z4011⟩,⟨Z945,Z2056,(R u64 Z3279 64),Z4096⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1248 57),(R Z2592 u122 122),Z3783⟩,⟨Z476,Z1554,Z2792,Z3940⟩,⟨Z776,Z1847,(R u63 (R u57 Z3011 57) 63),Z4032⟩,⟨Z989,(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3339,Z4129⟩⟩,⟨⟨Z161,Z1331,Z2649,Z3861⟩,⟨Z520,Z1659,(R Z2858 u127 127),Z3967⟩,⟨Z810,(R u101 Z1932 101),(R u63 (R u57 Z3106 57) 63),Z4055⟩,⟨Z1076,Z2229,Z3509,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1157 85),Z2413,Z3579⟩,⟨Z332,(R u92 Z1436 92),Z2679,Z3906⟩,⟨(R Z590 u28 28),(R u106 Z1758 106),(R u57 Z2921 57),Z3998⟩,⟨Z901,Z2042,(R u64 (R u63 Z3267 63) 64),Z4080⟩⟩,⟨⟨(R u65 Z68 65),Z1215,(R u121 Z2516 121),Z3670⟩,⟨(R u65 Z434 65),Z1511,(R u37 (R u21 Z2710 21) 37),(R Z3925 u96 96)⟩,⟨(R Z670 u69 69),Z1813,(R u121 Z2943 121),Z4017⟩,⟨Z959,(R u57 Z2076 57),(R u64 Z3290 64),Z4100⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1277 121),Z2615,Z3789⟩,⟨(R u106 Z498 106),(R u63 Z1562 63),Z2796,(R Z3946 u96 96)⟩,⟨Z782,(R Z1866 u108 108),(R u57 Z3015 57),Z4037⟩,⟨(R Z1014 u28 28),Z2192,Z3432,Z4134⟩⟩,⟨⟨Z176,(R Z1362 u28 28),Z2654,Z3866⟩,⟨Z531,(R u37 (R u1 Z1678 1) 37),(R u64 Z2873 64),Z3977⟩,⟨Z821,(R u101 Z1941 101),(R u121 Z3138 121),Z4061⟩,⟨Z1102,Z2233,Z3517,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1170 85),Z2426,Z3619⟩,⟨Z336,(R (R u92 Z1445 92) u96 96),Z2684,Z3911⟩,⟨Z602,Z1774,(R u57 Z2925 57),Z4002⟩,⟨Z927,Z2047,(R u64 (R u63 Z3271 63) 64),Z4086⟩⟩,⟨⟨Z87,Z1227,Z2563,Z3722⟩,⟨(R u65 Z449 65),Z1519,(R u101 (R u85 Z2745 85) 101),Z3930⟩,⟨Z703,Z1818,(R u57 Z2951 57),Z4021⟩,⟨Z969,(R u121 (R u106 Z2096 106) 121),Z3321,Z4107⟩⟩,⟨⟨Z150,(R Z1310 u28 28),Z2630,Z3830⟩,⟨(R u106 Z504 106),(R u63 Z1572 63),Z2804,Z3954⟩,⟨Z788,(R u37 (R Z1888 u5 5) 37),(R u121 Z3039 121),Z4042⟩,⟨Z1038,Z2196,Z3439,Z4138⟩⟩,⟨⟨Z186,(R Z1366 u28 28),Z2660,Z3883⟩,⟨Z550,(R u101 (R u65 Z1704 65) 101),Z2897,Z3982⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1985 101),Z3193,(R Z4066 u96 96)⟩,⟨(R u85 Z1107 85),(R u101 Z2316 101),Z3534,Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1187,(R u64 Z2455 64),Z3641⟩,⟨Z396,(R u85 Z1475 85),Z2688,Z3916⟩,⟨Z619,Z1798,(R u57 Z2929 57),Z4007⟩,⟨Z936,Z2052,(R u64 Z3275 64),Z4090⟩⟩,⟨⟨(R u1 Z102 1),Z1235,Z2586,Z3775⟩,⟨Z462,Z1545,Z2770,Z3934⟩,⟨Z752,Z1842,(R u63 (R u57 Z3000 57) 63),Z4026⟩,⟨Z980,(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3328,Z4124⟩⟩,⟨⟨Z156,(R u92 Z1317 92),Z2644,Z3841⟩,⟨Z515,Z1608,Z2838,Z3963⟩,⟨Z794,(R u101 Z1895 101),(R Z3076 u28 28),Z4048⟩,⟨(R u85 Z1062 85),(R Z2219 u108 108),Z3467,Z4144⟩⟩,⟨⟨Z193,(R u92 Z1422 92),Z2664,Z3895⟩,⟨Z557,(R Z1734 u42 42),(R Z2907 u128 128),Z3986⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1995 101),(R (R Z3209 u110 110) u122 122),(R Z4071 u96 96)⟩,⟨(R u85 Z1112 85),Z2382,Z3568,(R u85 Z1112 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1142 21),(R u63 Z2401 63),Z3575⟩,⟨(R Z298 u69 69),(R u92 Z1430 92),Z2675,Z3902⟩,⟨Z587,Z1754,(R u57 Z2917 57),Z3993⟩,⟨Z897,Z2009,(R u63 Z3237 63),(R Z4076 u96 96)⟩⟩,⟨⟨(R u65 Z63 65),Z1200,(R (R Z2486 u108 108) u128 128),Z3660⟩,⟨Z404,Z1500,Z2693,Z3922⟩,⟨(R Z665 u69 69),Z1809,(R u121 Z2940 121),Z4012⟩,⟨Z946,Z2057,(R u64 Z3280 64),Z4097⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z1251 57),(R Z2593 u122 122),Z3784⟩,⟨(R u106 Z489 106),(R u63 Z1557 63),Z2793,Z3941⟩,⟨Z777,Z1856,(R u63 (R u57 Z3012 57) 63),Z4034⟩,⟨Z990,Z2170,Z3341,Z4130⟩⟩,⟨⟨Z163,(R Z1339 u122 122),Z2650,Z3862⟩,⟨Z521,(R u37 (R u1 Z1666 1) 37),Z2859,Z3972⟩,⟨Z812,(R u101 Z1934 101),(R u57 Z3112 57),Z4056⟩,⟨(R u21 Z1078 21),Z2230,Z3512,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1158 85),Z2415,Z3614⟩,⟨Z333,(R u92 Z1440 92),Z2680,Z3908⟩,⟨(R Z591 u28 28),Z1761,(R u57 Z2922 57),Z3999⟩,⟨Z903,Z2043,(R u64 (R u63 Z3268 63) 64),Z4083⟩⟩,⟨⟨(R u65 Z69 65),Z1218,Z2537,Z3716⟩,⟨(R u65 Z437 65),Z1512,(R u37 (R u21 Z2716 21) 37),Z3926⟩,⟨Z692,Z1814,(R (R u121 Z2945 121) u122 122),Z4018⟩,⟨Z962,(R u57 Z2080 57),Z3317,Z4104⟩⟩,⟨⟨Z139,Z1282,Z2616,Z3791⟩,⟨(R u106 Z500 106),(R u63 Z1563 63),Z2797,Z3951⟩,⟨Z783,(R Z1868 u108 108),(R u121 Z3027 121),Z4038⟩,⟨(R Z1015 u28 28),Z2193,Z3433,Z4135⟩⟩,⟨⟨Z177,(R Z1363 u28 28),Z2656,Z3868⟩,⟨Z532,(R u101 (R u65 Z1692 65) 101),(R u64 Z2874 64),Z3978⟩,⟨(R Z824 u96 96),(R Z1957 u110 110),(R u121 Z3150 121),Z4062⟩,⟨(R u85 Z1103 85),Z2241,Z3521,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1171 85),(R Z2432 u127 127),Z3620⟩,⟨Z346,(R (R u92 Z1446 92) u96 96),Z2685,Z3912⟩,⟨(R u92 Z603 92),Z1785,(R u57 Z2926 57),Z4003⟩,⟨Z929,Z2048,(R u64 (R u63 Z3272 63) 64),Z4087⟩⟩,⟨⟨(R u1 Z91 1),(R Z1229 u96 96),Z2565,Z3724⟩,⟨(R u65 Z450 65),Z1533,(R u101 (R u85 Z2746 85) 101),Z3931⟩,⟨Z709,Z1822,(R u57 Z2953 57),Z4022⟩,⟨Z971,(R u121 (R u106 Z2100 106) 121),Z3322,Z4110⟩⟩,⟨⟨Z152,(R Z1311 u28 28),Z2641,Z3833⟩,⟨(R u106 Z505 106),Z1591,Z2806,Z3957⟩,⟨Z789,(R u101 Z1889 101),(R u121 Z3040 121),Z4043⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2215,Z3445,Z4139⟩⟩,⟨⟨Z187,Z1367,Z2661,Z3885⟩,⟨Z554,Z1712,Z2898,Z3983⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1986 101),(R (R (R Z3205 u110 110) u122 122) u128 128),(R Z4067 u96 96)⟩,⟨(R u85 Z1108 85),(R u101 Z2317 101),Z3545,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1188,Z2470,Z3652⟩,⟨Z399,(R u85 Z1481 85),Z2689,Z3918⟩,⟨Z621,Z1799,(R u121 Z2935 121),Z4008⟩,⟨Z941,Z2053,(R u64 Z3276 64),Z4092⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1239 57),(R Z2588 u122 122),Z3776⟩,⟨Z470,Z1546,Z2771,Z3936⟩,⟨Z753,Z1843,(R u57 Z3001 57),Z4027⟩,⟨Z983,(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3331,Z4125⟩⟩,⟨⟨Z158,(R u92 Z1325 92),Z2645,Z3854⟩,⟨Z516,(R u64 Z1610 64),Z2839,Z3964⟩,⟨Z796,(R u101 Z1898 101),(R u92 Z3087 92),(R Z4050 u96 96)⟩,⟨(R u85 Z1066 85),(R Z2220 u108 108),Z3500,Z4145⟩⟩,⟨⟨Z261,(R u92 Z1423 92),Z2665,Z3897⟩,⟨Z558,(R u106 Z1749 106),(R Z2909 u128 128),(R Z3987 u96 96)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1996 101),(R (R (R Z3210 u110 110) u122 122) u128 128),(R Z4072 u96 96)⟩,⟨Z1129,(R u63 Z2388 63),Z3569,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1144 21),Z2409,Z3577⟩,⟨Z300,(R u92 Z1434 92),Z2677,(R Z3903 u96 96)⟩,⟨(R Z588 u28 28),(R u106 Z1755 106),(R u57 Z2918 57),Z3994⟩,⟨Z898,Z2011,(R u64 (R u63 Z3265 63) 64),(R Z4077 u96 96)⟩⟩,⟨⟨(R u65 Z65 65),Z1201,(R (R (R Z2487 u108 108) u110 110) u128 128),Z3665⟩,⟨Z405,Z1501,Z2696,Z3923⟩,⟨(R Z666 u69 69),Z1810,(R u121 Z2941 121),Z4013⟩,⟨Z956,Z2060,(R u64 Z3281 64),Z4098⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1265 121),Z2594,Z3786⟩,⟨(R u106 Z492 106),Z1559,Z2794,Z3942⟩,⟨Z778,Z1860,(R u57 Z3013 57),(R Z4035 u96 96)⟩,⟨(R Z1011 u28 28),Z2179,Z3351,Z4131⟩⟩,⟨⟨Z173,Z1341,Z2651,Z3863⟩,⟨Z522,(R u37 (R u1 Z1672 1) 37),(R u64 Z2861 64),Z3973⟩,⟨Z816,(R u101 Z1937 101),(R u57 Z3124 57),Z4057⟩,⟨(R u21 Z1080 21),Z2231,Z3514,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1159 85),Z2417,Z3615⟩,⟨Z334,(R (R u92 Z1441 92) u96 96),Z2681,Z3909⟩,⟨Z592,Z1765,(R u57 Z2923 57),Z4000⟩,⟨Z922,Z2045,(R u64 (R u63 Z3269 63) 64),Z4084⟩⟩,⟨⟨(R u65 Z70 65),Z1221,Z2541,Z3718⟩,⟨(R u65 Z440 65),Z1513,(R u101 (R u85 Z2736 85) 101),Z3927⟩,⟨Z698,Z1815,(R u57 Z2948 57),(R Z4019 u96 96)⟩,⟨Z967,(R u57 Z2083 57),Z3318,Z4105⟩⟩,⟨⟨Z141,Z1288,Z2618,Z3792⟩,⟨(R u106 Z501 106),(R u63 Z1566 63),Z2802,Z3952⟩,⟨Z784,(R Z1869 u108 108),(R u121 Z3028 121),Z4040⟩,⟨(R u92 Z1023 92),Z2194,Z3436,Z4136⟩⟩,⟨⟨Z182,(R Z1364 u28 28),Z2657,Z3875⟩,⟨Z545,(R u101 (R u65 Z1698 65) 101),Z2882,Z3979⟩,⟨Z830,Z1958,(R Z3155 u127 127),Z4063⟩,⟨(R u85 Z1104 85),Z2243,Z3524,Z4162⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1180,(R Z2434 u127 127),Z3635⟩,⟨(R Z352 u69 69),Z1447,Z2686,Z3914⟩,⟨(R u92 Z605 92),Z1796,(R u57 Z2927 57),Z4004⟩,⟨Z930,Z2049,(R u64 (R u63 Z3273 63) 64),Z4088⟩⟩,⟨⟨(R u1 Z92 1),(R Z1230 u96 96),Z2567,Z3756⟩,⟨Z459,Z1536,Z2753,Z3932⟩,⟨Z747,Z1839,(R u57 Z2955 57),Z4024⟩,⟨Z972,(R u121 Z2102 121),Z3325,Z4111⟩⟩,⟨⟨Z153,(R Z1312 u28 28),Z2642,Z3835⟩,⟨Z506,Z1596,(R u63 Z2811 63),Z3958⟩,⟨Z790,(R u101 Z1891 101),(R u121 Z3041 121),Z4046⟩,⟨(R u85 Z1060 85),(R Z2217 u108 108),Z3456,Z4141⟩⟩,⟨⟨Z191,(R u92 Z1375 92),Z2662,Z3886⟩,⟨Z555,Z1724,Z2901,Z3984⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1987 101),(R (R Z3206 u122 122) u128 128),(R Z4069 u96 96)⟩,⟨(R u85 Z1109 85),(R u101 Z2320 101),Z3563,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1193,(R (R (R Z2482 u108 108) u110 110) u128 128),Z3653⟩,⟨Z401,(R u85 Z1488 85),Z2690,Z3919⟩,⟨Z622,Z1800,(R u121 Z2936 121),Z4009⟩,⟨Z943,Z2054,(R u64 Z3277 64),Z4093⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1242 57),(R Z2589 u122 122),Z3780⟩,⟨Z471,(R Z1547 u96 96),Z2790,Z3937⟩,⟨Z754,Z1844,(R u57 Z3002 57),Z4030⟩,⟨Z985,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3335,Z4126⟩⟩,⟨⟨Z159,(R u92 Z1326 92),Z2646,Z3858⟩,⟨Z518,(R u64 Z1615 64),Z2842,Z3965⟩,⟨Z805,(R u101 (R Z1904 u69 69) 101),(R (R (R Z3099 u108 108) u122 122) u128 128),Z4051⟩,⟨(R u85 Z1069 85),(R Z2221 u108 108),Z3505,Z4146⟩⟩,⟨⟨Z288,(R u92 Z1424 92),Z2666,Z3898⟩,⟨Z559,Z1750,(R Z2910 u128 128),(R Z3988 u96 96)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1997 101),(R u64 (R u63 Z3219 63) 64),(R Z4073 u96 96)⟩,⟨(R u21 Z1130 21),Z2389,Z3570,(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1156 85),Z2412,Z3578⟩,⟨(R Z323 u5 5),(R u92 Z1435 92),Z2678,Z3904⟩,⟨(R Z589 u28 28),(R u106 Z1756 106),(R u57 Z2919 57),Z3997⟩,⟨Z899,Z2028,(R u64 (R u63 Z3266 63) 64),Z4079⟩⟩,⟨⟨(R u65 Z67 65),Z1206,(R u57 Z2490 57),Z3668⟩,⟨(R u1 Z408 1),Z1506,Z2697,Z3924⟩,⟨(R Z669 u69 69),Z1811,(R u121 Z2942 121),Z4014⟩,⟨Z957,Z2064,(R u64 Z3284 64),Z4099⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1274 121),Z2604,Z3787⟩,⟨(R u106 Z495 106),(R u63 Z1560 63),Z2795,Z3945⟩,⟨Z780,(R Z1865 u108 108),(R u57 Z3014 57),Z4036⟩,⟨(R Z1013 u28 28),Z2191,Z3388,Z4133⟩⟩,⟨⟨Z174,Z1358,Z2653,Z3864⟩,⟨Z528,(R u37 (R u1 Z1677 1) 37),(R u64 Z2868 64),Z3974⟩,⟨Z818,(R u101 Z1938 101),(R u121 Z3137 121),Z4058⟩,⟨(R u21 Z1085 21),Z2232,Z3515,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1168 85),Z2421,Z3618⟩,⟨Z335,(R (R u92 Z1443 92) u96 96),Z2682,Z3910⟩,⟨(R u92 Z597 92),Z1773,(R u57 Z2924 57),Z4001⟩,⟨Z925,Z2046,(R u64 (R u63 Z3270 63) 64),Z4085⟩⟩,⟨⟨(R u65 Z71 65),Z1224,Z2562,Z3721⟩,⟨(R u65 Z441 65),Z1517,(R u101 (R u85 Z2742 85) 101),Z3928⟩,⟨Z700,Z1817,(R u57 Z2950 57),Z4020⟩,⟨Z968,(R u121 (R u106 Z2093 106) 121),Z3319,Z4106⟩⟩,⟨⟨Z149,(R Z1309 u28 28),Z2619,Z3826⟩,⟨(R u106 Z503 106),(R u63 Z1571 63),Z2803,Z3953⟩,⟨Z787,(R Z1870 u108 108),(R u121 Z3029 121),Z4041⟩,⟨(R u92 Z1032 92),Z2195,Z3437,Z4137⟩⟩,⟨⟨Z183,(R Z1365 u28 28),Z2659,Z3881⟩,⟨Z547,(R u101 (R u65 Z1703 65) 101),Z2888,Z3981⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1970 37),Z3158,(R Z4065 u96 96)⟩,⟨(R u85 Z1106 85),(R u101 Z2313 101),Z3525,Z4163⟩⟩⟩,⟨⟨⟨Z35,Z1182,Z2435,Z3639⟩,⟨Z353,(R u21 Z1449 21),Z2687,Z3915⟩,⟨Z618,Z1797,(R u57 Z2928 57),Z4006⟩,⟨Z934,Z2051,(R u64 (R u63 Z3274 63) 64),Z4089⟩⟩,⟨⟨(R u1 Z100 1),(R Z1232 u96 96),Z2579,Z3763⟩,⟨Z460,Z1544,Z2764,Z3933⟩,⟨Z749,Z1841,Z2999,Z4025⟩,⟨Z979,(R u121 Z2106 121),Z3327,Z4112⟩⟩,⟨⟨Z155,(R Z1314 u28 28),Z2643,Z3839⟩,⟨Z512,(R (R Z1603 u96 96) u127 127),(R u63 Z2823 63),Z3959⟩,⟨Z793,(R u101 Z1894 101),Z3052,Z4047⟩,⟨(R u85 Z1061 85),(R Z2218 u108 108),Z3460,Z4143⟩⟩,⟨⟨Z192,Z1393,Z2663,Z3888⟩,⟨Z556,Z1728,(R Z2906 u128 128),Z3985⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1988 101),(R (R (R Z3207 u110 110) u122 122) u128 128),(R Z4070 u96 96)⟩,⟨(R u85 Z1111 85),(R Z2325 u110 110),Z3564,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1194,(R (R (R Z2484 u108 108) u110 110) u128 128),Z3656⟩,⟨Z402,(R u85 Z1490 85),Z2691,Z3920⟩,⟨(R Z644 u5 5),Z1801,(R u121 Z2937 121),Z4010⟩,⟨Z944,Z2055,(R u64 Z3278 64),Z4095⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1245 57),(R Z2591 u122 122),Z3782⟩,⟨Z473,Z1553,Z2791,Z3938⟩,⟨Z763,Z1845,(R u63 (R u57 Z3010 57) 63),Z4031⟩,⟨Z988,(R (R (R u106 Z2168 106) u110 110) u122 122),Z3337,Z4128⟩⟩,⟨⟨Z160,(R u92 Z1328 92),Z2647,Z3859⟩,⟨Z519,(R Z1627 u28 28),(R Z2856 u127 127),(R Z3966 u96 96)⟩,⟨Z807,(R u37 Z1911 37),Z3105,Z4052⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2228,Z3508,Z4150⟩⟩,⟨⟨(R Z294 u69 69),(R u92 Z1428 92),Z2667,Z3900⟩,⟨Z565,(R u106 Z1752 106),(R Z2911 u128 128),Z3991⟩,⟨Z894,(R u101 Z1998 101),(R u64 (R u63 Z3220 63) 64),(R Z4074 u96 96)⟩,⟨(R u21 Z1131 21),(R u63 Z2394 63),Z3572,(R u21 Z1131 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
