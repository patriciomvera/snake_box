import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2755306 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 57349) (lf 57349)) (lf 123705863954589) (lf 125908377215173) (lf 13208364209916567142438)) (node (node (lf 92919001391241) (lf 10603905054) (lf 92919001391241) (lf 92919001391241)) (lf 792726454291169416) (lf 7315496973) (lf 8389615707)) (node (node (lf 86321931657363) (lf 14227767363) (lf 86321931657363) (lf 86321931657363)) (lf 97318390276241) (lf 120960776315028) (lf 3326245)) (node (lf 102814874558611) (lf 139101174472877) (lf 53332690001999) (lf 3359063))) (node (node (node (lf 1409392645) (lf 125353990062096) (lf 1409392645) (lf 1409392645)) (lf 8264866511433774596240) (lf 98530627489893313900199942) (lf 893035)) (node (node (lf 43432789811215) (lf 15033172003) (lf 43432789811215) (lf 43432789811215)) (lf 128655344124076) (lf 5302181903) (lf 139104060407996)) (node (node (lf 6641530511650192507012) (lf 1032259) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11363464594523139899412) (lf 123159866572952) (lf 3277107)) (node (lf 85837127663781805736230924) (lf 12953575611) (lf 123160269275294) (lf 3440993))) (node (node (node (lf 2617319431) (lf 123155503644696) (lf 2617319431) (lf 2617319431)) (lf 125906229469349) (lf 119311039013061) (lf 16980484301)) (node (node (lf 82208726765350394861289480) (lf 11275124776) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 15906349229) (lf 53331750412305) (lf 3227907)) (node (node (lf 10671546503) (lf 15772319828) (lf 10671546503) (lf 10671546503)) (lf 532505) (lf 53332555767837) (lf 3350935)) (node (lf 86441664369572614550798350) (lf 106115691323553) (lf 123709890961617) (lf 3506535))) (node (node (node (lf 40133852209159) (lf 10469687324) (lf 40133852209159) (lf 40133852209159)) (lf 11745419399) (lf 1679555) (lf 17248886993)) (node (node (lf 10134659219) (lf 138550545711156) (lf 10134659219) (lf 10134659219)) (lf 16040452263) (lf 14027399313) (lf 3227925)) (node (node (lf 119307280490633) (lf 15301656676) (lf 119307280490633) (lf 119307280490633)) (lf 68723839311917) (lf 139103322218709) (lf 3195211)) (node (lf 53328528793625) (lf 1614019) (lf 13134568226422340206660) (lf 3424633)))) (node (node (node (node (lf 286727) (lf 85771570872336) (lf 286727) (lf 286727)) (lf 106113677910161) (lf 125908377182341) (lf 57731273498665)) (node (node (lf 6198790635083801870468) (lf 10604077086) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1044931881915957384) (lf 14832738501) (lf 2072701)) (node (node (lf 117108525670547) (lf 15033172035) (lf 117108525670547) (lf 117108525670547)) (lf 106114751733905) (lf 52232641372183) (lf 3260711)) (node (lf 981886983952629915) (lf 139100905971869) (lf 69825498701855) (lf 3490135))) (node (node (node (lf 9463472261) (lf 9664708624) (lf 9463472261) (lf 9463472261)) (lf 417827) (lf 109964519030918) (lf 1941739)) (node (node (lf 113809185431687) (lf 1925155) (lf 113809185431687) (lf 113809185431687)) (lf 4094009381) (lf 14027448519) (lf 1720444884832075870)) (node (node (lf 47830433718291) (lf 123158724870216) (lf 47830433718291) (lf 47830433718291)) (lf 12617949332) (lf 14967087323) (lf 3424565)) (node (lf 6936696433977169445004) (lf 106115691307167) (lf 53332690051105) (lf 3228003))) (node (node (node (lf 9597689991) (lf 15771828248) (lf 9597689991) (lf 9597689991)) (lf 125906229436549) (lf 119311039013001) (lf 1957999)) (node (node (lf 114910844690577) (lf 11275321384) (lf 114910844690577) (lf 114910844690577)) (lf 3288719399) (lf 12396576851988690042896) (lf 3318163)) (node (node (lf 13745439023113) (lf 15301640278) (lf 13745439023113) (lf 13745439023113)) (lf 4228358203) (lf 68725718556749) (lf 3227973)) (node (lf 8191075032088930599054) (lf 141300197728433) (lf 9445746397716005191888) (lf 3244399))) (node (node (node (lf 40134926016521) (lf 10469859356) (lf 40134926016521) (lf 40134926016521)) (lf 2751782921) (lf 1794255) (lf 1071986469257216176)) (node (node (lf 46730922074131) (lf 109964048269376) (lf 46730922074131) (lf 46730922074131)) (lf 8781505959783715618958) (lf 6107603027) (lf 3277079)) (node (node (lf 972865490711134356) (lf 15301853284) (lf 972865490711134356) (lf 972865490711134356)) (lf 68723570745373) (lf 139103053717709) (lf 3342667)) (node (lf 18143888220177) (lf 55530505183301) (lf 130307497435301) (lf 3539321)))) (node (node (node (node (lf 1597573) (lf 98965710602256) (lf 1597573) (lf 1597573)) (lf 106113677893785) (lf 8412670172895966150788) (lf 7047258153)) (node (node (lf 42333143965709) (lf 11274616867) (lf 42333143965709) (lf 42333143965709)) (lf 876603) (lf 14832738445) (lf 1711436586065559612)) (node (node (lf 117108525703317) (lf 835651) (lf 117108525703317) (lf 117108525703317)) (lf 3557187603) (lf 1540282755446259734) (lf 3522857)) (node (lf 33537319477275) (lf 9298010295745849426076) (lf 52232641437727) (lf 3440987))) (node (node (node (lf 10000375941) (lf 92369177608216) (lf 10000375941) (lf 10000375941)) (lf 55528894308389) (lf 57729259987013) (lf 68726792429613)) (node (node (lf 113810124955783) (lf 105564391079976) (lf 113810124955783) (lf 113810124955783)) (lf 11879686309) (lf 14966972615) (lf 17249050849)) (node (node (lf 47830836371463) (lf 15772221512) (lf 47830836371463) (lf 47830836371463)) (lf 1564823) (lf 53332555817045) (lf 3211577)) (node (lf 8117414157133615890572) (lf 1581121) (lf 1585320401457348640) (lf 3391845))) (node (node (node (lf 10134610055) (lf 10469269532) (lf 10134610055) (lf 10134610055)) (lf 1368103) (lf 8560226109437932765320) (lf 13503584176538449985582)) (node (node (lf 7674638256168252850316) (lf 109963242962996) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7449468967) (lf 15101206735) (lf 3449251)) (node (node (lf 10330320810210796666888) (lf 16912449622) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12819325083) (lf 105180088500219139439820828) (lf 3211591)) (node (lf 8191210140077751713934) (lf 1153027620231151776) (lf 9445746397715736690848) (lf 3342703))) (node (node (node (lf 92919001325703) (lf 10603487262) (lf 92919001325703) (lf 92919001325703)) (lf 92919941079177) (lf 1053962173398220994) (lf 1007715)) (node (node (lf 46731190542357) (lf 125357211287616) (lf 46731190542357) (lf 46731190542357)) (lf 11215908654132681343016) (lf 51132995510293) (lf 3408153)) (node (node (lf 1269787) (lf 1032294) (lf 1269787) (lf 1269787)) (lf 139101174472891) (lf 9298167940976811344076) (lf 3293521)) (node (lf 53330676293661) (lf 55531042086981) (lf 127558718357668) (lf 3391869)))) (node (node (node (node (lf 106662426886276) (lf 109960827043856) (lf 106662426886276) (lf 106662426886276)) (lf 106113677861009) (lf 56630687899719) (lf 128108474212521)) (node (node (lf 112710479126669) (lf 1597475) (lf 112710479126669) (lf 112710479126669)) (lf 1925293) (lf 6376005711) (lf 139104127525053)) (node (node (lf 99516339626117) (lf 1597547) (lf 99516339626117) (lf 99516339626117)) (lf 4094074931) (lf 123709622395033) (lf 3309867)) (node (lf 51129505521685) (lf 69823350956063) (lf 123710025195679) (lf 3211615))) (node (node (node (lf 13221666949) (lf 13087473688) (lf 13221666949) (lf 13221666949)) (lf 99517413531813) (lf 12101532530700077023240) (lf 13429788191944845393964)) (node (node (lf 927837191354318991) (lf 116559507521576) (lf 927837191354318991) (lf 927837191354318991)) (lf 12684992677) (lf 16040714383) (lf 141304157438144)) (node (node (lf 87421443301511) (lf 123159530176596) (lf 87421443301511) (lf 87421443301511)) (lf 434217) (lf 51133398294557) (lf 3326269)) (node (lf 34636696870935) (lf 11806208975238779502624) (lf 123710025212121) (lf 3359079))) (node (node (node (lf 13356032135) (lf 10469531676) (lf 13356032135) (lf 13356032135)) (lf 10846892702916925472774) (lf 647245) (lf 17248919785)) (node (node (lf 1543675923) (lf 125356405981236) (lf 1543675923) (lf 1543675923)) (lf 11879702671) (lf 15101206733) (lf 3326223)) (node (node (lf 119307817394327) (lf 15033262176) (lf 119307817394327) (lf 119307817394327)) (lf 68723570860085) (lf 139103322218715) (lf 3408201)) (node (lf 35736342749213) (lf 565315) (lf 1876069) (lf 3506547))) (node (node (node (lf 92918464454789) (lf 10603749406) (lf 92918464454789) (lf 92918464454789)) (lf 128104447402121) (lf 5436448781) (lf 679987)) (node (node (lf 46732801187861) (lf 138551351017536) (lf 46732801187861) (lf 46732801187861)) (lf 106114751783057) (lf 1531274456545656852) (lf 3440927)) (node (node (lf 10404369013426366930962) (lf 1925246) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 106115557138605) (lf 9298167940976408625308) (lf 3424597)) (node (lf 53330676293649) (lf 97926681115943859833552900) (lf 61029808136231) (lf 3539325))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 155653) (lf 155653)) (lf 88521357598865) (lf 117111478853765) (lf 1908841)) (node (node (lf 110511187435657) (lf 123155906297886) (lf 110511187435657) (lf 110511187435657)) (lf 1044931881915957412) (lf 14027432133) (lf 8389615675)) (node (node (lf 99516071190675) (lf 14228676692) (lf 99516071190675) (lf 99516071190675)) (lf 11879686313) (lf 118761551593620) (lf 3162407)) (node (lf 102815008776339) (lf 139101174472861) (lf 69825498701911) (lf 3408215))) (node (node (node (lf 2483200005) (lf 9664512016) (lf 2483200005) (lf 2483200005)) (lf 8265006124671624773776) (lf 98531217785703672605851654) (lf 909419)) (node (node (lf 9961593105863934074886) (lf 15301640227) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1417261) (lf 7449862223) (lf 1153060608667254972)) (node (node (lf 7822122132367603810436) (lf 1597566) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103915996881045) (lf 6376104027) (lf 3309875)) (node (lf 103914654638235) (lf 106115691405471) (lf 122610177917086) (lf 3490145))) (node (node (node (lf 2617434119) (lf 125354526933016) (lf 2617434119) (lf 2617434119)) (lf 125905424130181) (lf 114912455598217) (lf 16980484269)) (node (node (lf 82209907429028706310520840) (lf 11275165736) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 15906218125) (lf 53331750395977) (lf 3252619)) (node (node (lf 711652314142883974) (lf 138552693194836) (lf 711652314142883974) (lf 711652314142883974)) (lf 335897) (lf 68725987057741) (lf 3522881)) (node (lf 86441664369572614550765582) (lf 141300197744817) (lf 123709890961569) (lf 3178861))) (node (node (node (lf 13745036271621) (lf 123155772080156) (lf 13745036271621) (lf 13745036271621)) (lf 95668787273862) (lf 1794253) (lf 17248886961)) (node (node (lf 10403094675) (lf 12080627764) (lf 10403094675) (lf 10403094675)) (lf 12819226767) (lf 15101206673) (lf 3326229)) (node (node (lf 119307817394313) (lf 15301697636) (lf 119307817394313) (lf 119307817394313)) (lf 68723839311901) (lf 123709890928797) (lf 3244363)) (node (lf 35736342749201) (lf 1630403) (lf 13134568226422340206628) (lf 3449251)))) (node (node (node (node (lf 9518817198302440767492) (lf 86871082516496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123705863954577) (lf 7822338331541218279556) (lf 7047274569)) (node (node (lf 7379382255801213173892) (lf 15771877406) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1044931881915941000) (lf 15906480325) (lf 68727732019293)) (node (node (lf 117110136283283) (lf 15033983072) (lf 117110136283283) (lf 117110136283283)) (lf 12953460905) (lf 1540282755446358086) (lf 3309863)) (node (lf 981886983818403986) (lf 139100905906333) (lf 69825364451415) (lf 3539287))) (node (node (node (lf 10000343173) (lf 85772107743256) (lf 10000343173) (lf 10000343173)) (lf 811043) (lf 113263053914246) (lf 1958123)) (node (node (lf 96217938927759) (lf 16912449571) (lf 96217938927759) (lf 96217938927759)) (lf 7315234853) (lf 14966989007) (lf 1720444884832075838)) (node (node (lf 47830836387863) (lf 125357748158536) (lf 47830836387863) (lf 47830836387863)) (lf 12148048020) (lf 14832853147) (lf 3506485)) (node (lf 8117288054694580748428) (lf 12819325087) (lf 53332689952801) (lf 3309923))) (node (node (node (lf 10134560903) (lf 138548666662936) (lf 10134560903) (lf 10134560903)) (lf 810742502202318980) (lf 128107668906121) (lf 69826438291535)) (node (node (lf 6493974569610265067656) (lf 105565196386356) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4228259887) (lf 12396644407632502292496) (lf 3326211)) (node (node (lf 1677910037) (lf 835670) (lf 1677910037) (lf 1677910037)) (lf 4228341811) (lf 51132995575837) (lf 3293509)) (node (lf 8191210140627843104918) (lf 141300197728417) (lf 8302034753247350751392) (lf 3260783))) (node (node (node (lf 40134926082057) (lf 15771861020) (lf 40134926082057) (lf 40134926082057)) (lf 7046832169) (lf 1925327) (lf 1153052362329948336)) (node (node (lf 46731190509587) (lf 116561118134336) (lf 46731190509587) (lf 46731190509587)) (lf 1450033) (lf 6107619411) (lf 3293463)) (node (node (lf 972861642219094152) (lf 876646) (lf 972861642219094152) (lf 972861642219094152)) (lf 95507501207548606221221916) (lf 121510330736797) (lf 3359055)) (node (lf 53328528777241) (lf 55531042054213) (lf 129757943210180) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 105562780467216) (lf 1204359) (lf 1204359)) (lf 123705863938201) (lf 1630279) (lf 7047028777)) (node (node (lf 86321394720901) (lf 12080021539) (lf 86321394720901) (lf 86321394720901)) (lf 10994736881380318609442) (lf 15906480269) (lf 14020088513050138345532)) (node (node (lf 99516071190661) (lf 1597542) (lf 99516071190661) (lf 99516071190661)) (lf 3959840787) (lf 123709622493385) (lf 3162411)) (node (lf 51129237069845) (lf 1564735) (lf 69825364418591) (lf 3178845))) (node (node (node (lf 11074117765) (lf 98966247473176) (lf 11074117765) (lf 11074117765)) (lf 55528894341157) (lf 57729796874311) (lf 68726792233005)) (node (node (lf 113811198828687) (lf 11274838056) (lf 113811198828687) (lf 113811198828687)) (lf 12685025453) (lf 16040714439) (lf 17249050817)) (node (node (lf 10256524826167014998022) (lf 138551887888456) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1368215) (lf 68725987057755) (lf 3227961)) (node (lf 1302559) (lf 4362592317) (lf 12986944728738600452128) (lf 3424613))) (node (node (node (lf 11208351879) (lf 92369446043676) (lf 11208351879) (lf 11208351879)) (lf 56628003282983) (lf 8560262138234951729288) (lf 16040714415)) (node (node (lf 7674638256168252850312) (lf 116560312827956) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7449600047) (lf 14027448465) (lf 3514795)) (node (node (lf 88520954929301) (lf 1032278) (lf 88520954929301) (lf 88520954929301)) (lf 104466222637210) (lf 105181121531399715726917660) (lf 3227975)) (node (lf 1318945) (lf 1153027620231053472) (lf 9445746396616225063072) (lf 3482023))) (node (node (node (lf 110511187370119) (lf 92369580261406) (lf 110511187370119) (lf 110511187370119)) (lf 128104447402149) (lf 5436448837) (lf 1007699)) (node (node (lf 46730922074117) (lf 12885737536) (lf 46730922074117) (lf 46730922074117)) (lf 106114751783081) (lf 1531274456545771588) (lf 3522841)) (node (node (lf 17044376608787) (lf 16912449643) (lf 17044376608787) (lf 17044376608787)) (lf 103916399665309) (lf 8265136760400524181660) (lf 3342673)) (node (lf 35736342700049) (lf 55531042021381) (lf 129757741613220) (lf 3416479)))) (node (node (node (node (lf 1089541) (lf 116557896908816) (lf 1089541) (lf 1089541)) (lf 123705863905425) (lf 47833655336967) (lf 15638012073)) (node (node (lf 918828891648401540) (lf 13422362659) (lf 918828891648401540) (lf 918828891648401540)) (lf 1532079) (lf 7449747535) (lf 140754468831452)) (node (node (lf 117108525670533) (lf 1925315) (lf 117108525670533) (lf 117108525670533)) (lf 33538661834773) (lf 123159866671304) (lf 3326251)) (node (lf 51131384602653) (lf 69823216705567) (lf 123710025097375) (lf 3318163))) (node (node (node (lf 13221798021) (lf 109961363914776) (lf 13221798021) (lf 13221798021)) (lf 95119098552453) (lf 12101532530700077006856) (lf 16980484325)) (node (node (lf 927837191354310790) (lf 11274993704) (lf 927837191354310790) (lf 927837191354310790)) (lf 11611185293) (lf 8781650092566125265038) (lf 3162371)) (node (node (lf 10671562903) (lf 125358553464916) (lf 10671562903) (lf 10671562903)) (lf 434201) (lf 68725718605853) (lf 3211583)) (node (lf 34636696870927) (lf 106115691421873) (lf 141302345490653) (lf 3408231))) (node (node (node (lf 7305658333200028598407) (lf 13087506460) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11745435815) (lf 745549) (lf 17248919761)) (node (node (lf 3422724115) (lf 12080431156) (lf 3422724115) (lf 3422724115)) (lf 16040468655) (lf 14027432081) (lf 3522833)) (node (node (lf 119307280507017) (lf 15772418144) (lf 119307280507017) (lf 119307280507017)) (lf 68723570860061) (lf 139103053766869) (lf 3424585)) (node (lf 53328528793629) (lf 581699) (lf 59930162520133) (lf 3252619))) (node (node (node (lf 92919001325701) (lf 13087522846) (lf 92919001325701) (lf 92919001325701)) (lf 97318121808009) (lf 6241755205) (lf 1666398938913718322)) (node (node (lf 46732801122309) (lf 12885934144) (lf 46732801122309) (lf 46732801122309)) (lf 12953460911) (lf 121510599237781) (lf 3522847)) (node (node (lf 87421711769747) (lf 16912466044) (lf 87421711769747) (lf 87421711769747)) (lf 106115557138589) (lf 1826911) (lf 3473749)) (node (lf 87045020344130017658339344) (lf 117111747322053) (lf 13208364209916567371846) (lf 3359103))))) (node (node (node (node (node (lf 286725) (lf 3539327) (lf 286725) (lf 286725)) (lf 106113677910169) (lf 125907571875973) (lf 7047274597)) (node (node (lf 110512261177481) (lf 125354929586206) (lf 110512261177481) (lf 110512261177481)) (lf 8560081976655523119240) (lf 14832771277) (lf 8523833435)) (node (node (lf 117108257235091) (lf 704579) (lf 117108257235091) (lf 117108257235091)) (lf 106114751766673) (lf 120960574849172) (lf 3211559)) (node (lf 120407194820755) (lf 103915996946589) (lf 53332690001951) (lf 3424599))) (node (node (node (lf 4630683653) (lf 15771762704) (lf 4630683653) (lf 4630683653)) (lf 303139) (lf 113812943986823) (lf 876643)) (node (node (lf 87420906365063) (lf 835619) (lf 87420906365063) (lf 87420906365063)) (lf 3288703013) (lf 7449731087) (lf 69827243663423)) (node (node (lf 7822230220957683957892) (lf 116561655005256) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103366241058964) (lf 8255152219) (lf 3326259)) (node (lf 121508719730843) (lf 12953575599) (lf 1843297) (lf 3514795))) (node (node (node (lf 4764917767) (lf 10201382936) (lf 4764917767) (lf 4764917767)) (lf 99517413499013) (lf 128107668906181) (lf 15906480301)) (node (node (lf 82209907429036952849072140) (lf 15771959336) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8707709976289488437388) (lf 53331750395921) (lf 3260675)) (node (node (lf 1253401) (lf 14228111444) (lf 1253401) (lf 1253401)) (lf 1405158271601672216) (lf 53332555702301) (lf 3547567)) (node (lf 105014031999119) (lf 141300197744801) (lf 123709890896033) (lf 3309933))) (node (node (node (lf 40133852209157) (lf 125354795368476) (lf 40133852209157) (lf 40133852209157)) (lf 1384489) (lf 1925325) (lf 1153052362330144976)) (node (node (lf 84672462880915) (lf 12885450816) (lf 84672462880915) (lf 84672462880915)) (lf 16040583343) (lf 8265082710607389065360) (lf 3211543)) (node (node (lf 720660063086346376) (lf 15772450916) (lf 720660063086346376) (lf 720660063086346376)) (lf 68723570810925) (lf 139103322218701) (lf 3260747)) (node (lf 53328528793617) (lf 1613893) (lf 13134550210374361710628) (lf 3473785)))) (node (node (node (node (lf 1106053) (lf 9663963152) (lf 1106053) (lf 1106053)) (lf 123708011454623) (lf 8412634141899923931268) (lf 7047274537)) (node (node (lf 7379454313395251101828) (lf 138549069316126) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 368675) (lf 13758931085) (lf 1711436586065690716)) (node (node (lf 86321931657349) (lf 15301640259) (lf 86321931657349) (lf 86321931657349)) (lf 11879653521) (lf 1540282755446358038) (lf 3326247)) (node (lf 981886983952621714) (lf 7084401006900703232156) (lf 52232909938719) (lf 3359067))) (node (node (node (lf 11074084997) (lf 86871619387416) (lf 11074084997) (lf 11074084997)) (lf 1351717) (lf 1646665) (lf 1941613)) (node (node (lf 113810124972175) (lf 1032227) (lf 113810124972175) (lf 113810124972175)) (lf 7315365933) (lf 16040730831) (lf 1720444884831944766)) (node (node (lf 47830433718279) (lf 13422608456) (lf 47830433718279) (lf 47830433718279)) (lf 12819161239) (lf 122060556427418) (lf 3522869)) (node (lf 8117414157133615939732) (lf 12819226783) (lf 1585320401457348688) (lf 3342691))) (node (node (node (lf 11208302727) (lf 10201579544) (lf 11208302727) (lf 11208302727)) (lf 1026915284316102788) (lf 8560262142083443769540) (lf 69826438291503)) (node (node (lf 7674566190327676371080) (lf 12080144436) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7449485359) (lf 123709085573321) (lf 3350935)) (node (node (lf 18143619768329) (lf 876630) (lf 18143619768329) (lf 18143619768329)) (lf 12819341499) (lf 68725718556701) (lf 3342661)) (node (lf 8191210140627843104910) (lf 869299194305052832) (lf 9445746397716005191840) (lf 3285391))) (node (node (node (lf 84122371432583) (lf 138548935098396) (lf 84122371432583) (lf 84122371432583)) (lf 89464347790445215167578120) (lf 1794243) (lf 1153052362061512880)) (node (node (lf 46732801122323) (lf 12885606464) (lf 46732801122323) (lf 46732801122323)) (lf 26941055115281) (lf 5839151123) (lf 3326231)) (node (node (lf 972865490711134344) (lf 1925222) (lf 972865490711134344) (lf 972865490711134344)) (lf 106115557187765) (lf 139103053717661) (lf 3178833)) (node (lf 35736342732817) (lf 46734143692805) (lf 129757943210148) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 9664225296) (lf 1597575) (lf 1597575)) (lf 106113677893777) (lf 47834058006599) (lf 15638241481)) (node (node (lf 95117487743109) (lf 12885426211) (lf 95117487743109) (lf 95117487743109)) (lf 1433773) (lf 1695823) (lf 1711436585126035516)) (node (node (lf 117108257235077) (lf 876611) (lf 117108257235077) (lf 117108257235077)) (lf 11289668610479358230546) (lf 123709622493337) (lf 3195179)) (node (lf 51131384569883) (lf 69823350956091) (lf 69825364353055) (lf 3195229))) (node (node (node (lf 13221601413) (lf 105563317338136) (lf 13221601413) (lf 13221601413)) (lf 55528357404677) (lf 12101532530700077023300) (lf 13429788191944845590604)) (node (node (lf 927828394321764486) (lf 13087604776) (lf 927828394321764486) (lf 927828394321764486)) (lf 11879686285) (lf 13893165199) (lf 141304224555201)) (node (node (lf 87421443301523) (lf 13422805064) (lf 87421443301523) (lf 87421443301523)) (lf 12752044182) (lf 53332555816989) (lf 3309881)) (node (lf 34636831121435) (lf 35738356260897) (lf 1585320401457250336) (lf 3457381))) (node (node (node (lf 11208417415) (lf 98966515908636) (lf 11208417415) (lf 11208417415)) (lf 56627600613383) (lf 8560262142083443769480) (lf 131407344681134)) (node (node (lf 7674638256168252833928) (lf 12080300084) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702695) (lf 123709085556937) (lf 3547567)) (node (node (lf 119307280507029) (lf 125359358771296) (lf 119307280507029) (lf 119307280507029)) (lf 1548349) (lf 105181121517887267174711324) (lf 3342663)) (node (lf 18144022470681) (lf 1153027620096835744) (lf 6913040483) (lf 3359091))) (node (node (node (lf 110512261111943) (lf 98966650126366) (lf 110512261111943) (lf 110512261111943)) (lf 97318121824393) (lf 6241787981) (lf 1007667)) (node (node (lf 46732801155093) (lf 12885778496) (lf 46732801155093) (lf 46732801155093)) (lf 97318524493969) (lf 1531274456545771540) (lf 3326235)) (node (node (lf 32437673631771) (lf 16913358972) (lf 32437673631771) (lf 32437673631771)) (lf 139100906021045) (lf 9298167940976811344028) (lf 3375445)) (node (lf 53328528744465) (lf 97926090784102505085681668) (lf 61029942616135) (lf 3441021)))) (node (node (node (node (lf 1409359877) (lf 9664380944) (lf 1409359877) (lf 1409359877)) (lf 123708011454617) (lf 56630687948871) (lf 128108407095464)) (node (node (lf 918828892453707908) (lf 14227767331) (lf 918828892453707908) (lf 918828892453707908)) (lf 1925295) (lf 6375989319) (lf 140754468831420)) (node (node (lf 117110136348821) (lf 16912449603) (lf 117110136348821) (lf 117110136348821)) (lf 4094074901) (lf 123159866671256) (lf 3522861)) (node (lf 85837127537679366701088780) (lf 69823216607263) (lf 123160269373646) (lf 3375457))) (node (node (node (lf 1105927) (lf 116558433779736) (lf 1105927) (lf 1105927)) (lf 125905692598437) (lf 110514274869385) (lf 15906676941)) (node (node (lf 1187857) (lf 123156577386536) (lf 1187857) (lf 1187857)) (lf 15906218149) (lf 1712209) (lf 3187075)) (node (node (lf 10268893319) (lf 14227914836) (lf 10268893319) (lf 10268893319)) (lf 4362412057) (lf 53332555767885) (lf 3244351)) (node (lf 34636696838159) (lf 106115691421857) (lf 123710025212065) (lf 3424615))) (node (node (node (lf 1122313) (lf 109961632350236) (lf 1122313) (lf 1122313)) (lf 96218610196615) (lf 12175328519692063703106) (lf 17248919729)) (node (node (lf 3422740499) (lf 12080472116) (lf 3422740499) (lf 3422740499)) (lf 12819226791) (lf 15101206729) (lf 3490067)) (node (node (lf 88520954912905) (lf 138553498501216) (lf 88520954912905) (lf 88520954912905)) (lf 68723839311925) (lf 121510733455517) (lf 3490121)) (node (lf 18144022437905) (lf 680003) (lf 59930430971973) (lf 3375481))) (node (node (node (lf 110511187370117) (lf 109961766567966) (lf 110511187370117) (lf 110511187370117)) (lf 128104984289445) (lf 7315497029) (lf 3080296)) (node (node (lf 83417800140907063963435012) (lf 13422362691) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11879702673) (lf 121510330671253) (lf 3244321)) (node (lf 102815008792731) (lf 139101174472885) (lf 53332690034775) (lf 3490133)) (node (lf 88521357631641) (lf 125907840344261) (lf 13208364209916567371814) (lf 3383707))))) (node (node (node (node (node (lf 155655) (lf 83572547584016) (lf 155655) (lf 155655)) (lf 123705863954585) (lf 125908377247941) (lf 57731273498697)) (node (node (lf 110512261243017) (lf 10604036126) (lf 110512261243017) (lf 110512261243017)) (lf 1044928033423917192) (lf 15906513101) (lf 8523833403)) (node (node (lf 99516339626131) (lf 1597526) (lf 99516339626131) (lf 99516339626131)) (lf 12953460909) (lf 990910679573102740) (lf 3227943)) (node (lf 981871590655615122) (lf 139100905971885) (lf 69825498701903) (lf 3473751))) (node (node (node (lf 4630814725) (lf 138548129792016) (lf 4630814725) (lf 4630814725)) (lf 319523) (lf 113263121064130) (lf 1007723)) (node (node (lf 96216999387271) (lf 876579) (lf 96216999387271) (lf 96216999387271)) (lf 7315267629) (lf 100949364644900102929432590) (lf 69826438225983)) (node (node (lf 1237015) (lf 13422477384) (lf 1237015) (lf 1237015)) (lf 12617949348) (lf 104576584825608357357961242) (lf 3391797)) (node (lf 121508719763613) (lf 12953575583) (lf 53332690051153) (lf 3539297))) (node (node (node (lf 4765048839) (lf 10201423896) (lf 4765048839) (lf 4765048839)) (lf 125906229502117) (lf 119310502109321) (lf 9298226494919463764140)) (node (node (lf 114909770817673) (lf 138549740404776) (lf 114909770817673) (lf 114909770817673)) (lf 1433647) (lf 53331750363153) (lf 3293443)) (node (node (lf 18143619768341) (lf 15033172054) (lf 18143619768341) (lf 18143619768341)) (lf 1531963) (lf 68725987057693) (lf 3178821)) (node (lf 7010483411371519295630) (lf 106115557105825) (lf 141302345474209) (lf 3211631))) (node (node (node (lf 40133852274697) (lf 10469818396) (lf 40133852274697) (lf 40133852274697)) (lf 2751782949) (lf 1695939) (lf 1153052362330144944)) (node (node (lf 1220629) (lf 13087801408) (lf 1220629) (lf 1220629)) (lf 16040452239) (lf 5839167571) (lf 3227927)) (node (node (lf 7969714099905612644488) (lf 138553766936676) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723570810909) (lf 139103322218653) (lf 3293515)) (node (lf 53330676293663) (lf 46734412161093) (lf 128108474179749) (lf 3506553)))) (node (node (node (node (lf 1204357) (lf 92368640737296) (lf 1204357) (lf 1204357)) (lf 88521223381137) (lf 8412670170696942895236) (lf 7047258185)) (node (node (lf 24740957921293) (lf 10604232734) (lf 24740957921293) (lf 24740957921293)) (lf 876591) (lf 15906611405) (lf 1711436586065690684)) (node (node (lf 99516339658901) (lf 15302418532) (lf 99516339658901) (lf 99516339658901)) (lf 12953460881) (lf 1540278906820018198) (lf 3457321)) (node (lf 1286173) (lf 9298023808194401632412) (lf 69825364418639) (lf 3391835))) (node (node (node (lf 13221568645) (lf 10200834072) (lf 13221568645) (lf 13221568645)) (lf 55528357437477) (lf 44535120453701) (lf 68726792429645)) (node (node (lf 113811198713999) (lf 98967321215016) (lf 113811198713999) (lf 113811198713999)) (lf 90673421238059478307602444) (lf 14027448463) (lf 1720444884026638398)) (node (node (lf 47830836371475) (lf 13422649416) (lf 47830836371475) (lf 47830836371475)) (lf 1564839) (lf 1810525) (lf 3178809)) (node (lf 8117414157133615939724) (lf 864796144299262110) (lf 12986944728738600452128) (lf 3375461))) (node (node (node (lf 13355786375) (lf 86871887822876) (lf 13355786375) (lf 13355786375)) (lf 1026919682631049348) (lf 7969930299079227113608) (lf 13503516619794991923246)) (node (node (lf 7674638247921714299016) (lf 13087703092) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4228243495) (lf 14027448521) (lf 3416479)) (node (node (lf 2214797333) (lf 1925206) (lf 2214797333) (lf 2214797333)) (lf 12685107355) (lf 68725718491165) (lf 3162439)) (node (lf 8191210140627843072142) (lf 1153027620231151792) (lf 9445746397716005126304) (lf 3309935))) (node (node (node (lf 92918464454791) (lf 10470015004) (lf 92918464454791) (lf 92918464454791)) (lf 97318121824421) (lf 1925339) (lf 1153051262549885104)) (node (node (lf 15944596496389) (lf 123158187999296) (lf 15944596496389) (lf 15944596496389)) (lf 35737416605713) (lf 1744981) (lf 3375385)) (node (node (lf 972865490711117960) (lf 16912449638) (lf 972865490711117960) (lf 972865490711117960)) (lf 106115557187741) (lf 139103053652125) (lf 3211601)) (node (lf 53328528777233) (lf 55530236715013) (lf 1062977070777794724) (lf 3375485)))) (node (node (node (node (lf 1597587) (lf 13087408144) (lf 1597587) (lf 1597587)) (lf 123708011454621) (lf 56630151028807) (lf 15638241449)) (node (node (lf 95118293082253) (lf 548899) (lf 95118293082253) (lf 95118293082253)) (lf 1532077) (lf 5436465223) (lf 141304224522429)) (node (node (lf 117110136316053) (lf 1925187) (lf 117110136316053) (lf 117110136316053)) (lf 1482805) (lf 119311307448473) (lf 3244331)) (node (lf 33537319477269) (lf 69823350956079) (lf 105785658228184424664121374) (lf 3277149))) (node (node (node (lf 11074183301) (lf 10201096216) (lf 11074183301) (lf 11074183301)) (lf 88253503491431971867082756) (lf 12101532526851584983048) (lf 13429720636300764741676)) (node (node (lf 927837190414786694) (lf 109962437656616) (lf 927837190414786694) (lf 927837190414786694)) (lf 15906250925) (lf 14966972559) (lf 17248821441)) (node (node (lf 10268893331) (lf 14227783764) (lf 10268893331) (lf 10268893331)) (lf 532533) (lf 68725718605909) (lf 3178813)) (node (lf 34636831121431) (lf 4362592289) (lf 1585320401323032608) (lf 3506533))) (node (node (node (lf 13355901063) (lf 105563585773596) (lf 13355901063) (lf 13355901063)) (lf 56628003266567) (lf 8560262142083443753096) (lf 17248936169)) (node (node (lf 1204243) (lf 123157382692916) (lf 1204243) (lf 1204243)) (lf 12819243183) (lf 14027432137) (lf 3383707)) (node (node (lf 88520954929289) (lf 15033221216) (lf 88520954929289) (lf 88520954929289)) (lf 68723839311931) (lf 123709890978005) (lf 3375433)) (node (lf 18144022470673) (lf 1597507) (lf 106993846205060452603936802) (lf 3391859))) (node (node (node (lf 84122371432581) (lf 105563719991326) (lf 84122371432581) (lf 84122371432581)) (lf 128104984289447) (lf 7315529805) (lf 811091)) (node (node (lf 46731190509573) (lf 15772155968) (lf 46731190509573) (lf 46731190509573)) (lf 11879702697) (lf 1531270608053633044) (lf 3522845)) (node (node (lf 50029859676187) (lf 1032299) (lf 50029859676187) (lf 50029859676187)) (lf 139100906021021) (lf 9298167940976811278492) (lf 3391829)) (node (lf 53330676293657) (lf 97926681079912863791333380) (lf 61029808365639) (lf 3506557)))) (node (node (node (node (lf 4630585349) (lf 123154966773776) (lf 4630585349) (lf 4630585349)) (lf 123708011454609) (lf 56630687883271) (lf 1925227)) (node (node (lf 25840603766799) (lf 704547) (lf 25840603766799) (lf 25840603766799)) (lf 1925307) (lf 7449731143) (lf 140754468700348)) (node (node (lf 117110136283269) (lf 16913031292) (lf 117110136283269) (lf 117110136283269)) (lf 3557072917) (lf 119311240331416) (lf 3211569)) (node (lf 85837127663781805736280084) (lf 11732417495893935505438) (lf 123160269373598) (lf 3408225))) (node (node (node (lf 1543577607) (lf 10201251864) (lf 1543577607) (lf 1543577607)) (lf 99517145063557) (lf 119310502125705) (lf 15906676909)) (node (node (lf 44533509398543) (lf 125355600674856) (lf 44533509398543) (lf 44533509398543)) (lf 12684992653) (lf 53331750412361) (lf 3195139)) (node (node (lf 10671546515) (lf 14227955796) (lf 10671546515) (lf 10671546515)) (lf 532521) (lf 68725987057749) (lf 3309887)) (node (lf 86441664369572614550798358) (lf 141300197744829) (lf 141302345490649) (lf 3457383))) (node (node (node (lf 13745036271623) (lf 116558702215196) (lf 13745036271623) (lf 13745036271623)) (lf 11342766215) (lf 1695949) (lf 15906513073)) (node (node (lf 82814444134824463330082835) (lf 15772057652) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11745419407) (lf 123709085524113) (lf 3178773)) (node (node (lf 119307817394325) (lf 15033417824) (lf 119307817394325) (lf 119307817394325)) (lf 35738221912093) (lf 123709890928845) (lf 3162443)) (node (lf 35736342749209) (lf 811075) (lf 59930162274341) (lf 3408249))) (node (node (node (lf 110512261111941) (lf 116558836432926) (lf 110512261111941) (lf 110512261111941)) (lf 128104447385737) (lf 7315628109) (lf 8523849851)) (node (node (lf 83418980840616371454885892) (lf 13423370312) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 106114751766697) (lf 120960776315076) (lf 3227941)) (node (lf 120407194837147) (lf 106115557073053) (lf 69825498701915) (lf 3539285)) (node (lf 106113677910173) (lf 112713432342661) (lf 13208337187768711561254) (lf 3408255))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x142a4bec4190a15 0x624bfc41d0b02 0xc924c0c06d00ee 0x1ab24c1c119047e) (w 0x139c28649858cfe 0x262633986ac930f 0x262e039807d0031 0x14424c6c7f30f61)) (q (w 0xdec194498f8b0a 0x264e3fe87809323 0x1e7c4cac7f30fe1 0x26662d8868d132f) (w 0x33a4cdc2750799 0x2a6238809d0152 0x140431d80390819 0x632067c69b09fe))) (q (q (w 0x26760d581b1069e 0x11c2377c9930ddd 0x13d24cfc59b0b32 0x44c00c49a189ce) (w 0x1ff43fd49a38206 0x1ab44d3c7ef134b 0x26a633f85930d22 0x26ae09a81390031)) (q (w 0x26b608f84030a05 0x1c224c7c12b131d 0x18ec46c47098f9a 0x83444649af91c2) (w 0x5b24d8c95d11f2 0xea415049b3840e 0x8140b643a38746 0x26de2ea85fa936b)))) (q (q (q (w 0x26e6468851711a5 0x26ee3fd87fd0fb9 0x1dd24dec1170a01 0x27063c089bf8ffa) (w 0x220a4e1c7ed0ec1 0x5b44e2c21d040a 0x22e428a88bc938f 0x272e3fe879c9393)) (q (w 0x270427b49cd8ff6 0x19ea4e7c4e70a16 0x24e23eac6d70faa 0x24924e8c9290a2e) (w 0x27464e885190a2a 0x274e4a38519124d 0x21da4e3c9c711dd 0x5b44e3821d040e))) (q (q (w 0x1efc3e98786938f 0x27563f987768f0f 0x186447849d78f3e 0x23aa4ecc8b111d2) (w 0x17aa4edc8e90a2e 0x272c3c049dd8c32 0x1e8a4efc50b1397 0x1f8c3bc47a38f4a)) (q (w 0x278633986a88ef3 0xfec27f49e38a16 0x23a428c88ee93cb 0x24d428c895e93cf) (w 0x9044b282a093d3 0x18144aa49eb8472 0x27be108884e93db 0x71a4f8c6e50265))))) (q (q (q (q (w 0x45c42f49f383fa 0xbfc15049f590aa 0x27e61fd850693ef 0x7224fdc30b07a9) (w 0x13742e949fd83fa 0x217428c886293ff 0x22e408b88ae9403 0x249408b88d09407)) (q (w 0x281e33885e4940b 0x1baa504c63b0d45 0x45c0b546c98d92 0x250c08b88e08dd7) (w 0x238c08b89449417 0x1c643cd8766941b 0xca2507c29308ba 0x42c00c4a118216))) (q (q (w 0x128425289e29427 0x278e18583ce894b 0x1c6a50ac37d0d3d 0xa1a38dc2930d9a) (w 0x26242854a1780b2 0x286e12f83349433 0x4040b24a1d874e 0x288612f805a943f)) (q (w 0x59a511c3890d3d 0x1f6c3734a2583fa 0x43c08888d28dcf 0x120c22a49f593ea) (w 0x1b343764a2788a6 0x28a615882a08ddb 0x1a8a393c7f30e4d 0x1dea2b7c56f0c82)))) (q (q (q (w 0x13dc515c7b50fa6 0x275c2db4a2d8bca 0x28c61c48328945f 0x1df2519c25b0669) (w 0x14fc4254a358f4a 0x235c10e88ca946f 0x251c10e88ec9473 0x28f6185828a9477)) (q (w 0x28fe109821111dd 0x220a520c4cd08e1 0x1f82521c21303fa 0x27543ef4a458fc6) (w 0x29263fe87b8948f 0x1992525c6850d59 0x293635884dd0c76 0x174a38cc7190525))) (q (q (w 0x159c5114a4f8a5e 0x294e259865494a3 0x12c4294848908e1 0x19f252ac5d10ba6) (w 0x1ee42fd4a57948e 0x296e181828a94b3 0x297617f82390515 0x19ba52fc30b07a5)) (q (w 0x5ba530c6430606 0x62531c211021e 0x26ac4404a6590f6 0xaf433349ab920e) (w 0x62533c61b0516 0xa22534c13d026e 0x29b630d8a6b8616 0xf52537c92314d1)))))) (q (q (q (q (q (w 0x1fd2538c2110706 0x47c5094a738fc6 0x29d62a386909427 0x1a4253bc08302d9) (w 0x18b43344a798a5e 0xb7416a83cc94f7 0x29fe086816e94fb 0x62540c4010be1)) (q (w 0x270c3e34a8381c2 0x1e124e1c64f08ba 0x142c542c8010fc6 0x1e843f1875a950f) (w 0x16d4544c4390eb7 0x2a363ed86c09517 0xa82547c00b0e2e 0x1d8a548c375070e))) (q (q (w 0x2a3622e800b151a 0x2a4e36787f10d21 0x16dc54ac9970d21 0x916122832a952f) (w 0x142a54cc7db0ec5 0x1fcc3ac4a9b8b06 0x1e414547598eee 0x2a7e1aa8328953b)) (q (w 0xdde1bb838b0541 0x1b2a550c9cd0d59 0x19dc2f046cb8d9a 0x1b3c3bb87b109e6) (w 0x1ec608383288d9b 0x28c2551c1071461 0xed44c24aa58232 0x1fbc40085b10d22)))) (q (q (q (w 0x1e1436b86d10f3a 0x19fc273850b0f02 0x3e427a43b58a7e 0x12f433646d78a82) (w 0x2aa633f8690954f 0xf42555c9970b6d 0x277c2d84aad8742 0x23c41f588e893bf)) (q (w 0x2ac64eb85b0955f 0x199254aca950b61 0x16c2559c66d056e 0x2acc3234ab59396) (w 0x1e943ae4ab38cca 0x1bce36a86f28ebb 0xf541e9837f0745 0xfac2794ab783fe))) (q (q (w 0x2aee07888549573 0x13d255ec7790fe9 0x1fd43be86910ce6 0x1ca439586d10da6) (w 0x1b0c360800a8da3 0x13d44e08a9a8d83 0xb541e746c389ce 0x139433246d385ba)) (q (w 0x19b424386468e53 0x5f40e544878cce 0x23441f588d88e57 0x2afe38d87d08efb) (w 0x103a560c47d0d19 0x1b543884ac38076 0x1b5636a872c8e23 0xc9a396ca8f0525))))) (q (q (q (q (w 0x1d6c2db4a8f848e 0x2b1e1f285f0958b 0x13d238bc7170525 0x1d8c22e4ac9957a) (w 0x2b2e1b682a08ec7 0x2b362f2822d0649 0xdce1c283730541 0x1a42567c8f710ae)) (q (w 0x1ddc3f884f30ce6 0x19dc56646cf8d9e 0x2b3601b83288fe3 0x2aea568c2b90651) (w 0x7ac42b4abb81ea 0x19d43564ad383ee 0x1bc64ea86f095ab 0x1aee35e86bb0015))) (q (q (w 0xf3235ec3a71119 0x150427a4ad7874e 0x2b6e2a085b095b3 0xed256ec1eb0b61) (w 0x1bc427a43b58b06 0x160c55a8a9a8de3 0x2b7e2738a9a956b 0x2322570c4090be1)) (q (w 0x392571c8bb0b06 0x2b9e0848ae582f6 0x2ba607c85410d85 0x34a575c1e710e5) (w 0x28bc36b4aed8102 0x13d2517c4e70a82 0x6c2515c5e31456 0x76c54a4aef8052)))) (q (q (q (w 0x13ca579c36715e3 0x8ac55f4af5955e 0x126c169867b0c9e 0x188415683590636) (w 0x1a442d686a9130a 0x1e7440087d90d1a 0x1ff43f187a50fde 0x1b0c3c087850f12)) (q (w 0x14fc33f84e715be 0xb7c06547d98b06 0x2afe16f80b68197 0x143a57bc08702dd) (w 0xd9c42b4af9824e 0x2bf61bc8aca95f7 0x2bb257fc2b9071d 0x7bc54a4aed861a))) (q (q (w 0x2c0e3fe87ae9603 0x2c162c983990d59 0x2684583cabd0d21 0x2c261b380f90a9a) (w 0x91619482451595 0x352565c2b10499 0x164c2884b0b83a6 0x19dc2fd4b0d8832)) (q (w 0xbe457e4b0f8a1e 0x1a72588c3d307a2 0x1bbc0a842b7856e 0xf4a589cb0d0ddf) (w 0xea61d48b1585f6 0x11c40c580b30399 0x14142af85570b72 0xec14d837b0a06))))))) (q (q (q (q (q (q (w 0x284c19582450652 0xc9a122c019041a 0x2ac06945b9959a 0x2c5e35b83d0959b) (w 0x13d258cc123042e 0x5dc5074b1b8a9a 0x1adc1e7417582ea 0x157c2ab8a40963b)) (q (w 0x144c20084ff089e 0x12c50985029483 0x2c7e2898a410802 0x50e007800d0285) (w 0x1eca3acc7590875 0x85c1c847b394e6 0xac458e4b2187a6 0x101c27f4b1d849a))) (q (q (w 0x16fc2dd899f049a 0xf441e681cf0562 0x2c6419445bb841a 0x4c006826115fa) (w 0x261c4e084f48b7f 0xdf44ba8afc9383 0x2c8e095887e9633 0x2c961b7837f0541)) (q (w 0xa82593c6f302a1 0xc1c1ea4b29860e 0x1bc637881509657 0x1a42596caaf09ed) (w 0x9341934ac99592 0x85c1ea4297852e 0x17fc13385e2965f 0x192c3268a0e9663)))) (q (q (q (w 0x2cd635b86d29667 0x17fa59bc4010a05 0x137422b4b398cee 0x5bc016832a9677) (w 0xe945924b3d8226 0x2ab259fc3d307aa 0xc1c17d82a1164a 0xbec57e4b41967e)) (q (w 0x2cae1bc8b2a9687 0x2d162b284d50ba5 0x1fea5a3cabd0d25 0x267c43a49bf937e) (w 0x1efa4cfc8cf11be 0x12f452747bf8fa6 0x2d2603e8a7e949f 0x26a25a5c09f02e9))) (q (q (w 0x22325a6c3670a9a 0x2d3e4a8897b0b26 0x5a23dac7d30f69 0x2bfa5a8c16d0056) (w 0x2bfe1958329069a 0xe8c5a9c2d507a5 0xe8a5aac37915fa 0x2d5e1e883d5060a)) (q (w 0xbe45acc0ab05d1 0xde457e8b550746 0x14bc34f4b5596ae 0xe945944b5b89e6) (w 0x2ca61e883d50742 0x121c3fe864914b1 0x19f435b82fb0fba 0x211430e85d50832))))) (q (q (q (q (w 0xde4132842d107e 0x20cc1be884915fa 0x296630885d90672 0x19f43488a730fc1) (w 0x199a5aec67f14e7 0xcac28285e70d6e 0xb8413082d51426 0x4fc1224b5f9072)) (q (w 0x14442c9882d0282 0x210c5af8335024e 0x1a3c52c84190c5a 0x144c3fa87811076) (w 0x1f7441e87e30ffa 0x19f4297854d0fc2 0x211441f860d16ba 0xd5441c884d0cfe))) (q (q (w 0x2bf41d2837b1056 0x20cc1be884b1092 0x264c3ee42458672 0x106433e85110fc3) (w 0x179413385fc94b3 0x1ff43f187af0f7a 0x192435487fb1002 0x210c2ea82fb05d2)) (q (w 0x164c52c883b0802 0xf940a08051105a 0x20e428084ff1426 0x20fc33f83391066) (w 0xcd409388450c1a 0x14bc5ae4267874a 0x183442582670ff7 0x15345ae4267908a)))) (q (q (q (w 0x284c3fd850096bf 0x2d7c41e826704c2 0x20cc41c88450c1a 0x20ac1aa884b0672) (w 0xdf44248afd06f6 0x213412283391066 0x99e4dd867c848b 0x26ee33e87e10a19)) (q (w 0x2c7c41e8a1389ce 0x212441c8a591076 0x15c4168593024e 0x9343068b1f8282) (w 0x2134422883f0032 0x16e419480e1064e 0xa541d28b35066a 0xce4419883904ca))) (q (q (w 0x15842b38122966b 0x3400986b50d3e 0x2d8e1d082a096c3 0xcd25b2c17d06a5) (w 0x91c15083a1163e 0x99c3564b1f9092 0x8341c9882d0b26 0xac435b83d5079e)) (q (w 0x212c33f8b1f049a 0xc9c194883f16c2 0x2cd419c883304ca 0xf5258fc60d001a) (w 0x2c7c4224b618d6e 0x16e45418328963f 0x99c4c24a83866a 0x212c35a869c96cf)))))) (q (q (q (q (q (w 0xaf4306859316ce 0xa841938845107e 0xe4c1d383a1105a 0x20e44268b1f1506) (w 0x2cd419c88331092 0x2da61f285e4963f 0x2dae122832f163d 0x2db6015802d0649)) (q (w 0x1e043dc8b390a15 0x106433e87dd0ffa 0x2c74520883b0f73 0x213441f882d0b26) (w 0x211430685bf0b76 0x154029804d00b2 0xc9c194803704c6 0x2cd458f825116d6))) (q (q (w 0x20d419c8833048a 0xd0c13288391092 0x19f452384f4848b 0x16fe10e8b168b77) (w 0x25b44bc860d16bd 0x2bf458c894110d6 0x87435b83d305aa 0x16fc08b837b06aa)) (q (w 0x184c306892c8b7f 0x291e35b83d29483 0x1c3c3e987e50cf9 0x146402e8a4104da) (w 0x94410e816902ca 0x16fc1958333045a 0x1c3e1588b608b7f 0x25d23e9c63b0d39)))) (q (q (q (w 0xac415086290d3a 0x2c5e58c832707aa 0x252a58ec59316cd 0x16fa58fc93d09ce) (w 0x139c4a9432f865e 0x1c3c19345bf928a 0xe94387c2a115fa 0x254259ac94f0742)) (q (w 0xd541be886116be 0x4f40aa8a831322 0x184c541cb35066a 0x169449b890713a6) (w 0x2d8628a85bf043a 0x4ec43f859314b1 0x282a5b5c335024e 0xca45b38b170d6a))) (q (q (w 0xe9443f8afd0b26 0x2dac1c983a70742 0x25044e88613163e 0x16942df8b6109ce) (w 0x282e28a821d062e 0x8745b0c6b7162d 0x213a5b7c3a50742 0xca4073810f1636)) (q (w 0x222c3f98afd0eee 0x19f42c987df10fe 0xe4c28a8b6f16ce 0x146452083a5074e) (w 0x2dbc4bc870e96df 0x1c3e10e83a1074a 0xfac3fe87af0bc9 0x143c4b487810baa))))) (q (q (q (q (w 0x25c453784190492 0x8b40938945126a 0x2c0c3c04b6f9482 0xfac2878b038bca) (w 0x21725b8c5d50832 0x2dce5b8893316be 0x49c5b98b6b13a1 0x2d7c4324b6b866a)) (q (w 0x24f25b9c93b12ce 0x2dd64b7886716be 0x247c42d8b5f1205 0x2dac5b9824914d2) (w 0xcd45208b6f16ea 0x26441aa837d045a 0xcd40aa83290656 0x146428a85a50e1e))) (q (q (w 0x28a2387c32f1416 0x2a0c4a94a0b85ae 0x24dc48389d30c26 0x8742d285150e1e) (w 0x241c534470f865e 0x28a459a83349453 0x1ad44b74a83843a 0x164c5208b67162e)) (q (w 0x244c4b888871316 0xe841d38393043a 0x1ad458b4b35874a 0x2c5e1d283a10d12) (w 0x2d861d283a116c1 0x213c3f987771635 0x2d9c33e85930fbe 0x2c7443f4b6b89ce)))) (q (q (q (w 0xe9c1c98b6116d6 0x5a408b810f01ce 0x1f7c33e4b61843a 0x2dce52b8b1a96df) (w 0x25142df897b10de 0x45c59a860d16c2 0x5b4073810f0206 0x2c5c59e8a8302d2)) (q (w 0x140a198c331043a 0x284c48145bf822e 0x244c2c9860d0b7e 0x29bc53483e110f6) (w 0xcc419a81270276 0xcc610e8b3d1506 0x284a43dc3c91599 0x13743364a838b26))) (q (q (w 0x124c04e4b178c2a 0x1b2e365800a8927 0x67c0d0808f02e9 0xe84505417583ae) (w 0xcbe1978330966b 0x4ec4458a83129d 0x1c3c1974331824e 0x2d3c5098950865f)) (q (w 0x2bf2387c1270276 0x2d861ea83d3074a 0x45c5bacb5f1281 0x25d459e8a6902d2) (w 0xdec48d897910d6 0xf545b0835506fa 0x9ac17586b7043a 0x2dd44ba4b77865e)))))))) (q (q (q (q (q (q (q (w 0xdf41bd897910d6 0x2dd61ea8b6106aa 0x2dd25bcc59310fd 0x8745bb85150d6e) (w 0x9ae197826b05d6 0x932197c3991351 0x15343484b75805a 0x2dee124832a96ef)) (q (w 0x6fa5bec67f160d 0x1be427b84f30326 0x1e143fe87e30eea 0x139c1f5850d0f02) (w 0x1e162b085008df3 0x6402780490975 0x62423880e50ca6 0x15942ac85c50b7a))) (q (q (w 0x934024c63b0d36 0x81c0b5832b005a 0x2cc22dec2a10426 0x1ff43d287af0f82) (w 0x175430487810f12 0x1f06321869c8f13 0x1f04598c7d30499 0x140c4754b7f864e)) (q (w 0x2e061aa885716be 0x23e43c28a1311d5 0x49c195803b1702 0x164c5bd88f10c22) (w 0x17f25c0c32911da 0x2e0447d4b838baa 0x29a409d88770426 0x9ac473813d1346)))) (q (q (q (w 0x239c5348b3d067e 0xe3a5c0c26b067e 0x13419a834d0b7a 0x2dce2738b728b7b) (w 0x239c1ba80490541 0x934109820711ee 0xae4132816b005a 0x392024c3290656)) (q (w 0x84c024838f069e 0x126194832b0572 0xb402485bd0031 0x5ac19583290572) (w 0x84c47388f704ca 0x18ec3c488f08093 0x13d4297869b0c5a 0x142c3c087fd0eea))) (q (q (w 0x164c273805b0826 0xcd447988ed05c6 0x2dfa15cc33f04c2 0x23dc13282b91522) (w 0x23ca15cc33f10ee 0x2dcc47645bd8c1a 0x23ac15c88f90b7a 0x44c08b815d1346)) (q (w 0x2e04473804901ce 0xcfc1098857040e 0x2b44195404984d6 0xcfc02488fa8573) (w 0x18ec2f9404984d6 0x164c4e783e5155e 0xc8c54883ad10ee 0x23cc20c80e711ee))))) (q (q (q (q (w 0x23e22f9cb7f11d2 0x23b42f9878996e6 0x23a419a861311f6 0x215c4c588eb009a) (w 0x43c08181171346 0x5a40b68b5101ce 0xcfc4738b810092 0x1402024c26b04ca)) (q (w 0x284c4758b3d0b8e 0x2dec2c988f10c22 0x29a443b89a311da 0x239c093813b027a) (w 0x268e35888f88be7 0x23cc475860d16be 0x215c19483550a02 0x17cc0b482130b8e))) (q (q (w 0x18345b989a28be7 0x43c42b80e711e6 0x23b42f9811711d6 0x124135833f11f6) (w 0xd8c2a6832e8093 0x2b4620c88f28be7 0x1d0a5bfc5c702dd 0x20141dc87438e8a)) (q (w 0x2e161cc83b89703 0xcac1168b7111e5 0x5545348b7b11e2 0x2dc627388e7024e) (w 0xeb419a82df039d 0x164c43b8207170f 0xb5419a4b898af6 0x2e363ee867c9717)))) (q (q (q (w 0x142c5c7c7810ffa 0x23cc20c8b891723 0x139c47b83291522 0x23ac476861316e2) (w 0x1242d289e70a2a 0x2b442854b9384d6 0x2b3a5c4cb89172b 0x2e24194835516be)) (q (w 0x19f43ee87fd0f02 0x2dc42738b9311f2 0x145447588ed0c26 0x9ac02485a513ce) (w 0x2a44358869e9727 0x1e0427a8b890a5e 0x1f743f987fd0eee 0x139c47b867d0fbe))) (q (q (w 0x23ac476861316e2 0x9ac2d289e70a2a 0x1e240248b9301ce 0x2e4c073810f10ae) (w 0x184c476851511d6 0x12413585a513ce 0x1dde2ea85fe8093 0x12447d47818832)) (q (w 0x1704335404984d6 0x1a64335426b8d36 0x2c14542850c8b83 0x1223c4c67f0b26) (w 0x2c744164049867e 0x2e2620c843696e3 0x932024c0490489 0xcac28182458802)))))) (q (q (q (q (q (w 0x8341d183d29727 0x1ef63f187bc972f 0x2c6a024c33f0091 0xe9458a47e389ce) (w 0x2c561c083710542 0x169451c88cb0d6a 0x12419c88df067e 0x4ec54188749733)) (q (w 0xb5c16a8335024e 0x2d7c42a8b3f164a 0x141a5cdc35511be 0x4540b7802f0ff6) (w 0x1732534c8cf14d2 0xe4c2978b670af6 0x64026833516ba 0x5a40b68b51020a))) (q (q (w 0x234c28a88cf14d2 0x2e6e35b8b9a973b 0x26044c5804d0119 0x5b45a88335020a) (w 0x14541df8a6902d2 0x18345cd88d3173a 0x2e6447088e311b6 0x169451c88cb04ca)) (q (w 0x12419c88cf067e 0xdc4150498186aa 0x260446a498b8702 0x232a4c0c0490672) (w 0xcfc2d28a391652 0x2604024833911be 0xce419f88cb0d6e 0x3e458d49818092)))) (q (q (q (w 0xa5414d839094d3 0xe945c583d29733 0x270627389c09717 0x140a5cdc2fb1315) (w 0xe9c19a4b9d805e 0x19fc5c08b04973f 0x1d1437d4b818732 0x2e8609d81688df7)) (q (w 0x2e8e19c83431065 0x2c12024c0491302 0x104c22749818cfe 0x2e9609381570a1e) (w 0xfdc22e8a990e91 0x14542b089bc9533 0x2d845a18b28974f 0x2d861be83289687))) (q (q (w 0x2ea649983eb12cd 0x9325d5c5931309 0x2afa5d6c0330576 0x18ac32a4baf80a6) (w 0x10ae1f1842a8cab 0x1042213c3e3084d 0xf84205441187c2 0x10361f0840c8817)) (q (w 0x10a2207c3e1081d 0x18a4323442987c6 0x294e3158a528c8f 0x2642561c3e11585) (w 0x188431a4bb1821e 0x18e631086388c6b 0x96231bc6210c6d 0x8a418a4259844e))))) (q (q (q (q (w 0xfe61ec83f8862b 0x10821fbc3d907ed 0xf6c211442187b6 0x8de11282368847) (w 0xfd2328c6230ca1 0x188c32743f587b2 0x175e31285d68c9f 0x1e0250ec1411439)) (q (w 0x4ac58647818c0e 0xade1c382b6961b 0x2952533c30314cd 0x8245ab4a5587c2) (w 0x33e23680ce96af 0x2bca252c58f0949 0x188c5994af38a8e 0x2d561048b549667))) (q (q (w 0x2a054c0150151 0x1afc00546c78d8e 0x2e362800a8d7f 0xa4a06fc6dd01bd) (w 0x1c5414946c58e26 0xabe38e82ae8527 0xc5236ec7210629 0x1c9418a47138e46)) (q (w 0x1c563af845c862b 0x117238ec76108b9 0x1d9c22e47218eca 0x11763b4845c8e47) (w 0x149a253c76b094d 0x1e3c29347258f1a 0x149e3c885268ebf 0x175a3b0c7a90bad)))) (q (q (q (w 0x1eac2eb47658f5a 0x19ee3eb867a8baf 0x1c92253c7fd094d 0x1fcc3af47258ffa) (w 0x19ee3f9867a8ebf 0x1bda06fc7a501bd 0x1d1436d46f78e8a 0xabe3a282ae8db7)) (q (w 0x1d3a381c7eb0e05 0x1fac36247458fd6 0x1c563f587148d8b 0x1afa3a7c7ed0f29) (w 0x1fb414946bf8fda 0x1c763f6871c8527 0x1bfa370c7db0dc1 0x1f6c38346ff8fb6))) (q (q (w 0x1cce3ed87328e0f 0x1d4a3a4c7db0e91 0x1f6c3b047538fb6 0x1d9e3e687ca8ec3) (w 0x1c82005c7cd0015 0x1e6c3a547218f9a 0x1da63cd87708e97 0x1c8a363c79b0d8d)) (q (w 0x1d0436c47238f36 0x1c063a087008db3 0x1c3237ac7410de9 0x1d04371470d8e82) (w 0x1ce63a087388dc7 0x6218ac7410629 0x119c00c47419236 0xf861f0801888cf))))))) (q (q (q (q (q (q (w 0x623b5c8990031 0xf5c00c47719232 0xf8e1f1801887af 0x62230c4610031) (w 0x22d400c446d88da 0x1e3e48780188f1b 0x623c8c8ff0031 0x239c00c47959206)) (q (w 0x1e9648f80188f37 0x623d4c9230031 0x244c00c47ab920e 0x1f2e41c80188f5b) (w 0x623e6c90b0031 0x205c00c47d7919e 0x6642d80188fb7 0x11c200bc01708e1))) (q (q (w 0x5423840118022 0x11c61158764802b 0x1d822ebc22b0bad 0x118c06747618456) (w 0x1d963058a58819f 0x1e6a054c00d0151 0x115a3f5c13d026e 0x1fb626e86150802)) (q (w 0x1fce19582b916e9 0x185426e840508ad 0x4f409b83e08ffb 0x20e6120832a902f) (w 0x216e08281150f19 0x226626e861b08a9 0x1884153847d141d 0x236a45ac5e30bca)))) (q (q (q (w 0x239e46888cf8832 0x1444276841b0d81 0x163439148ff8a1a 0xfac49a49038b22) (w 0xf8c229490792d2 0x242e09b813d102e 0x25a2487c23f0655 0x21f2489c9350c1e)) (q (w 0x249248cc8850c1e 0x236248dc93b0c1e 0x24ca48fc8d10c1e 0x70a491c9670c1e) (w 0x70c05081bf1696 0x4f409b878c8387 0x4f409b87d694b3 0xbe41828b629697))) (q (q (w 0xf4a5bac3d507a2 0x262c17c8bb3874a 0xf942824b7596ea 0xa5c01b8326976b) (w 0xadc16b82a1052f 0x2ede5b083d507a2 0x2eb61928bad0361 0x1fc25dcc22d0bc9)) (q (w 0x263427c84f301ce 0xdf45db47f193aa 0xa5e14b8328976f 0x2eee18282f90541) (w 0x292a5dec3930799 0x27342d84a4b8afe 0x14c42bf8a4b177f 0x275407384f69783))))) (q (q (q (q (w 0x2f1629884f29787 0x14c45e3c57f0b61 0x2f2e1d3888e9793 0x27544d2898909e9) (w 0x2f362d8879f0f3a 0x2f1a5e7c5db0fa9 0xc1404e4bc78a6a 0x123404e4305891a)) (q (w 0x42c08f83d697a3 0x15b408e850097a7 0x2f5e2b489e497ab 0x4400a80170f35) (w 0x2f6e04980d497b3 0x2f76350852f09e9 0x228a5efc39b0d59 0x2f86112822b0bc6))) (q (q (w 0x10325f1c73706d5 0x1a0c3484be5806a 0x13ca5f4c35b17cf 0x1aba5f5c3dd07b2) (w 0x18e2165c2cb059a 0x2fb631087150f86 0x1c543b642a7854e 0x1d325f7c4c90edb)) (q (w 0xf6401283f50d96 0x2d661d68b588e9b 0x2a425f8c6250bc5 0x19ea5f9c62b05c2) (w 0xfc43664bf58baa 0xd5c5f346cd8c5e 0x2fde02285fe97cf 0xb2616682c91705)))) (q (q (q (w 0x17ea166c7b50fc9 0x21b25fcc49d0946 0x2fda5fdc37d06f6 0x17542f04bf78086) (w 0x2ffe25f876297fb 0x25ec600c37d064d 0xa9e23f82a69807 0x301631386230d51)) (q (w 0x301e1ca86870d59 0x1d32604c6b311f5 0x30244bd474d89e2 0x302e23f85e09813) (w 0x2fda606c4e10cd1 0x13842284c0f8baa 0x304e03584389823 0xf825f8c62117e1))) (q (q (w 0x17543ea4c158076 0x3066321824c982f 0x2d8435980370d46 0xec2084c1b9802) (w 0x307e08f87a4983b 0x10ec610c75d0fcd 0x30962bd8b669847 0x20a25ecc8f717b1)) (q (w 0x12242bb4c27861e 0x1efc3f24c298a06 0x1f9626980d08f7f 0x30ae39187c50c6d) (w 0x1f443274c2d855a 0x1cb61b0872c985f 0x5c00880150f55 0xc3c0694c31929e)))))) (q (q (q (q (q (w 0x30d61d283ce9867 0x10ea61bc3a7079d 0x2e4a3adc5b50eb6 0x30e64d6810b0572) (w 0x16da61dc3fb089d 0xeac1504a899512 0x30fe1f78436987b 0xdec620c11d0651)) (q (w 0x1a343d985e09887 0xf3a3d9c62f08e6 0x12242064c458726 0x42c623c5010a06) (w 0x1774346400f801e 0x17764ea899509e6 0x25ea5dfcbbf1309 0x1f02624c88d0b12))) (q (q (w 0x16c2625c2a11522 0x19fc54a42a7854e 0x1032627c589189b 0x15fc3b14c518022) (w 0x13a45e24c538b0e 0x2c441728afc978b 0x2c461048b5716aa 0xa825aac53f0b61)) (q (w 0x1b3a5abc30705f6 0x62367c7f106aa 0xf523f8c11d023e 0x10442294c55861e) (w 0x42c3f84a27944e 0x1154017844c8fe3 0x3166085850298af 0x16c462dc9d709e9)))) (q (q (q (w 0x317e3d185b098bb 0x27362d889cd0d51 0x342630c67f0d51 0xca2631c2fd0156) (w 0xc9a632c11d06e6 0x306634e85b91832 0x319e1f4862f0bc1 0x16d2634cbeb1201)) (q (w 0x11c2104bf997f2 0x1d2e3a587c4808f 0x31ae24d84970bf5 0x1f1c3284bf997f2) (w 0x31be116832a98db 0xf6c1ec843511f9 0x8de155823698e3 0x31ce1f980f309f1))) (q (q (w 0x19f2539c67314e5 0x16c463ac7a1148a 0x31e61ae868e98ef 0x15d62bc84630ae9) (w 0x22dc5bd85171725 0x181430582b9117e 0x22ea2bcc1170cfa 0x1e8c3f34c7b8b0a)) (q (w 0x22e263fc5b118fb 0xd12640c4e70af2 0x1cd41aa88c7065e 0x17ac36383290c76) (w 0x13d41f2802501ce 0xc5c459889109e6 0x320e0878a308e6b 0x14fc2a088c710a6))))) (q (q (q (q (w 0x181445c88bf0e6a 0x1de433e85790c06 0x2304640812f0262 0x1cd6522812b1062) (w 0x321620085170a05 0x231c0f585471331 0x18b431d8ae310a6 0x100445885eb1886)) (q (w 0x20c445f88b70682 0x19cc64086050c16 0x19f430184e71172 0x321e37481329903) (w 0x13d401280d90016 0x5142bc88b909e6 0x15e646088b31122 0x32260fa84c70b69))) (q (q (w 0x34406980290139 0x322e3e98c188053 0x7c456d4c8d8d62 0x280c64688bd191f) (w 0x1f9c3d183170652 0x25f2646cc8310a6 0x1aa44608c918ce6 0x203c17e86690c92)) (q (w 0x93426385e90bce 0x145c01d88b71176 0x14bc25e89bd0a0a 0x26944c985b10b6a) (w 0xcac3f387a30fba 0x231464683871522 0x7c456d8a031172 0x1f9c3d18c8310a6)))) (q (q (q (w 0xfc459945e9862e 0x18b42f185e1054a 0x137458b866b117e 0x142c20c85f5116e) (w 0x1a141dc82eb1176 0x224433886730d4a 0x26343f487431166 0x269460389930fbe)) (q (w 0x22e464683550fba 0xa9632486b1174e 0x14645a280170315 0x71c45b859b0b32) (w 0x142c16f8419039e 0x81c09d84e7066a 0xe4c1cc88731176 0x26944c982a50d5a))) (q (q (w 0x2a441ba8c830fba 0x2e9c45c88c5191a 0x180c33642a58d62 0x2fcc16a84dd0bfa) (w 0x106419a88b704a2 0x142c09386710726 0x139c4c386a90d5e 0x1ac45d388b9054a)) (q (w 0x1f744d28a491326 0x22ec46088c51522 0x49c19a42a5991a 0xca25f9c251168b) (w 0x12c42154c8d821e 0x16ee27385ba9927 0x23141d2898b1651 0x325e039878c992b))))))))) (q (q (q (q (q (q (q (q (w 0x32660b4816d0206 0x326e4578b3d14b2 0x1ad464a4c9d866e 0x325628c8c9d1162) (w 0x5a40b68101192d 0x22ea64bcb4914b2 0x1cc42d88b9169a 0x325c429816902da)) (q (w 0x2d3408a88b8993f 0x296403e88bb02de 0x232464b8853193e 0x44c0b74b4d8726) (w 0x326664c8c9f80fa 0x32544638b4d1935 0x29625a6c8730a32 0x14640b4816f00fa))) (q (q (w 0x326e28c8c9a992b 0x22e42c9854d1381 0x49c52c81151176 0x2e6453e4ca181ce) (w 0x5b419a807304c6 0x325c42988c91942 0x326c18b83371162 0x2d3443985190d12)) (q (w 0x2e6c1e94b99992a 0x327445886b507a2 0x23145a68b99118e 0x12dc55f4b4d8a32) (w 0xe9c0e383350396 0x1e3419b80e31162 0x32640398083115e 0x4ec5a8816902da)))) (q (q (q (w 0x2d3628c8b4d157f 0x141c4648a831171 0x1a24323866b0b8e 0x1ac42e085c88b8f) (w 0x12c425985c7118e 0x113c301842b08be 0x22ec17584dd08ae 0x23243a18b848b83)) (q (w 0xd5426e8ba50f16 0x2dec195803b0b82 0x55c15c832914b2 0x21cc10e88b1024e) (w 0x22e427381d3040e 0x54c09e85190f0a 0x2e0446445c79176 0xd542e085c7118e))) (q (q (w 0xca45bd88bb0076 0x4f40ab832b0572 0x22c4093815314b2 0x74c1038873043a) (w 0x14bc4de41578a32 0x22ec2f9832f1172 0x22c42e0c8c906c6 0x21cc1098853043a)) (q (w 0x171e4578519040e 0x22fc31d86b10d39 0x29325c2c67d0c0a 0x181419a88bf05ca) (w 0x1e3433e82610c06 0x293645781030226 0x18ec5ccc6b10d35 0x3940c485591737))))) (q (q (q (q (w 0x1f403987f30f1a 0x2a441ba8a4d02d6 0x22ec2c982a5170a 0x87445888c51182) (w 0x74c10388730426 0x231c45781570a32 0x22c419b88c90b8e 0x1be20abcb4d043a)) (q (w 0xa9433e45c78b26 0x230445d860b0b26 0x87443988b11192 0x19f2526c1d3040e) (w 0x2e164608b4d8c16 0x23242c982a5854a 0x27245018168974b 0x1a8429785ba992b))) (q (q (w 0x230419382bd0c16 0xeb41d58a910542 0x30f264cc8c5066a 0x15ec45f81cf048e) (w 0x264c524850b0eee 0x1064305867d0fba 0x14c54888c1064e 0x1e3464c825104c2)) (q (w 0x231407381030226 0xc5c5268c9509ce 0x15ec5c34c3d8b4a 0x30f419482a51522) (w 0x23244628ba510e6 0x142a152ca4d1176 0x1f740e789930af6 0x203c33e83ad0156)))) (q (q (q (w 0x7b4305841910e6 0x2a4442988c103b2 0x139c46283291462 0xc5c5268c951176) (w 0x21ca5d2c2a50b4a 0x43c61e885303b2 0x22dc45d82a5174a 0x1ad45a142a582ae)) (q (w 0xa944584ba5918a 0x55c45b8a4d174a 0x7641cc85c6854b 0x214c45f88b11192) (w 0x2dec45d8b611392 0x21cc0898b3d154a 0xa94093813b14b2 0x55c45b85a5149a))) (q (q (w 0x171e31d869a854b 0xe9c5c5898b07a1 0x2c545944a4d8276 0x22c410e86b5162b) (w 0x231415288af066e 0x15345ae88c8854b 0x30f630588c0974b 0x55c45b8c99974a)) (q (w 0x214c10e88b106c6 0x326e15288c70426 0x21cc19b85c1115d 0x214c10e88b1040e) (w 0x272415288c70426 0x5ba2e0c5a51936 0x326e4578a030fe6 0x49c45d8a831191)))))) (q (q (q (q (q (w 0x2e94429810f02d2 0x296264ec8b70c1e 0x43c0b4816f16da 0x32861aa836310a6) (w 0x214c439810f1741 0x326c6508ba5193a 0x22dc45f860f115e 0x4ec3f98164974b)) (q (w 0x21cc4c088c89937 0x269427b80e71936 0x19f43ef87dd13aa 0x272445d83eb09ce) (w 0x169445f860f174a 0x21ca5d2c8af116e 0x142c4c0857b170e 0x19f43ee8993134a))) (q (q (w 0x230427384190c16 0xdcc64a88c91176 0x43c5bd832914b2 0x325645785a5118a) (w 0x59414d804d04c5 0x2bfc52c838f066a 0x32765bd82b90652 0xd8c64e8c991405)) (q (w 0x22bc5d28c9510a6 0x231c0ab88b7066e 0x280e1d885c1054a 0x2cf60b48b3d14b1) (w 0x43445d8b7310a5 0xa94463816d14b2 0x214a5d2c0e70b82 0x2e2c59288af1612)))) (q (q (q (w 0x19fc4628b291686 0x30f445b4b098d6e 0x2e9464cc157192b 0x29625d2c5c102de) (w 0x5b45d288b9022a 0x21ca5d2c5c102de 0x2c240938a830276 0x23245d289c91176)) (q (w 0xa9446385a51932 0x2a0e50188b10b82 0x22c42e0815b1611 0xa944638a831406) (w 0x1e340268b9e9613 0x231c5b988530202 0x2a0c50188b1054a 0x2c240b480e716a2))) (q (q (w 0xd5453c4b098b82 0x2c2609d8b08974b 0x264c28584191181 0x164c273867d0fba) (w 0x55c45b8b0910e6 0x18f43374b099176 0x22dc61e8b089933 0x10e2584c8c902ae)) (q (w 0xd5420c8b5d149e 0x1f9c3ae8b291182 0x1742e088c50cfa 0x169458489c91506) (w 0x22dc46482a5118e 0x280c45886b702ae 0x22ec0ab88b7187a 0xa9636a832082af))))) (q (q (q (q (w 0x23042e0c4191515 0x203c0f784c715c6 0x174039806d116e 0x45452c88bb02da) (w 0x22f4088885310b6 0x1cc45b8c3d02ae 0x45442d8a5902da 0x5bc5ce8a589393)) (q (w 0x16ca4e4c9c902d2 0x19cc28645b3932e 0x16c44e5850c932f 0x293e20c89de9407) (w 0x1a6c2ea862d0bc1 0xf9420086b3117e 0x131c27f88c7116e 0x16c42da852f0a8e))) (q (q (w 0x1f7c3f3898d0f46 0x2a0e63d88c10cfa 0x2a0a545c54718ed 0x84442981d30c06) (w 0x8144398219101e 0x162433f8af29613 0x114c02c8334993b 0x140c0ae815310b6)) (q (w 0x181445b88bf0802 0x74c54188c10c16 0x864407821110a6 0x2c2442dc20510e6) (w 0x19fc54987fe9507 0x2a4e2a38367130a 0x1f0654987c1118d 0x1f02650c6430d45)))) (q (q (q (w 0xe8415088c90b12 0x2a0c1c983bd074a 0x214c1028873118a 0x272419b88b10422) (w 0x216a3e0c157117a 0x22c458487c1078a 0x55c45e89c9066e 0x29a43398af2878b)) (q (w 0x844102885310e6 0x216e3398a948f83 0x1e7c4ea8a6906ce 0x19f24e4c53f0b62) (w 0x139c28584f30862 0x214c64b88b71176 0x264c52287c11392 0x1e7c3ce87a113aa))) (q (q (w 0x2e82218c53f0b62 0x161427a887301ce 0x21ca3e0c8bb09ce 0x2c261028a8398f6) (w 0x2a0a3e0c53f0f82 0x131c45b8b09157e 0x1f044ea879f0b6e 0x55c45e853f0862)) (q (w 0x22ea3e0c3c51172 0x275436b8a8389ce 0x8444298adb0f3e 0x2c5255fc8bd15c6) (w 0x231c55f8b098d66 0x22e40ab88c50f82 0x1acc5ba47c1878a 0x10c255fc219118a))))))) (q (q (q (q (q (q (w 0x203c55f88c715c6 0x22e40ab88bd0f82 0x1dc0b74431878a 0x214c407810d0f83) (w 0x4ec43981db03ca 0x71a55fc1d314b2 0x21cc40782630156 0x38c42981db03de)) (q (w 0xcd4026878d0202 0x2afc0b6816916a2 0x55c45e843103a6 0x2a5418e8bcc8863) (w 0x1e325d0c67f0a7e 0x2d44407806d0202 0x2afc0f2816d02d2 0x32745d0885303a6))) (q (q (w 0xe9c43985890726 0x55c45e83c51172 0x2c225d0c4311192 0x15045e64c97918a) (w 0x84442980f91947 0x4340d84ca583a6 0x231c6528c96994f 0x232443985891742)) (q (w 0x22f42188393074e 0xf161e288b902ae 0xf161e283371161 0x21cc27385851405) (w 0x49c09d8abf1176 0x43c3f9816a8863 0x1e3255fc3c5115e 0x231a5d0c04b16da)))) (q (q (q (w 0x2afc51884310a7e 0x43c45c8157117a 0x296255fc3c5115e 0xf14457810f16f6) (w 0x313c4644abf957e 0xca446383550a7e 0x5a40fe88731462 0x55c45e81f9157e)) (q (w 0x2ec4458810f1172 0x2cf255fc3c5115e 0x43c55f880f041e 0x1e3255fc3c5115e) (w 0x5bc09a813900ee 0x5b259ec20302d2 0x1b41018c978272 0x44c081878c994b))) (q (q (w 0x15e259ecca5167a 0x1e8402289d5148a 0x2b6c4ef8a030f3e 0x150445d8ae309ce) (w 0x1cd450145798366 0x22ec56d84e70f42 0x15e44398c7b1192 0x22e42a083c5115e)) (q (w 0x214c0ab88bd03e2 0x2cf44074579957e 0x2cf60ed81ef10e6 0x21cc45d8585130d) (w 0x21ca654c1270272 0x40c63d8169040a 0x1e341028b5098f7 0x31ee2c48c7b10e6))))) (q (q (q (q (w 0xd541be8aa9118d 0x44c5b6816a9957 0x1e34081832896db 0x1e7c4ca8cab16da) (w 0x2cf42a08c7b15b6 0x1e845228b8496db 0x22dc26385b7170b 0x5ac0368073101e)) (q (w 0x275454184f498f7 0x31ec0738adb0f3e 0x2b8c2a08b3d16da 0x22e42a084311192) (w 0x2afc42985791162 0x55c45e83c5115e 0x17a46408a4e8863 0x232445d8ae31182))) (q (q (w 0x2e4c59e88b1116e 0x14bc429837d0076 0x2f54194832b0572 0x55c45e85bf137a) (w 0xf144578431022e 0x293e08b83288af3 0x2a0e0b4804b02dd 0x2324460860b16b9)) (q (w 0xec5c988b7157f 0xcac15c852f06aa 0x45c2df89bd0652 0x231c1e288af0862) (w 0x100c12243c58af2 0x10c657188bc848b 0x19fc2ee457982ae 0x231c3598bb68bbb)))) (q (q (q (w 0x23144648a130bba 0x22fc273850d0f06 0x280c09d8aea8bbb 0x22e42738157117a) (w 0x49c1e288bb0a2e 0x92612485f095d7 0xf9450986030bba 0x14343c189d509e6)) (q (w 0x15e457588b109ce 0x145c45c8165024e 0x15e603e83c51176 0x17760a283b10689) (w 0x6cc575c4e10445 0x3f40c785dd0266 0x114437287310dbe 0x36430186bf0d76))) (q (q (w 0x13cc27a867d07ca 0x104c02289d5148a 0x16c44ef879f0f42 0x51445988911406) (w 0x22ec28b88b909ce 0x55c45e83c5062e 0x15e40e9807d0036 0x15e60ab88bd15c6)) (q (w 0x15044638a3110a5 0x22f42bc85dd8a7e 0xf1428b88b902ae 0x145c2ee88b88af3) (w 0x17760ab88bd078a 0xf9459ec4bd08a1 0x284c27985ad0c06 0x264c2c289d50f3a)))))) (q (q (q (q (q (w 0x15c65488730f06 0x1cc0b281270272 0x1d1c1fb4b6d89ce 0x2aac34a43f78d76) (w 0x2f5615c824c9557 0x2c044294c7b8656 0x231c1948bb106aa 0x20c33f880f16c2)) (q (w 0x59446388c915c6 0x2db43c6813716c2 0xf1445d85171172 0x17742bc8157117a) (w 0x13d401286be9603 0xd144ea873109e6 0x16c409781310f3e 0x81443985851406))) (q (q (w 0x22441d88b0103a6 0x22e427381451166 0xf1418b88bb0a2e 0x2c062ee8157117a) (w 0x3f40d9818f15d5 0x114437286df0266 0x36430186bf0d76 0x13d433e83e5004a)) (q (w 0x1144ea8a4509e6 0x277c3cf87a10826 0x22cc4488a030b62 0x58c0e984e7117a) (w 0x22ec28b88b9028a 0x4cc39a88c895d7 0x13d401286bf0dca 0x1e8402289d509e6)))) (q (q (q (w 0x280c2d889df0f3e 0x20c06b880f03f2 0x2bac5b681650f1a 0x2c044588a5915c6) (w 0x22cc44885790bba 0x145c45c84e7028a 0x22f41e283171176 0x2b8c2d8457982ae)) (q (w 0x13d44ea879f03e2 0x22f408788530a82 0x22e445d84e702ae 0xf142bc80e70a2e) (w 0x34c18280cc8bbb 0x203c4398451014a 0x104c0f781db097a 0x214c28585b10b5a))) (q (q (w 0x17744588ae3060b 0x1dd44ea89930f3e 0x15042dd84f50c06 0x43c08188530f1a) (w 0x39c0af81610226 0x139c0ab88bd0af2 0xf1445d85171172 0x15e616f826282bf)) (q (w 0x21cc1d38335038e 0x404071885303b6 0x2d5c1e645dd8f1a 0x9844f98b2502fa) (w 0x23141d3833500a6 0x2eec04b80d48dcb 0x29c19a83a10542 0x7944078c3300a6))))) (q (q (q (q (w 0x177418286e510e6 0x104c25e84510072 0x1e7c28585b10b5a 0x180c3ba89d51326) (w 0x5540b085bb09ea 0x22e427388c501ce 0x214a053c8bb0a2e 0x2d7407c88c70706)) (q (w 0x17c445f86050b76 0x29f412583551192 0x23044578263052a 0x1abc2fa867c860b) (w 0x1e743d089a5148a 0x21cc0f285b113be 0xcd41c983a71192 0x20c40788c1060a))) (q (q (w 0x29640b2844b088e 0x22ec0538b6d09ce 0x2ea182c5171172 0x35422882f9096a) (w 0x24c1f284bd019a 0x214c40784f30b5a 0x180c0f289d50f3a 0x21cc3c1899301f2)) (q (w 0x14344e08a031426 0x1f40b281270276 0x139c0538b6d060a 0x22bc45d85171172) (w 0x1e7c4ea86d6814f 0x74c10885b110a6 0x139c45e8431014e 0x22bc28b88b91176)))) (q (q (q (w 0xc1635983d0814f 0x231c42982111611 0x22c4053853f0a82 0x22e40af88af066e) (w 0x55c45e88c50a2e 0x2dc0e740a7878a 0x131c5c285b4816f 0x2c240e98219101e)) (q (w 0x2ce44be415f918a 0x264c5248251078b 0xe4c09387dd066a 0x182c5b387650cfa) (w 0x57c46344318832 0x22ec46488c10862 0x55c45e80a7116e 0x112e1aa8b5c82bf))) (q (q (w 0x55c45e8ae302bd 0x18dc22c864e82bf 0x13dc18f85e488b3 0x16d218fc9d5131a) (w 0x19f22eec1e70b0a 0x2304464860b0bd2 0x22f419b88af15c6 0x22c405388b702ae)) (q (w 0x10c4464415f82be 0x22dc45d8ae31182 0x22f40af88c7014e 0x42c3c640a782ae) (w 0xd04418415f823e 0x12f433545e9814e 0xcec62188ae8dcb 0x22e442980a71062)))))))) (q (q (q (q (q (q (q (w 0x16c239ac53f0a8e 0x322c4574a599542 0x1acc05388310676 0x317a53ec5e91162) (w 0x2614439880303c2 0x203a550c393074e 0x74c0fa83cd061e 0x200c3d185b115d7)) (q (w 0x29f446387351542 0x20c42f488b11192 0x2a845754803814e 0x232453e88c70e6a) (w 0x29c41885e91162 0x18dc302864e95d7 0xa5a580c4c50982 0x6ec0ce4b398bb2))) (q (q (w 0x120419480c501ce 0x203c5808b390c6e 0x22bc462830f16ae 0xb4c05388310676) (w 0x183c3058458818b 0x19a411084e1116e 0x63c17880c5079a 0xe7c1b586030366)) (q (w 0x1f1c39b87c30cfa 0x1b6c522871f0e76 0x1e8414986c50dee 0x18b415683490f4e) (w 0x2bac4cc8a950b62 0x261435482d30c92 0x19fc39a8aa11006 0x230c4488a7d118e)))) (q (q (q (w 0xcec2f488b10b4a 0x31605388311192 0x19fc39a81eb1529 0xdf41bd88c710a6) (w 0xcec45780c506aa 0x17a445880a71062 0xaac5f640c59192 0x1b2a0cec5e10bca)) (q (w 0x117447f8129025a 0x129425341bb8ec6 0x14443c385fa85e3 0x12061f58a2c88b3) (w 0xf32252c3411161 0x312253c2091776 0x1f8c45d40c595c6 0x20c41bd885301e2))) (q (q (w 0x1a443fa8779014e 0xdf446388c90cfe 0x2a0445f45e986aa 0x26b45c986050646) (w 0x2afc45b88c10a26 0x2d7430185e91172 0xde41aa80c5117a 0x17a6464837d118e)) (q (w 0x144c38fc40109fd 0x21cc1068b428e6b 0x19f43ee8993161a 0x31445e88c50c16) (w 0x29c41888c11176 0xe6c1558b328e6f 0x2eac2f285e10d52 0x21cc4c689a50b26))))) (q (q (q (q (w 0x19f40a087df0fba 0x9842ea8605066a 0x13fc3c688bf07ca 0x144c61c89ad0e6a) (w 0x22ec4608737116e 0x31445e88b31122 0x19fc4628afd074a 0x14ec2a7852f1192)) (q (w 0x231c2f4854d1172 0x1adc1bd885306fa 0x2c3a2f4c0c5117a 0x270239bc9931492) (w 0x153445d812b0b26 0x31435b88bc8ef3 0x29c3bc88308f0f 0x306446347799192))) (q (q (w 0x91c10b88530ef2 0x282c150887307aa 0x23141d283a70742 0xca407383270f0e) (w 0x31445e88b90bd2 0xcd416a82628ef3 0x85c091801301c2 0x16e43bc83d1079e)) (q (w 0x31445e80a70652 0xc9a3bcc7870bd2 0x23141e883d5166a 0x158435147878bd2) (w 0x200e26e866e8f1b 0x203e301860f116e 0x2d9c53ec5931175 0x22fc3c688c7101e)))) (q (q (q (w 0xe841508247057a 0xe4c1e08327074a 0x1de446485e9118a 0x22f43c3820d10e6) (w 0x2e8419a4247818a 0x1094150844f0da6 0x17140c3801506a6 0x144c12285570abe)) (q (w 0x4ac3b288b70e6a 0x93453e88bb1182 0x16e4158815f0216 0x20c446283270652) (w 0x85c3bc88c9014e 0x22f43c3820d10e6 0x17a412383cf018a 0x61e0ca81be82bf))) (q (q (w 0x31445e86b702bd 0x57e10f8b74818b 0x20c4062833b115d 0xe1454740c5814e) (w 0x6fe08c8b7a832b 0x31641880c50949 0x13ac50140a7814e 0x2d0a123c5330afa)) (q (w 0x242442c86b7042e 0xe1648b853f0a9a 0x19f4252c6051221 0xe1427989d50fbe) (w 0x243448e83d907ba 0xa0c12d8afc8bd3 0x180c1858241064e 0x1f7c33e8343014e)))))) (q (q (q (q (q (w 0xe142f484f313aa 0xf641ee8917123a 0x2d8a1c2c33b119a 0xc2c11c83cf186a) (w 0xdf46008343014e 0x233448b83850d66 0xe428043858676 0x1ec53f45e989fe)) (q (w 0x1de629f8bea8da7 0x73a3c3c583191d 0x76c501478d85ce 0x14544de480f8b0a) (w 0x46c201850694fb 0x243420088fc9543 0x2bae30885e4957f 0x10da580c2410649))) (q (q (w 0xb342f24b0f9842 0xf641188aea859b 0xe0c351423187be 0x2cd61858a7095d7) (w 0x31a259cc08702d5 0x242442c8b638a82 0x2db6480821d0422 0x5a2166c2cd0cf9)) (q (w 0x2040b24b75843a 0x12242814b858406 0x30a42804b938a02 0x308602488b29743) (w 0x174a614c1d30381 0xc343364c3389b2 0x322e08b88cc9903 0x2402654c0710511)))) (q (q (q (w 0xe144804cab939e 0x32be1d183cc995b 0x16c2658c07311f9 0x2332659c52f03a6) (w 0x8742e64cb58676 0x45c6554cb78d6a 0x13dc4804cab81ce 0x32ee185866e9973)) (q (w 0x141a65ec37d13f5 0x21e265fc1170802 0xb741e94cc1840e 0x2852661c2f70506) (w 0x2c3c33e4cc58d6a 0xf5a587c3d907b6 0x43c0b44cc7820a 0x331e08a8cc69993))) (q (q (w 0x199a665c0870fe5 0x1ec1eb4ccd895a 0x16142d84ccf80e2 0x32fe28b8cbe99a3) (w 0x2402669ca5709e5 0x45c65c4b6396c6 0x216410788149973 0x1e8c21a8adb098e)) (q (w 0xf6c33e87e70eba 0x22ca66ac1d307b2 0x20e266bc339199e 0x23346678cd98206) (w 0x336e19f83371166 0x3376484858510f1 0xcaa66fc5831241 0xcfc45982411956))))) (q (q (q (q (w 0xf6c19b88cd19be 0x2d8a655c90507b2 0x142c3c189d50b7e 0xf6c5d88cdf10b2) (w 0x2d8e484890507ba 0x24141ed8ae91241 0x337e66f890499c3 0x24741eb838315dd)) (q (w 0x1de402581370a5e 0x39c0b4816f09e6 0x338442c8211139e 0x27545b188cd07b2) (w 0x239466f850b0f06 0x241448483db1956 0x41466b4aef87ba 0x23945b188cd0a06))) (q (q (w 0x2bbc48089091956 0x131c22b88fc96c7 0x86440a85b5097a 0x4f41eb4cd783a6) (w 0x5bc0b68105022a 0x2bbc4808b6319ae 0x337c28589930f3a 0xf6c4848cab11ca)) (q (w 0x23f2577c90507ba 0x19f4488860b0ffa 0x143c1eb89930fba 0xf6c093813d026e) (w 0x322c48047fd87ba 0xf743ba84f7066e 0x23325b1c0e707b2 0x164c4904c8b866e)))) (q (q (q (w 0x2d8c4c9850b1957 0x26cc10e887911ca 0xf6c3fe816d02d6 0x1ff6577890507ba) (w 0xf641ee80e71971 0x32e666d87fc96c7 0x414667cccf1841 0x5a407384f71202)) (q (w 0x275465c88e5043a 0x2bbc1ec83dd0fbe 0x182c4884cb98ffa 0x21c66fc8fd19af) (w 0x32e433e804902ae 0x333a0abc7fd15de 0x2bbc3fe8157026e 0x1ff60828b3682af))) (q (q (w 0x2bbe09e807302d9 0x55a562cac518e1 0x33742854cb98c2a 0x20544c9821b0406) (w 0x17403487dd02da 0xf741ed8b0f0cfa 0x55c30186171166 0x32e64828cb911fa)) (q (w 0x49c667cb8f0a1d 0xf741ed89051972 0x24120abc1570c06 0xf741ed8127199e) (w 0x333e28c88fc9973 0x233419b8b0911c9 0x150448e88591462 0x24244808c690ef2))))))) (q (q (q (q (q (w 0x335c47e85190a2e 0x27540ac8155122e 0x24141ee850f0f06 0x1f7433e812707b6) (w 0x24141ee850f1326 0x55c0aac12707b6 0x338631f85ee99bb 0x322e47282411915)) (q (w 0x22cc5b68617050e 0x39c128826902ca 0x275452484f70bfe 0x2c3c3ef87dd00ba) (w 0xf641ee83db0cfa 0x9a6277860b07be 0x2a6a671c2d10ca1 0x2414672c921171e))) (q (q (w 0x9a448085151212 0x9a61ee83db0c16 0x3392673ca9b1241 0x339a672c3dd07b6) (w 0x2392673c3dd07b6 0x33ae4668ce9866e 0x21640b28a3116da 0x1de42a080e7123a)) (q (w 0x1e0c4ea8c6909ee 0x1834459808719ce 0x2424482890119ca 0x9a447e85190a2e) (w 0x33740ab83d907ba 0x9442ff41579222 0x24443028ce48ef3 0x33760ab890d18d3)))) (q (q (q (w 0x1f7a3dfc7bf0cf9 0x3374482431f863e 0x339e043845699bb 0x184447e88b309ba) (w 0x24240ab890d0c1e 0x21c6104ced99ba 0x5b2610ccdd1212 0x8746744cef9972)) (q (w 0x33ce66e890919e3 0x23f267ac05d19dd 0x33bc02e8c21161e 0x33b419b88e5043a) (w 0x59267bccdd1212 0x32e402e87df1786 0x183c587867d19e6 0x145428c890111fa))) (q (q (w 0x337448483d907ba 0x2c3a5e1c157121a 0x33dc3018cf319ea 0x33c46774cb99786) (w 0x180c66e89091842 0x23f25e1cbc319ee 0x33b25e1cbc31972 0x158427f4c218c06)) (q (w 0x2d8c63785e49973 0xf7c1ec89d5131a 0x2f0c4668157121a 0x45c1954b6396de) (w 0x183c6678c209787 0x33744848157121a 0x26a448e415796c6 0x29f43c289050a5e))))) (q (q (q (w 0x248447288790732 0x205c0b4821d040e 0x2f0c194803b06aa 0x5aa3c2c157022e) (w 0x5a25b1c02f0072 0x33044844c2199e2 0x264c4d28a9b160a 0x2332637c3dd07b6)) (q (w 0x1bae19b8cdb0dd6 0x33060b6805d161d 0x31a448485150f09 0x239419b88cd120a) (w 0x5b40388cc6999f 0x336e28a821d02d2 0x242466ecc691209 0x33b266dccdb19db))) (q (w 0x331a677cccf043a 0x5a40b68cc11962 0x336c459861119de 0x14546764cb1999e) (w 0x2442658ccb1199f 0x55c20088fd04d2 0x66dccb1121a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,14794586003383372529668),(7,8412688192242479177875),(8,1053962173398220933),(10,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(20,515044718053547161499015979150),(35,12027664488512367419431),(36,1843241),(83,1376296),(84,38884340957047103400135936313234882695),(91,4503205020737253030085446568378502),(98,11275534376),(101,53199193175658590463164552),(103,77380587498749893256323272),(111,129660319644891343849947155),(161,86871620378757),(170,119307280506947),(171,13154590787),(175,9445872505102976688273),(186,25942836127355921462632720756362311845709443399697),(195,5801001907481576369783034735730710),(202,125906229502109),(206,59153161088741666315623555506903744578),(221,3813571724292565617873350145786860462323998724),(223,125906229371013),(225,26125523834744210752942738446213621525698821931025),(280,1603336997177827369),(283,10773389459995748507652),(290,7859218307238809895077),(291,4612122917624860639254),(292,1044961020786155653),(300,1324083581899038726),(307,3137640),(308,69219009748998723469910083),(309,77380587579824033001840816),(329,14499618255385133416482),(331,1026924081684324520),(338,15975150612950527803412),(339,58488547103227399698631887506232451104),(343,130870204740245898366582796),(347,1153060604975915181),(348,12148121748),(356,13208337187768912715823),(357,1720444882952527919),(358,468429893160960036),(376,68629144009654251201440942259461283910),(386,1139516821349040288),(394,1842004136921817106),(399,933438225419170410020041424949),(407,38388006873161902521286687),(408,8670658848408128520277),(441,1053946228801650845),(443,1139539361270186141),(450,106108576882713),(465,1053948428495978655),(468,1153027619224289439),(474,38388006895679902000398401),(482,7261949420530040974526888299511846),(491,80273342496835),(496,108311694327940),(497,109411205955716),(506,11953868503918762827780),(507,2028429149014349121198275170451460),(508,11953940565911115702276),(517,954875284611965060),(518,1026932878649892996),(519,1026937276696404100),(520,1026937276964839556),(528,12027664488512367419398),(529,12027736546106405347334),(531,13826064583),(532,13423403142),(533,13826056326),(536,4686036001306805198921),(549,851250156950847580),(556,272378244514564324466885181462),(558,15053020595190753755202),(560,112709740839044),(563,113809252466820),(566,120406322233476),(568,1837524729771876418),(576,257522057164249056065953759252),(579,633901471222454571343560442028),(585,1067447680156934276),(594,7047258179),(595,70729281746455554384191633),(659,126941712488478997090025498),(695,1153060606586618013),(698,1135030266232471708),(700,92370185085062),(729,14056855885013754445856),(732,12617949317),(733,468424944620576788),(734,105560163221545),(735,972894630655205529),(736,2109625643747786017824911181217800),(739,140754468774108),(747,1819510331262394434),(750,12986944724889504325663),(756,120960776315013),(761,38388006850642804872568861),(794,1639378441399468108),(795,1639370194458083372),(796,1639378441399271468),(803,1135037413527748780),(807,1648378493358686254),(808,1648386740299874350),(810,16040706222),(829,1878068121400131634),(861,14351864145614343290884),(862,1135013221788254238),(863,14499438098204019703812),(864,14647012050793696116740),(865,38386973855493776128655380),(866,14352044302795457003554),(867,14942159955973048942596),(868,3318039),(869,15089733908562725355524),(870,126035128849273411609469005),(871,1032496701269499159556171407428),(872,11400650838089163833364),(873,7969754636151019479173),(874,3547445),(875,12544222866021097578525),(876,3350799),(877,3547409),(878,1801471740275482642),(880,3252501),(881,3350805),(882,1153052362329686097),(883,3252503),(885,69218973125728206114545729),(886,3350807),(887,12654610563498200170504),(888,227806659927586938473215590408),(889,3547417),(890,3350811),(891,3547421),(892,16783410208714565355257269412828520470),(893,3547423),(895,3252517),(896,3350821),(897,3186983),(899,3252519),(900,3285287),(902,3350823),(903,9297848146914051948629),(904,3547433),(905,1819486138784964626),(906,14352044320389790793794),(907,14610298719827390726178),(908,14905446625006743552034),(909,15089914065743839068194),(910,14499618272979467206722),(911,1031445275444158665),(912,14794766178158820032578),(913,14942340130748496445506),(914,124826092304153396034289690),(915,3416373),(916,5192886189328711124974250772463760),(917,67102393593621030745907350),(918,170158797070213366351379405195609278300164),(921,3252537),(922,1031448024491663561),(923,124825649627337670324174870),(924,3350845),(928,129202415255684),(929,3547457),(930,3187015),(932,3252549),(933,2990405),(934,230279819554295322767127625734),(935,3219805),(937,3252551),(940,12581147876616525348872),(941,257520848090832965900827885576),(942,3514697),(943,126035018123768025208995866),(944,1787985133870800962),(945,14610298737421724516418),(946,463922444504735766),(947,3285359),(948,3318097),(949,80273342496803),(950,12433582936723997425730),(952,80273342496875),(955,13208337187768912887846),(956,13208620915095327490118),(958,8412616116498780954676),(960,13208332683068834390054),(962,8302007727798946570307),(963,106390158035979087915786269),(964,38388006850641155605127190),(966,72241508932122967436157078),(967,1026900988382969956),(968,900800198816596040),(970,954843394345042004),(973,864771401797632064),(977,3514721),(978,1134987379439861884),(980,80273342496894),(981,80273342496854),(982,80273342496870),(984,103366241001619),(985,309521885896220999690805190733),(986,3481957),(988,3837386689776091471910),(990,3449191),(991,2941032),(992,7969714099905478402181),(997,684627416702812184),(998,1008886589873487968),(1001,140754468774076),(1002,1860053722890649650),(1003,810728206269186100),(1004,314474552673922235021151223861),(1005,657604719426961424),(1008,3088727),(1009,12544348967910376710164),(1010,7637744768020833747084),(1013,864775251229179968),(1014,8449622214436684636296),(1016,959366236432547868),(1017,1026920232118288521),(1021,995365345026703420),(1022,8449581680389965160595),(1025,9445795942809799827632),(1031,29319845718422569682706454),(1035,108312164229252),(1052,125906229469332),(1069,37782510954696409440813088),(1085,5213094309532466471032427897823368),(1100,8302007721203017785480),(1114,3969674219586581375372662935562599130225475618),(1127,810695766582026292),(1139,900818887359651892),(1151,8052963392049551181626759792738308),(1153,122407650373614628820762655),(1155,1026930674659663941),(1157,70125667436395982534803588),(1159,99517144924293),(1161,125357748371561),(1164,1026930676807311390),(1165,1026937276695650388),(1167,1026930678283706420),(1169,1135032463845720169),(1214,12618036868861838114889),(1215,12618036870511105556559),(1216,14093884498192089227295),(1217,846776247090651269),(1218,1720444885033271358),(1219,1540282755446382614),(1220,1720444882952806462),(1221,1139539361538744494),(1222,3416421),(1223,12618009843414641926169),(1224,106115020071060),(1225,3383639),(1226,3416445),(1227,1540298698834763798),(1228,37783433354953239219109920),(1229,58337681405923517195878537),(1230,544759509646406076895413289100),(1231,8302039248048467902494),(1232,1531274456680013844),(1233,1157548812178260032),(1234,3383679),(1235,3137917),(1236,38388006873161902319960095),(1237,689133764974657566),(1238,972894630990749829),(1239,1067452076055625780),(1240,9297884160865784561694),(1241,8302007698110253547656),(1242,7969862721992052097160),(1243,13208364209916567396422),(1244,8006697660041149349940),(1245,468426044132179990),(1246,990910679572979865),(1247,3137877),(1248,3468402264857574031380),(1249,274854729019115366590001463342),(1250,869283249036984350),(1251,65287639638491247896166430),(1252,37782510954692559136620573),(1253,2892119),(1254,38387896273767753061204000),(1255,3468379745758919294996),(1256,977365238222061640),(1257,977365238222078024),(1258,3416405),(1259,2892117),(1260,8597047484457519939624),(1261,8006751703236677795904),(1262,1062975419631304873),(1263,29319919527919614859722784),(1264,1720444884026638419),(1265,1153027620231151785),(1266,990910679573176521),(1267,8006751703237483102272),(1268,977365240235425864),(1269,6863004042621361627236),(1270,1026943867390058592),(1271,7121168378863580069916),(1272,14462382474972792766470),(1273,57429843203460139597349006),(1274,689132662241525788),(1275,8633945523490613739689),(1276,8117540287063462060180),(1277,1153027620096778400),(1278,67101249760377172994998414),(1279,9445746396616225005728),(1280,8006589573650897764380),(1281,29319919527919614859411478),(1282,7379386762146062336052),(1283,13134635780416750518308),(1284,1153060608197492924),(1285,1053947328648847525),(1286,689132665060360244),(1287,2150158270771006118241827568320546),(1288,117110606307475),(1289,468426044132204566),(1290,1153060607593291957),(1291,8560185559446818193543),(1292,115465033918152339079348286),(1293,104464947265671),(1294,106114214781063),(1295,5903665252851260743816),(1296,7305671843998910709895),(1297,1153060607593193629),(1298,65287861030954679275782280),(1299,574473094970082794893887996036),(1300,84122774044758),(1301,2190757759251544686369216355663892),(1302,257522057164249056065618214932),(1303,29319661241973535297241117),(1304,139100368904340),(1305,104465350074518),(1306,3514709),(1307,9297843613625530097688),(1308,6641553030194527731764),(1309,725163659089330240),(1310,1044941227764777096),(1311,725165861937872960),(1312,13422633001),(1313,725165861937872926),(1314,3449209),(1315,1013416031782568096),(1316,3383655),(1317,1720444883154198590),(1318,77380587561785990629810329),(1319,117110606307481),(1320,1153060607928737949),(1321,16040648878),(1322,633896030576569881606447734944),(1323,2793576),(1324,38387896215219308503482400),(1325,1044930232648499336),(1326,8560158544446727987336),(1327,1153027620230996128),(1328,9445872504002324045993),(1329,7969862734086948462728),(1330,711649014467035166),(1331,9445804932963134414984),(1332,12544348966810663952413),(1333,1044941227764793480),(1334,905329639316308104),(1335,84122774044798),(1336,9445872482559699689625),(1337,563007134200651836),(1338,14020088513049399885853),(1339,7969898751338826875025),(1340,1711489362825265212),(1341,1071984268623085677),(1342,1013430876733087897),(1343,7969714102104837128325),(1344,1044961021927170212),(1345,972865490711117959),(1346,3137879),(1347,1724930340168548422),(1348,257520848017045989606123896840),(1349,4612154446121256878109),(1350,2150158270771006118228631549427716),(1351,125906699329709),(1352,1139539361270243502),(1353,38388006895683748747452445),(1354,37783433305411993916112928),(1355,37783433305410893599178784),(1356,2150183033198643116711202311913476),(1357,12618144956902162448454),(1358,8560081976655388745861),(1359,12147916861),(1360,8117540287063193264261),(1361,139100368904339),(1362,139100368904325),(1363,1153052362061250641),(1364,1711437685778513980),(1365,37782916796576829731733536),(1366,1153027620096925856),(1367,8412616123095850721344),(1368,1535780805556273184),(1369,633901471222454571343560704204),(1370,38386973855493775927328800),(1371,9445786914166779666589),(1372,12544240884268099321929),(1373,810733700538114069),(1374,3121493),(1375,959375029236727875),(1376,14020088513049064480837),(1377,1026937276696404133),(1378,60450128340398537081118752),(1379,127558718095429),(1380,37783433282889047305846804),(1381,1026918033095172228),(1382,62870636662092569238446216),(1383,7084401004151520624668),(1384,864738962110472256),(1385,864776896871931929),(1386,1720444882952634419),(1387,869298093987987615),(1388,12544222866021097381908),(1389,12986944728738130296861),(1390,12986944728738600034329),(1391,12618144956902162473030),(1392,1044961021926867077),(1393,92365487071272),(1394,716158662482231443),(1395,959354142341644435),(1396,38386973832974677473402909),(1397,9445872506202152771741),(1398,7674606730971398152334),(1399,972888031169290375),(1400,309521885637935054160797098013),(1401,37783433305411991298629661),(1402,841868142865338991989878308928),(1403,7969898756287098986644),(1404,1540314091527749702),(1405,7084252354570109820981),(1406,1053948428361834670),(1407,9298023809293577584788),(1408,1031427680908943508),(1409,12654934864457913368612),(1410,14093884496542821785631),(1411,1535796200598110268),(1412,139103925969056),(1413,7674638247921580048417),(1414,103367843513964111937658905),(1415,57179504140296),(1416,9445786914167115210897),(1417,21103583736698346516996984514950627336),(1418,1153060608532816032),(1419,9445804948359787126960),(1420,869298644079460476),(1421,12544348966810663755796),(1422,4686036001856091045919),(1423,14227914835),(1424,42540407589468783513700220804445634732),(1425,7822131103828367581207),(1426,1053948428361777309),(1427,15975024496765919461384),(1428,1153050160420847776),(1429,1153027619627049120),(1430,841868142865338988141386137620),(1431,9445746381770938777757),(1432,77380587354608863435595908),(1433,2576140873485644109582156943425570),(1434,9445872482559229927577),(1435,1031443076219478164),(1436,7969898756286629200020),(1437,8560302678878136598664),(1438,8560194582591139020881),(1439,9445786914166779674781),(1440,1153050160420618397),(1441,1153050160420790432),(1442,12752044055),(1443,12581242475300793319484),(1444,7969898751339095335045),(1445,810732055700734004),(1446,25233776713),(1447,138549069316191),(1448,972865490711134341),(1449,9445602264932722991264),(1450,12987070831177568526368),(1451,128655813984433),(1452,8781442908838572581009),(1453,102768140539723284663124036),(1454,572025879132864572),(1455,4686036001855956811805),(1456,139101174407316),(1457,972885831676248197),(1458,855787295844065437),(1459,572025879132880958),(1460,13134969046789176180772),(1461,3205006993057227892834533621874708),(1462,12544740839357175504963),(1463,3407976),(1464,391234996281361524632853135384),(1465,4612154440623094734868),(1466,8302007716801951219860),(1467,14020088513048594579485),(1468,7822131125819338842196),(1469,125906229297285),(1470,1535797300311064636),(1471,77681785940487368946647176),(1472,314474552120375782775898505247),(1473,13208364209916567396390),(1474,6235715653377287422097),(1475,999895335282401430),(1476,99135754595085519187116040),(1477,1153027619224289430),(1478,3375208),(1479,2809960),(1480,468426044132180038),(1481,118761551667348),(1482,103370241550161298137358400),(1483,77379886544978794094362783),(1484,139104060448988),(1485,139103590686940),(1486,972894627433619589),(1487,106114013454486),(1488,76170591758970140203647124),(1489,12080840745),(1490,1711489367120257146),(1491,1139534415078531225),(1492,9298185943824139460677),(1493,14093884498192089202719),(1494,564567155771003225575670390932),(1495,113260906021007),(1496,106115020071065),(1497,1153027619291521184),(1498,120960574455877),(1499,633901773306308479369782558880),(1500,13134824931601100324932),(1501,1053948428160475281),(1502,869298093987987519),(1503,38388006895683750760792096),(1504,4685909893919564873760),(1505,117110136406169),(1506,1531277205727518788),(1507,12987079838376621506589),(1508,12987079838376621940768),(1509,106115690905630),(1510,314466089898014508338383159316),(1511,124826092371712337643085874),(1512,887303695062114436),(1513,959366236432547907),(1514,8412530541514160504964),(1515,1139529467276402889),(1516,981897982156210240),(1517,62870636594536924620849285),(1518,102768029782697648740515860),(1519,14093884496543291498527),(1520,1603406818918072355),(1521,117268165960611931365933084),(1522,1026932878649893005),(1523,1711436584052072507),(1524,1711436584052023325),(1525,186923151433795),(1526,37480722203628425615786028),(1527,262470492148165809933201719312),(1528,1603340298196131876),(1529,12751003671),(1530,15385134053259932745778),(1531,13208337187768711176199),(1532,886471457437845056170932953120),(1533,869298644079050780),(1534,13134568226422474448964),(1535,980480551227314684194674253890),(1536,139101174407332),(1537,869294244891705468),(1538,210015244607582),(1539,1720444882952659003),(1540,141295700901952),(1541,107598235323386772811522116),(1542,8781713156154645151889),(1543,13208337187768912502791),(1544,8560194582591139094664),(1545,99135754491495030974652441),(1546,108312969494662),(1547,15237560100670256332850),(1548,9445872501801958678696),(1549,76472970796820940367241384),(1550,1026937276964839589),(1551,76170185763930494244798588),(1552,68010047035895949895950389),(1553,13909313449923613065224),(1554,1004372544281444414),(1555,106114751381520),(1556,86444136377410172380987406),(1557,269902968788186869195566759980),(1558,269902968788186869195566759997),(1559,1837529677708247086),(1560,119860593524822),(1561,9445746396616225038496),(1562,1153027620096835759),(1563,1153027620096835743),(1564,7969952817076222886035),(1565,65289853509026811628535944),(1566,92366023761960),(1567,99135754586070623149162501),(1568,117110606307485),(1569,117110941851805),(1570,1153027620096835647),(1571,8412688192242478907524),(1572,1134993975838253151),(1573,9445872505100359344302),(1574,38388006895683750760775712),(1575,38388006895682649101434911),(1576,70730573144651400432124101),(1577,119688342092277903713206338),(1578,1153027620096704657),(1579,8560262142083443769477),(1580,972894630655205523),(1581,1589821251701587988),(1582,29319919527918515347783700),(1583,1932097572764876832),(1584,1720444885033402462),(1585,7674633752569565028492),(1586,1053959422941184157),(1587,107599010100150317097787465),(1588,55531847475267),(1589,13208337187768711651407),(1590,1765480330611507246),(1591,1022587137359239306674805694529),(1592,1477290635920277571),(1593,12544240884268098854917),(1594,2891880),(1595,468427693869465632),(1596,14020088513050138124341),(1597,1026920232118288516),(1598,3088737),(1599,1697910392141611040),(1600,9445804950007913455761),(1601,139100368904345),(1602,1031441426146336916),(1603,14757530380152145592326),(1604,12986944728737324933137),(1605,1031429879126859843),(1606,103366241001625),(1607,12986944728738130567197),(1608,12618126945802657652809),(1609,14966907014),(1610,109962437926952),(1611,7969714103204348756103),(1612,9445777926760882086064),(1613,68915450196081254815965332),(1614,4686035998005518393373),(1615,7969898762884168753285),(1616,1153060607593250989),(1617,314466089897982970494594555924),(1618,972864940955279495),(1619,66497856775238581711110277),(1620,8560081976655523029127),(1621,52232641339423),(1622,116561185103897),(1623,70729281737441757120168095),(1624,959350843336597571),(1625,1585388575674605662),(1626,12080144409),(1627,76472860125378542650794137),(1628,1139534415280120004),(1629,9445795942808658911401),(1630,9445872482560035332256),(1631,8449599694788474871961),(1632,65287897906426775830339651),(1633,77379812613877415105822880),(1634,1139534415548391605),(1635,959350843269759043),(1636,7969808679346547925142),(1637,8412620620652728189065),(1638,9445795942808726134960),(1639,977398227396239427),(1640,12986944727638752886815),(1641,468424944486334532),(1642,398662937899852376261643542595),(1643,7047028803),(1644,1031423831812808851),(1645,977398227396640835),(1646,6778789955),(1647,13422633027),(1648,1044961020786090148),(1649,1648386740299874343),(1650,57181114916931),(1651,70125667467947571225632921),(1652,12885450805),(1653,12886376515),(1656,1013398437112602677)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755306,get4 s2755306 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755306 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19f46608c6f0fb9 0x244433f860b04d2 0x100447e8921120a 0x31be658890d02ae) (w 0x20542a384c71589 0x84410c890910b2 0x23f466081d3043a 0x32c448681570802)) (q (w 0x335c66d8c6f11ca 0x32c4486840111fa 0x9045e1481582ae 0x24246728904958b) (w 0x2ee45e14c6f8a2a 0xcdc37588cd121a 0x1bae63783df07b2 0x1bac5dcc98d16dd))) (q (q (w 0x31be08b8b608dd7 0x21e410e86b51499 0x142c54d85931212 0x24141ee891707b6) (w 0x239433e87dd1326 0x248440a891d0dd6 0x335c3028abe8dd7 0x1bae37581571222)) (q (w 0x242410e878519d5 0x24146678c6902de 0x2434017813d198e 0x55c37588170812) (w 0x169c66a81648dd7 0x13dc2798c7101ce 0x1f9c02e89d50eba 0xf7433e8b0f0fbe)))) (q (q (q (w 0x335c375890107b2 0x2db447245a791fa 0x143c3c1833f13aa 0x2414017803902de) (w 0xf6c093881702aa 0x556375815707ba 0x594134844711f9 0x2392134c15702d2)) (q (w 0x39c1348b6d067e 0x19f43ef89d509ee 0xf641ee860d02aa 0x24120aac6eb1202) (w 0x337c67247858a1e 0x55c40b8905080a 0xa1c5368c8a902b 0x2936081832a923b))) (q (q (w 0x2164073821104d1 0x24842c18ae9139e 0x3364466833711ca 0xf6c48e825f07ae) (w 0x1014375890107b2 0x20542d3808702ae 0x241448881551166 0x2056043816c8b4f)) (q (w 0x23f410e891d8a32 0x19f419b8cd711ca 0x13dc4ea87df157f 0x24041ec83dd01ce) (w 0x23342d389090dd6 0x24440aa88b319b2 0x2db4678826896db 0x205c1eb8cd9119a))))) (q (q (q (q (w 0x24440aa88b302ae 0x17fa134c5a71212 0xa1c30582510f7e 0xbc202803b11fa) (w 0x22cc0ab83df07b6 0x33a22d3c91102aa 0x90450588cd0742 0x1c419a82870512)) (q (w 0x169c40b826904be 0x245c48881551166 0x2442134c61702ae 0x55613488b302aa) (w 0x9a60aa8cdd1219 0x13dc07c832b1199 0x1e0c10989d510b2 0xbc01c850f02de))) (q (q (w 0x4dc40b8905182a 0xf741ed8127027a 0x1bac480815707b2 0x169e13489090a32) (w 0x273a5b6cccb02d5 0x24141ec83db1956 0xf5c03989b310f2 0x24045b680e70206)) (q (w 0x242428c85a716c6 0x55c0aa86eb04d2 0x242428c8c2096c7 0x2d8c46685a704d2) (w 0x8c455f88b29843 0x1dec4ea87b50fbe 0x233461080e709ee 0x9a448485a716c6)))) (q (q (q (w 0x1bac48083d907ba 0xcaa118c155121a 0x8c420780391586 0x55e0ab86eb02aa) (w 0x23f4134c60f0cf9 0x103e0aa890d0462 0x103a2d3c21302c9 0xf740ab88cd063e)) (q (w 0x183c48083df07b2 0x554118890d11fa 0x182c2ff41558dd6 0xf7c1ed82511222) (w 0x8c631f85ec82af 0x20da18fc18306a5 0x22ca207c1550682 0xe9c43c46eb8686))) (q (q (w 0x55c093812b066a 0xf6c4c98a490a1e 0x55e0aa883707ba 0x2412459ccd70cf9) (w 0x239445987dd02ae 0x1d41434157881e 0x20e41208bd304be 0x20dc30c833b119a)) (q (w 0x55c47e86eb02aa 0x20dc6568155106e 0x55e20788e502aa 0xe160aa8385106d) (w 0x1bae1ef83d90599 0x98419a81270f09 0xcac57e8bd3074a 0x1f741168993064e)))))) (q (q (q (q (q (w 0xf6c252867d0dd6 0x240448683dd122e 0x23940ab8cb5070a 0x55e0aa8837081e) (w 0x113462b848b0821 0x4400b879484c3 0x1e52207c941002a 0xc9a252c1030226)) (q (w 0x107456f46eb8482 0x22ce17989f68f0b 0x115c259804f0855 0x13f4208490d889a) (w 0x76c55844fd8072 0x1172488c5410dae 0x266223fc47f0a46 0x92a4fbc53f0cfe))) (q (q (w 0xe2442b4ab18076 0x17fc1688258957f 0x5342da4ac38bf6 0x19fc4e6414d8872) (w 0x79c4054b638a7e 0x1acc3514bd383f2 0x3ec3654c218706 0x5c3e54c5781da)) (q (w 0x31a64248011002a 0x62a638c10b01c9 0xd341504c8b86a2 0x1a7c34d82c11957) (w 0x14409d80b4995b 0xa02028cbaf066a 0x72205ac0370056 0xd9c53a41c99916)))) (q (q (q (w 0xd943484a758cfe 0x32c628b816e9917 0x7942da4cb5810e 0x20c28d4cc1898e) (w 0x2792663c16502d2 0x125c21149e58abe 0x224441c88a29997 0x2a52667c60d0c0a)) (q (w 0x2dea66ac54706c6 0xacc1404cd78226 0x89c20c85fe99b7 0xd8c5ae4cdd8456) (w 0x3396273889e99bf 0x339433d4ce9913a 0x19fc301867d0fbe 0x1412672c2290456))) (q (q (w 0x33ae1aa87fb8ff6 0x45c5e183290bce 0x33963018ce5113a 0x33ae08b8ceb0651) (w 0x228c2f283e519d2 0x1f7c4c6867b19ca 0x8ac11282290cfa 0x2242672c67f0c06)) (q (w 0x2242674c3430c2e 0xfac44d861b0686 0x263467488a30bca 0x8ac112867d0fbe) (w 0x13ac2104ced8c06 0x17f42ff864b0e2a 0xfd43a38745114a 0x228c5f085e50c5e))))) (q (q (q (q (w 0x33a44c6867b1492 0x8a411387df0fba 0x8ac1128009000a 0x19fc30188a7112e) (w 0x33b4301867d085a 0x243a002cce5105e 0x337444f4009823e 0x19f43ee8a49114a)) (q (w 0x180c00283f59136 0x10861a08894800b 0x17923a2c33f1129 0xd0441748a787d6) (w 0x33a619f889099cb 0xfd2002c0051159 0x33a41fac6030c36 0x15042dd889e99d3))) (q (q (w 0x2d845d880e710a2 0x22ac3018ce9112a 0x1d12674c82f000a 0x22ac674889d18de) (w 0x20bc1fa8891000a 0x161fa88910686 0x1daa3a2c113121d 0x2242674c13d026e)) (q (w 0x14450804907ea 0x26343168be0800b 0x19f429787df0d42 0x18145b585bb1156) (w 0x90450588a30756 0xa2414383930646 0x1dac12f8071066a 0x40c0878113113a)))) (q (q (q (w 0x1445480e7022e 0xfd6452889f115a 0x12f445085830b69 0x594228851903a6) (w 0x226c209808716da 0x179466e85ff07ca 0x1f9c4c68a490f46 0x89411387df0fba)) (q (w 0x227c45680050456 0x20e445188a5199e 0xfd4667867d07ea 0x1d1467443f5914a) (w 0xac14343f587ea 0xc2c44a4b6b847e 0x1dac02582890682 0x14070833316d6))) (q (q (w 0x16d23b5c3f5105e 0x2034450858303ea 0x19a425e84e109ba 0x18b444d86490616) (w 0x1e8c5f08cdd0bfa 0x1f743f3898d1492 0x8ac113867d0fbe 0x904113c8a30c0a)) (q (w 0x22b41fa882f000a 0x28ca5b5c8a5113e 0xc9c57e8ced874a 0x10843b588a916d6) (w 0x3392210c3f5105e 0x89c456476b87ea 0x1dac44a889f114a 0xfd441784211072))))))) (q (q (q (q (q (q (w 0x29f44504005800a 0x22745ae852f0a8e 0xdec455885116be 0xca41aa88ad16c2) (w 0x26b2113c8a5199e 0x137433443f58a2e 0x1dae3a987c88843 0x14448860d1149)) (q (w 0x22742a085ba935b 0x227c073811710a2 0x20bc4d682271762 0x225402488a10686) (w 0x160028891067e 0xf42113c9e10a19 0x38c1a949ad840a 0x2dae23e843493c3))) (q (q (w 0xf4a667c48b0815 0x160c3544ce5843a 0x18dc3474cef8cfe 0x33ce29f89a099e3) (w 0xfac30786cf16dd 0x33d626385b68d9f 0x33de10e81171969 0x1baa657c205195d)) (q (w 0xd9c4284cf986da 0x8a407381110642 0x33ee0028893044a 0x145c5a48ce902d1) (w 0x2254428821119fb 0x14449835d06ce 0x226c44e872719f6 0x141c2018ce899ff)))) (q (q (q (w 0x21c0b58a790a2e 0x1c9c28b8cfb132a 0x1c9c19c88908e4f 0x14449889b19fe) (w 0x182c4524727913a 0x4f4038816494f3 0x182c3df8cdc99d3 0x1c9e39388a519bb)) (q (w 0x224a67fc4010a09 0x20bc680c0050676 0x78466847278e4e 0x8ee11d828a9a07) (w 0x1c9e393867f1159 0xe9c4568bab10e1 0x32744284d058726 0x81410888a110e2))) (q (q (w 0x341e0028893043a 0x44467e8a791135 0x14449833b105e 0x33ec5c2880c94f3) (w 0x21c436a81ef0276 0x151c64e87f9152a 0x160c53c885114ea 0xf3435b83551142)) (q (w 0x20bc33f8d0707a6 0xce4448830b0676 0x144498337112a 0xcdc44a8d05115a) (w 0x1ffc44e80051126 0x1c9c5b7480d8e4e 0xc2c1e64727901a 0x22a412d8b25101b))))) (q (q (q (q (w 0x261c2c9887094f3 0x29e419a81270276 0x1dd46828a6910a2 0x19ec3ea87830ffe) (w 0x8ac11488ad0cfe 0xcdc44a872709ce 0x1444983391122 0x21442c289c8915b)) (q (w 0x81410888a110e2 0x225445681d3043a 0x1c9c0028893066e 0x1c9c19d882e8e4f) (w 0x22ca393c0051126 0x29c410888ad955a 0x22b41ea4a799152 0x22544548b08915b))) (q (q (w 0x2ab60028893066e 0x84445086d710a1 0xcdc44a8aad043a 0x27fa556c0051126) (w 0x2ab445549ff8a32 0x340441784e70e4e 0x22541c18a78955b 0x224c19c83371122)) (q (w 0x146457b4a79800a 0x594043851a95ef 0x161456d4b6f82d2 0x814450887119f7) (w 0x214445681d3043a 0xce444888a914f2 0x14449833b105e 0xd5407c8320915b)))) (q (q (q (w 0x1acc53c88ad10a2 0xcdc19d8895105e 0x1dfc4ea86d50f3e 0x22ac1128229155a) (w 0x8a600288930e4e 0x174a456c2f51599 0x87458a4aad8956 0x1a1433d4acd9152)) (q (w 0x155623a8554962b 0x33f626e85130ba5 0x54680c55b09fd 0x114c22b84a90856) (w 0x145c04384010c32 0x22744548cdd1136 0x224439388ab0452 0x224c19d882f0672))) (q (q (w 0x145c5eb4891800a 0x224466e889b17af 0x22ac114889d114a 0x224c19d882f0e4e) (w 0x1ad45664229800a 0x11f429a8bec9123 0x2f842f28bf90b62 0x1f9c4c68a490f46)) (q (w 0x181433e87df0fba 0x21c44518585114a 0x74c10288510452 0x22843598b0914f2) (w 0xcec44a882f1122 0x22a439388ab066e 0x225c146822b044a 0x5ba002c0051126)))))) (q (q (q (q (q (w 0x14bc351422580f6 0x190426c866e8453 0x16002889e8457 0x175a0aac155106d) (w 0xf7c3b0428d87be 0xf7e1ef84708baf 0x1292238c48909f9 0x145c3fe4489822e)) (q (w 0x13f628987ec894b 0x2e0a393c6050eed 0x181460747618c0a 0x1fb619d81548eef) (w 0x33a23fc62108fd 0x11d43d940cf8ab6 0x1ff63098c3c8f67 0x16820afc6b502bd))) (q (q (w 0x29a2cfc59f08d2 0x152436645a1867e 0x183430889608d9b 0x20de11c8c00905f) (w 0x2146298853d08b9 0x3252438c56d1445 0x1d6427948919482 0xfda3acc4e707d6)) (q (w 0x1da43e243f7800a 0x22563248aa69127 0x106427681290a1d 0x173c26e851e912f) (w 0x2af458d489b8b9a 0x227633a86790d22 0x2e4c01d85e70819 0x227e20c85fa8bcf)))) (q (q (q (w 0x2ed421a48a18baa 0x210a451c7e70eba 0x1a8a452c34318de 0x1722454c643070e) (w 0x962455c4dd0a26 0x4a42864a418082 0x1c412f828694f3 0x2b3630888c8954f)) (q (w 0x2e4e33e8c7d0b6d 0x496009800d0249 0x142c094841d1519 0x165a546c005130e) (w 0x25dc2cbc71d0f32 0x106428747999242 0x7440fe818a97c3 0x14dc279418b839e))) (q (q (w 0x1436583f708ba 0x152456084f283a3 0x1cb21fbc99513aa 0x13d42798691004a) (w 0x1cb6002899513aa 0x1435d86df01f9 0x1b7e08987c08d77 0x1f0608b8bd51785)) (q (w 0x2f5628a821d02dd 0x2d725f6c4c71725 0x15dc2824c0f8a8e 0x118423683e1187b) (w 0x33762068504992b 0x34162c4858512a5 0x34144408583111d 0x4f409b8c949a0b))))) (q (q (q (q (w 0x45c004837b06fa 0x30f62068c3c9a0f 0x145c08b846508de 0xcd2684c37b06fa) (w 0xdec1be8c9504ba 0x2b140048d0915fa 0x45c6838165077a 0x118c2958cdc9a17)) (q (w 0x342c66ecc710312 0x2408b8165040a 0x341c1bd836d0a2e 0x45c64a4d0b958a) (w 0x19a42ce878c9a1b 0x117c24784850f1b 0x308e611867c9a1f 0x141424584830f19))) (q (q (w 0xe8c61e845f1a1e 0x34346388cdd030a 0x342c0b1827f00e2 0x2f0c6848afd1166) (w 0xdb41bd8d07158a 0x2408b837906fa 0x58e08b83290a2e 0xe9412d81590669)) (q (w 0x4e409a87cc8f1b 0x1c409e816a958b 0x343261ec163022e 0xdec1be80091952) (w 0xf1c13d816e9953 0x32a4043800e99bb 0x58c66e82410512 0xb842434ca9822e)))) (q (q (q (w 0xf2c5d0846f0542 0x8e4120837d06da 0x5bc531827304de 0x58c08b8bc304e2) (w 0x3a1e5c1170652 0x9fc61e8c9514da 0x293c1be837b1952 0x58c5e182410796)) (q (w 0x213a0b1c1170012 0x202213fc80b03de 0x9fe13f81db03ca 0x5400880170fb5) (w 0x2ab42e643cb904a 0x16b44e58986955b 0x159c35049cb8a7e 0x30f61b086909743))) (q (q (w 0x6b417182bf1955 0x27f60e589fd0356 0x32560858839001d 0x32a6342858b0d51) (w 0x89e0958593044d 0x1636095858d0a19 0x29a3aac7550845 0x32ae28c8049102a)) (q (w 0x142c5858f141d 0x16d423a85b099bb 0x5d600281749a0f 0x22d2599c0051665) (w 0x1400548b5800a 0x1afe00286be8017 0x1b02365c0050d95 0x1436346c1800a)))))))) (q (q (q (q (q (q (q (w 0x1c6600287188d8f 0x1c6a0e1c0050385 0x1438b471b800a 0x1b1600286c48e2f) (w 0x23fa149c0050525 0x1450748ff800a 0x1d36002874c941f 0x315a0ddc0050375)) (q (w 0x97c1444005800a 0x2cca684c07118af 0x1b1c38c4d0b8466 0x2fbc1778a0e9a1b) (w 0x34462da8d071a1f 0x344e49984c7104d 0x19a268ac63b0d41 0x120268bc2bd0562))) (q (q (w 0x543e644818baa 0x34664ad80170022 0x346e32084d70cc9 0x2cba68ec6cb08b9) (w 0x18ec3374b2f964a 0x1a844254d1f89ba 0xa0a690c52f0a7e 0x29a691c289005a)) (q (w 0x1e4c2a84ba39746 0x193430045518e2a 0x142eb841b04ae 0x95e507845d0ec6) (w 0x175e2c784150a15 0x106420d800507bd 0x1afe35f89f087bf 0xe3614a829b0719)))) (q (q (q (w 0x1d8a4f8c0d90d75 0x3472692c5810afa 0xe40b74d2787ce 0x141a694c40b005e) (w 0x34ae20181150a2e 0x1432696c11f0a09 0x2312697c5930256 0x34ce19c8d318616)) (q (w 0x199269ac3391189 0x34de314862b09ba 0x14bc29f86a312e9 0x34144c24d398c52) (w 0x26941c983a712f2 0x1a7269dc67d0fba 0x17bc4b24d3d8c52 0x35065d5888a9a7f))) (q (q (w 0x350e1a18a4f1091 0x35163b187530845 0x39c0878b7310d5 0x25042dd894e9a8f) (w 0x18144f588c49a93 0x352414f829d0c1a 0x39c08b89410a9a 0x2ec4194832710d6)) (q (w 0x45c6a389409a93 0x34f46a489749a8f 0xeee4b683c30776 0xeee1dd8d3311bd) (w 0x34ce0b680e102dd 0x352609b813d0e81 0x1194315830f0e51 0x34c2394c62908d6))))) (q (q (q (q (w 0xd0c6344d318c1a 0x35361a188c49a97 0x11ac23783bb18d2 0x237a1ddc30b08ca) (w 0x10042f54d4f8676 0x1ca26a9c6291aa3 0x15045c947298092 0x11ac68c886b03de)) (q (w 0x35564a0846f08ca 0x31a469c81f51725 0x25046aa8a6306f6 0x354c22084431a32) (w 0x2ac425e87291a6e 0xa642f585ed0cca 0xf2c46286290c56 0x1194237846b061e))) (q (q (w 0x34e40e98b928883 0xce446f444387a2 0x25046aa844306f6 0x11942358d19098e) (w 0x7bc5c9444388de 0x310c58c886b0a8e 0xce446f829d1a86 0x34642218729898e)) (q (w 0x124237846b08ca 0xeec22086151262 0x11ac18783cb118a 0xeee698846508de) (w 0x110620087291261 0x13e4221c0e70651 0x275422089410a7e 0xf94558867d0fbe)))) (q (q (q (w 0x34644ba85eb0bda 0x1adc35986630792 0x231431482990776 0x11bc235830f0796) (w 0xeee4b28d3108ca 0x11bc23584651861 0xcac6a389748793 0x33ac4a044419802)) (q (w 0x16e41aa8b1916be 0x21ac220824d0076 0x176414e82991762 0x25e446283bb0c12) (w 0x11ac2328d4b0792 0x1f021ddc8c508de 0x34d446f43c987ea 0x4545ea43bb8776))) (q (q (w 0x110608a816e87eb 0x3524198807b1282 0x182667b816289f3 0x1d521ddc30b0775) (w 0x19fc34646638d96 0x1c6e38d8c2e8e53 0x25d414e8b191a79 0x298e08681648eab)) (q (w 0x2ac608181130e81 0x4c02a80530315 0x62e02480a680ab 0x25d2617c10502d1) (w 0x34c62978cf78d42 0x1d5435a85730d41 0x18a4237846512ea 0xeee1dd896c9a6b)))))) (q (q (q (q (q (w 0x7e469bc30d1049 0x34f6314869a9a73 0xa744b289eb0bd9 0x26ca6a1c629053e) (w 0x21c28c8d4b8276 0x355e1a088491aab 0xeec47b8d3912b5 0x12046ab89309a73)) (q (w 0xcd44a083af09ce 0x35240738117045a 0x16e419483270c0a 0xd0446f88491a86) (w 0x23dc14f829d066e 0xd544a7896d0776 0x16c44c28d309aaf 0x355c4ad8d390b06))) (q (q (w 0x34c64a7862906aa 0x43c0b2827b0655 0x21ac42488df0276 0x7b40f983371116) (w 0x34c41dc81d303c6 0xeec47b82eb1a6e 0x1e8c3f48743134a 0x4ec19a4d318fce)) (q (w 0x34e41a088489a73 0x34c41c983991116 0x350a698c3bb11ee 0xcdc33e88df0c0a) (w 0x355e4b683bb11ee 0x25044ba84e717b9 0x21ac073811706c6 0xd543148c8d0652)))) (q (q (q (w 0x2da65b4850497bb 0x34c44bc4d59845a 0x178a698cd570fba 0x24c2154c2a9055a) (w 0x181430589651aa6 0x355e19b88de9aa7 0xc9c195810f071d 0x23da6adc29f0532)) (q (w 0x34c669883bb0b42 0x1d021e2c4190789 0x4d45c24d5d8202 0x7b44354d5f8202) (w 0x2f741c48d370772 0xc9c3a189d51ab6 0xcd43f487df0726 0x2f0c4a083310cfa))) (q (q (w 0xd0413e88df1092 0x180c17585a1066e 0x25e41dd88f71a62 0x9d4131427d929e) (w 0x29241e24275809a 0x350c6ab4bdd9326 0x180c3068605118a 0x10644984d3192da)) (q (w 0xcaa69bc519129e 0x237c424825f1562 0x168419b834104de 0x9f613e83bb11ee) (w 0x2a321ddc67f0d1d 0x1b1c3854d5787e6 0x2cca6b1cac31ac3 0xdec4354d658a66))))) (q (q (q (q (w 0xa6459083ce9acf 0xf52590c27d053e 0x9f40e981eb1ace 0x35a62a3886a9acf) (w 0x5a26b5c5830b59 0xe4c69c4d6d8222 0x35c61f584f69adf 0x21ac10a837b07a9)) (q (w 0x13946b38b930a8e 0x9f4235846512b6 0x35326b3c755097a 0x18ac3338d4d8c36) (w 0x353a6b9c27d0c52 0x199c3018d731ace 0x9f4314862b0cd6 0x185c0c54d6791ee))) (q (q (w 0x10e420c894e9ae7 0x180c33e87e70eba 0x209403384bd0cce 0x19ac26e893109c6) (w 0x359c13e86290c56 0x253a6b3c84912da 0x20940fa85b50b06 0x19f463e84bd09c2)) (q (w 0x18146a188c49aeb 0x9f43348d750c1a 0x25b46a786290c56 0x35d629f86ce9a9f) (w 0x253c218c5830861 0x353c4988d7792da 0x256c359897512f2 0x17826a7c8f70d6e)))) (q (q (q (w 0x2d726bcc5e5046e 0x35a61aa837b1ad2 0x25e43598d7712e9 0x35de47b86b712b6) (w 0x35ee2c3864b0d51 0x353c6bb8d4d1261 0x132a6a6c8491ace 0x4fc57344cb8eda)) (q (w 0x95420f87268edb 0x353e01185e484ab 0x130c1f48c0b0b6d 0x21241a08d4c87d3) (w 0x18a41c48ba09093 0x137e26f85ca9743 0x353650981470b75 0x359e094812d0d95))) (q (q (w 0x35de34183590d1d 0x2d5269ec5611a79 0x2b726bec53f1a9a 0x160c4bc4add8a8e) (w 0xe5c1ca87189aff 0x360e1d383d29b03 0x1d564ba86b50ea9 0x2ebc5588b8504c5)) (q (w 0xa7419a81cf00aa 0x4ec237846b053e 0x20e44b24d859092 0x94412f87271562) (w 0x139c1fb4d879092 0x87413e8a4687ef 0xe9c6a04a479092 0x253c5238d418726))))))) (q (q (q (q (q (q (w 0x351e6a38848948f 0x2bae35a856715d5 0x26946a086b71641 0x1ac41354b218fba) (w 0x9ae13e86290c56 0x1ddc168870d04b1 0x27ac355845d0f02 0x25d46ad867f07ee)) (q (w 0xcd42c5839304d6 0x10645f08d870a16 0x29244d2896d0bae 0x139c3ef87dd1326) (w 0x24c44a0867d0662 0xa7c14e85190a2a 0x9ae42489170c3e 0x5a40b680711561))) (q (q (w 0x3943a04d419092 0xcd412f8ab11ab7 0x350410383af0312 0xa745d087451a92) (w 0x2e86424846f053e 0x1c403d81891ab5 0x35040b582070426 0x3506424846f053e)) (q (w 0xcc46a480091281 0x351c4ba43319092 0xcc41358ba11a82 0x9ae0c58049129e) (w 0x19f43ee89a5148d 0x1a6a135c26b0eaa 0x1e0c4ea89a10a5e 0x1d5627386290a16)))) (q (q (q (w 0x26864248d3712d9 0x222c07c85930ea9 0x1ad45758d8310d6 0x250410e827d0c52) (w 0x1d564d088490a2a 0x1d544ba8b210cf9 0x1d644b2475591be 0x199c498805d0c2e)) (q (w 0x27040938cab02da 0x32dc2e8852f097a 0x222c2d180f90b26 0x34f46c1886b1282) (w 0x11ac31586b515d6 0x87413e862908de 0xcdc47b87551092 0x1d660c5826b11be))) (q (q (w 0x21ac4a0836716bd 0x1c43a08101020a 0x13e40b48b5102da 0x62c3aa875912ea) (w 0x237c19b88f7043a 0x256c4a7884904d6 0x13e6043889884d7 0x24c2135c26b12f1)) (q (w 0x18a4315860b0842 0x9ac301895b04fa 0x2ec469a426b92da 0x2124344837d18de) (w 0x16d40fc88248843 0x19a413584bd09c2 0x1d660878b6e8eab 0x18a4315861b0ea9))))) (q (q (q (q (w 0xf144b6475584fa 0x29244c98d3904a2 0x25f44b643c59092 0x24c41e283931312) (w 0x264c13585830eaa 0x1f9c3d187dd134a 0x209635989748eab 0x1acc333495b8cd6)) (q (w 0x25b44be89310c36 0x19f24d0c98912ea 0x23dc13187558eaa 0x25e414e8d85040a) (w 0x212409d833500aa 0x11ac13585a50b3a 0x303202ac29f08de 0x73c49880510c36))) (q (q (w 0x23dc3ee8205078a 0xce419b867d118a 0x18a4315805511be 0x11ac2d2859d04fa) (w 0x9ac4bc858308de 0x168202ac8490276 0x1541d388f70eaa 0x35a4194405592f2)) (q (w 0x9ac21089751a8e 0x28c40c480e484c7 0x97c3a28ab10e82 0xcc45b3833512ea) (w 0x23dc1d785a10732 0x11bc14f829d04c6 0x9ac4bc85831092 0x32d202ac0551116)))) (q (q (q (w 0x14fc49889410222 0xe444ba8b5d0862 0xf4c1e686b306aa 0x212413e829f0532) (w 0xcdc47b897904d6 0x237c19c88c512da 0x29d44ad418980aa 0x8442da886b097a)) (q (w 0x18a4315818903a6 0x23dc2c1884904fa 0x1e8c3ef8995066e 0x15446f867d0fce) (w 0x26820c4c26b12f2 0x26940c483931a76 0x231447b87dd1326 0x237c19c83370cfa))) (q (q (w 0x9f4314862b00aa 0x15613589790b06 0x17f20c4c07b14c5 0x5aa131c2cf05a6) (w 0x2b6c4354299822a 0x9ac42481d30422 0xa7e30b824e853b 0x21ac2b9836719ed)) (q (w 0x1694314846f08ca 0x35b2167c35504d6 0x4346ae43318422 0x8141e643af9092) (w 0x108629f8b5c878b 0x34c402ac055129d 0x11424f81d088df 0x2a6c67780d9004a)))))) (q (q (q (q (q (w 0x264c4d284f309ea 0x1e7c3ce89d507ee 0x14fc2c185ad1396 0x1acc4ba89790cfe) (w 0x184c3348667097a 0x18a430f862b0c22 0x154301827d122e 0xeba0e8c4e704d6)) (q (w 0x154301827d1a12 0x16941088b6f1092 0x744462826b09de 0x11bc47b8849129e) (w 0x350c302896c875f 0x74446280550c06 0x15ce23788f7129e 0x227444588251b05))) (q (q (w 0x35fc1908911053a 0x13bc13e822d059e 0x1dfc36a80f90a82 0x237c36b89d50f3e) (w 0xa7613584e710d6 0x24c4694860f1a7d 0xa2c0ae8161010e 0x9f43148465053a)) (q (w 0x231427780550c06 0x222a14ec84903a2 0x5940e9820519f6 0x1b5c4ea879f1092) (w 0x9ac273886b11be 0x253c1d78573053a 0x19a214ec46f11ee 0xb3e040808709ca)))) (q (q (q (w 0x253c0e888c5053a 0x18a423584650c56 0x9ac2d2884904fa 0x11bc47b80550c06) (w 0x16840e888f6853b 0x18144b241d1918a 0x21246a4896d0486 0x180c13e828b00aa)) (q (w 0xb3c0e8829d00aa 0x11ac232862b03a2 0x1694424827d0c52 0x253c02a860304d6) (w 0x25046a9896c83a3 0x15602a860303a2 0x143a0e8c04513e1 0x9ae6b386cb083e))) (q (q (w 0x294213ec0530af1 0x302c279429d8d62 0x1b743ea42cf87e2 0x31821d7c6270522) (w 0x163c2858465893e 0x1c843cb855288d7 0x12d4052842a88df 0x14722b9c45101a6)) (q (w 0x15e6229845109ba 0x1d8a1d7c625075d 0x341c2d884970a62 0x167627385b50a16) (w 0x2f6230fc6310d1d 0x15be44d856f0b36 0x1c4a314c37d157d 0xdc091462b8696))))) (q (q (q (q (w 0x21ba36acb611802 0x159c44d46dd9322 0x29a3a0c2170d6a 0x1e4c2a947558686) (w 0x1f0c3418cf08aa7 0x1e4e29b8715141e 0x220a3cbc6830d1d 0xdf456b83d50d6a)) (q (w 0x21265cf888c904b 0x154e38a87930aa5 0x1e4e0ff82171105 0x238a435cb6112cd) (w 0x14dc22e849f18c2 0xe7a445c8dd07b6 0x31845b3834905a6 0x1b1c389489d96ba))) (q (q (w 0x19fc1fb845c8d8f 0x187a462c58b0b1e 0x305c21148df86c2 0x1d8c365875301ba) (w 0x318433f849f08ba 0x332247bc045134a 0x245e4f388570426 0x306a498c0730f49)) (q (w 0x2eb24a0c95d06fa 0x19ba4a7c10f06f6 0x154a4adc63b0c2a 0x154e29b8a0f06ae) (w 0x25961f684151a39 0x25741be86b31411 0xdf435a83d492db 0x196c32c844c92eb)))) (q (q (q (w 0xe242978d211446 0x14fc42585411056 0x23e464188568cb3 0x10741298a0e92f3) (w 0x2686641886e84a7 0x2a6437680030265 0x14c423d815510a2 0x272e641884e9383)) (q (w 0x212c5fd85d91835 0x150429f852f1066 0x253e108894e9447 0x291e5fd869f10da) (w 0x21ba528c94f10dd 0x8644044a639762 0x15344a04ab18422 0x2104297894f10c6))) (q (q (w 0x17642dd89418eaa 0x14bc2a6896c957f 0x1f4a4b6cbb110c6 0x25b42dd4aeb86fa) (w 0x21044778abf12aa 0x20d255fc75511ae 0x1acc436497992f2 0x25e4511894f148e)) (q (w 0x150429f852f0bb2 0x4bc36588509447 0xe9c3578875093e 0x84418280450726) (w 0x232c47088550706 0x30141f98a231746 0x264c4d284f70a16 0x284c3ef87dd13aa))))))))) (q (q (q (q (q (q (q (q (w 0x1d540aa84e70cfa 0x168455f85410a7e 0x294442643058092 0xc14511c8e312f2) (w 0x1d54297853f0a82 0x176402485a1157e 0x18ec69043058b76 0x15045fd88431096)) (q (w 0x1acc50a4a478a7e 0x29445d8886c94a3 0x15042978755148e 0x298c4264a478a7e) (w 0x1d54523897894c7 0x2afc2a0853f060a 0x1a7a182c0490b42 0x21541c18a478d66))) (q (q (w 0x150418288cb11c2 0x168455f852f0a7e 0x3472182c5bb0092 0x2afe07b85390a96) (w 0xca2590c9a11099 0x25b44a04ba197f6 0x1242d0884111de 0xf9c22e49418eaa)) (q (w 0x25d610e897492db 0x2d844ae8a9f16b9 0x250402485a111de 0x250618b830501ce) (w 0x11725d6c68717bd 0x1abc356849f0d0a 0x1a1424f846e97bf 0x1f52605c6ad0d5e)))) (q (q (q (w 0xf9c4b283df0d0a 0xf7e07684e707d6 0x146426e86150899 0x2ca602a8b28981b) (w 0x2c2260bc3a707a1 0x306e10e8b0980aa 0x235a65bc0a500b5 0x25064a080490672)) (q (w 0x2b6c07b81db0d7d 0x232a678c0d902aa 0x2d84419497992f2 0x18ac24f872299ef) (w 0x301433a8ad50d52 0x125c0db85b48c57 0x11cc2644ad597be 0xd243564cfb892e))) (q (q (w 0x2b544284d218d0e 0x214256acc050a7a 0x1aa4099849f0dda 0x30140aa8687175a) (w 0xb2c0614687808a 0x1cfc37e839f03f6 0x4cc2da86c90dce 0x2b545ef84970942)) (q (w 0x114602815510a2 0x2042061c6870a7a 0x7ee67b8cc716c2 0x9b2364cba111c1) (w 0x7ea165c2cb05a2 0x9b2051c0a31852 0x330417684230bf2 0x1abc16587190146))))) (q (q (q (q (w 0x7ea051cc050b4a 0x3020fdccf71562 0x6dc0de871905da 0x1c743a880a3073a) (w 0x301409381550e46 0x125c2da40a3808a 0x1b240fd80a303ca 0x1bd437681790266)) (q (w 0x25e434380c30db2 0x13cc5e2853d0a7e 0x7401280210046 0x33c407380d90d76) (w 0x1142d08339060a 0x264c4d287a30a16 0x1c4437d86db13aa 0x1f7c3ee87e7024e))) (q (q (w 0x169433e8a130fd2 0x55427384ef1282 0x1c8c14640a38eaa 0x5a2060c4150832) (w 0x14dc3b140c38a32 0x159c42e41bd8a92 0x18542f741fb9252 0x12840e042cb8c76)) (q (w 0x64e0cc8193157e 0x20d44788c0d11d1 0x1244af419991de 0x213a2fcc0a30943) (w 0x13ca343c88d0ace 0x2c2447846d992da 0x1bf659088e28db7 0x15042d089790d92)))) (q (q (q (w 0x17e405187550a7e 0x28e19c830501ce 0x742364cb6111c5 0x264c279850b004a) (w 0x284c3ef87dd13aa 0x7460aa84e70cfa 0x1e8c285804519e1 0x284c3ee87e71326)) (q (w 0x25060e884e70cfa 0x1d5419c83050146 0x8445a040a38bf2 0xc1602a884d10de) (w 0x25922fcc5411445 0x213a4b2c3e70836 0xc1447d496d840e 0x1ac435988ee860b))) (q (q (w 0x23ec35a895e9447 0x2e8623e86369563 0x12742c881330a1d 0x14005845d0dd2) (w 0x3b407d815509ce 0x2f1644d88408017 0x25744778c0111ad 0x150437e897a9853)) (q (w 0xce405187550b06 0x29405880508dfb 0x220c4e283a7039e 0x257c3e68593027a) (w 0x23bc46b8b610206 0x1d5437e884112ba 0x12419c80a30af6 0x235c66b85bb0b42)))))) (q (q (q (q (q (w 0xce43aa884112aa 0x4bc06f4cf18092 0x1ac44af40df82e6 0x34a635888d682e7) (w 0x1bf667886fd0b75 0x33c609b813d0f49 0x2afa061c2070185 0x2d844774abf81d6)) (q (w 0x1242d0895d11ae 0x34c637e80e70672 0x16844718b6111f5 0x39c698858312f6) (w 0x1bf619c80a30dfa 0x198e01289650cc5 0xa82698c01d0875 0x15405442a180aa))) (q (q (w 0x295602a8a548153 0x2ada1d1c0550745 0x1542434ab780aa 0xdde02a8376890f) (w 0x2bf21b9c05506e5 0x1545924afd80aa 0x2ace02a8ab2964b 0x2d0a59fc055167d)) (q (w 0x1545054b4380aa 0x2e5e02a8b969417 0x2a424c5c0551315 0x1540084a9180aa) (w 0x2ede02a8bb68023 0x525ddc0551775 0x15400b401580aa 0x312e02a8c4a802f)))) (q (q (q (w 0x3192628c05518a1 0x1545884c6580aa 0x2d5e02a8b569623 0x129a5a0c0551681) (w 0x1540af44a780aa 0x32b602a8cac82bf 0x27f2459c0551165 0x15465749fd80aa)) (q (w 0x15602a8b2e995f 0x16da597c4751a61 0x1b2c0f8845d08e6 0x1aee01281550d76) (w 0x3414698c13b02c9 0x160c4b84d35909a 0x334a69bc2650146 0x1244ab4d3b8a7e))) (q (q (w 0x55406c86be9a7b 0x34de69b8d3c9a7f 0x1a4a69ec1350f49 0x188431388dd153e) (w 0x18da349c7df132a 0x19c4346869106d2 0x1b2c5f087c317ee 0x350622e8a990e2a)) (q (w 0x11f42db81970d29 0x5540758d4108e6 0x28c2be85810eaa 0x34ec012853f04ca) (w 0x264c3ef899509ce 0x1f9c3d187dd1492 0x298c47d41978cfa 0x19f4349819711c6))))) (q (q (q (q (w 0xce43aa86fd0a7e 0x28c2c18d3701ce 0x2d7c4af419784ca 0xca45d8835510c6) (w 0x12442088d711de 0x39c13283390eaa 0x8344164197832e 0x218a349c9c51082)) (q (w 0x218a531c211043a 0x1745c44d379322 0x4ec1038165122e 0x245e41a88ef10ee) (w 0x34dc5c4c6b71685 0x9940cb86fc9a6f 0x35060c588ee832f 0x99405188fb0b06))) (q (q (w 0x351e29f85ba9a87 0x9940c5819712be 0x354e00887d69a93 0x35261328d490df9) (w 0xcd413ec27d039d 0x213c6adc13b074e 0x35740878d369abb 0x35760a083349a6f)) (q (w 0x99469b818b1081 0xad46534d378d26 0x2c9415087d7079a 0xb7c0be817b00a6) (w 0xe9c19a81cb039e 0x20cc42a88750276 0x2dcc29786931a6e 0x15ec19c87550b76)))) (q (q (q (w 0x164c2c18d43032e 0x1bf413280a31a92 0x14e13285a104ca 0x3494360825512e1) (w 0x19f43ee8a4902aa 0x99405187550942 0x14c36680f701d6 0x2f3a0cbc67d0fbe)) (q (w 0x19fc4628729062a 0x26542798be9032e 0x19f43ef87dd13aa 0x55419c80a309ce) (w 0x3ac02982650eaa 0x9560c5895e832f 0x21ba15ac2a906d5 0x213469a83158422))) (q (q (w 0xb24136805d11f6 0x177c3188253141e 0x1f5434182b50d2a 0x36c2878d450baa) (w 0x1ce407e800701b2 0x26544c98a490dc2 0x349422e8711131a 0xfc43f487df0fba)) (q (w 0x34ec33e83f307d6 0x139c2c085830afa 0x28c3aa81550672 0x65c073805304ca) (w 0x36c3ea42538942 0x1ca437185db01fa 0xfcc129867f118a 0x1f744ea899509e6))))))) (q (q (q (q (q (q (w 0x28c273867d0fbe 0x9943aa81550672 0x65e2dd819700a6 0x235c477894f10c5) (w 0x1a2c5e742539082 0xad63628be284db 0x14fc2a6818b04a5 0x1d5419c81970a5e)) (q (w 0x65e02985d904ca 0x2562129c58312ed 0x28c0cb82530316 0x65e13285a104ca) (w 0xb264ae8b6111ad 0x16ec47d80e70d91 0x28c19c858312f6 0x16ea1b5c19704ca))) (q (q (w 0x23bc16484a181ce 0x65c19c804906d6 0x14bc2c185f88593 0x65c164825506d7) (w 0x28c19c80530bb2 0x2b2a12ac2650eaa 0x33146148825006e 0x9f442445f996c2)) (q (w 0x212c446813b074e 0xf4213ec6930bf2 0x4ec1d38b8b1316 0x20cc47088750d6a) (w 0x3504349827d11ae 0x1d541b582550b26 0x994051857b0672 0x14bc0cb80530bb2)))) (q (q (q (w 0x2afc27b40538592 0x24cc38780c28147 0x30e425895d169e 0x14a0cbc0170f49) (w 0x314029c2650b42 0xfc4135845c818b 0x13d42798beb01d2 0x1b7212ac4e718e6)) (q (w 0x23ec6a380e701e2 0x2e2213ec84d12f6 0x257c44788fb041a 0x107c360427d84fa) (w 0x1d8c28780f701d6 0x2754366899309ea 0xb2627387df0fba 0x114452e848b0c8d))) (q (q (w 0xc2c26e861b0cde 0xdec10b89fa86d7 0xdac209850e8bf3 0x19c3ba89351326) (w 0x1bc441484f500ba 0x21bc0e9821f01e2 0x139c35b85f91686 0x257c47d812b109a)) (q (w 0x176413e8585109a 0xcec470427d818a 0x1a0e19d883486d7 0xcec426468b9196) (w 0x2c92364c8e30d8b 0x9f436446cd85e6 0x1bc64ea8ab884fb 0x241c07380871a69))))) (q (q (q (q (w 0x17642738d3b1a8e 0x81402988c9028a 0xc2c5958b968dfb 0x295c55c47118d6e) (w 0x139c0738af7126a 0x1ce62dd80531192 0x23ec10286fd12be 0x1bf613e897b111e)) (q (w 0x2e22565c053014d 0x87439c4b2b843a 0x1bf42c2827d12be 0x21c30d8b3a84fb) (w 0x5ac2098af88dfb 0x1ce628c80871132 0x17c213ec27d11f5 0x213a57cc2410c2e))) (q (q (w 0x2f3e3c98863041a 0xc9c5f1c25b15f9 0x185c639c8b30506 0x9f44b48cf90482) (w 0x546a940c5818a 0x8f41184ca7802e 0x31436442318c2e 0x185c11e8ce0818b)) (q (w 0x146c537816899c3 0x17bc54c8243085a 0xd5434a862d08fa 0x1f7c4ca8ce1195e) (w 0x81433e83e5004a 0x16042be8d051a76 0x55427384ef0b4a 0x185c18580e7028a)))) (q (q (q (w 0x330c57e4d3592d2 0x3e41824cc38482 0x1adc1ea8cc311c6 0x185c69a895f043a) (w 0x25ec4b481450616 0x16ec0628acb04fa 0x9f60738838818b 0x34d6205807b0515)) (q (w 0xf32062c0c511f5 0x34ee1d18d379166 0x1b241be84430b75 0xdc44594443818a) (w 0x27be10289ee9a83 0x34146a1c2051611 0x262c4598bb29a93 0x8745d9c9fb06e2))) (q (q (w 0x2ac6558895f1aa7 0x14c22188c91a92 0x28c442b40c5818a 0x31606288fa8887) (w 0x73a6a4c243050d 0x2c609c80b10392 0x72641680f510e9 0x20cc46d80e904d5)) (q (w 0x2fdc5614d6989ce 0x35fe27080d49adb 0x3ac16487770d75 0x2dbc0fe897110de) (w 0x341441c813b12d2 0xc5c4bd88c9109a 0x39c2d2805309de 0x1e8c3ee8a490b76)))))) (q (q (q (q (q (w 0x2fac27384f30fce 0xd0433e87df13aa 0xb2606285810afa 0xb2435dc33711c5) (w 0x186c22842c9818a 0x4400a819697d7 0x21341a080c4832f 0x257c39c89349b0b)) (q (w 0x39c16484e71572 0x264c3ef89d50b76 0x3614565867d0fba 0x39c565883912d2) (w 0x3d446b42c98b76 0xcdc4194d879082 0x20ca6c5c3411b13 0xb244714d8d8682))) (q (q (w 0x13e2164c0c5066e 0x2a9c3d244f98a32 0x26dc67187269b1f 0x364635885ce99c7) (w 0x364e30b863b0bdd 0x143a6cac3411099 0x81c57b4d978836 0x366e427885d1b33)) (q (w 0x179237ec5190df9 0xeb469c4d9d8baa 0x2a44464825b1a0a 0x14c2dd80e70652) (w 0x241c4f48b6c9b3f 0x36864b484f31572 0x1ed42f28739120d 0x36843ba877b1326)))) (q (q (q (w 0x20e411689690baa 0x25c44af84e70656 0x1d1453784a10e73 0xb246c28d9f1596) (w 0x20ac07c88328593 0x185c2f544a19576 0x290c4b688628ef7 0x7f410188088f6b)) (q (w 0x213c107880a920f 0x186c4014907920e 0x4ec0fe8b6e92db 0x1aea521c5a51a0a) (w 0x24ca062c0c50592 0xb26463895d15ee 0x22f26c2cd9b10c5 0x186c1444d9f96de))) (q (q (w 0x18641434da1861a 0xd0447c4da38482 0x21c28c816a9b4b 0x36a620984f89b4f) (w 0x21026d5c3411195 0xcdc51f4dad8676 0x286e09e8a1a9b5f 0x36c6080810d0f99)) (q (w 0xa826d9c33711dd 0xa146dac2f70606 0x5f41504db78c36 0xddc0d881ad012e) (w 0x23e450e87a49b73 0x21da6ddc8c7111a 0x215a6dec201042e 0x23a26dfc21d0426))))) (q (q (q (q (w 0x137a6e0c9e7102a 0x4c46cb44df8a32 0x257c10b8b889b2f 0x3142a6886f0a7e) (w 0xeac1504dc391c6 0xcd40ca8dc5875a 0x18044db825112d2 0x143c447812712e2)) (q (w 0x65624e84a30b22 0x10646e3c5d51585 0x24d44b48d9712e2 0x84c0878af71072) (w 0x6f41a08707109a 0x264c52481950f32 0x370c47d867d0fba 0x232429184e711c6))) (q (q (w 0x257c2a4892100a6 0x3142a6886f0a7e 0x129a3ccc33b032b 0x96c028817d164a) (w 0x34e424a81cf0396 0x223c2cb8bcb0276 0x257c10b89210af6 0x21c537816c839f)) (q (w 0x129e4f489350da6 0x1b040978be112e1 0x139c6cb892107da 0x365c00584f69b87) (w 0x1f744ea89931b86 0x6f4253867d0fbe 0x1e6442681cf0b22 0x232429184e7042e)))) (q (q (q (w 0x257c2a4892100a6 0x3142a6886f0a7e 0xcdc47d41cf832a 0x6560ca81cf094f) (w 0x28744378aa30f51 0xdf42dc8d050a82 0x73c662895e839f 0x23ec4bd852f11c6)) (q (w 0x85c1c189fa839f 0x2a8e6a08d828f33 0x2324062833b039d 0xd04426819500a6) (w 0x5f469b41cf909a 0x4ec43781cb0706 0x34142a08bcb040a 0x23ec558857b0b0a))) (q (q (w 0x15044d086ba9563 0x6544bd81cf1562 0x34de06280531192 0x2afc6d38d971269) (w 0x350649084e701ce 0x16c26682e30171 0x368c4b4405b889e 0x16c2098ac30baa)) (q (w 0x1ea401e825f1436 0x24d40438da70206 0x13dc1f28dc313d2 0x1f7c3ee89d51492) (w 0x29bc4b8895f09ce 0x16e44780531192 0x1d145378d410cfa 0x1d8c10d80531192)))))))) (q (q (q (q (q (q (w 0x240c38585230b22 0x34dc4af8207111e 0x6544bd89a10a96 0x2e3c49080c5039e) (w 0x13dc6e189348173 0x1f7c02d89d509be 0x6cc383895f09ce 0x1d8c2cb8d410cfa)) (q (w 0x2484291852f0af6 0x26842a58d3712be 0x25ec3a28a6f018a 0x14c46481cf032a) (w 0xeb4548405b8172 0x9443758d390173 0x1efc4db860112d2 0x12742518591111e))) (q (q (w 0x113e02988c912e2 0x73c2278b8f00b5 0x2ac435d819512f6 0x14c46480c5039e) (w 0x364a02dc19512f6 0x31d45aa40c58482 0x6546a68940832b 0x2a3447941959a8e)) (q (w 0x73e27389d907e6 0x742227c0fb1a7d 0x139c27a85b103e2 0x13364a085ba83a3) (w 0x10bc474808717d5 0x137e25e83e50826 0x16c4291c1d316dd 0x16ec3f380e70f46)))) (q (q (q (w 0x49c2d284ef0cfa 0x1dcc264454b9426 0x142398497085e 0x16b427981d103f2) (w 0x27540aa85b10b76 0x1143f387a30fbe 0x19f43ee89930a16 0xc9a0e8ca1309ce)) (q (w 0x138440845918472 0x622cbc45103f2 0x18060088017002a 0x1efe46b883912a9) (w 0x275441c8da715e9 0x19f42dd87df01ce 0x49c509490389ce 0x1f744c98b949283))) (q (q (w 0x5ec4fe49d989ce 0x2bd61a088409563 0x20ac08381190f95 0x1d7e340875e96ab) (w 0x1ec4108cd90fb5 0x1f5a410c0710102 0x27f403d807102f6 0x14644d949fd82ca)) (q (w 0x21f455c88849367 0x2e3e1f286fc9573 0x2e5626e861b0cd9 0x139c20a89650145) (w 0x36c45b740a38a72 0x23a269bca6310c6 0x24744994d4189f2 0x365e1d082a09a9b))))) (q (q (q (q (w 0xc2c61ac3cf186a 0x8fc51389349b47 0x106413982710482 0x25c45cf84131806) (w 0x1e8c447850b1afa 0x1f9c093812b1326 0x13bc33e8a130fba 0x289e02988c909ce)) (q (w 0xf344cd827708a5 0x300e19d88e29337 0x257c28e8a270d91 0x289e02d884d09de) (w 0x2b5a6bec0f10fc5 0x96c57e832704de 0x4ac4478b9f041a 0x21344718a13024e))) (q (q (w 0x17c26e1c0531192 0x370a13bc27704de 0x16c4268a270676 0x14fc2a54a2791f6) (w 0x2c842a084cc9b87 0x257c6e1897b11c6 0x2324513814500b6 0x205449a44cd80a6)) (q (w 0x2cac26649e993d2 0x133647d8a2711c6 0x114431d86411839 0x21c30d866f0516) (w 0x104c25e84c7126a 0x1e7c28585af0616 0x30243ba89d51326 0x21bc41485410dae)))) (q (q (q (w 0x13bc0e982110432 0x23ec6e1897b09ce 0x34722d7c0531192 0x2c244bd4b2b87e6) (w 0x13344af85af1b86 0x23ec02988c900b6 0x10644b844cd944e 0x27a42738b910b5f)) (q (w 0x87402d8a13024e 0x289c47d84cd0b4a 0x262a266c0531192 0x13324f4c9fb1716) (w 0x16bc49a4a279b2a 0x264c6d3850b1717 0x284c4af87dd024e 0x16c2738dc30cfa))) (q (q (w 0x39c02988c9144e 0x16c0e88738983b 0x29bc0738145099a 0x289c02988c90e8a) (w 0x264c4be89348e73 0x17944af87af1b4e 0x175439c84f10a82 0x25a4537822d12e2)) (q (w 0x2c8441c87450656 0x139c0738c1d12f6 0x2324513814500b6 0x13e449a473980a6) (w 0x25c428584190826 0x13d44af87751326 0x133402d84e703a2 0x14c4648a27028a)))))) (q (q (q (q (q (w 0x26844bd4b218e72 0x14c4648dc30a82 0x139c6d4850a9343 0x257c02988c9126a) (w 0x2c8402d8a271342 0x27545c784f6983b 0x139c49a8c1d0f06 0x257c39c80531192)) (q (w 0x16c5138b211342 0x1ce420c8b908e73 0x16e02d84e712e2 0x270430c8b3d0bb9) (w 0x133402d86ba8e73 0x160c29f819480b7 0x20d467b884a832b 0x359c24b845c899b))) (q (q (w 0x3cc2da8bc91a0e 0x51e1ed8583028e 0xf3a0cac1950999 0x51c0ca49a18d66) (w 0x1e8c2c18a1301ce 0x1f744c98a9b0fce 0x656273805b0cfa 0xfcc5468b6112dd)) (q (w 0x139c5fd8b0110d6 0x110e22188f8944f 0x178a513c4cd144e 0x1a842ea822d0c5a) (w 0x212c42288431802 0x259a546cbfb0dd6 0x2944273896f1aae 0x26345fd86eb151a)))) (q (q (q (w 0x19f43ee89930fbe 0x114c03a879a9643 0x215c0e78aa5020e 0x14c590883511f2) (w 0xf9433e87dd1326 0x21f450e8790839f 0x24cc0958aa5020e 0x73c41d88e910ba)) (q (w 0x13bc2d2851d144e 0x2a6c022841307b6 0x160c50987dd1326 0x14bc27b847b1a8e) (w 0x65427a85410a62 0x19f43ef89d509ce 0x20d20e7cacb00b6 0x175c1f681bb151a))) (q (q (w 0xf6c4c68583039e 0x351c3ee89931536 0x14c429784f708f6 0x139c0ca84f50a82) (w 0x16c33e87df13aa 0x266c46841cf9596 0x25941d381ff173e 0x4ac094838310ea)) (q (w 0x232c41988e110aa 0x169428e8acb039e 0x160c509812709de 0x264c54d841307b6) (w 0x13dc1f28d470fba 0x65427a85410a62 0x19f43ef89d509ce 0x1a4c388419580b6))))) (q (q (q (q (w 0x219a0e7c841105a 0xf6c462826b1322 0x39c3ee899309ce 0x73c6be80f301d2) (w 0x19f43ef89d51596 0x266e02d8593032a 0xe14513cd671189 0x73c079899b0a1e)) (q (w 0x164c0ca8acb09ce 0x19f43ee89930fbe 0x9ac47941cf80b6 0x20d446280e901e6) (w 0x1f7c27381cf11ca 0x16c33e87dd1326 0xe165c48862839f 0x220a4cdc30b15ad))) (q (q (w 0x2b2c1bd899b1712 0xe1402d8593179e 0x2dcc2c98195179e 0x34ea1c2c05b039e) (w 0xc4c135499b82fa 0x9b43188cdd11e6 0xd54567868f058e 0x20e447883f30652)) (q (w 0xf644c9867f09ce 0x2b3c2c882a08627 0x50419a83ad0756 0x41c08c879b04be) (w 0x20d443b88570626 0x2dcc1ec88c5070a 0x139c0e784f709ea 0x26544ea85931596)))) (q (q (q (w 0x1f7433f87df07ee 0x6b208cc05b0cfa 0x3cc6b441cf9336 0x233446287dd1326) (w 0x16c33e87df1066 0xbfc0e743138232 0x1adc5cb4385879a 0xdfe592837f05e6)) (q (w 0x72c01880e10fad 0xe1417f899b035e 0x28741d3837f079a 0x215418984f50a5e) (w 0x20cc43a820d1afa 0x139c08c88d71196 0x164c2bd81951596 0x16c33e87df13aa))) (w 0x63 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089819494550180372486),(4,117110136447109),(5,465523892145839736004465362548103865081862),(7,8412688192242479177875),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(20,515044718053547161499015979150),(24,3083235776805246819953510753763380),(35,12027664488512367419431),(36,1843241),(40,927845987111796879),(41,57180443811881),(42,9445746381770133455005),(45,567511834144989269),(81,462801633169899980844313658383171229728774),(83,1376296),(84,4422080338314117699579800034803847),(88,4503234736435614099234905578946695),(90,792726454291046533),(91,4503205020737253030085446568378502),(92,1139515721770246303),(96,2150183035919168982243682177048642),(97,5111533687852387182614710202204184),(98,1139536612960936105),(101,53199193175658590463164552),(103,9445872496856035664072),(111,1062178850868924119162109984787),(146,954862087519248519),(161,86871620378757),(163,58488607943028570159653938817478615061),(166,58492684702407144246499531251719020567),(170,548888),(171,67),(175,139103321989265),(177,8265100717857529208985),(185,141304223744096),(186,3166850113202627131669033295454382120826470417),(195,5801001907481576369783034735730710),(196,6235720159176139391109),(197,1843368),(201,26125523834747035747821853432657438059536396206086),(202,376365812314335055572365738036),(203,1135026966690889852),(204,490283500006171842738209161240),(206,59153161088741666315623555506903744578),(221,465523892125557326400555437718122614956036),(222,119688268305299409180672066),(223,125906229371013),(225,3189150858733424164177580376726053472253952017),(228,6641539518845151330325),(231,4462608014484391613099742269251732),(232,257520848090887016794078847000),(253,9335047906772287815708),(274,7969754636150751002757),(275,115465033918161135172050969),(276,1153060608666992733),(277,9445872504003465158832),(280,15369347241),(283,10773389459995748507652),(285,8560081978854747472005),(290,7859218307238809895077),(291,4612122917624860639254),(292,1044961020786155653),(297,58830382424151),(298,465562772287855141106436279592508826697753),(299,147279036065467034142336513585044173315239148728465484673228046357),(300,1324083581899038726),(304,586853704731496090487578239174),(305,13208337187768711503919),(307,3137640),(308,25233760329),(309,8296352310013454361379438493581316),(310,1022576255403432186992227033138),(314,97318457368713),(315,1031432078687019175),(318,125906229469205),(319,711654512695975969),(326,222108194734179),(329,1769972931565568044),(331,1026924081684324520),(332,7969952790685863182469),(334,139103321890973),(335,8596993480850920480900),(336,12483674284),(338,15975150612950527803412),(339,58488547103227399698631887506232451104),(340,13134550210374361653293),(343,130870204740245898366582796),(346,262462633392378466706752110620),(347,1153060604975915181),(348,12148121748),(356,623970142477986531192284446760),(357,1139536613296603300),(358,468429893160960036),(359,881516070503235683983752314957),(376,68629144009654251201440942259461283910),(386,1152990778134593560),(394,869283249037230108),(399,855787295844065427),(407,38388006873161902521286687),(408,7969952812676565639318),(437,138550545711129),(441,103915996954781),(443,139100905914525),(447,8301904131812572258461),(450,4462608015089444818717415562256532),(454,864795044384989340),(465,106115691282591),(468,1153027619224289439),(471,15238812103564413272082),(474,38388006895679902000398401),(477,1711437685778645052),(482,7121298999746992791705),(484,8412674674845252124825),(485,981897982155816976),(491,80273342496835),(495,37726427255218218923819748748294928732881879736326),(496,108311694327940),(497,109411205955716),(500,7221409360123449572328093277298720),(506,8301994206003068993669),(507,15385147574503235821645),(508,11953940565911115702276),(517,954875284611965060),(518,1026932878649892996),(519,981901280825409620),(520,1026937276964839556),(528,4686036001856762323004),(529,12027736546106405347334),(531,13826064583),(532,13423403142),(533,13826056326),(536,4686036001307006525513),(544,7969952794534355206277),(545,7084364957209204359196),(549,851250156950847580),(551,25691629156803867679301638),(556,272378244514564324466885181462),(558,15053020595190753755202),(560,112709740839044),(562,14093884498192559104071),(563,113809252466820),(565,115465033918169381509677135),(566,120406322233476),(567,2515281263158786803703400460992540),(568,125359158239381),(575,15053034108739421585474),(576,257522661737839327822798422036),(579,77380550686333686760472748),(580,815235655193903188),(585,1067447680156934276),(592,810733705034899477),(594,1031441426146336915),(595,12885934133),(613,262472305868950137102397882384),(614,5608476799326570840088),(623,58034675030094392188248128),(636,1013420430365892761),(638,1031448024021803144),(657,67707668079098946366111777),(659,126941712488478997090025498),(677,418469978528418460660499406933),(680,2150173130585465956269840052797468),(681,284361177722717743866271213213327654953301500601139228),(682,105181121517887267174752284),(695,23386847547852749235905302103461211309309804347456),(697,4706034071859284608583636526178440),(698,1135030266232471708),(700,70125519862468134890045576),(710,12617982821817683009561),(712,103366241132713),(715,38551689132376393863577733250689695777),(718,65803926046316848081239311119546859552),(719,15034212510),(720,1376321),(723,8301741982433502462088),(727,69275071619143),(729,14056855885013754445856),(732,12617949317),(733,468424944620576788),(734,105560163221545),(735,972894630655205529),(736,2109625643747786017824911181217800),(739,140754468774108),(747,12618144951404268740681),(750,12986944724889504325663),(755,70427898945368676967424148),(756,120960776315013),(761,38388006850642804872568861),(764,9445746381770468958365),(768,981897982155915292),(772,7859218305040390627481),(783,14020088513049668321325),(788,1139514621720789020),(789,63473212897509327714118340331534966802),(794,1639378441399468108),(795,1639370194458083372),(796,1639378441399271468),(803,1135037413527748780),(807,1648378493358686254),(808,1648386740299874350),(810,16040706222),(812,35893233140806562154735664873465356312),(817,1182078345683406502083690742530483288358928390),(829,1878068121400131634),(833,105563317338165),(835,8302030215556687446044),(837,105565197107264),(841,869283245211238424),(861,12080627777),(862,1135013221788254238),(863,19948382936384840604368900),(864,1787965337157812228),(865,38386973855493776128655380),(866,10201579573),(867,19949416080169151068422148),(868,12080840830),(869,1842008532686258180),(870,869298643810984093),(871,6678284360167790911561),(872,11400650838089163833364),(873,7969754636151019479173),(874,76472380379406792505098386),(875,12544222866021097578525),(876,67797524066767048029186841210625007682),(877,1139536060788539456),(878,869294243817963548),(879,7969808679346279424133),(880,3252501),(881,3350805),(882,1153052362329686097),(883,3252503),(885,125906699329705),(886,3350807),(887,12654610563498200170504),(888,15385039471619370270793),(889,3547417),(890,3350811),(891,3547421),(892,16783410208714565355257269412828520470),(893,3547423),(894,1013420430231675033),(895,3252517),(896,3350821),(897,3186983),(899,3252519),(900,3285287),(902,3350823),(903,9297848146914051948629),(904,8301904127414525755551),(905,1819486138784964626),(906,14352044320389790793794),(907,1783483730447679532),(908,1819512527466643500),(909,33551602663459632861003820),(910,14499618272979467206722),(911,1031445275444158665),(912,14794766178158820032578),(913,14942340130748496445506),(914,124826092304153396034289690),(915,1612345298226036774),(916,1711437685778645084),(917,67102393593621030745907350),(918,38091780385586974664184160368549709326000882597894),(921,3252537),(922,1031448024491663561),(923,124825649627337670324174870),(924,79613384027758666841413156818844560145164598507344837224286020726724803878918),(928,76472860125374143060484248),(929,3547457),(930,99517144965253),(932,3252549),(933,2990405),(934,28110329535436439895031814),(935,3219805),(937,3252551),(938,1376281),(940,554661217346772489492417945750),(941,257520848090832965900827885576),(942,3514697),(943,126035128804232467466305562),(944,1612349146651205670),(945,14610298737421724516418),(946,463922444504735766),(947,3285359),(948,3318097),(949,3006791),(950,117108659953811),(952,80273342496875),(955,1612345298225651719),(956,13208620915095327490118),(957,129757741613225),(958,8412616116498780954676),(960,13208332683068834390054),(962,103367843513969610435764303),(963,106390158035979087915786269),(964,38388006850641155605127190),(966,8006756218936638054553),(967,1026900988382969956),(968,900800198816596040),(969,869283249305419806),(970,954843394345042004),(971,1711436585125773371),(972,9445872500153026683037),(973,864771401797632064),(977,3514721),(978,1134987379439861884),(980,80273342496894),(981,80273342496854),(982,80273342496870),(984,103366241001619),(985,37783433336941040001228877),(986,725163659088871452),(988,3837386689776091471910),(990,3449191),(991,8264902534729476866100),(992,8412674663849263308932),(997,684627416702812184),(998,1008886589873487968),(1001,140754468774076),(1002,1860053722890649650),(1003,810728206269186100),(1004,314474552673922235021151223861),(1005,657604719426961424),(1008,3088727),(1009,12544348967910376710164),(1010,7637744768020833747084),(1013,864775251229179968),(1014,548917),(1016,959366236432547868),(1017,1026920232118288521),(1021,64382531684758469925994556),(1022,11275149385),(1025,9445795942809799827632),(1030,869299194304995488),(1031,29319845718422569682706454),(1034,7969898756287098986646),(1035,108312164229252),(1040,6678482547141717557264),(1042,76471679349086047502598174),(1047,15301681193),(1051,1139516820744937641),(1052,125906229469332),(1060,9298028299147228971038),(1064,123314344747336099095494722),(1069,37782510954696409440813088),(1077,8412584591855373484132),(1080,1153060607123431581),(1085,5213094309532466471032427897823368),(1093,67798376111195500999202731406769315892),(1096,13423149161),(1097,2990417),(1098,1153049059767738449),(1099,12618036865012607426579),(1100,8302007721203017785480),(1101,77379554490089514263117976),(1102,7748667836847930531011633986666526),(1103,108202919607636519910301769),(1104,108202919607636520111628361),(1105,933473288400235097203642277958),(1106,76472970765295742505222185),(1107,107598235323386772274618404),(1108,1153060607593193645),(1109,9445746397716005167305),(1110,62870599741582824055120008),(1113,106115355779241),(1114,484579372508127609298420768501293839138852),(1122,8458775002182810373307018299220034),(1127,810695766582026292),(1135,14020088513049668362285),(1139,900818887359651892),(1147,309054892286630592928740262131003897905269026316279812),(1151,983027757818548728225922727940),(1153,306286035372278063339164735232029923909696),(1155,725163654659670032),(1157,70125667436395982534803588),(1158,8818588621107931717828),(1159,99517144924293),(1160,29319919496391666742583325),(1161,125357748371561),(1163,29962924683211595241304238436066135283896617762840),(1164,1026930676807311390),(1165,1026937276695650388),(1166,8301940149613870915734),(1167,1026930678283706420),(1169,1135032463845720169),(1176,76169742915970285777748092),(1184,680100724646535253),(1191,68916889154720540321357977),(1197,9445872502353056833712),(1202,2150158273491421285300415744196626),(1206,9445795938959898312873),(1210,9335065917328211706009),(1212,7084108205846123741208),(1214,12618036868861838114889),(1215,12618036870511105556559),(1216,14093884498192089227295),(1217,846776247090651269),(1218,1720444885033271358),(1219,1540282755446382614),(1220,1720444882952806462),(1221,139101174472878),(1222,3416421),(1223,12618009843414641926169),(1224,106115020071060),(1225,3383639),(1226,3416445),(1227,1540298698834763798),(1228,37783433354953239219109920),(1229,477901681024119831346986328219),(1230,544759509646406076895413289100),(1231,8302039248048467902494),(1232,1139516821349040304),(1233,1157548812178260032),(1234,3383679),(1235,3137917),(1236,38388006873161902319960095),(1237,689133764974657566),(1238,9445602264933595340953),(1239,1067452076055625780),(1240,9297884160865784561694),(1241,8301940144115842990216),(1242,7969862721992052097160),(1243,13208364209916567396422),(1244,8006697660041149349940),(1245,468426044132179990),(1246,990910679572979865),(1247,3137877),(1248,1182075624587667325345406371240467051877425158),(1249,274854729019115366590001463342),(1250,869283249036984350),(1251,65287639638491247896166430),(1252,37782510954692559136620573),(1253,9334867739701273673756),(1254,38387896273767753061204000),(1255,3468379745758919294996),(1256,977365238222061640),(1257,977365238222078024),(1258,3416405),(1259,2892117),(1260,113948342471789303617364032),(1261,8006751703236677795904),(1262,1062975419631304873),(1263,29319919527919614859722784),(1264,855787295843983507),(1265,1153027620231151785),(1266,1013428677710029001),(1267,8006751703237483102272),(1268,9445872482559229952150),(1269,6863004042621361627236),(1270,1026943867390058592),(1271,869283249036443676),(1272,163423802254450953630540414980),(1273,57429843203460139597349006),(1274,689132662241525788),(1275,38388006945224996063715360),(1276,8117540287063462060180),(1277,1153027620096778400),(1278,302207299246929641495460197286859846615092),(1279,9445746396615218036889),(1280,8006589573650897764380),(1281,29319919527919614859411478),(1282,7379386762146062336052),(1283,13134635780416750518308),(1284,1153060608197492924),(1285,105015844151461),(1286,689132665060360244),(1287,262470492037476332793191841836),(1288,117110606307475),(1289,468426044132204566),(1290,1153060607593291957),(1291,8560185559446818193543),(1292,115465033918152339079348286),(1293,104464947290247),(1294,106114214781063),(1295,5903665252851260743816),(1296,7305671843998910709895),(1297,141304223498304),(1298,65287861030954679275782280),(1299,567612092054122115056376828903478601637892),(1300,84122774044758),(1301,2190757759251544686369216355663892),(1302,257522057164249056065618214932),(1303,29319661241973535297241117),(1304,139100368904340),(1305,104465350074518),(1306,3514709),(1307,9297843613625530097688),(1308,6641553030194527731764),(1309,725163659089330240),(1310,1044941227764777096),(1311,725165861937872960),(1312,1324083581899038729),(1313,64079304146221524157472863),(1314,3449209),(1315,139102986444988),(1316,3383655),(1317,1720444883154198590),(1318,99516809420947),(1319,117110606307481),(1320,139102986444981),(1321,16040648878),(1322,77379554463061318557016224),(1323,2793576),(1324,38387896215219308503482400),(1325,1044930232648499336),(1326,8560158544446727987336),(1327,1153027620230996128),(1328,9445872504002324045993),(1329,869283249036984348),(1330,711649014467035166),(1331,9445804932963134414984),(1332,12544348966810663952413),(1333,1044941227764793480),(1334,905329639316308104),(1335,84122774044798),(1336,9445872482559699689625),(1337,563007134200651836),(1338,14020097521897922011165),(1339,7969898751338826875025),(1340,12617996332616565071891),(1341,1071984268623085677),(1342,1013430876733087897),(1343,7969714102104837128325),(1344,1044961021927170212),(1345,972865490711117959),(1346,3137879),(1347,1724930340168548422),(1348,257520848017045989606123896840),(1349,4612154446121256878109),(1351,125906699329709),(1352,139100905971886),(1353,38388006895683748747452445),(1354,37783433305411993916112928),(1355,37783433305410893599178784),(1356,2150183033198643116711202311913476),(1357,12618144956902162448454),(1358,8560081976655388745861),(1359,12147916861),(1360,8117540287063193264261),(1361,77380587377136207488352415),(1363,1044928033289609351),(1364,1711437685778513980),(1365,37782916796576829731733536),(1366,9445746396616225054880),(1367,8412616123095850721344),(1368,4503239673990855957787116230049939),(1369,77380550686333686760734924),(1370,38386973855493775927328800),(1371,1153027619291390109),(1372,841868142865185869602547712030),(1373,810733700538114069),(1374,3121493),(1375,262471398990104467994314973190),(1376,14020088513049064480837),(1377,886453928013460644046087454726),(1378,8264857501485405077600),(1379,127558718095429),(1380,37783433282889047305846804),(1381,92365956767829),(1382,92367433310309),(1383,7084401004151520624668),(1384,864738962110472256),(1385,864776896871931929),(1386,4549872030445510235590201543533733273726607383),(1387,869298093987987615),(1388,12544222866021097381908),(1389,12986944728738130296861),(1390,12987070831177568067609),(1391,12618144956902162473030),(1392,1044961021926867077),(1393,92365487071272),(1394,716158662482231443),(1395,959354142341644435),(1396,38386973832974677473402909),(1397,1153060608197271733),(1398,7674606730971398152334),(1399,972888031169290375),(1400,309521885637935054160797098013),(1401,37783433305411991298629661),(1402,123155503644737),(1403,8301940149613870915732),(1404,125907236200617),(1405,7084252354570109820981),(1406,106115557138606),(1407,9298023809293577584788),(1408,1031427680908943508),(1409,12654934864457913368612),(1410,14093884496542821785631),(1411,1535796200598110268),(1412,16980123808),(1413,7674638247921580048417),(1414,103367843513964111937658905),(1415,57179504140296),(1416,1153027619626934417),(1417,21103583736698346516996984514950627336),(1418,15385156568508619440178),(1419,9445804948359787126960),(1420,869298644079460476),(1421,12544348966810663755796),(1422,4686036001856091045919),(1423,14227914835),(1425,7822131103828367581207),(1426,106115557081245),(1427,15975024496765919461384),(1428,140750441906336),(1429,17614319690375003757757909580850020358),(1430,841868142865338988141386137620),(1431,812120101273960655710389968901),(1432,77380587354608863435595908),(1433,314470321470415540720478142508),(1434,9445872482559229927577),(1435,1031443076219478164),(1436,7969898756286629200020),(1437,8560302678878136598664),(1439,1153027619291398301),(1440,140750441676957),(1441,140750441848992),(1442,12752044055),(1443,12581242475300793319484),(1444,7969898751339095335045),(1445,810732055700734004),(1446,25233776713),(1447,138549069316191),(1448,972865490711134341),(1449,9445602264932722991264),(1450,6678405983748827086872),(1451,12953534641),(1452,8781442908838572581009),(1453,102768140539723284663124036),(1454,572025879132864572),(1455,4686036001855956811805),(1456,139101174407316),(1457,38388006954232195318456352),(1458,855787295844065437),(1459,572025879132880958),(1460,881479806750249125659288551460),(1461,99135939067026007887781958),(1462,68916741616796746657218708),(1463,67707668079102794858152084),(1464,391234996281361524632853135384),(1465,4612154440623094734868),(1466,8302007716801951219860),(1467,14020088513048594579485),(1468,7822131125819338842196),(1469,125906229297285),(1470,1535797300311064636),(1471,77681785940487368946647176),(1472,314474552120375782775898505247),(1473,13208364209916567396390),(1474,6235715653377287422097),(1475,999895335282401430),(1476,123708011618464),(1477,109959619207239),(1478,3375208),(1481,468427693735149600),(1482,9445804946159153053865),(1483,9445746381770133438623),(1484,139104060448988),(1485,139103590686940),(1486,972894627433619589),(1487,106114013454486),(1488,1639370194458026028),(1489,12080971928),(1490,1711489367120257146),(1491,1139534415078531225),(1492,9298185943824139460677),(1493,14093884498192089202719),(1494,1720444882952609823),(1495,113260906021007),(1496,106115020071065),(1497,1153060605781156000),(1498,120960574455877),(1499,77380587534764394274947232),(1500,2924648),(1501,106115355779217),(1502,869298093987987519),(1503,38388006895683750760792096),(1504,4685909893919564873760),(1505,117110136406169),(1506,633892403614625556191884607512),(1507,12987079838376621506589),(1509,106115690905630),(1510,314466089898014508338383159316),(1511,869283245211238428),(1512,887303695062114436),(1513,711647912471830561),(1514,8301994206003069091976),(1515,1139527817472057497),(1516,981897982156210240),(1517,62870636594536924620849285),(1518,124825428261900238379884582),(1519,8276168942867201469388755357417534),(1520,12618036865013211799574),(1521,869298644079419559),(1522,1026932878649893005),(1523,1711436584052072507),(1524,1711436584052023325),(1525,7674750867053080813704),(1526,3837359667077875761169),(1527,262470492148165809933201719312),(1528,1603340298196131876),(1529,12751003671),(1530,15385134053259932745778),(1531,13208337187768711176199),(1532,886471457437845056170932953120),(1533,869298644079050780),(1534,13134568226422474448964),(1535,980480551227314684194674253890),(1536,139101174407332),(1537,12080627737),(1538,210015244607582),(1539,1720444882952659003),(1540,141295700901952),(1541,4259615216966928964569845422441027113862021148),(1542,8449622206189340754073),(1543,4686036001856762118173),(1544,8560194582591139094664),(1545,99135754491495030974652441),(1546,108312969494662),(1547,1153027620096704671),(1548,9445872501801958678696),(1549,139103321989273),(1551,76170185763930494244798588),(1552,1139540462862344349),(1553,468418346611146760),(1554,1004372544281444414),(1555,106114751381520),(1556,8264880003536931782708),(1557,269902968788186869195566759980),(1558,269902968788186869195566759997),(1559,7969952794534355320979),(1560,119860593524822),(1561,9445746396616225038496),(1562,1153027620096835756),(1563,1153027620096835743),(1564,7969952817076222886035),(1565,65289853509026811628535944),(1566,14020088513049064382509),(1567,99135754586070623149162501),(1568,117110606307485),(1569,117110941851805),(1570,1153027620096835647),(1571,8412688192242478907524),(1572,1134993975838253151),(1573,1153060605311492270),(1574,38388006895683750760775712),(1575,38388006895682649101434911),(1576,8412697195593711812805),(1577,119688342092277903713206338),(1578,1153027620096704657),(1579,1044931881915711623),(1580,972894630655205523),(1581,1589821251701587988),(1582,29319919527918515347783700),(1583,1932097572764876832),(1584,1720444885033402462),(1585,7674633752569565028492),(1586,117110136488093),(1587,107599010100150317097787465),(1588,981897982155882520),(1589,13208337187768711651407),(1590,1765480330611507246),(1591,1139527816666587289),(1592,959366236768223379),(1593,8560158547196043927716),(1594,2891880),(1595,468427693869465632),(1596,14020088513050138124341),(1597,1026920232118288516),(1598,3088737),(1599,1697910392141611040),(1600,9445804950007913455761),(1601,139100368904345),(1602,1031441426146336916),(1603,14757530380152145592326),(1604,12986944728737324933137),(1605,14020088513049064284205),(1606,103366241001625),(1607,12986944728738130567197),(1608,12618126945802657652809),(1609,14966907014),(1610,7969952816526467080339),(1611,7969714103204348756103),(1612,9445777926760882086064),(1613,68915450196081254815965332),(1614,4686035998005518393373),(1615,7969898762884168753285),(1616,1153060607593250989),(1617,314466089897982970494594555924),(1618,972864940955279495),(1619,981897982156111924),(1620,1720444884026613847),(1621,1013420427815624854),(1622,1153060607593275566),(1623,7121289985950399848601),(1624,7859218286896569548936),(1625,1585388575674605662),(1626,7859218291844841676948),(1627,59847953106111429574983815),(1628,1139534415280120004),(1629,9445795942808658911401),(1630,9445872482560035332256),(1631,8449599694788474871961),(1632,12986944728737324982289),(1633,633895426261130433643538620576),(1634,1139534415548391605),(1635,67707668038566549719777425),(1636,7969808679346547925142),(1637,12027736547755672788998),(1638,9445795942808726134960),(1639,1067469673342738564),(1640,12986944727638752886815),(1641,468424944486334532),(1642,37783433305411992103944221),(1643,125906229338245),(1644,1031423831812808851),(1645,6973648475517619568776),(1646,2576128491667288936085707345477676),(1647,4686036001856426614813),(1648,125907236135081),(1649,906280312266801808104976138310),(1650,9445746381771072995481),(1651,70125667467947571225632921),(1652,761196308224704647),(1653,64382531833391551414771816),(1654,106114617516182),(1655,14093884498193632993367),(1656,1134991228871409788),(1657,12544348973408069525524),(1658,12986944727637813362705),(1659,9334921779597931872280),(1660,1031430430090764457),(1661,12396576848689819590672),(1662,9445746396616023679136),(1663,1031445275242733716),(1664,1139531116745236676),(1665,12986944727638752878617),(1666,10603995231),(1667,1585320401457225760),(1668,1044931881915850887),(1669,21103746035597721608254844369900052517),(1670,262463237744553761983627837444),(1671,144294679032498808326202026140991415001134),(1672,32154218092820564943392169036001517737131282645024),(1673,9298059812248247607377),(1674,139103590645948),(1675,1071984268623061157),(1676,1008926177124515936),(1677,9445872507302469804233),(1678,262470492037476332790507159556),(1679,77380587552798586946789552),(1680,1720444882952626235),(1681,1044931881915957381),(1682,119687567288493311217205314),(1683,17614096571487847391846150224063021060),(1684,1157564204535513140),(1685,990909029500002437),(1686,990909029164687493),(1687,12618144951404268347417),(1688,720663361822556296),(1689,972865490711109768),(1690,4706043976286440924873786215661721),(1691,4543784696131537661236728377901084),(1692,104464746012825),(1694,76168193389470842753155196),(1695,1106912743459423043588),(1696,68009383128760127515590720),(1697,139101174227097),(1698,2150187984958800258232302042628102),(1700,8560320667435773526149),(1701,1013428674085724296),(1702,623989788112905138417150427208),(1703,107598235323386771133341701),(1704,1062977070777934025),(1705,9445872500153026683033),(1706,1013420428419653785),(1708,881479806750325711042411012194),(1709,8191223655824838877337),(1710,104464746012807),(1711,6235715655576511996049),(1712,1328598175166021636),(1713,59485062437019034444379781391863300100),(1714,21104030009139818081447655068085469228),(1715,15089828501747556081668),(1717,12987079838376689066064),(1718,886453928013460644046087454743),(1719,91270136668223),(1720,12544240880419607224340),(1721,15638241505),(1722,6678284360168126455881),(1723,1711436585125765173),(1724,7221260807318735326679160785797124),(1725,14093884496543895789647),(1726,12544348967910376710169),(1727,7416383839136319111304),(1728,14905541226988472623148),(1729,1153027619291398303),(1730,418470887030793775535081373724),(1731,8264952076524132671509),(1732,98966247579672),(1733,12080840769),(1734,98966247579700),(1735,623991903733107478416447275132),(1736,9335065933273747816608),(1737,1139536612960837796),(1738,10201579585),(1739,106115691298988),(1740,8301940149613803806868),(1741,557124100550373124896297566236),(1742,13134550211474074664996),(1743,554661216571937175304416264232),(1744,905316444975276168),(1745,1153027620096802985),(1746,138551351017497),(1747,8301940149613401129108),(1749,105565196288025),(1750,123155503644725),(1751,725165861937872949),(1752,8264848494286016135264),(1753,123158187999285),(1754,12483698857),(1755,7416428880081804624008),(1756,626464157218668824716580651153),(1757,76167713679534486024683550),(1758,1013398437381013534),(1759,1013398437112578076),(1760,475420058105111980443754364992),(1761,418469979303213238603093827669),(1762,12819202207),(1763,886453928013460645695354896390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755306 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf3424883090135 0x266c1d181cf0352 0x220c3a08b4e8233 0x21b208cc57b0232) (w 0x8fc08c81af96c2 0x2fec5e783250472 0x3c45b0884a8233 0x46607384ef0232)) (q (w 0x23e407886290651 0x4660738119106a 0x25720e7c6b51979 0x243c6dd431396c2) (w 0x223412d8849027e 0x1d06194837d1632 0x96c150484980a6 0x266e1d18b9f06a6))) (q (q (w 0xc2c30d890d1729 0x170c238887d151b 0x1ad466284810b8a 0x266c4418885110e) (w 0x1bac11680e101c6 0x13bc60088370daa 0x26c41be879309ce 0x1f344f088b28903)) (q (w 0xe9c412837d047e 0x220c4ae8c29143a 0x120642484811712 0x16c2c980310232) (w 0x1e6a36acacb032a 0xeb419a8141027e 0x243c1948a9104b6 0x1e2c02f8b268f27)))) (q (q (q (w 0x11746b3826b0d96 0x175451683f107e6 0x8b409180d711e6 0x1bac19385b911e2) (w 0x163c2c584e709de 0x17e472883500b6 0x38409182f70169 0x2a4412d83ad066a)) (q (w 0x82c409805f016b 0x1e4c27781d30402 0x17e02d859310ee 0x72a105c25f1ab9) (w 0x82c3cd80e101c6 0xc9c2dc82391b8a 0x20941c480b4904b 0x23e443b879300be))) (q (q (w 0x13bc08c86d511de 0x164c2bd81951596 0x27ea02fc03100b6 0x2d635a820d1546) (w 0x235c46588e110ea 0x164c0ca8acb00be 0xca2018c03100b6 0xcd412d805f95fa)) (q (w 0x49c5b3839301ce 0x284a08cc05b1426 0x13343a086d58256 0x29b2266c0e700a6) (w 0x464266474180ea 0xa3208ccacb0062 0xd2c13687d50bee 0x26943548d210f2e))))) (q (q (q (q (w 0x17dc6a2426d8cfe 0x4bc31589650faa 0x1cfc1698045073e 0x1aa424f83d90e46) (w 0x139c4c9850b134a 0xf6424f872304da 0x269427b850b0d52 0x14dc4ea89951326)) (q (w 0x284c3ef87dd0a92 0x19fc5b3867d0b76 0x1202146c05b09ce 0x4641468acb032a) (w 0x96c529434b8062 0x14bc3168a2a8903 0x2114662869d0baa 0x3004375822d1086))) (q (q (w 0x2104425837d0d6a 0x2b2c273834b0daa 0xc408c828d032a 0xd2e59588428233) (w 0xcd412d8acf0651 0x2d9c5098393024e 0x110e07380f10886 0x96c07183530541)) (q (w 0x371410583350f36 0x1e4c19385b90472 0x2a446e28a3281c7 0x38e07184cd870e) (w 0x21da424ca13024e 0xa3447c88490daa 0x16c08c88350886 0x227208cc0311596)))) (q (q (q (w 0x1b04285873d1116 0x359c1fb8993134a 0x1f7c3ee812d0256 0x139c33f867d1426) (w 0x1ad43cc4443919a 0x3cc22188e10dab 0x20cc46584a101d2 0x29b424085788887)) (q (w 0xf94468861b172a 0x54427b805d00ce 0x1e0c37989d50616 0x21d409589870f16) (w 0x204442a81e9016a 0x238435a815f0f32 0x232c4198443051a 0x654018811911ae))) (q (q (w 0x2b2c02d84e709de 0x367c56288828063 0x6564e287108233 0x213c0f4c6b70bf1) (w 0x2bdc0ca8ab90a9a 0xc94580823f0232 0x271402984e709de 0x65633e87df13aa)) (q (w 0x2d7c427871110c5 0x27140ca835506f6 0x65602d85830b26 0x73c221c711169d) (w 0xc9411f81190903 0x164c4e2805309de 0x4660ca805b0b06 0x15e655f86cb0db1)))))) (q (q (q (q (q (w 0x4641be844312b9 0x164c4e280e7032a 0x1f5208cc05b0b06 0x287442740c18182) (w 0x43c08181130032 0x16c2c98b73032a 0x22cc14541198232 0x6561208cf90c32)) (q (w 0x220c4ae8a23182d 0x16c2c18593138a 0x271424044438232 0x46402d85830b26) (w 0x25741be84428903 0x46402d85830902 0x245a08cc0311596 0x215c0878839155e))) (q (q (w 0x240c479842d0a9a 0x81c0a2813b1b82 0x1f9c3ae88ef10ee 0x4e40b244438cfa) (w 0x4d4558448180e2 0x160c2c984428bf3 0x3ac2bc444380b6 0x1e4c43b457981ee)) (q (w 0x110c47c805b0b26 0x209405c8a1a8db3 0x2e608181130f36 0x1cf61f280c5155d) (w 0x110c47c80b90db1 0x4644778877040e 0x160c2bd80311596 0x9d205cc05b0b26)))) (q (q (q (w 0x34e41e6816504b6 0x215208cc3a70276 0x4641aa8b5f06fe 0x235c2c988751196) (w 0x160c0188a391596 0xe8a13ac0b900b6 0x26b41ea82ff85fe 0xdc44598b9686ff)) (q (w 0x110e35a837f0702 0x4340808a1d0fad 0x9d40738b7310aa 0x232c43a844311c2) (w 0x164c05c88d71472 0xc4565805b0b06 0x370c2a081ae8173 0x2d7a0d7c2110a96))) (q (q (w 0x298c1898275953e 0x29b20d7c21d035e 0x330442e831384be 0x27bc40480190f46) (w 0x152c33e85410fce 0x365a221c2110432 0x20dc50d86d9874a 0x110c3e6895d0f17)) (q (w 0x40c089815d051a 0x16c10e81af01ce 0x57605c80311596 0x2fec3ac8a4710d9) (w 0x284c2978541024e 0x13bc2d2854b1b86 0xc9413d83cc835f 0x14dc20c89c284f7))))) (q (q (q (q (w 0xdec5af8b5d1402 0x127c169827b06aa 0x5940b4850b18c2 0x49c1fb8993134a) (w 0x284c1c987df0fba 0x139c33f8b670cfa 0x6bc0a2815500b6 0x2b2c01880b902ba)) (q (w 0xdf45c4895c84f7 0x5740d7827b0652 0x9ee56580310172 0x25740d7878b0f99) (w 0x10644b741af835e 0x1c40b685191266 0x264c28581270f4a 0x139c33e8a130fba))) (q (q (w 0xa020d7c1af039e 0x6ba221c25d00e2 0x39c0818113051a 0xc4565815d04f6) (w 0x9d442b415d8172 0x370c1468a3f01ce 0x2e40188acb00b6 0x15042a541af82ba)) (q (w 0xe4c37c88e884eb 0x1fac51988f11b4e 0x1cf213dc7451072 0x23ba37cc3e50dfa) (w 0x2c0c285427b84f6 0x23cc11684190baa 0x23a441c832b11e2 0x1be413d81271b4e)))) (q (q (q (w 0x9d4477820710ee 0x139c19486291522 0x2b44474427b83a6 0x1be44e7841309f2) (w 0x215c13a88ef0df3 0x23e413d80e7021e 0x2e40188acb035e 0x9d44bc41af82ba)) (q (w 0x9ee0a288ef1b86 0x2bdc47489d90cf9 0x2b2c01880b904f6 0x23e20d7c15d035e) (w 0x6bc073828d0df2 0xc4565815d04f6 0x9d442a415d8172 0x6be4658a390422))) (q (q (w 0x9d6277894116dd 0x1f744c988e70a15 0x9d457b84e70cfa 0x2b2c01880b9035e) (w 0xa7c144427582ba 0x2c24465427b8502 0x23845658031035e 0x2e413a80e7051a)) (q (w 0x1464577403182ba 0x5761f68d268173 0x6be09f81410f99 0x16c2c18af50061) (w 0x3a407986ca84eb 0x1f5406d8712851b 0x2a645f387290bb6 0x1c8c33f802509e2))))))) (q (q (q (q (q (q (w 0x1be648787ca853f 0x9ac389c90f0f59 0x139c37c80e901e6 0x1be239ec3db1326) (w 0x4fc0188acb0682 0x8c11b46f98282 0x21142ea85e50bc2 0x2e1c1b942379086)) (q (w 0x219c0bd8201035a 0xa3401e841f0e7a 0x13cc297854d046e 0x1f7402984e7053e) (w 0x15ec4ca898d13aa 0xfdc13a858f0b16 0xf6c46287010cfe 0x16c018867d0fbe))) (q (q (w 0xca239ecacb1072 0x20ac1008b8706e6 0x15ec39e8b730682 0x1f744c9850f04ea) (w 0x1be4018867d09ce 0x25841468d708df3 0x1be45f0841b108a 0x231456589d51072)) (q (w 0x1f744c9850f07b6 0x16c33e87df09ce 0x20b41a080308df3 0x1be602d85930df2) (w 0x1cf61c486b116b5 0x28cc3acc13f0f95 0xae45488dc50416 0x1e2e425890f0652)))) (q (q (q (w 0x1e664b78a3110cd 0x20964b38a3110c9 0xd043c5c78b1059 0x2b2c01886f91093) (w 0x8da37cc05b0b26 0x231414f82378e02 0x1f7402984e702aa 0x163c2c58995131a)) (q (w 0xc433e87df07ee 0x289a380c05b0cfe 0x1f7c38080f302ae 0x1be441c805b0cfa) (w 0xfac11b47019596 0x14c0aa8843118a 0x16c33e87df131a 0x3cc5878a26846f))) (q (q (w 0x1f7c38082370292 0x1be441c805b0cfa 0x1ddc6e341499596 0x27aa11bc843108a) (w 0xdcc0d6832502fa 0x21944428201170e 0x289c1f981ad9072 0xf64462870d046e)) (q (w 0x16ec27b8b730a5e 0x275402984e70292 0x19f43ee8a490fbe 0x9d402d85930af6) (w 0x1be409388390a12 0x2b2c01888491596 0x154a0a4c05b0b26 0x90416542758c9a))))) (q (q (q (q (w 0x11741f882cb9086 0x940ae86cb1076 0xdcc2c8455387ca 0x5041008b871b8a) (w 0x20b45aa882b0416 0x15ec5b983411082 0x16c07385930b06 0x2a4412d8db68df3)) (q (w 0x8fc01585b906ea 0x20ec36580d70246 0x1baa380c3d908ba 0x210c07084cd899a) (w 0x13bc00d83f30246 0x222e20f88448eef 0x22762c7858b0e02 0x143c44e8be11089))) (q (q (w 0x1ddc4c984e709de 0x8da44ec593105a 0x22740938509099a 0x2924029882d1096) (w 0x162c391870b0b26 0xd041ec805b0b1e 0x1f7437c846f031e 0x162c2dd847b0b06)) (q (w 0x39c27b83d90b1e 0x19f43ef89d509ce 0x2b2c018814900b6 0x1ca41f586368293) (w 0x139c278829f187a 0xfdc39187c5132a 0x2bdc49542378cfe 0x2fd4211429f8f7e)))) (q (q (q (w 0x108a06dc00701b6 0x3f400080231b3a 0x263441c829f01b6 0x35c38940db828a) (w 0x221c2fc87ac8847 0x108c07e801b10ce 0x143c06d8be119d2 0x1d4433f857b1326)) (q (w 0x5140aa858f0e3a 0x160c2c987b50b16 0x4cc00080fc81b7 0x14bc2a680db01b2) (w 0x1f74273823709e6 0x162c2c98acb13aa 0x1b8c33f83f70b1e 0x5140aa88c50dda))) (q (q (w 0xc433e87df0292 0x4ec0d6400180b6 0x36e41c87bf110a 0x2bdc49640fd87d6) (w 0x1e420d6c7b512ae 0x2dbc6d3816500f6 0x220c57b887c8847 0x1b2c06b84230276)) (q (w 0x36c1f981ad083e 0x13bc28780fd19d2 0x1ed40a2815509ce 0x108e2fc879081b7) (w 0x1c407e8d9b10fa 0x2dbc6d3816500f6 0x14bc3da80db024e 0x42dd84f716e6)))))) (q (q (q (q (q (w 0x275427384ef118a 0x19f43ee89930fbe 0x16c2c985830af6 0x5240a281551596) (w 0x1c3c09d89ca8003 0x10ec02e816501b7 0x3f633e87e70eba 0x3f41648c831b09)) (q (w 0x14c3da846f08ea 0x10da07ec14502aa 0x264c20d850f007e 0x106e3f3875d0fba) (w 0x4dc51983ad110d 0x133601e841f0f5a 0xeb44418da710f9 0x133428781271466))) (q (q (w 0x133648783291522 0x3f455f841b0186 0x1f744c984e709e2 0x162c2c985830cfa) (w 0x554565805b0b1e 0x14260008149028a 0x2b2c1f58af91049 0x142427983e50002)) (q (w 0x139c33e87df13aa 0x320c6cd8b6e8dc7 0x1ed437180c301b6 0x16c2c9858309de) (w 0x45658149028a 0x1b8e548832881b7 0x2ea44428207170e 0x49c37cc8390f7e)))) (q (q (q (w 0x10b41f589650a1e 0x160c2bd87dd1326 0x554565858b0b26 0x13cc0008149028a) (w 0x19f43ef89d50a12 0x36c07584e700b6 0x1efc10388848e1f 0x1b2c22e83f1053e)) (q (w 0x5542738839099a 0x3ac38780c3028a 0x1424279802501b6 0x264c3ef89d509ce) (w 0x164c2c1867d0fba 0x51402d858f0b16 0x36e0008acb0292 0x20e437c813b1109))) (q (q (w 0x34e214fc3eb085a 0x4f453243f19b8a 0x220c43e8da7026e 0xae4548825b07e2) (w 0x30c266c90f0652 0x406d84f7053e 0x19f43ef89d509ce 0x16c2c985830af6)) (q (w 0x65658149028a 0x1aac15183eb04e9 0xe4c6e2885d10ce 0x213c00c8a1b0172) (w 0x19fc5b987b510c6 0x5543ee89a5132a 0x139c27b847b028a 0x16ec33e87df13aa))))) (q (q (q (q (w 0xacc6e240c380b6 0x1c450d825f0502 0x259c3d282410dd6 0xc9c11c8dc481b7) (w 0x1e3c13aca911436 0x36c06281130206 0x28ca062c1030226 0x4ec06280db875a)) (q (w 0x2a4416b8280818b 0x1bac0388a1b04be 0x22344428a650482 0x3160898103018a) (w 0x39c27b83e507d6 0x19f43ef89d509ce 0x25741038d4c853f 0x1be604389b28a13))) (q (q (w 0x9d2387c7910f9a 0x14243878a1b075a 0x1bf443e42758276 0xa7c13ac2751106) (w 0x44c27b83e50186 0x4073810f0206 0x19f43ef89d509ce 0x163c2c985830062)) (q (w 0x60a48acb00b6 0x5264958da712a9 0x1ed442e8a011029 0x1b9c0de872c8e1f) (w 0x19fc5b38133072e 0x269460387df1302 0x139c285804507b6 0x284c33e87dd1326)))) (q (q (q (w 0xb4c327471380b6 0x116c6548bdf0c9f 0x1bb427980fd0ece 0x4cc1f680f70dd2) (w 0x2b2c3ef89d50d7e 0x106402283db134a 0x284c06c87130a16 0x1f744c984e70bae)) (q (w 0x40a2805b0cfa 0x2cbc60540fd8062 0x5742bc84f313e2 0x3f458283990d0a) (w 0x1d744d287df13aa 0x142c02283db0fce 0x175c50980d90e26 0x19f43ee899309ce))) (q (q (w 0xc4000814500b6 0x2c14503882081fb 0x8c3ad8133098e 0x1bb40b581d3003a) (w 0x146c5b789f109e2 0x16943c381d110a2 0x263427780d901fa 0x1f9c3d189a50fbe)) (q (w 0x142c02283db024e 0x2b2c0a280011426 0x264c27385d7085a 0x16c018867d0fba) (w 0x19fc29b80c0803b 0x1e3a060c3db09ce 0x594240807b1072 0x20e444240fd840e)))))))) (q (q (q (q (q (q (q (w 0x49c35f80d701fa 0x28c60540fd828a 0x116e4c08399025e 0x1141ed87bf01fa) (w 0x169429185b481fb 0xfb41f5842f01fa 0x742dd84f708f6 0x26943ef89d509de)) (q (w 0x139c28587e70f46 0x49c33e87dd1326 0x16c01880011426 0x30c14f401d9596) (w 0x43c3ee89930bae 0x139c07381130206 0x269422d805b0cfa 0x264c285804507b6))) (q (q (w 0x13dc23d8a130fba 0x19f43ef89d509ce 0x30e02d80e70b76 0x30c6e185dd0189) (w 0x13dc1f283eb085e 0x1f7c4ea801d01ce 0x428587e70f46 0x19f43ee899309ce)) (q (w 0x1c4a00ecacb0062 0x1cf40d682c9083a 0x3dc38787b516de 0x14c27786bf004a) (w 0xf6c09387df13aa 0x264c273850b008a 0x3640a2867d0fba 0x20e40a440c39426)))) (q (q (q (w 0x1b2c0128d4e818b 0x127c06282cf08ba 0xe6433886850d5e 0x26344ea80c3160a) (w 0x49c56589a50fbe 0x139c285804507b6 0x7433e87dd1326 0xc40008a1301b2)) (q (w 0x2c0441240c380b6 0x2fc07ec3b906aa 0x132433881c10bca 0x1dbc582839902f2) (w 0x214438e81330dea 0x16d42ce84970dce 0x27c427881d30046 0x370c29e853116de))) (q (q (w 0x30c2d2878703a2 0x1bec3a184ef01b2 0x1e8c3ef898d0fd2 0x49c4d28c070fce) (w 0x139c285804507b6 0x284c33e87dd1326 0x51402d80310002 0x23da061c01d1596)) (q (w 0x22320a4c3db0a6e 0x2f7a0d6c4cd0a12 0x6b41cc812f0d96 0x269406283f30292) (w 0x142c02283db024e 0x31623d899309ce 0x2ccc68882a90771 0x5262ea86af0c9a))))) (q (q (q (q (w 0xe5c35282591705 0x3742ea867b0292 0x11ec4c681331382 0x344407e41ad8a62) (w 0xe6435781490c9a 0x1b9c3838d45035a 0x74c2da859d092e 0x1e1c6e1853116de)) (q (w 0x13dc23d80c50b4a 0x14c27780c30b76 0x26344ea87e90e86 0x1f9c3d18a490fbe) (w 0xf6c09389a5180e 0x264c273850b008a 0x4509867d0fba 0x2b2c0a2805b0062))) (q (q (w 0x153413a40c3803a 0x2e6c49540c58e1e 0x342207ec5191a9a 0x24a44aa87cd0c32) (w 0x3f607e816c83a3 0x3f410d84f91031 0xbbc0e888210826 0x2ccc1af83b905d6)) (q (w 0x7643658d4507e6 0x1abc6058bdf093e 0x2c141cc812f0d0a 0x1fa43a180c51302) (w 0xf6c09389a5180e 0x264c273850b008a 0x16c509867d0fba 0x31623d83e50a5e)))) (q (q (q (w 0x32b4350865b17d5 0x286c51082e31522 0x21744368019010e 0xf9406287871b86) (w 0x44c2dd84f70a5e 0x30c073810f0206 0x1e8c3ef89d5003a 0x284c0938acb0fce)) (q (w 0x139c000850b0826 0xc433e87dd1326 0x3cc6b3401d80b6 0xfdc389853708ba) (w 0x264c28583db0cfe 0x13dc06c84f30fba 0x19f43ef89d509ce 0x2112061c05b1426))) (q (q (w 0x139c28584190682 0x433e87dd1326 0x30a062c01d0062 0x142c4d28c61093e) (w 0x19f43ee899309ce 0x39c42440c380b6 0x1f7c4ea84e709ee 0x175416740f38cfa)) (q (w 0x210c605898d13aa 0xd041cc8193108a 0x1fa437d883901e6 0x1141ed89a51596) (w 0x743ee89930a16 0x13dc06c80e709e6 0x19f43ef89d509ce 0x4061805b1426)))))) (q (q (q (q (q (w 0x28c442540f38062 0x3cc3c381471056 0x275427b80e70186 0x284c3f387a30fbe) (w 0x264c27380010a16 0x16c018867d0fba 0x13c439640f3803a 0x37431540fd81b2)) (q (w 0x14dc6a285f70cf6 0xe5c24f80fd0b76 0x19fc5b38c6107ee 0xf6c4d28c070fbe) (w 0x264c273850b008a 0xc4509867d0fba 0x2c5412a40fd80b6 0x1e64412841d0baa))) (q (q (w 0x1f7c4ea84e71072 0x34fc07887dd1326 0x154a0a3c0e7008a 0x212c4228685083a) (w 0x1f744d28341160a 0x64e1ed805b0cfa 0x64c01284f1028d 0x264c273850b008a)) (q (w 0x19f43ee8a1301b2 0x36401286c700b6 0xf6c4d28c071596 0x264c273850b008a) (w 0xc4509867d0fba 0x3cc07e801d00b6 0x2b2a0a3c001018a 0x31407e801d1092)))) (q (q (q (w 0x64e07980310002 0x210c3bb83890dd5 0xd041f9884b105a 0xf6c1a086be83a3) (w 0x264c273850b008a 0x7440c942558fba 0x3f412a801d1596 0x19f40008a13018a)) (q (w 0x210a0c9c0f30062 0x1b2c1f986b10b8e 0xe64420884b17be 0xf6c4d281930682) (w 0x264c273850b008a 0x74509867d0fba 0x14bc00080c501fa 0xc40a385bb08f6))) (q (q (w 0x1c020c9c0f300b6 0x175433d829d0d0a 0x20ec3c5841d0596 0x374420884b108a) (w 0x64c0018129025e 0x11456587df09de 0x1f744c984e70a16 0xf9400e8a130cfa)) (q (w 0x11ec00080c501fa 0x3cc02d81470b76 0x104c32c883a8007 0x1f744c984e70a16) (w 0x13bc2d2851d0cfa 0x51c2dd80030682 0x7406280f307ca 0x27f2000c0310002))))) (q (q (q (q (w 0x2382001c8af0276 0xa342e688c51a52 0x80400188330a3e 0x10b420d857910aa) (w 0x15ec02988cd09de 0x160c46b858f0b16 0x39c000859310ea 0x2754279852f09ee)) (q (w 0x139c02d867d0fbe 0x23446cc8d8c8007 0x139c27b80e70006 0xc433e87df13aa) (w 0x160c46b8053115e 0x402d859310ea 0x8dc4d7877a8007 0xc433e87dd0fbe))) (q (q (w 0xf942c7858b119a 0x247446883eb0efa 0x4ec2c188d7040e 0x22bc02d859310ea) (w 0x76001800100a6 0x1f5c50d8ce11b89 0x21544fe810d0202 0x316297813b0a9a)) (q (w 0x10e425e8d290b9d 0x1f5c06b896501e7 0x594674805d00f6 0x81c48e88d1119a) (w 0x3ca07ec13b11ae 0x1f9c3ae815d007e 0x143c00088d7119a 0x139c33e87dd1326)))) (q (q (q (w 0x1f5c01b8d92807f 0x494473803f01ae 0x2384237818f01fa 0x742dd852f018a) (w 0x2474468877d07ce 0x1d74277813b040e 0x22bc466867d0fce 0x163c2c5857b00a6)) (q (w 0x164c43a858311ae 0xc1f2800100b6 0xe00080311b1a 0x264c2858001119d) (w 0xc33e84e70fba 0xabc1aa8d14803b 0x18d459980bf11b2 0xe6435781c10292))) (q (q (w 0x1f140bc81331022 0x1bb410780230042 0x21544f887230dea 0x14f429888510b6a) (w 0x235c0e987850f0e 0x21c6d3816511b6 0x1d0c0a2801d11a2 0x1e8c4c687e90df6)) (q (w 0x14c45788cd0fce 0x11409389a5180e 0x39c3ee89930a16 0x14bc50984f701b2) (w 0x19f43ef89d509e6 0x30c47084e700b6 0x363400080310006 0x235a00ec0310002))))))) (q (q (q (q (q (q (w 0x39c2788da70a96 0x284c0938053115e 0x186c2cb81ac8043 0x1f7c1f986cb025e) (w 0x1f9c3d187e90e86 0x21c0a28045180e 0x235c42886ed0e1a 0x26941f2842d09f2)) (q (w 0x104c46d841d1492 0x842dd88cd1426 0x264c273850b11ce 0x14c457867d0fba) (w 0xc40008003003a 0x1ce446c403f80b6 0x16ec27c88d7007e 0x21c46d841d0042))) (q (q (w 0x104c3f387a3028a 0x10b41f28a13008a 0x264c273850b11ce 0x22bc018867d0fba) (w 0xc00e800100a6 0x601880011b1a 0x1740b2813b110d 0x1ed423a8be10876)) (q (w 0x39c07c800b089e 0x27544c9875d09ee 0x1f7c3ee87e70836 0x160c00084e70cfa) (w 0x51402d858b0b26 0x764e28b088007 0x259a010c88d10ee 0x2d44b740318db6)))) (q (q (q (w 0x744ae403f91e6 0x1ac4425401d91de 0x2c10085490b9a 0x3d42508d870392) (w 0x106c4ea899309ee 0x139c33e87df0fba 0x160c2bd8001062e 0x14bc02d858b0b26)) (q (w 0x2fe277842d0a3e 0x361c0e482011789 0xc5c27780f50942 0xe00180be8187) (w 0x334a01fc419007d 0x108a001c4e70006 0x21f409d816500f6 0x2fe6748af71b36))) (q (q (w 0x2fc441813b16dd 0x1f7c4ea84f701ce 0x13bc2a6867d0f6a 0x164c2c1857b09ce) (w 0x1ed405f40c58a5e 0x3702079c0e701f2 0x142410380fd816a 0x419b80210276)) (q (w 0xc06285930b06 0x1ed40b2412980b6 0x720a3c0e701f2 0x3140948149866e) (w 0x16c2c985830002 0xe2738cd30006 0x143a062c3370001 0x2c9451981271116))))) (q (q (q (q (w 0x31441a83a7070a 0x12840e4800b0402 0x264c27b80e701ea 0x19f43ef87dd13aa) (w 0x418b84e70a92 0xc02d858b0b26 0x1ac4061400b8a5e 0x275427b80f51096)) (q (w 0x4273867d0fbe 0x16c2c985830af6 0x2d441a40c38a5e 0x5e641681299096) (w 0x334c001800b0185 0x427380031b5a 0x14c053805b0b06 0x2e35b8b408007))) (q (q (w 0x33846e2872b0541 0x297a061c857165a 0x30c0c9c3a70d6e 0x1f7c4ea8337170e) (w 0x4273854d0cfa 0x4ec48e84f107ca 0x1adc4d140c3840e 0x4946e280b6835b)) (q (w 0x138c21c805d02ca 0x6b42e784bd09a2 0x81c09d8b8719c2 0xc6103803f0062) (w 0xc43ae87e70cf9 0x11bc0c780c50af6 0xc5c27783eb0186 0x14bc1f285830002)))) (q (q (q (w 0x16c2c7858b08f6 0xc62bd800307b2 0x287405bc33711d1 0x2fc08681010f22) (w 0x2474297854d0e1e 0x3f205fc2070276 0xc405f8509018a 0x15ec00082070276)) (q (w 0xc602d85930b06 0xcdc05fc00b10ed 0x213c02d85930002 0x164c2c1854d0f6a) (w 0x31401040c380b6 0x16c2c980c30b06 0x176c12b40218062 0x292408c872911d2))) (q (q (w 0x39c3ea899507ee 0xd941ac87df0fba 0x16ec1aa831b06ba 0x139c33f8b5d0cfa) (w 0xc61ec800100b6 0x17e42e786b10f49 0x37140e540c3840e 0x2ea43d28ce102f6)) (q (w 0x24741f280c30ace 0x30e1038ce90276 0x33846c9827107e1 0xf94061886d10ca) (w 0x17421c84bd00f6 0x3e40a3875d12ca 0x16ec3f380e701da 0x4ec1ec80010cfa)))))) (q (q (q (q (q (w 0x164c2c1857b07d6 0x81c09d891d0062 0x162c2c780030042 0x7ec07940c380b6) (w 0x30c28485bb01f2 0x81c09d891d0062 0x164c2c1857b0002 0xc02d858f0b16)) (q (w 0x2fc42740318042 0x2d741b3835d0f6a 0x364a05fc00100b6 0x4dc09e8a650486) (w 0x10e425e8d908187 0x1d744b2868700ba 0x1f9c07680f9028e 0xf64000867d0b76))) (q (q (w 0x2ae443e80c3111a 0x3e43da89d515ee 0x19f42dd87df01ce 0x8401880bf111a) (w 0x160c2bd800109ce 0xf9402d858b0b26 0x28746d940038006 0x1ed44318b6f1b62)) (q (w 0x19f43ef89d514d2 0x4ec00084e709de 0x160c2c980031106 0x524000402180b6) (w 0x8402d85830b26 0xc4406040038006 0x861f583d912ca 0xc635b830b156d)))) (q (q (q (w 0x20aa05fc33b0001 0x29a405f88350062 0x433e87df13aa 0xcec3e5403189ce) (w 0xc06280308183 0x21dc6de800a8063 0x29a42c98031109e 0x1f7c19b84e713aa)) (q (w 0x36b4000805b0cfa 0x16c00080030b06 0x30e09488408063 0x31405f81791081) (w 0xc02d85930b06 0xe02980a70062 0x3b407d86c10379 0x392018c4f709e6))) (q (q (w 0x1e4442e81010302 0x28cc69b82a1123a 0x2ca205fca631436 0x28cc10b8b250d6e) (w 0x66405f88411056 0x1a3c36586310036 0xa8c1b2812b025e 0x9b419b8719073e)) (q (w 0x1c8c22e80210e76 0x13bc29b853f0e3a 0xfdc4ca81270726 0xb4c2098a690cfe) (w 0x318424f803107ca 0x264c2858045134a 0x8627387ed13aa 0x348407680fb1a19))))) (q (q (q (q (w 0x845ae84f51916 0x142c630804505a6 0x27544ca8993134a 0x1fb450987df0fba) (w 0x139c33f8b670cfa 0x86001800100b6 0x219c47986d512dd 0x106405f88e88063)) (q (w 0xe7438b82a30062 0x23a205fc5a50726 0x11d421d8d4d1836 0x17403d80bf17be) (w 0x2eb419b8dbf02ca 0x369c69f86c10d96 0x3b407c80fb008a 0x1d7427b850b01ce))) (q (q (w 0x49c4ea8993134a 0x284c3ef87dd0fce 0x16c27384ef0cfa 0x55401080030002) (w 0x8744f440bf828a 0x35344f48dc081e7 0x8746a040fd8b4a 0x4966d788628233)) (q (w 0x2dbc35f86cb15aa 0x3b407c80fb008a 0x1e8c27b850b01ce 0x49c4ea8993134a) (w 0x284c3ef87dd0fce 0x16c27384ef0cfa 0x5140aa80030002 0xcdc41a40bf817e)))) (q (q (q (w 0x128442586d50253 0x1f7c4ea84f701ea 0x418b84e70cfa 0x20d20a3c0bf0042) (w 0x3d4250884b0daa 0x1b2c56a4149862e 0x3b407d80450d7e 0x1e8c27b850b01ea)) (q (w 0x1f9c4ea8993134a 0x1fb450987df0fba 0x402d84e70cfa 0x51c6d641798006) (w 0x2fe00080bf02f2 0x3ca01fc03f10ed 0x28c097803f0d6a 0xf6420c896f0062))) (q (q (w 0x370201fc045024e 0x16946a680fd0d6a 0xcdc01f811901e7 0x27544c9850b0826) (w 0x284c3ef87dd024e 0xc00084e70cfa 0x23a201fc0bf0042 0x4bc34940fd8dfa)) (q (w 0x14e405189e90376 0x25bc47986b50062 0xf641f685d70832 0x11409385a508f6) (w 0x346a018c4e70a16 0x2f641bb822b05b6 0x226c2cc859b0ade 0x6b46de861b10ee))))))))) (q (q (q (q (q (q (q (q (w 0x20d442b88e90256 0x6b45a040a391f2 0x212c436812b1b7a 0x2f3c095882a8233) (w 0x28c08c8b090daa 0x284c29784ef0b4a 0x18ec20e834a8147 0x20b44018845025e)) (q (w 0x30c35a830b0c36 0x16941ec884b1076 0x142c341833b008a 0xc4051853909ce) (w 0x1f744ea8993018a 0x16c33e8a130fbe 0x11ec01080030002 0x2112018c03f017e))) (q (q (w 0xa0a01fc2510ec2 0x1eb2051cd23049e 0x35c5a8816d00e2 0x49c0a286bf13de) (w 0x14c42a08965025e 0x146c06288f312ae 0x13bc21683ed0832 0x11401880bf07b2)) (q (w 0x19f43ee89930a16 0x30e0018a1309ce 0x25bc43382111611 0x1acc59a40c591e6) (w 0x466474893310ba 0x2a9c68483ab1415 0x79423688771436 0x204c5ec810d0202)))) (q (q (q (w 0x138426784d716de 0x186c2da845103a6 0xf94477885709be 0x1e920a3c0870826) (w 0x2c2401b886d0202 0x12f42da81d316de 0x186c1458d0908a2 0x5e623780870616)) (q (w 0x14c44ae8a631611 0x107408c814702f2 0xf641f284ef018a 0x93a062c41308f6) (w 0x1b2c5338a090036 0x96c22e86551316 0x1144144841d099e 0x186c043828b12ae))) (q (q (w 0x288c494812f0616 0x14e44ae801d11de 0xc5c27380c50dae 0x11ec1ec83e50a5e) (w 0xcdc0228413024e 0x264c3d1850b0186 0x1f7c3ee87e713aa 0x4273867d1426)) (q (w 0xc405f80210006 0x14c40dd8844803b 0x142c2eb841912ae 0x11ec1ec83ed09ce) (w 0x31618589a08187 0x220c1d38a331316 0x21044ae88ef0256 0x2adc43e4147824e))))) (q (q (q (q (w 0x23a4095830b0d66 0x5e641d893310ba 0x9840e984bd0b69 0x308430d8b090c76) (w 0x14bc19d884b1056 0x51c2a081790d06 0x261c273850b0826 0x1e8c0618021066e)) (q (w 0x19f43ee89930fce 0xc4277851d00b6 0x400180bf003a 0xc63838762803b) (w 0x2f7c33a81b90e49 0xf9c2eb83df02ba 0x144d280ed09e6 0x13d44c9850b008a))) (q (q (w 0xcdc07940bf89ce 0x113c05f885d0426 0x264c6d3850b008a 0x19f450987dd024e) (w 0x554010800300b6 0x13d407c80e70676 0x400e84e714ae 0x3e40928b6e8187)) (q (w 0x16ec2a5812701ce 0x3ce00084ef1426 0x3ca092c4cf0ca9 0x30e00e80030186) (w 0x33ea079c3370291 0x21042d885ad03ca 0x113c3b980bf01e6 0x13cc2858045000a)))) (q (q (q (w 0x1f9c4ea89930f46 0x284c2dd87df0fba 0x84001805b0cfa 0x400e833b02aa) (w 0x14c05380c309ce 0xe23a84348003 0x1f74524889f12d5 0x1631286230cfa)) (q (w 0x834388401d8002 0x17841f986c68043 0x1bac3b8896301ae 0x1a3c43483551306) (w 0xa4431386210a9a 0x16e46e89150c4a 0x1c2412c85fd12d5 0x1894311828f075e))) (q (q (w 0x107c4b540bf9492 0x264c05f812d0a1e 0x2d41a088f4817f 0x3a42dd805b12e6) (w 0x355442380bf000e 0xe4c4ac88890416 0x1aa435585830b26 0x26344ca867b134a)) (q (w 0x139c33e87df0fba 0x230c31286230c4e 0x400e892f00a6 0x258a003c00112ee) (w 0x16e116824117e2 0x24ba005c2170015 0x25641098af7000a 0x211c4348a4310d2)))))) (q (q (q (q (q (w 0x13bc07380f501f2 0x400380531186 0x1bf419d8846800b 0x13dc1f2825312b2) (w 0x275402988c3000a 0x139c003867d0fbe 0x16000801d125e 0x188c00286a912ed)) (q (w 0x189c33e87dd134a 0x1b3459f40018002 0x1e108800593f6 0x29a42a68367168d) (w 0x4ec1038168803b 0x2fe563843680a7 0x2902061cd0512bd 0xad206bc0611ac2))) (q (q (w 0x3ce16980e9855a 0x139c3c3854118b5 0x8e466d8326828f 0x3409e81228293) (w 0x2a4457f412381c2 0x7f4674415d8652 0x5ee215845082f3 0x33d20ccc0851b41)) (q (w 0x97414441ad83f2 0x138c2e941b985ee 0x6f6329866a8377 0x72631d86170bd9) (w 0x21c27c861b142d 0x7ee10e81ce83a3 0x12c4100c4630b45 0x13e426e85c90822)))) (q (q (q (w 0x1042115c6b10dfa 0x8ae37e822b0aca 0xa2c16a8a910dd5 0x21c30c8237850e) (w 0x1c43d442538482 0x1ec03887a484ab 0x43c1b9832484af 0x8de120823684b3)) (q (w 0x17c42f68039199d 0x9860f08a0284bb 0x98209ac1350fad 0x85c00242618b0a) (w 0x72612081c8800b 0x329a12ec25d1601 0x34f2136c5590aca 0x12a421542758272))) (q (q (w 0x1162146c45308ae 0x17ba147c58f083a 0xa4630c8243080a 0xa7612184050be1) (w 0x1e9214fc1f90991 0x2ef215ac13f0282 0x295437e42c986aa 0x360a165c4dd09f2)) (q (w 0x135c33742cf840a 0x4dc09e879085b7 0x84459283d485df 0xc6e26886548623) (w 0xd2e20f841d1a39 0xfc411e83010501 0xf0c68443018102 0x2a8c1bf43859436))))) (q (q (q (q (w 0x66c0c34397840a 0x66e30c829c830f 0xa7618586431869 0x1ea21d5c52f0d46) (w 0x3e443743af8272 0x19b4172898a87b3 0x74c25e83d507a6 0xf421efcc5d0b5a)) (q (w 0xbfe0ff8ab705fe 0x31541e983711775 0x1aba1f3c3a70412 0x21445643ed937e) (w 0xf3c32183a287e7 0x81460b43f78d3a 0x106e0878b608823 0x2552124c4050491))) (q (q (w 0x29a211c8bd0c22 0x22cc144442f8672 0x219c48889568877 0x164c5d98007043a) (w 0x139c2178397110e 0x2b344b4444f908a 0x113e227897088b3 0x116e46c8611115d)) (q (w 0x2f045ad849f0cc5 0x3644ea89a50d5e 0x31743cf879d008a 0x160c50185b1156a) (w 0x39c435446f89ce 0x12863e9882e88eb 0x76c1858c4508dd 0xe5c4ab88870a82)))) (q (q (q (w 0x219c25088c103f6 0x211446d841b06fa 0x25c4227800102aa 0x210a0fdc96b0d66) (w 0x1f4c45f441b8fa6 0x11be3e98884889f 0x244462e847511b1 0x1f4c43289550a82)) (q (w 0x74c10e846f0b26 0x139c1858a7107aa 0x25a2237c3970d12 0x106c227846f0fa6) (w 0x430686050d66 0x96c21d441b83f6 0x210425e8a2e889f 0x2c24401866f03a6))) (q (q (w 0x210c41588b30c76 0x4301883b1062 0x10ec170866688df 0x21c4c5863b08eb) (w 0x214c08c88651166 0x4661c183710d12 0x150436b89d707bd 0x430184e70b06)) (q (w 0x347c45e43df81f2 0x2552250c8b7117e 0xb845ca86670c76 0x24a2258c0870876) (w 0xf7c25084b11aa6 0x262c000860316ae 0xdc4237811906e2 0x1834301841b0706))))))) (q (q (q (q (q (q (w 0xf7e0fd80010c0a 0x2460d0809102e9 0x9fc40c892f10fa 0x25fc2278081010e) (w 0x1dfc3ba86f71326 0x180c27385410dae 0x5d616380f90002 0xe5c0ba84b11269)) (q (w 0x18343018b571192 0xd544c580010c0a 0x213408c838306e2 0x180c20d815507be) (w 0x7ec00086050c1a 0x262c45984748233 0x20cc45789af010e 0xdc4344811911a2))) (q (q (w 0x1834301841b06fa 0x1acc0fd80010c0a 0x5d630580008233 0x2d8208cc1fb0232) (w 0x20dc36c41fb81ce 0x106e18583cf07bf 0x261a227c4dd12b5 0x280a237c05d0dde)) (q (w 0x22bc0a5814f0756 0x31720a7c4e701ea 0xf540e9829d0452 0x53c19d88af0616) (w 0x12c045414f89ce 0xc2c14e88028453 0xcec45788d111ae 0xd0c0008603029e)))) (q (q (q (w 0x53c20d8754829f 0xeae3028970829f 0x220a20dc33b11b5 0x1a8c33783a70b8a) (w 0xc2c14e8b29079e 0xd0c0008603014e 0x11d60a785830b26 0x11d4250c3431191)) (q (w 0x200c06144b18232 0x278c14e83a7126a 0x53c00086030616 0x30e258811908ea) (w 0x3172051c25b0145 0x49c237414f8a82 0x2c24519828903a6 0x18ec33382e505c2))) (q (q (w 0x2aec00086030146 0x113c0d7888288df 0x348c02580c70116 0x96c5848a330512) (w 0x28c31d866f0db2 0x51423785930b06 0x29c45980010c06 0xe0c1b883811316)) (q (w 0x300a045c34306fa 0x464061808b06fa 0x182c20d408b8d66 0x30e04581190002) (w 0x22444b0824104b9 0x183c1be842d09de 0x30c000860b0c06 0x1814479408b8116))))) (q (q (q (q (w 0x23c2063c0010187 0x46604580c70fa6 0x31a12ec60b11e5 0x96c13d40c78116) (w 0xdde1bb838b05ee 0x350426e8a530cc9 0xc34337438b91d2 0x7bc2d68813097a)) (q (w 0x15044ea8c5d0f3e 0xe2c47785830dae 0xddc42b838d01f2 0x180c273863b0522) (w 0x31c47881191196 0x16f44588835010e 0xcec04588e90002 0x97447d808b1196))) (q (q (w 0x17b208cc08b0002 0x18ec2de88b10482 0x430180c711e2 0x20d208cc1190116) (w 0x232a129c8b104a6 0xf821c5c08b0672 0x286c43b82a1063e 0x1abc1c981b71466)) (q (w 0x2a6c4c385b10bea 0x27544c989a50f3e 0x139c1f284f30eea 0x17ac3f585830002) (w 0x296a18fc0010c06 0x1a84297831f047a 0x288c0008603010e 0xa4434481191812)))) (q (q (q (w 0x22c4478863b11d2 0x22c063838b11e6 0x114415f8bd0863f 0x204c18684e101aa) (w 0x317420981d303de 0x215c07c854115d2 0x20d4043831f06ee 0x139c47482910676)) (q (w 0x18ec46580010c06 0x288c2c180c711e2 0x22c434481191812 0x412e808b0716) (w 0x16f400040c78116 0x30c47842bf8116 0xc7e04580010187 0x18a40738ad3029d))) (q (q (w 0x94c19388390712 0x139c474831f0482 0x22c15f88b1018e 0x4646048a230b06) (w 0x22c000825d0d12 0x31e16a86668117 0x31a08cc4cf194d 0x4ec0b640c785c2)) (q (w 0x94e01a8bd0829f 0x163212ec47b0e99 0x55435f42bf89d6 0xc7e0aa89f085ab) (w 0xb2a06fc4ed01bd 0x2d843c942cb8a32 0x2c600980b08717 0xd2a1bfc20506fd)))))) (q (q (q (q (q (w 0x1acc14e434b87b6 0x70e0eb81c2853b 0x3102115c5190455 0x181c45043898712) (w 0x2c623480b0871b 0x98220dc2051ab5 0x51c43342618256 0x7f4532444f92ae)) (q (w 0x133c329866c88df 0x13d41db83ec88eb 0x1bc44b043b798ba 0x277c2d884190f3e) (w 0x3e446843ed89ce 0x13841f944b190ba 0x261c20f82d487e7 0xb562c184e71536))) (q (q (w 0x2ad44d285f50d5d 0x15041f644cd8f3a 0x181c00043ed83e2 0x160c1f6886710ca) (w 0x2114078886687db 0x36d412d828889bf 0x13c619483751522 0x13de43986111109)) (q (w 0x20bc45f86051181 0x22f430689568a13 0x20c430688448a3b 0x232430689708a3f) (w 0x14c62d0808a8a47 0x236a1d5c3ab12d1 0xcdc29cc8d90c0a 0x15264f689568a7b)))) (q (q (q (w 0x22a5c3370115 0x238a2a9c08b0a7a 0x17d428545598a96 0xedc2fa86c28acb) (w 0x21541bb86a10a5e 0x235c2c184e7028e 0xa441a08833010e 0x22c2a985590c76)) (q (w 0x446d860b11a2 0xb521dbc5310a96 0x3dc075879d1326 0x6cc0fe88550f0e) (w 0x13342d840eb9066 0xddc42a40f78b06 0x3dc29785410d42 0x74c07588750732))) (q (q (w 0x21c1db80e716de 0x13bc1a088331696 0x235c045855909ce 0x236c30588d10522) (w 0x154c31d854b0002 0x5043d440eb8a62 0x12cc27c8d8c81ef 0x13743328b9b04da)) (q (w 0x152c46d860b11a2 0x154c31d80eb0d62 0x14c404580010c06 0x210c302884481d7) (w 0xa461d5800084db 0x320c227860510c9 0x22c0a3834104da 0x20920a3c0010a92))))) (q (q (q (q (w 0x9b426f80f10c0a 0x88c5b742d581ce 0xfc4043808105de 0x13c41f6827105aa) (w 0x243c51882b90656 0x13bc344814701ce 0x14c404583b10c06 0x42a4829101d6)) (q (w 0x51e07585310392 0x9b216aca910d3d 0x22c00083778682 0x8ac30782ee8117) (w 0x4dc09e813b0f1e 0x183c302892c876f 0x24ac305896087db 0x1be4115444f87da))) (q (q (w 0x22c3a283b7089e 0x3ac298800109de 0x14c407581c9028e 0x3ae09c81348117) (w 0x213209ac07107c1 0x7bc41541398b06 0xf9c1e888070706 0x31520a3c1d3074e)) (q (w 0x79441588070706 0x74c0a3882d03b6 0x24c08d81b0828f 0x348c15e824e8457) (w 0xb5c15043b78506 0xc2c14e866e85af 0x13ac342852687a3 0x164c4cb43e78b16)))) (q (q (q (w 0x1bc65b44cd960a 0x137e08487d680df 0xf82100c45f0401 0x10242038015002e) (w 0x149e62885048813 0x232a298c473086d 0xf7454d454b9b16 0x14bc68143db87b6)) (q (w 0xd401780cc8aa7 0x13ac286402f881a 0x1b0409888fe8ab3 0x16d45e38bfe8263) (w 0x133444145679a0e 0x1f322b7c1270276 0x32e22bcc105022a 0x54008801707c2))) (q (q (w 0x174c55680cf09b2 0x1ac428a856113fe 0x165e2068cb88b1b 0x16764c5829d0d39) (w 0x262c34c83c70379 0x23e04782ae8b77 0xabe31683e517f9 0x4d22e2c08714d9)) (q (w 0x17a4280827b020a 0xc5c5d1413589fe 0x174e60a85028b9f 0xf4630d84cf07a1) (w 0xa221cbc3970d89 0x175e12d8221010a 0x176e41184c71259 0x2da22f0c78d1765)))))))) (q (q (q (q (w 0xc2c1fb45ed8cee 0xadc59843f786fa 0x2a602780a8856f 0x300461b85b9056d) (w 0x371215bc37d07ee 0xce445e43f79152 0x8742c645f791ae 0xe3444a8c128bf3)) (q (w 0x22bc30e88db11ce 0x116e468845b11b2 0xdc44c58b570379 0x23e176808e837b) (w 0xdf460085b90499 0xd0c637884085db 0x1784280460791de 0x189e4c5869e8c4b))) (q (q (w 0x15e408a824f0885 0x189c14a830b0c4a 0x110e50a88d71b5a 0x278c17484af0b75) (w 0xc2c5d9825b0db2 0x156c68c8653052a 0x23ba257c59d0ad2 0x15a468c459d95ea)) (q (w 0x18962e385bb8ab6 0x9ea315c34d1b69 0x28cc30d81430452 0x57c36c80a304b6) (w 0x2d614a830b016a 0x57e2b081438c4e 0x33c34d86410a4d 0x168c26c85c88453)))) (q (q (q (w 0x194e19d8daa8c6b 0x158428a81170451 0x23ec53e8d948453 0x18d45ec46598ac2) (w 0x14542c68207019e 0x18d646586830ac2 0x140408281d107c5 0x144c27c8d2b049e)) (q (w 0x186c530868b03a3 0x18d62b0863509ba 0xa0402e8b1311e5 0x103428280e70646) (w 0x4ac0ea800904b6 0x82c3cd440d91d2 0x14b40c280091b8a 0x1a7c20688770b32))) (q (q (w 0xbdc438885708c6 0x6162b088a905aa 0x6145ec86411731 0x158431a8229106a) (w 0x8a635d88fa830b 0x2a625d80a90851 0x165a114c6590451 0x1454206c5610bd2)) (w 0x214c45f0d16 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6980034645),(1,99135754550044025355288644),(2,1153045212618367133),(3,1153027618821611673),(4,117110136447109),(5,15101075613),(7,8412688192242479177875),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(14,37783433354946641343717405),(16,1013416031178530975),(20,515044718053547161499015979150),(23,564563529583925776382690467982),(24,10884056434532395089986),(31,13208620941484076343320),(35,12027664488512367419431),(36,1843241),(40,927845987111796879),(41,1013428674085724308),(42,9445746381770133455005),(45,13134897024933561196648),(47,106115020210324),(55,59848063818106017361830023),(69,16979255381),(71,1072088717232080886421141037073),(72,3166850113202627106908418604445470220431294481),(81,70126110063690805383889065),(83,1376296),(84,2654090885592652086103661895611615333145780366),(88,67103020661321796974485639),(90,626466576952024579827087777944),(91,109964048269365),(92,1013420427815624839),(95,812158791918094542103326015496),(96,684627416702812213),(97,125357211328576),(98,1139516821349040297),(99,1153051262549614759),(101,53199193175658590463164552),(103,9445872496856035664072),(107,1480779323055880451892698872356868),(109,96218610131094),(111,129660504112334830194294803),(113,76471642455594051726131264),(116,269902967459890680502558244892),(117,6641544022998964535348),(121,2251617368972795316747496375877660),(123,716155363678781566),(126,68009309341783832677384256),(140,8043721780623161327668),(145,954848893044170887),(146,131405666918574),(148,105563317248024),(152,8052963392049551181626759591378948),(154,4462664967282280292620794456227993),(156,684600476050317336),(161,5192923325111779774714660517126296),(163,77380587377115861690359832),(164,815246651652620424),(166,58492684702407144246499531251719020567),(167,972865491113812104),(170,548888),(171,67),(174,7084410011350776119444),(175,5192923325111779743189463125532824),(177,8265100717857529208985),(185,141304223744096),(186,56630687998025),(188,6235715655576512004231),(189,70125372311035192617795718),(194,2854839789054805701297244672450164610780815424),(195,708130115659372115451963482134),(196,6235720159176139391109),(197,1843368),(201,1013416030373150879),(202,8449514115399096279176),(203,1135026966690889852),(204,110512261349521),(205,125907571646597),(206,59153161088741666315623555506903744578),(214,12986944727637813633041),(215,1008893737839919200),(220,1044931332159897735),(221,9445746396616224669841),(222,77380587570801439376154813),(223,125906229371013),(225,389300641935232441916208542080267184160785),(228,139103590326441),(231,9335065917328211648672),(232,4624946529149038574886175469019289),(244,1013416031178530973),(253,139101174407189),(256,14966956190),(261,104464947339399),(274,7969754636150751002757),(275,115465033918161135172050969),(276,1139534415078621310),(277,66498779238544706290983045),(280,15369347241),(283,9335097462316812542088),(285,8560081978854747472005),(290,7859218307238809895077),(291,4612122917624860639254),(292,1044961021121699973),(297,108313439338637),(298,6235688627930359955582),(299,9297920205609078169724),(300,815247201072816281),(302,3431418694817707868166),(304,3579082729299630088217),(305,13208337187768711503919),(307,3137640),(308,25233760329),(309,8296352310013454361379438493581316),(310,125354526973976),(314,9297875169613139968124),(315,1031432078687019175),(317,54408155911284314405404804),(318,125906229469205),(319,711654512695975969),(326,8560262138234817020038),(327,314470019275912684101796749334),(328,125352781996117),(329,1769972931565568044),(331,1026924081684324520),(332,7969952790685863182469),(334,1139541010806177961),(335,831925025839625061987854589985),(336,12483674284),(338,15975150612950527803412),(339,58488547103227399698631887506232451104),(340,13134550210374361653293),(343,13135149241901763059813),(346,1134994527406293116),(347,1153060605781254303),(348,12148121748),(351,1540281106178498585),(356,869291495843684413),(357,9445746386167710089369),(358,468429893160960036),(359,1153027619291390105),(362,1153060607593193646),(363,105015844151468),(365,9445795942808457650352),(374,9335079428127093784744),(375,900804048248143944),(376,68629144009654251201440942259461283910),(383,9445602263832808644765),(384,8449369985366136922257),(386,1152990778134593560),(392,9445602257236074406041),(393,905329639316062343),(394,869283249037230108),(397,131406740725934),(399,15717068780757343856017412),(407,38388006873161902521286687),(408,7969952812676565639318),(421,262474421489161483201370275844),(437,138550545711129),(441,103915996954781),(443,125354526974017),(447,9445602263832808644761),(450,9482671395114474217607),(452,139102516584605),(453,9334867745748991246400),(454,13208364209366677250121),(459,77380587377125211700707381),(465,106115691282591),(468,1153027619224289439),(469,15301853289),(471,5866753749205551972478),(474,38388006895679902000398401),(475,71637415128336662732808358),(477,1711437685778645052),(482,7121298999746992791705),(484,8412674674845252124825),(485,981897982155816976),(488,77380587440193200952148137),(491,80273342496835),(492,702630816807034901),(493,1540300898059345987),(495,1139516821416091817),(496,108311694327940),(497,109411205955716),(499,15495837029652341907482),(500,7221409360123449572328093277298720),(502,13422633061),(504,94569141362841),(505,7416379340485500854417),(506,8301994206003068993669),(507,9445872497404113494175),(508,11953940565911115702276),(516,1031444175731146949),(517,954875284611965060),(518,76472970819351584565723336),(519,981901280825409620),(520,1153027620096696473),(525,999905231423922329),(528,4686036001856762323004),(529,1026943871617933408),(531,13826064583),(532,5132014198391723349317386837065792),(533,13826056326),(535,1376309),(536,4686036001307006525513),(541,8560158547195238596744),(544,7969952794534355206277),(545,5192923325111742881237509086716000),(549,851250156950847580),(551,15302459497),(556,125355600887913),(557,487338852971472480876015857191507309527065),(558,15053020595190753755202),(560,112709740839044),(562,14093884498192559104071),(563,113809252466820),(565,115465033918169381509677135),(566,120406322233476),(567,48665057206258985411313694),(568,125359158239381),(570,9445777914665784180911),(575,15053034108739421585474),(576,6235720160275651002503),(579,77380550686333686760472748),(580,815235655193903188),(585,1067447680156934276),(592,11275321369),(594,1031441426146336915),(595,12885934133),(599,633901772937342083694121525344),(600,7379508363184359145493),(613,262472305868950137102397882384),(614,115465033918148489311936534),(623,64381941429492603098791988),(632,9335097435927727997064),(635,1026913084621266974),(636,1013420430365892761),(638,1031448024021803144),(644,15302197353),(654,123156577460320),(655,92369178140696),(657,11275321449),(659,564567156877952006079993413780),(664,99135754496000829826842632),(668,125356406022196),(670,125356406022209),(676,125359358812256),(677,105565197107252),(680,2150173130585465956269840052797468),(681,12987503176741325889561),(682,105181121517887267174752284),(684,1540282755714834454),(690,103367253227169749989515346),(691,65803925514002631188525785215066701853),(695,7748727287287300584275039063040065),(697,4706034071859284608583636526178440),(698,1135030266232471708),(700,8265100695865148883040),(710,1139534415078359193),(712,103366241132713),(718,123158188458080),(719,15034212510),(720,1376321),(723,8301741982433502462088),(727,69275071619143),(729,14056855885013754445856),(732,12617949317),(733,9335061429123894853728),(734,105560163221545),(735,972894630655205529),(736,2109625643747786017824911181217800),(738,905329639316308121),(739,140754468774108),(743,11275534389),(745,7969952797282798813318),(747,38552155635218873274292905782212264088),(749,900799097157197905),(750,12986944724889504325663),(752,77380587485224797971226777),(755,70427898945368676967424148),(758,881479806750249125659288428580),(761,38388006850642804872568861),(763,123157383282784),(764,1139534415078629529),(768,981897982155915292),(771,76472823191336550054494249),(772,7859218305040390627481),(783,14020088513049668321325),(786,77380587539285038480343136),(787,1153060607593291950),(788,1139514621720789020),(789,105016045478057),(794,42540427879315699656266635317328814144),(795,1639370194458083372),(796,1639378441399271468),(803,1135037413527748780),(807,1648378493358686271),(808,1648386740299874350),(809,12886376473),(810,16040706222),(837,105565197107264),(841,869283245211238424),(862,1135013221788254238),(864,1787965337157812228),(868,12080840830),(869,1842008532686258180),(871,6678284360167790911561),(872,11400650838089163833364),(873,7969754636151019479173),(875,12544222866021097578525),(876,12953575596),(878,869294243817963548),(879,7969808679346279424133),(880,3252501),(881,139100369043604),(882,1153052362329686097),(885,125906699329705),(886,3350807),(889,3547417),(891,3547421),(893,3547423),(894,1013420430231675033),(895,3252517),(897,3186983),(899,3252519),(902,3350823),(906,14352044320389790793794),(907,1783483730447679532),(909,33551602663459632861003820),(910,14499618272979467206722),(911,1031445275444158665),(912,14794766178158820032578),(913,14942340130748496445506),(915,1612345298226036774),(916,1711437685778645084),(921,3252537),(922,1031448024491663561),(923,124825649627337670324174870),(928,905329639316308103),(929,3547457),(930,99517144965253),(932,3252549),(933,2990405),(935,3219805),(937,3252551),(938,1376281),(940,5866749245605119295512),(942,3514697),(943,126035128804232467466305562),(945,14610298737421724516418),(946,463922444504735766),(948,3318097),(949,3006791),(950,117108659953811),(956,13208620915095327490118),(960,13208332683068834390054),(964,38388006850641155605127190),(967,1026900988382969956),(968,900800198816596040),(970,954843394345042004),(971,1711436585125773371),(972,815232904736849948),(973,864771401797632064),(977,3514721),(978,1134987379439861884),(980,80273342496894),(981,80273342496854),(982,80273342496870),(984,103366241001619),(985,37783433336941040001228877),(988,3837386689776091471910),(990,3449191),(991,8264902534729476866100),(992,8412674663849263308932),(997,684627416702812184),(998,1008886589873487968),(1001,140754468774076),(1002,1860053722890649650),(1003,810728206269186100),(1004,314474552673922235021151223861),(1005,657604719426961424),(1008,3088727),(1009,12544348967910376710164),(1010,7637744768020833747084),(1016,959366236432547868),(1017,1026920232118288521),(1021,64382531684758469925994556),(1022,11275149385),(1030,869299194304995488),(1031,29319845718422569682706454),(1034,7969898756287098986646),(1035,108312164229252),(1052,125906229469332),(1069,37782510954696409440813088),(1080,1153060607123431581),(1085,5213094309532466471032427897823368),(1096,13423149161),(1097,2990417),(1099,12618036865012607426579),(1100,8302007721203017785480),(1103,108202919607636519910301769),(1105,933473288400235097203642277958),(1106,76472970765295742505222185),(1107,107598235323386772274618404),(1108,1153060607593193645),(1109,9445746397716005167305),(1110,62870599741582824055120008),(1113,106115355779241),(1114,484579372508127609298420768501293839138852),(1135,14020088513049668362285),(1139,900818887359651892),(1151,983027757818548728225922727940),(1155,725163654659670032),(1157,70125667436395982534803588),(1158,8818588621107931717828),(1159,99517144924293),(1160,29319919496391666742583325),(1161,125357748371561),(1164,1026930676807311390),(1165,1026937276695650388),(1167,1026930678283706420),(1169,1135032463845720169),(1176,76169742915970285777748092),(1191,68916889154720540321357977),(1206,9445795938959898312873),(1210,9335065917328211706009),(1212,7084108205846123741208),(1214,12618036868861838114889),(1215,12618036870511105556559),(1216,14093884498192089227295),(1218,1720444885033271358),(1219,1540282755446382614),(1220,1720444882952806462),(1221,139101174472878),(1222,3416421),(1223,12618009843414641926169),(1224,106115020071060),(1225,3383639),(1226,3416445),(1228,37783433354953239219109920),(1229,58337607546889627782824086),(1230,544759509646406076895413289100),(1231,8302039248048467902494),(1232,1139516821349040304),(1234,3383679),(1235,3137917),(1236,38388006873161902319960095),(1237,689133764974657566),(1242,7969862721992052097160),(1243,13208364209916567396422),(1244,8006697660041149349940),(1245,468426044132179990),(1246,990910679572979865),(1249,274854729019115366590001463342),(1250,869283249036984350),(1251,65287639638491247896166430),(1252,37782510954692559136620573),(1254,38387896273767753061204000),(1255,3468379745758919294996),(1256,977365238222061640),(1257,977365238222078024),(1258,3416405),(1261,8006751703236677795904),(1262,1062975419631304873),(1263,29319919527919614859722784),(1265,1153027620231151785),(1266,1013428677710029001),(1267,8006751703237483102272),(1271,869283249036443676),(1273,57429843203460139597349006),(1274,689132662241525788),(1275,38388006945224996063715360),(1276,8117540287063462060180),(1277,1153027620096778400),(1281,29319919527919614859411478),(1282,7379386762146062336052),(1285,105015844151461),(1286,689132665060360244),(1287,262470492037476332793191841836),(1288,117110606307475),(1290,1153060607593291957),(1292,115465033918152339079348286),(1293,104464947290247),(1294,106114214781063),(1295,5903665252851260743816),(1296,7305671843998910709895),(1297,141304223498304),(1298,65287861030954679275782280),(1300,84122774044758),(1305,104465350074518),(1306,3514709),(1307,9297843613625530097688),(1308,6641553030194527731764),(1309,725163659089330240),(1310,1044941227764777096),(1311,725165861937872960),(1312,1324083581899038729),(1314,3449209),(1316,3383655),(1317,1720444883154198590),(1318,99516809420947),(1319,117110606307481),(1320,139102986444981),(1321,16040648878),(1323,2793576),(1324,38387896215219308503482400),(1326,8560158544446727987336),(1327,1153027620230996128),(1328,9445872504002324045993),(1330,711649014467035166),(1333,1044941227764793480),(1334,905329639316308104),(1335,84122774044798),(1336,9445872482559699689625),(1337,563007134200651836),(1338,14020097521897922011165),(1339,7969898751338826875025),(1340,12617996332616565071891),(1341,1071984268623085677),(1342,1013430876733087897),(1343,7969714102104837128325),(1344,1044961021927170212),(1345,972865490711117959),(1346,3137879),(1347,1724930340168548422),(1348,257520848017045989606123896840),(1349,4612154446121256878109),(1350,633893310161398322718521696425),(1351,125906699329709),(1352,139100905971886),(1353,38388006895683748747452445),(1354,37783433305411993916112928),(1355,37783433305410893599178784),(1357,12618144956902162448454),(1358,8560081976655388745861),(1360,8117540287063193264261),(1363,1044928033289609351),(1364,1711437685778513980),(1365,37782916796576829731733536),(1369,77380550686333686760734924),(1370,38386973855493775927328800),(1371,1153027619291390109),(1374,3121493),(1376,14020088513049064480837),(1377,886453928013460644046087454726),(1380,37783433282889047305846804),(1383,7084401004151520624668),(1385,864776896871931929),(1387,869298093987987615),(1388,12544222866021097381908),(1389,12986944728738130296861),(1390,12987070831177568067609),(1391,12618144956902162473030),(1392,1044961021926867077),(1393,92365487071272),(1394,716158662482231443),(1395,959354142341644435),(1397,1153060608197271733),(1398,7674606730971398152334),(1399,972888031169290375),(1400,309521885637935054160797098013),(1401,37783433305411991298629661),(1402,123155503644737),(1405,7084252354570109820981),(1406,106115557138606),(1407,9298023809293577584788),(1410,14093884496542821785631),(1411,1535796200598110268),(1412,16980123808),(1413,7674638247921580048417),(1414,103367843513964111937658905),(1416,1153027619626934417),(1419,9445804948359787126960),(1420,869298644079460476),(1421,12544348966810663755796),(1422,4686036001856091045919),(1423,14227914835),(1425,7822131103828367581207),(1426,106115557081245),(1428,140750441906336),(1433,314470321470415540720478142508),(1435,1031443076219478164),(1436,7969898756286629200020),(1437,8560302678878136598664),(1439,1153027619291398301),(1440,140750441676957),(1441,140750441848992),(1442,12752044055),(1444,7969898751339095335045),(1445,810732055700734004),(1446,25233776713),(1447,138549069316191),(1448,972865490711134341),(1449,9445602264932722991264),(1450,6678405983748827086872),(1451,12953534641),(1452,8781442908838572581009),(1454,572025879132864572),(1456,139101174407316),(1457,38388006954232195318456352),(1458,855787295844065437),(1459,572025879132880958),(1461,99135939067026007887781958),(1462,68916741616796746657218708),(1463,67707668079102794858152084),(1464,391234996281361524632853135384),(1466,8302007716801951219860),(1467,14020088513048594579485),(1468,7822131125819338842196),(1469,125906229297285),(1470,1535797300311064636),(1471,77681785940487368946647176),(1472,314474552120375782775898505247),(1474,6235715653377287422097),(1475,999895335282401430),(1476,123708011618464),(1477,109959619207239),(1478,3375208),(1481,468427693735149600),(1482,9445804946159153053865),(1484,139104060448988),(1485,139103590686940),(1486,972894627433619589),(1487,106114013454486),(1488,1639370194458026028),(1489,12080971928),(1490,1711489367120257146),(1491,1139534415078531225),(1493,14093884498192089202719),(1494,1720444882952609823),(1495,113260906021007),(1496,106115020071065),(1497,1153060605781156000),(1498,120960574455877),(1499,77380587534764394274947232),(1500,2924648),(1503,38388006895683750760792096),(1505,117110136406169),(1507,12987079838376621506589),(1509,106115690905630),(1510,314466089898014508338383159316),(1513,711647912471830561),(1514,8301994206003069091976),(1515,1139527817472057497),(1516,981897982156210240),(1517,62870636594536924620849285),(1518,124825428261900238379884582),(1520,12618036865013211799574),(1521,869298644079419559),(1522,1026932878649893005),(1524,1711436584052023325),(1526,3837359667077875761169),(1527,262470492148165809933201719312),(1529,12751003671),(1531,13208337187768711176199),(1532,886471457437845056170932953120),(1533,869298644079050780),(1534,13134568226422474448964),(1536,139101174407332),(1537,12080627737),(1538,210015244607582),(1539,1720444882952659003),(1540,141295700901952),(1542,8449622206189340754073),(1543,4686036001856762118173),(1544,8560194582591139094664),(1545,99135754491495030974652441),(1546,108312969494662),(1548,9445872501801958678696),(1549,139103321989273),(1551,76170185763930494244798588),(1553,468418346611146760),(1554,1004372544281444414),(1555,106114751381520),(1557,269902968788186869195566759980),(1558,269902968788186869195566759997),(1559,7969952794534355320979),(1560,119860593524822),(1561,9445746396616225038496),(1564,7969952817076222886035),(1565,65289853509026811628535944),(1566,14020088513049064382509),(1567,99135754586070623149162501),(1569,117110941851805),(1570,1153027620096835647),(1571,8412688192242478907524),(1572,1134993975838253151),(1573,1153060605311492270),(1574,38388006895683750760775712),(1575,38388006895682649101434911),(1577,119688342092277903713206338),(1578,1153027620096704657),(1579,1044931881915711623),(1580,972894630655205523),(1582,29319919527918515347783700),(1583,1932097572764876832),(1584,1720444885033402462),(1585,7674633752569565028492),(1586,117110136488093),(1587,107599010100150317097787465),(1588,981897982155882520),(1589,13208337187768711651407),(1590,1765480330611507246),(1591,1139527816666587289),(1592,959366236768223379),(1593,8560158547196043927716),(1594,2891880),(1595,468427693869465632),(1596,14020088513050138124341),(1597,1026920232118288516),(1598,3088737),(1599,1697910392141611040),(1600,9445804950007913455761),(1601,139100368904345),(1602,1031441426146336916),(1603,14757530380152145592326),(1604,12986944728737324933137),(1606,103366241001625),(1607,12986944728738130567197),(1608,12618126945802657652809),(1609,14966907014),(1610,7969952816526467080339),(1611,7969714103204348756103),(1612,9445777926760882086064),(1613,68915450196081254815965332),(1614,4686035998005518393373),(1615,7969898762884168753285),(1616,1153060607593250989),(1617,314466089897982970494594555924),(1618,972864940955279495),(1619,981897982156111924),(1620,1720444884026613847),(1621,1013420427815624854),(1623,7121289985950399848601),(1624,7859218286896569548936),(1625,1585388575674605662),(1626,7859218291844841676948),(1629,9445795942808658911401),(1631,8449599694788474871961),(1632,12986944728737324982289),(1633,633895426261130433643538620576),(1634,1139534415548391605),(1635,67707668038566549719777425),(1636,7969808679346547925142),(1637,12027736547755672788998),(1638,9445795942808726134960),(1640,12986944727638752886815),(1642,37783433305411992103944221),(1643,125906229338245),(1644,1031423831812808851),(1646,2576128491667288936085707345477676),(1647,4686036001856426614813),(1648,125907236135081),(1649,906280312266801808104976138310),(1650,9445746381771072995481),(1651,70125667467947571225632921),(1652,761196308224704647),(1653,64382531833391551414771816),(1654,106114617516182),(1655,14093884498193632993367),(1656,1134991228871409788),(1657,12544348973408069525524),(1659,9334921779597931872280),(1660,1031430430090764457),(1662,9445746396616023679136),(1663,1031445275242733716),(1664,1139531116745236676),(1665,12986944727638752878617),(1666,10603995231),(1667,1585320401457225760),(1668,1044931881915850887),(1669,21103746035597721608254844369900052517),(1670,262463237744553761983627837444),(1671,144294679032498808326202026140991415001134),(1673,9298059812248247607377),(1675,1071984268623061157),(1680,1720444882952626235),(1681,1044931881915957381),(1682,119687567288493311217205314),(1685,990909029500002437),(1686,990909029164687493),(1687,12618144951404268347417),(1688,720663361822556296),(1689,972865490711109768),(1690,4706043976286440924873786215661721),(1692,104464746012825),(1696,68009383128760127515590720),(1697,139101174227097),(1700,8560320667435773526149),(1701,1013428674085724296),(1704,1062977070777934025),(1706,1013420428419653785),(1708,881479806750325711042411012194),(1710,104464746012807),(1711,6235715655576511996049),(1713,59485062437019034444379781391863300100),(1714,21104030009139818081447655068085469228),(1717,12987079838376689066064),(1718,886453928013460644046087454743),(1719,91270136668223),(1721,15638241505),(1722,6678284360168126455881),(1723,1711436585125765173),(1724,7221260807318735326679160785797124),(1725,14093884496543895789647),(1726,12544348967910376710169),(1727,7416383839136319111304),(1728,14905541226988472623148),(1732,98966247579672),(1733,12080840769),(1735,623991903733107478416447275132),(1742,13134550211474074664996),(1745,1153027620096802985),(1746,138551351017497),(1747,8301940149613401129108),(1750,123155503644725),(1752,8264848494286016135264),(1754,12483698857),(1756,626464157218668824716580651153),(1759,1013398437112578076),(1762,12819202207),(1763,886453928013460645695354896390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755306 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ae2828be50355 0x11a422f80af0151 0x2be07081208153 0x12ee28984d50b91) (w 0x135642285f911e5 0x2c22165c21d0595 0x154c426452d8432 0xadc63788a9111e)) (q (w 0x19f43f387a305da 0xbb647d845911c6 0x154e50a8cb3176d 0xa614a82fd0051) (w 0xc3c296845b1065 0x232c43a8cc11022 0x36406e80de8b2f 0x159c00d813111fe))) (q (q (w 0x25e443b81db0f82 0x160c34481450aa6 0x20aa06cc3db0f46 0x3762d88d0303b6) (w 0x154c47440df8a5e 0x37c50a456791a2 0x3641a18835105a 0x264c2b3859710e2)) (q (w 0x1f9c3d1875d1492 0x19f43ee89a5180a 0xbb42c180a70c22 0xc3c40840d9885e) (w 0x350c419845b1912 0x131c40940df9196 0x326c0e982030b6a 0x20d222dc1170aa6)))) (q (q (q (w 0x37c22d85530686 0x1f9c3d1875d1492 0x29c308867d0fba 0x36421782ed0b06) (w 0x234415b88e881bf 0x36621780d901be 0x36445e860711ad 0x22fa06cc5a1085e)) (q (w 0x23c206fc8d9114a 0x10bc06c80df0b42 0x37e21782ec81b3 0x2c2215bc5170a01) (w 0x7ac42742ed83a6 0x159e2a9887488b7 0xea610283a90c4d 0x283c316822f011d))) (q (q (w 0x13041aa869b178e 0x84440883cf10aa 0x14b416382fb074a 0x159c5d686271612) (w 0x16d46838c050aa6 0x1f02047c5b10a5e 0xea4047422f9a56 0x2e8a047c5b10a5e)) (q (w 0x16c4297808f142a 0x32cc64f408f85da 0x20d428b87c1045e 0x10bc1a1808f1196) (w 0x1e8c06f858307b6 0x1f743f38993134a 0x29c308867d0fd2 0x229446c408f81b2))))) (q (q (q (q (w 0x23c45f88f1085e 0x210463788d6811f 0x22f44778343085e 0x79c668408f811e) (w 0x37e4fa82b681b3 0x145c08b856f16d9 0x23e2d0808e8753 0x23ea1edc5a111dd)) (q (w 0x6f465344c195d6 0x1a454441bd86fa 0x204430688d111ce 0x14b446d84cf03a6) (w 0x12f45d18ca71612 0x10bc31d81bd06fa 0x156c29787d3014e 0x2cda0dec5c70ad2))) (q (q (w 0x1f922a9c8e913b6 0x204c43b80ad05fa 0x31dc0e981ef03b6 0x1f4c15c8a91013a) (w 0x130466b81170b06 0x232c41a897917b2 0x156c2b481bd0b7a 0xd0c2e3852f0ada)) (q (w 0x23c344842f014e 0x2bac2fb41bd8b42 0x6f41ed81bd011e 0x20ac0f78806811f) (w 0xbf609d8b9e837b 0x4c21edc1170a09 0x1412097c8ff025e 0x318c0558099005e)))) (q (q (q (w 0x20a42b681111b72 0x149a017c86f111e 0x20a401784db09a6 0x16d40e981f9056e) (w 0x21bc088856d0bba 0x5fc15b81aa8133 0x26444781d308c6 0x4442b685dd0b6a)) (q (w 0xe4c5a2409990de 0x9444c485110263 0x5fe5ee897d0832 0x6ae2c189a51326) (w 0x193c35442b79812 0x134e08885068983 0x144226dc6b311e5 0x25f420c86771ada))) (q (q (w 0x15f429a85b08a4f 0x15b64c4897c8acf 0x2f0c3e0803b1a59 0x23cc15b8b8c8b2f) (w 0x1a5c04585970aa6 0xd0c41a81170652 0x1acc4658689014e 0x10bc2d085a5011e)) (q (w 0xadc30684da856f 0x29c2d085a5011e 0xebe08a83ae856f 0xba26dc1d31765) (w 0x7c40fc8099097a 0x1552017c1d311f6 0x149c27587050e9e 0x266524899312fa)))))) (q (q (q (q (q (w 0x23ca2a9c1050f51 0x5fe4d2899302fe 0x13ac3838d7b0ec5 0x264c4be85270ce6) (w 0x15564d28c051492 0x221c09d8b851045 0x17942758d0a8b2f 0xf942ea850b136e)) (q (w 0x115422b88f30826 0x23a44ed80870c36 0x26340a2815511e2 0x1f7452489930fbe) (w 0x1e8c2da84bd1a0e 0x2eb419b85998fce 0x13c22dec7dd134a 0x21c30d84f1822e))) (q (q (w 0x1e6a2eec8e91196 0x32d45778d33022a 0x17a647489db010e 0x206442e81111709) (w 0x17dc28b88148bef 0x205c0b545f78276 0x4ec5c246078a0e 0x193e40c887d0c83)) (q (w 0x4ec0c48ae70f35 0x21dc42b811102f2 0x2024320884e82f3 0x198e3598cba8cb3) (w 0x2bb445680ad0ca9 0x2b633482030102 0x23ea26dc6b309b5 0x444320466b82fe)))) (q (q (q (w 0x41412f80188cf7 0x202432c8301022a 0x10046734301909e 0x18ec33188e913b6) (w 0x186422b46838c2e 0x1a162008517010e 0x1a0e25e808b0d05 0x14b441485550bb5)) (q (w 0x10b40a2815504ca 0x26447985db898e 0x1f74132808b0d12 0x23ca343c2b70cfa) (w 0x23d422e870d0a4e 0x12fc34385350bb6 0x1e8c2da85b11a0e 0x1f743f389931492))) (q (q (w 0x55415b82650cfa 0x155446d45db828a 0x25c2343c26511c6 0xfbc2f28671160a) (w 0x1c34097852712c2 0x99402d845d0ec6 0x2ee4116814502aa 0x29244d286871786)) (q (w 0x5140aa82b71326 0x12fc68385db066e 0x238a02dcb8d0b6a 0x269404c8b050f32) (w 0x2e34132808b0d12 0x16c29a852513ea 0x176c19b82b70116 0x236a02dc5b10b6a))))) (q (q (q (q (w 0x237422e870d0a4e 0x264c0a2815504ca 0x1c3429340999492 0xfc4444888708ba) (w 0x45c371829504b6 0x5140aa82650132 0x165a04cca491326 0x13ac29a897d13ea)) (q (w 0x2e3404589930132 0x341c25f84c700b6 0xcdc15b85b50b62 0xc1202dcc750bb6) (w 0x1a2426d817f1812 0xadc33e87dd028a 0xba04cc05b03b6 0x1f7402d842d02fe))) (q (q (w 0x26433e87e70f46 0xbe02d82b709b6 0xe4c2098a1911f5 0x1e6c12f8a1b00de) (w 0x4ec5c28115020a 0x2042037c8771026 0x2661c488750c82 0x7e419b89f50cb2)) (q (w 0x16c01781e703e2 0x2e4a017c2b70116 0x198c25e85c70a5e 0x16e31d86170d66) (w 0x4be4c989a50ad9 0x236c4718399171a 0xadc2ed83370392 0x9446b7417f805e)))) (q (q (q (w 0x2b2182cbdd025e 0x131c40880ad861a 0xc143ce85b5097a 0x72443a88db11c6) (w 0x176c19b86170c76 0x5fe01782b702fe 0x19f43ee84db0cd5 0xc1615b817f03ce)) (q (w 0x74c0bc81ef00dd 0x1f7426d89a51326 0xc140bf82b70cfa 0x27d404c830080df) (w 0x1bc0f881f9066e 0x22c017817f060a 0x96c09a402f856e 0x189c14a830b0bc2))) (q (q (w 0xc5c15b806f8d66 0x1f9c3d185b10a5e 0x16f447d40998cfa 0xbc15b808b0132) (w 0x1e8c2da86830cfa 0xbc15b867d0fce 0x16940b1806e826b 0x1e8c2ee85b10a5e)) (q (w 0xadc017867d0fce 0x12a45eb8ca680df 0x18646808453046e 0x1ba0bcc6850802) (w 0x36d468440998132 0x1154082834707c6 0x23ec30d816b0b32 0x21dc09d80871a56))))))) (q (q (q (q (q (q (w 0x22c04c88e913b6 0x12f409a802f056e 0x1e8c2d8852f0b6a 0x1a0c037867d0fce) (w 0x19f43f387a30b6a 0x2ce2037c02f056e 0x22d41dc40998a2e 0xe4c2ea8bf9175a)) (q (w 0x8b4496893510fa 0x2f0c1f883350ace 0x96c42e835505de 0xca40048295058e) (w 0x234450286e30712 0x5140aa808b1256 0x2694524806f066e 0x1f7c4c687e90e86))) (q (q (w 0xbc33e87e70f46 0xf940ce4135856e 0x159c2ea8bf909fe 0x236430389f511b6) (w 0x263419b814502aa 0x19f43f387a30fbe 0x26f469580870a2e 0x1e8c68381350a2e)) (q (w 0x1a24524867d0fce 0x2e3403782b70116 0x4d42978c76826b 0x23445028838826b) (w 0x145c043817882ff 0x1bc19b813502fe 0x1be01782b70116 0x2bbc00c81db14c9)))) (q (q (q (w 0x34cc08a81110276 0x145c0438cb502da 0x17dc43e413583a6 0x74c0f381f103f2) (w 0x5e426d85e882f3 0xbc03781d3026a 0x25aa017c2b70116 0x31b2037c623071a)) (q (w 0xe343c0871d05a2 0x7c1fc406f80de 0x25c209ac439086a 0x2f2c69c82510f02) (w 0x292468288fb12d2 0x16142c1867d0fba 0x17541f44179805e 0x5140aa897100de))) (q (q (w 0x1f9c4c68a490f46 0x25a433e87df0fba 0xbc2be85810b06 0x4d43a48d2482ff) (w 0x1d745c9843508f6 0x20a20cec67d0fce 0x67425e84c7015a 0x185c31d89710832)) (q (w 0x17640a281550116 0x5fc682858312ee 0x9da056c02f056e 0x262c21a83cd07ca) (w 0x23ec2d78bcb173e 0x1d742d5858502f2 0x4ec5c3867d0fce 0xbc2c18d050af6))))) (q (q (q (q (w 0x5e605681d3056e 0x7e4437867b1051 0xadc682817903e2 0x2b6056802f0b06) (w 0x26d469983af1969 0x5e60438517040a 0x23ec0b583371419 0x145c04381790276)) (q (w 0x160c0568d05126a 0xbe15b808b005e 0x1a2447d8c09072d 0x298405140ad856e) (w 0x1acc185861b0c4e 0x155441d805b80b6 0x16c468384bd0a5e 0x1f9c42287a30b6a))) (q (q (w 0x55418b867d0fba 0x99442688350272 0x20ea0bcc02f056e 0x49c025876514da) (w 0x21143e5825f066a 0x33dc1ef80090216 0xadc41a81391066 0xbb40bc417f805e)) (q (w 0x5e6017883502fe 0x5fe30c840108a1 0x8da0cec33702f1 0x151463b42378c32) (w 0x42c3e542778aaa 0xcd4519825f0dc6 0x82c3ac43018012 0xc0409384cd105a)))) (q (q (q (w 0x82e4d289930012 0x343c599835f0771 0x1d0c3d185b51a0e 0x193433e87e90fce) (w 0x292c4c486af12fe 0x301c13b820b0726 0x5541328993134a 0xe244158179108e)) (q (w 0x674419884d056e 0xbc4228b8d005e 0x5e209cc02f0272 0x20ac1c4802f1b16) (w 0xbc0bc813903e2 0x234209cc33b005f 0x12f4297855500b6 0x1e8c2da85b11a0e))) (q (q (w 0x99433e87dd0fce 0x238c46588cd056e 0x4e446d405b8272 0x16e017834100b6) (w 0x160c47180ad1a09 0x16e017834100b6 0x2b61be83df0189 0x49c09580e310ed)) (q (w 0x1740778150818b 0x186c28882890696 0x23a427686f31326 0x1d944dd87e90fba) (w 0x36d412d80e38cfa 0x2b406283751522 0x1a7c32e86a081df 0x42c3cd825f01c6)))))) (q (q (q (q (q (w 0x2f1c06280ef0652 0xbc05688fb10ae 0xadc02d83890012 0x31d42d8852f1a0e) (w 0x31405688f4818b 0xbc1a0805b056e 0x287408587a8818b 0x341447d80090716)) (q (w 0x3be30c8a8081c7 0x3142c1834101c5 0x31601782b700b6 0x23ca071c13f01ed) (w 0x16c15b80c5015a 0x194a02dc02f0682 0x316017805b05da 0x2b4c4278a1d0fe1))) (q (q (w 0x31431483890652 0x16c0fb81eb03c2 0x29b2017c2b7005e 0x2f5c00a405b818e) (w 0x340422984a90856 0x100428b80870d0a 0xf4432a8666818b 0x1acc12d898b053a)) (q (w 0x30c0438a6d0616 0xadc0178603089e 0x171c2b484e4818f 0x198c2968667095a) (w 0x3de31d830b0d66 0x4e6479860b11d1 0x169406380c501ee 0x31e0178603056e)))) (q (q (q (w 0x9b4056833b0a71 0x31c01782b70186 0x67620485ea82f3 0x198c33380cf095a) (w 0x4e431d830b0d66 0x32a2067c6030a42 0x33a13bc4eb0aca 0x31c0bc863b1aa2)) (q (w 0xbc30182b70b4a 0x13c4017853d018f 0x113c30182b7010e 0x31c0178377005e) (w 0x25c43058934819f 0x236c30588d082f3 0x2114305883a853b 0xbc19b829c85db))) (q (q (w 0x3146c54301818e 0x31c01786030602 0xa0a063c2b7019e 0x2a446da830184b6) (w 0x31c12086eb06ea 0xbc30182b7019e 0x31e1f88222805f 0xbc511818b011d)) (q (w 0x145c269408f8b42 0x2c142c98c90819f 0x113215bc9a51326 0x2132027c457009e) (w 0x12bc2214305941a 0x23c01788ef1446 0x288c214863486bf 0x17e45d38375805e))))) (q (q (q (q (w 0x2e9c53081d086ef 0xddc0e8c61b09ba 0xdde0178a230ac2 0xbc51180ad02bd) (w 0xd7c0478377106a 0x51405680b482bf 0x1584047815f0c4e 0x2d60178a2306be)) (q (w 0x21dc05983ad05d1 0xbdc47d8b0d030a 0x1924128837505aa 0x23c474838d0f02) (w 0xd7c2b0802f1446 0x19f43ee8a491326 0x2d4478815f0186 0x19bc157890c8167))) (q (q (w 0x232c16a82f7172a 0x186c28984dd0676 0x19f43ef898d0166 0x158405a88f10186) (w 0x23c0178a2306be 0x1a9c3b240b382be 0x16ec4de40b5871a 0x24a44e8861b08ea)) (q (w 0x57e08b86e305ee 0x1e04441825107e1 0x1b8c14a815f056e 0x292419b88d7022e) (w 0xbc045867d0fba 0x57e017895512be 0x28cc15b83ad1105 0x45c1d486e31252)))) (q (q (q (w 0x26942b7833711ae 0x5cc33e87dd1326 0x5aa0afc02f02be 0x57c42041739216) (w 0x2cc047802f0a92 0x61608f87ca82bf 0xba64558c9309f1 0x21f43c08bf30169)) (q (w 0x19f43ee8a4905d2 0xe4c1cc88851436 0x13e45d388d0816b 0x262419b850b0826) (w 0x26944c98593056e 0x136420642e98fba 0x21f4097857b0b92 0x81c28a86b10ac2))) (q (q (w 0x1f7417481d10b1a 0x1ac42b080b3011e 0x2cc04780b50cfa 0x163410386b10ac2) (w 0x1ac42b081d0816b 0x104c157844c83a3 0x144c30d84dd1732 0xadc4c4883b0a16)) (q (w 0x264c2b083990b26 0xfdc10542af934a 0x2634157882d1b12 0x158433e87df0fba) (w 0x8a405a88430d62 0x57c05983b1011e 0x5b40828254816b 0x744136420b96a2)))))))) (q (q (q (q (q (q (q (w 0x23c0af80b5089e 0x133c26b8010816b 0x7460328c3e82bf 0x2ce05983410169) (w 0x2d6096841f0a21 0x358a096c4ed14f1 0x2e6a114c419112e 0x186406242558ac2)) (q (w 0x31430b80f6818b 0x23c01788ef1082 0xcdc05982550166 0x3140e488d6818b) (w 0x954017808f0166 0x333431240c58166 0x18ec511830b0cc6 0xd0401788ef0c2e))) (q (q (w 0x23c05980c504aa 0xbc26a8956811f 0x2e9c46d40b3811e 0x21140178957066e) (w 0x236a059c0b3011e 0x255c2b0833b198a 0xbe059808f005e 0x23c017834111e5)) (q (w 0x14bc62f402f8166 0x264c5248228811f 0x3164fa816e8167 0x96417a80cb0501) (w 0x2041078093047e 0x3de03e82988197 0x62a0e4c11f16f5 0xd9c54a420f8c36)))) (q (q (q (w 0x126433b850a84b3 0xb745a9429998d6 0xb761a088ea855f 0xba6475802f11d9) (w 0x77e0f981df1015 0x77c43b81dd1025 0x77e1c08ca083bb 0x7ce469808b11a9)) (q (w 0x234a17ac33b107d 0x2b40a1435f805e 0x9540c585610d6a 0x956056818a8287) (w 0x20f412a833b06bd 0x50c49b42558286 0x28cc4c5414384aa 0xbd446a4255877a))) (q (q (w 0x62c0a1808b015a 0x18444a441439836 0x22c207435f9176 0x136465343759862) (w 0x335c553879086ef 0x180c2278cd90482 0xd841ab8cdc8713 0x235400089f486af)) (q (w 0x204404188d08717 0xea60f78a8a872f 0x11721c7c34f071d 0x447643af8a66) (w 0x25f21efc2e907a3 0x64a1f4c4eb0b16 0xbc49c4193841a 0x44406343ef8116))))) (q (q (q (q (w 0x5ac11e83c10192 0x286c5538d0915de 0x114c146805900ae 0x21c30c84010d0a) (w 0x235401781f280b3 0xe23d8002818f 0x32663584170869 0xf320f9c49d141d)) (q (w 0x29cc27a43c1861e 0x17f402385fa87ef 0x10262b18506808f 0x2c92023c753008d) (w 0x1fc428240ab8156 0x1022206c52f0a8e 0x81c05844098a2a 0x19cc28740b18b36))) (q (q (w 0x107e12f8280882f 0x2182214c1150a05 0xca464680e71946 0x186c28d816a8887) (w 0x36d420f8d090646 0x22040f38443069a 0xe4c0a48dc51a0a 0x4f412f80711436)) (q (w 0x5264a98937128e 0x68c3d18adb10c1 0x181433e80e50fce 0x1eac09b894b16de) (w 0x251c194832b047e 0x79c41c8949126e 0xcdc46a8d051102 0x251c2d08341107e)))) (q (q (q (w 0x218429f8cde8347 0x252c0fe89510c0a 0x4ec06d8b6f0dc6 0x168441c89490346) (w 0xcdc46a8341107e 0x1eaa0d1c937128e 0x68c221c1030226 0xcdc46a8341107e)) (q (w 0x20fc19b88d50292 0x5264a985a10682 0x109c25480a90445 0xb944a88a211906) (w 0xa845058b6705c6 0xd342cf8d050a2e 0x33a41f8816b0726 0x251c12f80711436))) (q (q (w 0x254c5e182390652 0x24514894b0c0a 0x2a608b88391292 0x178c5fc8a4b054d) (w 0x29244d287a30772 0x1f743f38743131a 0x19f45b387e90fbe 0x22040f386050baa)) (q (w 0x28cc06d83931a0a 0x1eac638834f0542 0x254c514894b0152 0x8b411c894906aa) (w 0x2f0c00488390652 0x24144a38149022e 0x20fc19b88d50762 0x169a054c5a10682)))))) (q (q (q (q (q (w 0x18ac20f40db821e 0xc9c08187ab1436 0x29343d541498656 0x5263a2814900e2) (w 0xfac49b85150a05 0x21c3d589270206 0x8fc120894900e2 0xfac49b41a387ca)) (q (w 0x88e2d2851513a6 0x24dc45386fd124d 0x68c111816b022e 0x1f7c4c685e507ca) (w 0x252c30285d50cfa 0x90411f89491452 0xcdc46a8149045a 0x2a42d08341107e))) (q (q (w 0x5262a686ce8153 0x68e038807b0f55 0xc8433a86791591 0x2645c542238da2) (w 0x203c4ef8127085e 0x223c6828af30ce6 0x81425342a78a8e 0x19f2153c1d3054e)) (q (w 0x14fc4bd42e38c22 0x10640e882288643 0x1754132892112a6 0x1840594229807a) (w 0x179c28140b380ca 0xfae17c8b248773 0x23220afc15f08ad 0xcec1a188e30482)))) (q (q (q (w 0x12a6323896c883f 0x12b614a8a531a2d 0x11fa257c55f1865 0x5a223fcac30e1a) (w 0x97c3d4420b8416 0x341463b44cd9422 0x257c2e18b8889a7 0x3164282852f09a6)) (q (w 0x13541f282cc89ab 0x17541d580e301c2 0x24d2166c96912e2 0x29243ae8a6d0452) (w 0x17943d787b71326 0x1adc4f142298baa 0xf94282832309ab 0x170c19183b889b7))) (q (q (w 0x29b45c484d50512 0x8e436c84db0616 0x19f463e8d028773 0x8a41dc895f0a8e) (w 0xccc16687a90096 0x223c4b883ab03aa 0x8fc62180e310de 0xcec464896911c6)) (q (w 0x25ec1168343083e 0x20320eac953005e 0x7544a242298db2 0x6c415d822883ab) (w 0xcd457e84cc8453 0x8e411f86d91466 0x25140ea8c030942 0x7541a088fa83ab))))) (q (q (q (q (w 0xb362a38bec83ab 0x223a129c2bb04a5 0xf6c1f8852f01b2 0x17943c083e504a2) (w 0x257c4c68a490f46 0x14543ef87dd0fce 0x25c462385d50cfa 0x29bc04c89351226)) (q (w 0x90411c823f12d2 0x168419b88e3060a 0x21344a28953045a 0x20406a43b983aa) (w 0x16c425e882903a6 0x1f9c3d185ad1982 0x244c15882bb0cfa 0x1ee21f8c935049e))) (q (q (w 0x25c40bc841f84a2 0xfc411e86d9066a 0xfc649a858514de 0x309c25e8b0b1051) (w 0x1e8c2d68cc10b62 0x90c489867d0fce 0x16141f8802d0066 0x1d944b84033926a)) (q (w 0x2c941df8a33024e 0x44400382110452 0xcc297854710de 0x25ec0b18517126a) (w 0xce4af8585005e 0x39c33a82a50f4d 0x151c1538af30b62 0x82c43781d306ce)))) (q (q (q (w 0x1614017897b0662 0x89415383148453 0xcc1148a6f006e 0x257c017897b045a) (w 0x154a019c16311c6 0x34e41388165006e 0x2f2c50e82050276 0x892019c033111e)) (q (w 0x29bc1054225806e 0xcc28a821d044a 0xee447d8953128a 0x134a019c1d5109a) (w 0x148c36e854703b6 0xbc4bd842f11c6 0x23ec105c88f12a6 0x8964a280330772))) (q (q (w 0x107a114c1ef0599 0x25c419a89350af6 0x2f2c28b841b0a46 0x213411281b302d2) (w 0xcc1dc88fb03aa 0x8964a9895f128a 0x23240ea83390609 0xa5c5ab42a58066)) (q (w 0x151c539880e854f 0x1b74447835508b2 0x29bc09d832919ae 0x894093842f11c6) (w 0xee447d81d5109a 0x2514017897b0066 0x8964af82a512a6 0xa9411282050415))))))) (q (q (q (q (q (q (w 0x754426894512be 0x62c01983b911f6 0x11cc1fc40338066 0x82e185828283ab) (w 0x1022112c4030851 0x42c28042a58222 0xc162b18500859b 0x26da16dc64505b5)) (q (w 0xfec46c891f11ce 0x19ba18ac8db080e 0x1f5a1dcc63d0c2e 0x11a42bb43f180e6) (w 0x2d7447143f988be 0x101e2a3842d123e 0x329a204c5831899 0x107e29484ab090a))) (q (q (w 0x59a214c9f50a01 0x86c0dd4167821a 0x86e17282a08377 0xdda090c00d0241) (w 0x19c419437789a2 0x1d742e684390a2a 0x19f45b387e70af6 0x234447388110aae)) (q (w 0x12f426e84e306ee 0x86a22cc0c711c2 0xd34337866d0582 0x422c88d28437) (w 0xe4c10d84dd053a 0x62c18583d307aa 0xd54622818688b3 0x1bec4ca868f0d1a)))) (q (q (q (w 0x192463088050ffe 0xc2c4b68b950c5a 0x164c095876511a2 0x834419885510ea) (w 0x62c22c821d042e 0x31c470867f11b6 0xbec32a41878d6e 0xc2454e44598cca)) (q (w 0x76c075887488e7 0x12ae46989f5022a 0x133629f84e718b9 0x315222cc4590cdd) (w 0x32621f5cb3f07d6 0x262c3e944db89ae 0x197c14544e585f6 0x141e1cc8b6689e3))) (q (q (w 0x18603280610d81 0x234a032c4dd0539 0x1454287c8d50002 0x149e12185388a4b) (w 0x275427a84e711a9 0x12f429785b70f3e 0x238a294c8d711a6 0x23544c385358b06)) (q (w 0x1e744c985290296 0x235c29784bd0b6e 0x7320a5c83311a6 0xc241d383cd0156) (w 0x232c0f088751746 0x20cc0fa881103ee 0x15c4295814b03a6 0x31c20f8575090a))))) (q (q (q (q (w 0x11418f40ab91ae 0x13cc2858987004a 0x1e744ea899309ea 0x139c2c185ad0f3e) (w 0x14bc25e88e311aa 0x2ac0a2818f11ae 0x19446980c70aea 0x52e2ab83768157)) (q (w 0x18b42f541cd8156 0x265430188e30e52 0x235c20085b70f3e 0x14e4270881103de) (w 0x14bc25e855d10aa 0x73446b80c711c2 0xa7408c829d0156 0x52c46b40ab890a))) (q (q (w 0x52e00088d48233 0x1f9c3d18d6b0231 0x446988e30cfa 0x14bc25e80ab11aa) (w 0x46652b83f68157 0x13920e6c61b19cd 0x186c640431f8d66 0x1304356437789c2)) (q (w 0x1a340798c6087ef 0x1f741a48995134a 0x19f45b38b5d0fbe 0x1e45ed40f38cfe) (w 0xc461858310883f 0x2384260c58916cd 0x29c4301839310ea 0xbcc21d83d3156e)))) (q (q (q (w 0x1c418888e30536 0x9ea14dc21104be 0x1c4006829505e6 0x844406427b84be) (w 0xc4642a827b164a 0xc441e186170511 0x215414d825f00e2 0x27d424088748623)) (q (w 0xe4c5b388a70b12 0xf3447088e3045a 0x263418586b30502 0x23642ea867d0fbe) (w 0x1c4468829d0622 0x236c14d821104be 0x29b442a827b164a 0x5ba13dc25f00e2))) (q (q (w 0x29aa14dc5250716 0x235c14d83118c06 0x1c442a821104f6 0x1c4188427b84be) (w 0x8a4470429b84be 0x198406a438b818e 0x93c1aa82bb07aa 0x185c06388e1080e)) (q (w 0x204418482890502 0x97c038800d0716 0x21d215dc29b04f6 0x5b407584ab19a2) (w 0xaec46889b9196a 0x151c33e87e70f46 0x31c00088e111a6 0x9ec038800d11aa)))))) (q (q (q (q (q (w 0x29b446840eb8536 0x14945a5816c8577 0x3414d80eb11ae 0xe2c15d40eb80e2) (w 0x9ec12f80710622 0x86440883b11472 0xe4c5b340eb81d6 0x236213dc33511c6)) (q (w 0x8c14dccff0bca 0x1f5c0a8810904ba 0x2d41a5801b00c6 0x4469825f11b6) (w 0x2344297851111ba 0x3fc012829a8047 0x8b43eb81510212 0xa0c691805d00ea))) (q (q (w 0x186c370802314da 0x125c29788d10ec6 0x16d42d88d071982 0x26344c987a30a22) (w 0x234c33b84ed0de6 0x1fa43ef87dd0fce 0x233433e80011376 0x235c0c7830b11ba)) (q (w 0x14e2011c12b0016 0xa1a012c10919fe 0x943eb807f0a4e 0x152a012c29d0c06) (w 0x1d42008a6d019e 0x960128539053a 0x236c2fa822711c5 0x194c0ff8875131e)))) (q (q (q (w 0x20cc342829c80c7 0x2ac29c88d500c6 0x1e744c989a5004a 0x18e03f8d48804b) (w 0x340c273802511a5 0x424282402584c2 0x14bc29f88d30802 0x18c3eb88d5004a)) (q (w 0x1d0406388e10c06 0x21d410b88d70a72 0x139c130402583fe 0x6041a940638a7e) (w 0x8f43eb86d90542 0x96c592825f0486 0x234c03188d48157 0x9429c80ab01de))) (q (q (w 0x7fc43a80c711c2 0x8a012c21711ae 0x161409588e1048e 0x2e72055c8d5018e) (w 0x1c40c540cf822a 0x86418780d481df 0x21544fa8a2481ff 0x46e08d84de8303)) (q (w 0x3ca12ec6170cd1 0x1e8c2d881f703d6 0xe7a130c67d0fce 0xb4c6908a0f06c2) (w 0x1cfc33f86ad18c2 0x151c130429b8e46 0x4e00981208577 0x962090cb250799))))) (q (q (q (q (w 0x2dba12cc67f0a8e 0x12342054311840a 0x125c14c4035806a 0x4f409b87948533) (w 0x24ec302867c86a7 0xd3415982d686c3 0x2e843a581d48567 0x9e01382ab0bbe)) (q (w 0x35b20eac1f119a9 0x264c288850b0cee 0x2bf454742ab9492 0x168441a42d78db2) (w 0x207c0f188828717 0x13a429b875e880f 0x61608581848817 0x3a207bc51701ed))) (q (q (w 0x11dc5b540e98692 0x1f7c4ca80030e52 0xe33e87e70eba 0x12064c282d318c1) (w 0x61208dc11d0235 0xde42c84185822e 0x125e2af84ba891b 0x2792165c6b70595)) (q (w 0x185426d44ab8a26 0xb5e1d282d68977 0x1f4a0a7c205029d 0x32fc11744db8d66) (w 0x86e159821a845f 0x1c6a074c62101d1 0x192c14744df8c46 0x28e14a80a2851f)))) (q (q (q (w 0x16206ec58501b9 0x1ac05940598a2e 0x2460eb809080d7 0x2ea059cc050535) (w 0x75e06a80cd05b2 0x25ba14ac38911a1 0x1eb214dc9330c16 0x336466b8241154e)) (q (w 0xa5430588db089e 0x84c65542d98c06 0x17cc3c48855024e 0x238c04588e109ce) (w 0x1d40dc438990ea 0xbb20dccb5506e6 0xb6619b82d90682 0xdce44386051109))) (q (q (w 0x13964b7860512cd 0xe642c98a871755 0x104c1b984e50756 0xb646aa84e709f2) (w 0x13a6000808b0316 0x33641208aa707c5 0x13a41c484f919ae 0xb6419b86031aaa)) (q (w 0x2c6a1c4c0010316 0x20aa274c54d16fa 0xd5442684e90372 0x180c41c86eb01ce) (w 0x9b46c583410316 0xd0416c83891096 0x62c00084e70116 0x1ca44d38c608373))))))))) (q (q (q (q (q (q (q (q (w 0x25b45ca862d0c92 0x20b441d854d0b26 0xc2c010860f1056 0x442181e90d6e) (w 0x20ea0f4c08b1096 0x211430586b7162e 0x33e44598afd05c2 0x9044598283064e)) (q (w 0x180c41a81e919f2 0x7a60dc818b0002 0x9043018cf918e5 0x2c1c6be42d98316) (w 0xbdc18042e18a9a 0x1bac1aa82e1159e 0x180c04588f90cfe 0x416c82410002))) (q (q (w 0x219a180c1b90316 0xe261bd88650c0a 0x1394170c67f05c1 0x22c00083550712) (w 0x2eac54289868713 0xdcc1c985930256 0xe24272802109aa 0xc04000818b0116)) (q (w 0x7a418080c303d2 0xeaa010c1b90002 0x401088fb05b2 0x7a636480218372) (w 0x20ac4b6862d0039 0x1adc185800b1076 0x212c422867f0c16 0x139c04581870676)))) (q (q (q (w 0x62c00086030042 0x6e4010868b03d2 0x273c2c988fa803b 0x104c4e3816b01ce) (w 0xf94202843d1216 0x3f447489e71a82 0x169406188f30c16 0x740c580010c06)) (q (w 0xb2c0c540218372 0x34d467040fd889e 0x136436c81b9847a 0xc2c1e983d50436) (w 0x62c301821d0d6e 0x7401082cb01fa 0x7600084ef0316 0x8642580f511c1))) (q (q (w 0x9da07ac56518c1 0x20e401040fd8b16 0x182c433402181ce 0x184c46341e990ba) (w 0x1084494421b9266 0x183445c4277926a 0x22c49d42d9927a 0x23ac00e88ec8603)) (q (w 0xb4c24d84de8713 0x2d9c63085ad1666 0x22c017893c880b 0x10f624e84648843) (w 0x119624d849918c1 0xa8224cc24315c1 0x32c224eca330462 0x2bc226ac083022e))))) (q (q (q (q (w 0x219c1aa84d98a8e 0x137a279cc43149e 0xb4c24f82ad0692 0x2d8c4cc8c4f14b2) (w 0x13d629f867f0b06 0x219c411810f198d 0x255c0e981db03ca 0x13d458f89de8a4f)) (q (w 0x13cc49e853f0a4e 0x160c210896f0cfe 0x2542279c95712e2 0x13d628a8943003a) (w 0x1cd20b3c07d02cd 0x22cc14145278aae 0x185c294c24119f2 0x78435e83cc8a57))) (q (q (w 0x195c691453783a6 0x209c44682b516b2 0x74c0fa81e107a6 0xe9412d8ced0616) (w 0x37429785ec8a7b 0x250c1bd898d0f46 0x26ec19487df0fce 0x2234070867d0002)) (q (w 0xad43d2896709ca 0xa0c6918529045a 0x186c53680750b8a 0x25442c187651266) (w 0xcd4093830b12de 0x1adc4ae83b11812 0x25443b2896e81bb 0x171469c89331892)))) (q (q (q (w 0x1adc4ae8335024e 0x212c06e836a8a8b 0x3843d240dd8a8a 0xa04195804b00f2) (w 0x87c2908c468a8b 0x6641e783d30646 0x1394000894301ba 0xcd42a28241047e)) (q (w 0x5141b589510612 0x1fc11d436b9b4a 0x29c01084e48477 0x860a280010686) (w 0x23841bd86eb09c9 0xd0c19d80a710da 0xd0462e88f90a82 0x257427385830042))) (q (q (w 0x864bd8001003a 0x29c29b853d1649 0x7d4413830f0686 0x7ac43681f711f2) (w 0x8600e895d0042 0x335c66c82411b1d 0x1834463833711c2 0x4301896f09ca)) (q (w 0x13920fbc0211096 0x76c4708c5d04fa 0x223213ec5411222 0x1c436827d059e) (w 0x18344b740078616 0x23e400382cf918e 0x212c00084e703ee 0x25744bd85830042)))))) (q (q (q (q (q (w 0xb3c0004007803a 0x139c13e888c83ef 0x25744bd85830002 0x114213ec1f7003a) (w 0x3fc145893304a6 0x35ac04084bd0866 0x27540f7879f104e 0xc440738ad918ba)) (q (w 0x261c209812704fa 0x180c27384ef15be 0xc2c4bd85830002 0x212c00386b903ee) (w 0x257443685410042 0x8fc239427d803a 0x2dbc446882704ea 0x39c0e981db03de))) (q (q (w 0x1b5c56c8adb11c2 0x1e0c4c989d50f3a 0x139c277886d04fa 0x25ec2c180010c06) (w 0x1c35c81f712ba 0x9d6010884b003a 0x95c145824309c9 0x180c1c281370f4a)) (q (w 0xc2c00084ef16de 0x1ae413a821103ee 0x74010884b000e 0x95c62b87a484fb) (w 0x180c13e810d0202 0x1ae40fb830b0002 0x84425801d000e 0x90c145400784ea)))) (q (q (q (w 0x4362d088f88043 0x33c203ec07d1261 0xae41c741f7921e 0x1e9213ac0e51422) (w 0x9d44878aff1436 0x9f6003894303ee 0x58c167c4f516e9 0x1c4a181f704fa)) (q (w 0x9f6026833483ef 0x9f43d284a50119 0x1fcc19481c9077a 0x8640b580071286) (w 0x17044b7408d82d2 0x2234034858504fb 0x86410288271a26 0xb3c4ae88c703a6))) (q (q (w 0x23428b821b1266 0xc460fb80071286 0x7bc4bd858304f9 0x86c49988271a26) (w 0x1244068427d80ba 0xf9425e83db0052 0x2f743ab84370872 0xcd420c825105be)) (q (w 0x25ec16b858312de 0x1fcc02e821b1266 0x1e945088b1905f2 0x59413e806d00ee) (w 0x250c04685170622 0x7dc167895d000e 0x7dc2d0402990da 0x2ed4611408d91f2))))) (q (q (q (q (w 0x3946898923034a 0x95c0408cd90f62 0x174499808d021a 0x1dc03687a4811b) (w 0x4362ae8cfe81a3 0x62a0d2c55714f9 0x145408b830503ee 0x33c20fbc95d12a2)) (q (w 0x45c0b4816f019e 0x26461c807c8437 0x9d203ec11702d6 0x69e1668a11034e) (w 0x86c108802912a1 0x95c0b54029822e 0x170212bc117192a 0x25bc68989510ffa))) (q (q (w 0x1740d380d11892 0x24cc12b816b0052 0x74c0fb811700fa 0x174c5e140298436) (w 0xa408b8137027a 0x232068c13b0053 0x7dc08b816b00fa 0x34410d8029040a)) (q (w 0x6ac5c6402992a2 0x25ec4b7829b00fb 0x7dc4a885171266 0x1c4a840298052) (w 0xa6014808d9286 0x5ba068c60d1295 0xb8c45741a78222 0x18c415483ba83ef)))) (q (q (q (w 0x3ca10dc995131a 0xf9c2d88b5d0322 0x1f9c3d18a450a66 0x160c24041918b06) (w 0x228c2a389f484af 0x9d63f387a30b5a 0x1c8c3e784310ca1 0xb4413a82990986)) (q (w 0x2f7433b84eb113e 0x234c46688dd12fa 0x1f7452489930832 0xd0c1554275969a) (w 0xa6426187630e0e 0x25f428884eb029a 0x29243ae87a30a6a 0x2d343ee87e71326))) (q (q (w 0x20cc30588cd11ba 0x4c43b2414d8832 0x94406388e116ce 0x182c33b84190bfe) (w 0x18429884388263 0x19443e387c90e3a 0x304c00f80d680c3 0x18424d80c90872)) (q (w 0x13ac46688dd0262 0x17fc2fd82d109da 0x7e30586770832 0x49c063827b11c1) (w 0x2c143908c8680c3 0x106430580030c96 0x32627684eb0ce6 0x35e1fd86fd0315))))))) (q (q (q (q (q (q (w 0x2aca098c21914ed 0x162452c427b8966 0x2d8a13ec39903ce 0xaa62c183b50bea) (w 0x19fc39480e90d21 0x1adc1068cfc859f 0xb7e25f85b485a3 0x235c0f382a911c5)) (q (w 0x31c287801d000e 0xbe627788db11aa 0x15cc1298d5f1829 0xc3405280d50516) (w 0x21c10184e115da 0x238c15488d48407 0x235c101881103f2 0x31c45788e11aaa))) (q (q (w 0x52c301829d0c1a 0x52e17c887511b6 0x362a101c63f04b9 0x12b4127414b8296) (w 0x1a1408287d7154e 0x369c07b861b09f2 0x13740a588d30b42 0x94e33e829d1b16)) (q (w 0x19dc00f8bf70191 0x233446e876512fa 0x1e040348a40803f 0x138c09a84391022) (w 0x149410385cb097a 0x1d1c29786531066 0x1c8c38a8aa90e16 0x7c2bd858b06ae)))) (q (q (q (w 0x234414e88e70006 0x21d41d888cd11ba 0x235406388e11302 0x236c325864d0296) (w 0x6040b383f0803f 0x21540fe88d30a2e 0x2a6c02180c8826b 0x1d943ee899317ba)) (q (w 0x234414e88e7169a 0x260443a876d026a 0x23341a0883311b6 0x160c0ea885511ba) (w 0x31c470867f11aa 0xa72064c14b11a6 0x26633e85a10132 0x1f744d280c918c1))) (q (q (w 0x20cc0ea89f50132 0x19fc46a83410b06 0x52c46980c711c2 0x362c28a84288133) (w 0x26446b88550ac6 0x194a064c14b11a6 0x12ac00f41678762 0x1d745248993062a)) (q (w 0x20cc28a84ff0fce 0x23543ee89a502ce 0x3241b18aa90a5e 0x235c12987df132a) (w 0x234c06388e10132 0x239c21a401f8296 0x12f426e806511a2 0xf9400f899f0b96))))) (q (q (q (q (w 0x20cc28a820709fe 0xd8c554852f02ce 0x1d744c088750192 0x1f743f38995134a) (w 0x26446b82530fbe 0x234c06388e111aa 0x7340fb401f8296 0x137459b840311b2)) (q (w 0x20043b28a4511a2 0x21d408a89810b26 0x236c09d85151696 0x234c06388e111aa) (w 0x362c00f81270296 0x2a84297827c80cb 0x215446889b910ea 0x7543b2813b1696))) (q (q (w 0x235c1a085831066 0x19fc00f812700ca 0x236c46a80c711c2 0x4d200fc14b11a6) (w 0x19646988550eda 0x1bb402184ed0265 0x16ac22e8bdd12fa 0x238a021c9930986)) (q (w 0x1f845f0401f803e 0x11dc3464099969a 0x312064c5430b5a 0x7940ed89b9072e) (w 0x340c2d8883303a6 0x2d2c19840c58b0a 0x7c46585171a56 0x234414e82748267)))) (q (q (q (w 0x151c46988550266 0x238446d852f0a7e 0x10c44714133818e 0x4d606388e111b6) (w 0x107c5a58a1f0fad 0x1834457830b01d6 0x4d406283970002 0x7940ed881110aa)) (q (w 0x16b42d884bd03a6 0x7c46588db0266 0x125405d40c58b0a 0x2fbc069825f04b6) (w 0x12f405e80850332 0x12c08d8cfe8177 0x2c9424e825b14da 0x338436c83cd06de))) (q (q (w 0x204401185390802 0x233446e830b0176 0x23440d9801f1196 0x236c419812b0eca) (w 0x234c1238d071746 0x7842da852f00c6 0x151c42a85850256 0x238406288331a06)) (q (w 0x940554023818e 0x215401182151022 0x340c3b2854711a2 0x20cc5d181e10256) (w 0x7c46588db018a 0x8e06388e10b0a 0x234c27380f511c5 0x31c47085a500b2)))))) (q (q (q (q (q (w 0x236c30688af0a72 0x1384042817e804b 0x17d467788e280c7 0x23440128833131e) (w 0x26945228b4d0cfa 0x8c3ce87a11326 0x236c2c280c711c2 0x14d446a402391aa)) (q (w 0x4cc0a640ab8b62 0x236c46a85350177 0x2ae3f387a30156 0x13ac02181450299) (w 0x16b44be87650532 0x264c01188cd11ba 0x1f9c3d187dd1492 0x235405588db0c16))) (q (q (w 0x2352021c8d50a6a 0x2ac02185a90176 0x4ec032404391b6 0x1f5c50e8ba280cb) (w 0x1db400f88cb0036 0x14fc03288d310aa 0x234406388e10a8e 0x19cc6bd88e28157)) (q (w 0x1b2c1a5845d0a16 0x237405a812d0156 0x26944c988db119a 0x20cc29985430fba) (w 0x8c43a853f00ca 0x234406388e10a8e 0x642021c5350086 0x32434880b301fa)))) (q (q (q (w 0x233446e84650cfe 0x2654011801f11b6 0x1f744d289930fbe 0x1e8c2d680c711c2) (w 0x10c29a88e30fce 0x1fc010404391aa 0x269401288328043 0x2a543f781eb1326)) (q (w 0x2c9442a85470d22 0x8c40c1899b06aa 0x1f5c09f8ced093a 0xc2c46a85830042) (w 0x2d3446883a70cfe 0x22bc50e85390c06 0x31c470867d0c1a 0x8c43a88db0086))) (q (q (w 0x8e471801f1196 0x180c46a818711c5 0x182012c01f1196 0x25f43b286770ef2) (w 0x239c47180250b26 0x2d343ee8a491326 0x235c46a88d111b6 0x35cc0c340258046)) (q (w 0x235400f88cb11c6 0x1872021c02311ae 0x232c4718187041e 0x8c46b88d5003e) (w 0x9443a40438086 0x61c02181930c36 0x7c46588d511c6 0x144200fc02311ae))))) (q (q (q (q (w 0xefc1dc40238256 0x6e401a8483058a 0xc2c31f823d19c2 0xd61618492804b) (w 0x10e66381030f55 0x3540e280a5012a 0x2c441e183a301a6 0x19643d8afc80c3)) (q (w 0x2c4425e80830782 0x26ac02140959102 0x10e44086df194a 0x146c04180610129) (w 0x20fc40e88810086 0x7ac0f781db097a 0x16c42d688ed03a6 0x150427787a3191e))) (q (q (w 0xa9a021c94710c2 0x25d40e78061863e 0x18204ac21d06fa 0x2f32030c30b06fa) (w 0x254c0e9839303f6 0x251c1ea82051a0a 0xdf403083cf012a 0x31bc49b40958d66)) (q (w 0x1acc34f852f012a 0x34145df409586fa 0x151c0e9839312a6 0x25401483b11476) (w 0x27ec1bf821110c2 0x313c4a940ab93c6 0x81451d88810a8e 0x21841aa83b103a6)))) (q (q (q (w 0x25401480ab06f6 0xc2c66184868167 0x3c0d140b586f2 0x45c0b18bd50a2a) (w 0x185c4a48149126e 0xb942e28927016a 0x218405983d3055e 0xa4055837b15fa)) (q (w 0x252a055c30b012a 0x2ce1aa8b5d0c0a 0xb4c14987310689 0x2a5452c82ad06b6) (w 0x25340ed89f716c6 0x220429f89530cfe 0xcb41e640b59a0a 0x2184087821116de))) (q (q (w 0x29740598caf016a 0x249c0438a6d0c36 0x5141d883171aea 0x14fc4a9830b04ca) (w 0x2540148163126e 0x2ae05586b7128e 0x90430b81a30515 0xc2c055894919b2)) (q (w 0x2ce0688b5c8157 0x7a05aca5f0315 0xcec00f40bb95fa 0x251c0a18950817b) (w 0x137454640c591da 0x3ae1be801e818f 0x30c207ec47b1581 0x17342e8855709a2)))))))) (q (q (q (q (q (w 0x284460f411b895e 0x12a2096cafd00be 0x14a41e982210956 0x310c30d830b01ba) (w 0xad4014884b06d6 0x2424686d9066a 0x2d3c3b240dd805e 0x1b6419a8127056a)) (q (w 0x3744998009091a 0x4b206ec02f12de 0xbc06e825b04be 0x212c1a188c681bb) (w 0x14fc5fd412d8052 0x15044a1413390be 0xc02099c1330a8e 0xbc4934135805e))) (q (q (w 0x33e0ad80ce8297 0xd9c36b8673152d 0x14fc2db879f13aa 0x59e0398c96829b) (w 0x5fe1be806107a9 0x606337831b0ccd 0x199a0c1c5830999 0x16a092c66f024a)) (q (w 0xc2c33781250892 0xb4c0228d0c80b7 0x3ec52c836506b2 0x10245b18a0301da) (w 0x160c0c18ab50cfe 0x1022076c53f09ce 0x2341aa837b0266 0x4ce2af89f881f7)))) (q (q (q (w 0x6520c3c4250899 0x2f8c29441c5810e 0x2bf41e385d6839b 0x12dc0e341cf86f6) (w 0x26541dd41cb8396 0x123c32341f7909a 0x91e00e8b2283f7 0x5ea129c30705b5)) (q (w 0x117c006861b00fe 0x7441f417b87fe 0x5ec0c5425d907a 0x744a2417b89ba) (w 0x84323427592a6 0xc2c30d896d0476 0x5ec0c586b70286 0x218400e885e8043))) (q (q (w 0x30c400e840e82f7 0x13402583348477 0x191c20080c6809b 0xc2c4b68143091a) (w 0x243214ec5130d6e 0x1eea153c5130802 0xedc421803f03ee 0x212c4158367054e)) (q (w 0x50c14e801f0676 0x186c00282cb09ba 0x25b43168b950c92 0xfe35b818b0616) (w 0x1ca4123854d126d 0x1ffc379899502a2 0xe4c33f86ab100a 0x278c02e80e704ea))))) (q (q (q (q (w 0xaf41608a5d064a 0x50c046862d0326 0x74c35b800502f6 0xccc24e41f79712) (w 0x1b643238cf90a52 0x97419d801f03ee 0x2e544b68649007e 0x62c185861b0596)) (q (w 0x4ca01fc6b70286 0x7449e41338a26 0x38409981f79296 0x7dc2898c3a8267) (w 0x4cc23080570096 0xb442d1413389ba 0x117c35b84970abe 0x22640c5424788c6))) (q (q (w 0x11142458458853b 0x83c22842a788be 0xa7426e86b7054e 0xa765a180bc841f) (w 0x15e02b804b041d 0x83a14ec6b70539 0xd82107c45f0856 0x1bcc522815101e2)) (q (w 0x9d41dd87f90fea 0x18b436c83cf06aa 0x25b4129817b03a6 0x186c00283b9053a) (w 0x83c02e818b0616 0x15c230813704ba 0x49c26e86b70266 0x160a18247011a)))) (q (q (q (w 0xc2c67686551729 0x140c5845f0d6e 0x283a002c021007e 0xcec41d40218436) (w 0x62a02bc01f007f 0x2bf46d140f18326 0x33b419d801f091a 0x153c29d80208267)) (q (w 0x86147839b0fbe 0x17545b3867d16ba 0x164c295892b089e 0x2bf419982c7126a) (w 0x123436c83cf06aa 0xc2c496892f11fa 0x1adc0c58133017a 0x20ec09581431266))) (q (q (w 0x85c106885d10fa 0x15a05ec927043a 0x1435b80bd1686 0x414077879080af) (w 0x49c5a8816d02d2 0x1bec0dd88190386 0x26a4402852f0a9e 0x21f449a8593130a)) (q (w 0xe4c36c83a70546 0x50c499892f11fa 0x21742d284ef13a2 0x1adc59483550016) (w 0x249c05e8057016a 0x2bc0050d6e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6980034645),(1,4686036001855420047430),(2,15101141185),(3,138546787311701),(4,117110136447109),(5,15101075613),(7,8412688192242479177875),(8,119860593524869),(9,810733705035423879),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(14,15100207189),(15,1474612),(16,18932517435206777452572854379808226189557739512369266964013078),(17,12617996332615759814681),(18,4706086068665628249026239231500441),(19,490938544308133925),(20,138550613057660),(23,16980287575),(24,10884056434532395089986),(25,11073994836),(26,130302598029444),(31,109961363914805),(33,129665559110251301636325461),(35,8053003010967138916678163885572168),(36,1843241),(38,12751806599),(39,8560262142083443753095),(40,927845987111796879),(41,1013428674085724308),(42,9445746381770133455005),(43,123709353893960),(44,8449617709186984255641),(45,77379960363493482141589673),(47,106115020210324),(48,139101174407345),(49,8449568162993812086929),(50,5213094309532466498054025662046344),(53,8376892688969767052955846304800777),(55,59485508650031222213458178638443257922),(62,4685941425714831745097),(69,16979255381),(70,16913170556),(71,1932165742687141920),(72,386578382959305066761281567924922548912145),(74,1139516820744773718),(76,463918595878494230),(81,8560316169884131516585),(83,1376296),(84,704577),(85,869294245227470934),(86,139101174407337),(87,6641530511650326749316),(88,8301967165713808564359),(89,4686035995258954154025),(91,109964048269365),(92,1013420427815624839),(93,106115557081140),(95,812158791918094542103326015496),(96,684627416702812213),(97,125357211328576),(98,68176164077632),(99,77379554463057470064959657),(100,114860939934234693262360653),(101,6678482549341814923397),(103,959350843404001413),(104,7047135273),(107,1013427027905683609),(108,12986944727638753157151),(109,8301850071023783952520),(110,7859182269645496221783),(111,66498779297087648256393244),(113,87421308928126),(116,32945590051500394952376348),(117,139101174472756),(118,2576175536713696768907899732140064),(120,15101075615),(121,2576175536713955054853977213927452),(122,7748727257969816233773376708730962),(123,959377231817392261),(125,5111692165034522428958342495526944),(126,1711436586065436741),(127,7674714813513627435144),(134,8449595191188847304852),(140,4612154443371874058260),(141,77379554490087315306971222),(144,7121298993149788815517),(145,954848893044170887),(146,9445795942808189010094),(148,105563317248024),(150,138550613180540),(151,124826276812127629019258942),(152,7969898769480768733329),(154,139103522553943),(156,109964048539712),(161,16980385985),(163,77380587377115861690359832),(164,6678284360167321051165),(165,139102516740168),(166,37782510914157413711216669),(167,972883633055670408),(170,548888),(171,67),(174,7084410011350776119444),(175,70125741290952663082532997),(177,8265100717857529208985),(179,7969898751339229552775),(185,70125667436395982333476996),(186,56630687998025),(188,13422805097),(189,123709286481948),(191,1153060605781254304),(192,9445795942809799622830),(193,38388006895679902000087060),(194,959366236432547864),(195,70125667467950870096281735),(196,6235720159176139391109),(197,1843368),(200,62642445476900874465660271943595065396),(202,8449514115399096279176),(203,1135026966690889852),(204,110512261349521),(205,125907571646597),(206,8707908163813171175630),(209,761192459464155222),(210,1013430326977274009),(211,7969952794534623781000),(213,124826276816636177120157769),(214,12986944727637813633041),(215,1008893737839919200),(220,4706086068665775854495779962298521),(222,5756068777312087449624),(223,125906229371013),(226,8449514115399096279193),(228,125908377051269),(229,7637807818416556556438),(230,8560320680631456932009),(231,38552155635224011725589149613848510616),(232,99135754586070623149301765),(234,4612235510914549817373),(235,515045321926098099812703469702),(238,864777999537676313),(239,1153060607593291949),(244,109961632620572),(249,2150170653798176453410861072367660),(251,15101231206),(253,1135037413527888044),(256,14966956190),(257,8781681617761436278953),(261,1044941227764793508),(269,126035202730826948493983789),(273,37782326446705681499455508),(274,972894630990520453),(275,115465033918161135172050969),(276,4612154446119847567377),(277,66498779238544706290983045),(279,8117526769665899298969),(280,15369347241),(283,9335083936124767641736),(285,1013429777154556108),(290,7859218307238809895077),(292,1044961021121699973),(298,9334921799940307165334),(299,14093884498192760496175),(300,38388006895683748143300637),(304,2576175536713955068365877486714905),(305,13208337187768711503919),(307,3137640),(308,25233760329),(309,8296352310013454361379438493581316),(310,125354526973976),(314,15101231230),(315,67707225159055851334991932),(317,633901471001066607665733009607),(318,4686022487209253806111),(319,711654512695975969),(326,8560262138234817020038),(327,38387232159456451411697686),(328,125352781996117),(329,1769972931565568044),(330,7379458821940532805684),(331,1026924081684324520),(332,108211478896886720404004943),(333,138551887888489),(335,831925025839625061987854589985),(336,12483674284),(338,1013427027301343385),(340,2576175536411686719970224013582368),(341,1022627332334852472087108960296),(345,12819341489),(347,124826276812123779788972063),(348,12148121748),(349,2576175536713955068365874802171929),(351,1540281106178498585),(356,869291495843684413),(357,1013420430030348441),(358,990910679572979859),(359,7707630123939939599821518391328796),(362,1153060607593193646),(363,125907034955957),(364,116559507693652),(366,116561118134297),(367,12986944728737727979552),(368,38388006850642804537008153),(369,25233760297),(372,139101106503744),(374,109961364185112),(375,900804048248143944),(376,68629144009654251201440942259461283910),(378,10201251893),(382,106114013454489),(383,9445602263832808644765),(386,1013428677709635732),(393,905329639316062343),(400,1134976381840236629),(407,38388006873161902521286687),(421,262474421489161483201370275844),(425,954847243776589908),(431,125355600715862),(432,1693478818444795988),(441,125354929627166),(442,1139530566720929996),(443,1153052359980818577),(450,9482671395114474217607),(452,123709286776896),(453,105564391800856),(454,13208364209366677250121),(465,106115691282591),(468,4612154446121256853521),(469,15301853289),(471,1010196854899879905402200621122),(477,1711437685778645052),(482,7121298999746992791705),(484,8412674674845252124825),(485,981897982155816976),(488,105560096284736),(491,80273342496835),(492,702630816807034901),(493,990909029164687513),(495,139101106667584),(496,108311694327940),(497,109411205955716),(500,12618144960200965808201),(501,1153027618217631889),(502,13422633061),(503,139103254085719),(505,7416379340485500854417),(506,8301994206003068993669),(507,115465919361883271307444302),(508,1135030266232430748),(514,34897276695314462254667551977972120849510635618348),(515,8264852992934283845665),(516,38388006895682650913603616),(517,15385147559110341468186),(518,64382531833381105919860829),(520,1153027620096696473),(523,1540298698364862486),(525,999905231423922329),(528,16979378263),(529,1026943871617933408),(531,13826064583),(533,13826056326),(535,1376309),(536,4686036001307006525513),(541,8560158547195238596744),(542,1720444885033148487),(544,7969952794534355206277),(545,815235655193903190),(549,851250156950847580),(551,15302459497),(557,5829873742162616893465),(558,15053020595190753755202),(560,112709740839044),(562,1720444885033164879),(563,113809252466820),(565,115465033918169381509677135),(566,120406322233476),(567,48665057206258985411313694),(568,125359158239381),(570,9445777914665784180911),(575,3991981770931012347563009191532153602413232134),(576,1720444885033271343),(579,77380550686333686760472748),(580,815235655193903188),(582,106115020202153),(588,1044961021926908037),(590,1031428780756115606),(592,11275321369),(594,1031441426146336915),(595,12885934133),(600,7379508363184359145493),(605,1153047412447191216),(608,4686036001856762134559),(613,262472305868950137102397882384),(617,711625922239496224),(618,7859218298441911443601),(620,37783433305411991768391709),(621,139103590424764),(623,4095636594410358423596),(626,138553766936681),(628,38388006841633956014825492),(632,8744801640962185265288),(633,554655474949057256908550496287),(635,1026913084621266974),(638,1031448024021803144),(643,4686036001856560832543),(644,15302197353),(654,123156577460320),(655,92369178140696),(657,11275321449),(659,1031448024424554697),(661,1031430429688012966),(662,139101174177937),(676,125359358812256),(680,2150173130585465956269840052797468),(684,1540282755714834454),(691,12986944727088997072925),(697,4706034071859284608583636526178440),(700,8265100695865148883040),(718,123158188458080),(720,1376321),(729,14056855885013754445856),(732,12617949317),(735,972894630655205529),(738,905329639316308121),(743,11275534389),(758,881479806750249125659288428580),(768,981897982155915292),(772,7859218305040390627481),(783,14020088513049668321325),(795,1639370194458083372),(796,1639378441399271468),(803,1135037413527748780),(807,60452526669360484243980304),(808,1648386740299874350),(810,16040706222),(812,51082871952001188873076752),(841,869283245211238424),(869,1842008532686258180),(871,6678284360167790911561),(873,7969754636151019479173),(875,12544222866021097578525),(876,12953575596),(882,1153052362329686097),(885,125906699329705),(889,3547417),(891,3547421),(893,3547423),(895,3252517),(897,3186983),(899,3252519),(902,3350823),(906,14352044320389790793794),(907,1783483730447679532),(910,14499618272979467206722),(911,1031445275444158665),(913,14942340130748496445506),(915,1612345298226036774),(916,1711437685778645084),(921,3252537),(923,124825649627337670324174870),(938,1376281),(942,3514697),(945,14610298737421724516418),(946,463922444504735766),(948,3318097),(949,3006791),(950,117108659953811),(960,13208332683068834390054),(967,1026900988382969956),(968,900800198816596040),(970,954843394345042004),(971,1711436585125773371),(973,864771401797632064),(977,3514721),(978,1134987379439861884),(980,80273342496894),(981,80273342496854),(982,80273342496870),(985,37783433336941040001228877),(990,3449191),(991,8264902534729476866100),(997,684627416702812184),(998,1008886589873487968),(1002,1860053722890649650),(1004,314474552673922235021151223861),(1005,657604719426961424),(1009,12544348967910376710164),(1016,959366236432547868),(1021,64382531684758469925994556),(1031,29319845718422569682706454),(1035,108312164229252),(1052,125906229469332),(1069,37782510954696409440813088),(1096,13423149161),(1097,2990417),(1099,12618036865012607426579),(1105,933473288400235097203642277958),(1109,9445746397716005167305),(1135,14020088513049668362285),(1155,725163654659670032),(1157,70125667436395982534803588),(1164,1026930676807311390),(1165,1026937276695650388),(1191,68916889154720540321357977),(1214,12618036868861838114889),(1216,14093884498192089227295),(1218,1720444885033271358),(1219,1540282755446382614),(1221,139101174472878),(1222,3416421),(1223,12618009843414641926169),(1224,106115020071060),(1225,3383639),(1226,3416445),(1228,37783433354953239219109920),(1230,544759509646406076895413289100),(1232,1139516821349040304),(1234,3383679),(1243,13208364209916567396422),(1246,990910679572979865),(1249,274854729019115366590001463342),(1250,869283249036984350),(1252,37782510954692559136620573),(1254,38387896273767753061204000),(1256,977365238222061640),(1257,977365238222078024),(1258,3416405),(1261,8006751703236677795904),(1262,1062975419631304873),(1265,1153027620231151785),(1271,869283249036443676),(1273,57429843203460139597349006),(1274,689132662241525788),(1282,7379386762146062336052),(1287,262470492037476332793191841836),(1288,117110606307475),(1294,106114214781063),(1296,7305671843998910709895),(1300,84122774044758),(1305,104465350074518),(1306,3514709),(1307,9297843613625530097688),(1310,1044941227764777096),(1311,725165861937872960),(1314,3449209),(1316,3383655),(1319,117110606307481),(1320,139102986444981),(1324,38387896215219308503482400),(1327,1153027620230996128),(1330,711649014467035166),(1334,905329639316308104),(1337,563007134200651836),(1338,14020097521897922011165),(1341,1071984268623085677),(1342,1013430876733087897),(1343,7969714102104837128325),(1344,1044961021927170212),(1345,972865490711117959),(1352,139100905971886),(1353,38388006895683748747452445),(1354,37783433305411993916112928),(1364,1711437685778513980),(1365,37782916796576829731733536),(1374,3121493),(1385,864776896871931929),(1387,869298093987987615),(1390,12987070831177568067609),(1393,92365487071272),(1394,716158662482231443),(1402,123155503644737),(1405,7084252354570109820981),(1406,106115557138606),(1410,14093884496542821785631),(1412,16980123808),(1414,103367843513964111937658905),(1422,4686036001856091045919),(1423,14227914835),(1426,106115557081245),(1428,140750441906336),(1433,314470321470415540720478142508),(1435,1031443076219478164),(1437,8560302678878136598664),(1440,140750441676957),(1441,140750441848992),(1444,7969898751339095335045),(1446,25233776713),(1451,12953534641),(1454,572025879132864572),(1456,139101174407316),(1458,855787295844065437),(1459,572025879132880958),(1462,68916741616796746657218708),(1463,67707668079102794858152084),(1464,391234996281361524632853135384),(1467,14020088513048594579485),(1468,7822131125819338842196),(1471,77681785940487368946647176),(1472,314474552120375782775898505247),(1474,6235715653377287422097),(1476,123708011618464),(1481,468427693735149600),(1490,1711489367120257146),(1493,14093884498192089202719),(1494,1720444882952609823),(1495,113260906021007),(1496,106115020071065),(1497,1153060605781156000),(1503,38388006895683750760792096),(1505,117110136406169),(1510,314466089898014508338383159316),(1513,711647912471830561),(1514,8301994206003069091976),(1516,981897982156210240),(1524,1711436584052023325),(1527,262470492148165809933201719312),(1534,13134568226422474448964),(1536,139101174407332),(1542,8449622206189340754073),(1543,4686036001856762118173),(1544,8560194582591139094664),(1546,108312969494662),(1548,9445872501801958678696),(1554,1004372544281444414),(1557,269902968788186869195566759980),(1558,269902968788186869195566759997),(1559,7969952794534355320979),(1566,14020088513049064382509),(1569,117110941851805),(1571,8412688192242478907524),(1573,1153060605311492270),(1575,38388006895682649101434911),(1577,119688342092277903713206338),(1580,972894630655205523),(1584,1720444885033402462),(1586,117110136488093),(1587,107599010100150317097787465),(1588,981897982155882520),(1591,1139527816666587289),(1592,959366236768223379),(1596,14020088513050138124341),(1597,1026920232118288516),(1599,1697910392141611040),(1601,139100368904345),(1602,1031441426146336916),(1609,14966907014),(1614,4686035998005518393373),(1623,7121289985950399848601),(1632,12986944728737324982289),(1635,67707668038566549719777425),(1636,7969808679346547925142),(1637,12027736547755672788998),(1643,125906229338245),(1644,1031423831812808851),(1648,125907236135081),(1649,906280312266801808104976138310),(1650,9445746381771072995481),(1652,761196308224704647),(1653,64382531833391551414771816),(1654,106114617516182),(1655,14093884498193632993367),(1657,12544348973408069525524),(1663,1031445275242733716),(1666,10603995231),(1667,1585320401457225760),(1680,1720444882952626235),(1681,1044931881915957381),(1686,990909029164687493),(1687,12618144951404268347417),(1688,720663361822556296),(1689,972865490711109768),(1697,139101174227097),(1701,1013428674085724296),(1708,881479806750325711042411012194),(1710,104464746012807),(1714,21104030009139818081447655068085469228),(1717,12987079838376689066064),(1722,6678284360168126455881),(1723,1711436585125765173),(1724,7221260807318735326679160785797124),(1725,14093884496543895789647),(1727,7416383839136319111304),(1728,14905541226988472623148),(1733,12080840769),(1742,13134550211474074664996),(1750,123155503644725),(1752,8264848494286016135264),(1759,1013398437112578076),(1762,12819202207),(1763,886453928013460645695354896390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755306 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15c492801d124d 0x2d840144005800a 0x296407384b10cfe 0xe4c49a8589179a) (w 0xf541e7887d03a6 0x2d642e85410822 0x19bc67084830371 0x10bc08c8603089e)) (q (w 0xb04499801f0962 0x2d41aa838106f2 0x21742a084ef060e 0x21f42c48934816b) (w 0x297c0e982051392 0x1b6442e801f085e 0x313c49a40bd816a 0x2d0c0e9820510fa))) (q (q (w 0xd5442e8541017a 0x24cc0458926817b 0x449340bd817a 0x1b6405e89e31122) (w 0xd9c08c40b5816a 0x1b5c55e8a74817b 0x42738891052a 0x1acc4998935124e)) (q (w 0x2dba05ac85d016a 0x1b4c17787910202 0x43018891070a 0x84427789270a36) (w 0x10140da840a81df 0x2d9c69085b10192 0x1f744d2867f0b12 0x1ca415687e70f46)))) (q (q (q (w 0x14fc33e87df132a 0x8440778b408267 0x2d60028929016a 0x21f40a58c9d1265) (w 0x24d4108885d040a 0x151c26940ef9252 0x58c63788911266 0x84442e80ef003e)) (q (w 0x249449481d3040a 0x21741aa8c0e81df 0x310c5278891126a 0x2494494801f02c6) (w 0xd2a0a5cb091266 0x3414288850d09da 0xbbc09d801b124e 0x52a0c9c92f024e))) (q (q (w 0x1405a80ef085e 0x64c6768b248297 0x151c299899310ba 0x19f45ae87dd0a86) (w 0x12720c9c355126a 0x21741b7849905de 0x45404e41b58a8e 0x144327808101fe)) (q (w 0x21740e581c703de 0x127443e8b25069e 0x49c0db863d19da 0x12f428886690406) (w 0x26146b586490bea 0x264c4d287a319de 0x1a4420487ef0fee 0x64c301844f036a))))) (q (q (q (q (w 0xf341aa89270b06 0x24d433f830b125a 0x283a028cb091266 0x27e04f8c2b1aee) (w 0x291433e8231089d 0x21f42c486ad1002 0x1441c986d9074e 0x24cc0a589350cfe)) (q (w 0x2d449280ef1612 0x7a028c0051252 0x217419d80b59886 0x296429f8547124a) (w 0x16240f083930cfe 0x3be49a83a710fa 0x1acc19d8c4b003d 0xe841d280ef1266))) (q (q (w 0x22dc056801e81df 0x52e41d83430676 0x21f201fc051007d 0x7fc13b89350266) (w 0xc2c37583cd089e 0x24941bd892911fa 0xd0c45b41939886 0x3be49480ef0326)) (q (w 0xd5413086eb089d 0x249c00f84090b06 0x151c49a8343116e 0x7c077885d03d6) (w 0x20ec0a58933007e 0x14497892900a2 0x19a42708220807f 0x29c0d9830b079a)))) (q (q (q (w 0x180c39d8343073e 0xe4c16982610526 0xd541b4835b0c5a 0x266452c86490c46) (w 0x5141d889cd152a 0x1460f5818f0cfe 0x11a077c1cd0dd5 0x1f745998c531492)) (q (w 0x19f43d9836906b6 0x17543028b9316ba 0x19fc482894b1292 0x3bc2c3857f0b06) (w 0x160c4a681eb0c36 0x13244498636808f 0xd0c571414b88ee 0x1402880470327))) (q (q (w 0x2182023c01f007e 0x2182028cad706f6 0xc2c682805103fe 0x2b5a028c5830326) (w 0x9820c9c37b03fe 0x219c43488650c0a 0x296416980e8836b 0x78462789cd1332)) (q (w 0x222407940e98cfe 0x3bc0da819306e6 0x3a400f830b0c36 0x183444341b58762) (w 0x6e6439888904c2 0xdec0c98b6516ad 0x21a407941bb874e 0x6ec43388530c1a)))))) (q (q (q (q (q (w 0x6e4079c01f0762 0x1440da83b101d2 0x11e00f803f008e 0x11c2a3834310a5) (w 0x33b2028c01f0376 0x1fc400c805f027e 0x28740c9885f0012 0x14fc2a380510616)) (q (w 0x22e2028c01f008e 0x283a02fc6eb0686 0x2d9c10d839b073a 0xd84302828f0fbe) (w 0x17c49d893d0baa 0x1624480893f0256 0x17c621893680bf 0x17e621837b10fe))) (q (q (w 0x111c122825b14d9 0xcac57e8501081a 0x151c3f882b90652 0x1d418940e98a5e) (w 0x3a41a188530327 0x14cc028805f10be 0x11c2a1853f0a8e 0x4b2023c01f007e)) (q (w 0x1464a8808d01ba 0x212a023c01f008e 0x441f405f8052 0x7c4158c43107a) (w 0x9b4375851e81bb 0x7c415837b01ba 0x3a62c1883e81bb 0x26943d180c90809)))) (q (q (q (w 0x1f743f38191132a 0x19f41b4835b0fbe 0x6462a3867f16ba 0x3bc28f81b5907e) (w 0x211c0aa83b10c2a 0x6e600f80e901ba 0x3a40dc826d0369 0x5541d8884701ba)) (q (w 0x74c664827e81bb 0x34430684f281d3 0x1ccc39d8345073e 0x291438b82930cfa) (w 0x1e8431182d3055a 0x27344cc8a950692 0x7c1d88a590b62 0x6d606e80d18cfe))) (q (q (w 0x21c108822f10bd 0x151c4fa816b02d2 0x3a40da852f0a7e 0x7c06e8d050262) (w 0x151c5d8885e81d3 0x9fa098c01f0a7e 0x6d60e98cc71322 0x13dc30881db10c9)) (q (w 0x2d9c1648b5c8373 0xb9c25c86548377 0xd40dd86030cd2 0xc3c27080ff01a6) (w 0x44c087816104fe 0x4c406881d3036a 0x37468280e90a2e 0x1941e240d3803e))))) (q (q (q (q (w 0x81418784e10106 0x3cc0f7882280cb 0x33b4041c0a70c1a 0x20a074c01f15fa) (w 0xe9c07483cd0616 0x11940f7814a8107 0x16b42ec80f3055a 0x26943d182970e52)) (q (w 0xd541858b57132a 0x6ec3ef87dd0fce 0x7c041867d16ba 0x151c06f81308107) (w 0x34206fc52f0a7e 0x8145a180650106 0x37406983a701be 0x196002803f003e))) (q (q (w 0x15ec2c180ab0835 0x7c06e80d300ca 0x242a032c005007e 0x2bf411f83cd02b2) (w 0x21c12d828b065a 0x20e185861b0b8a 0x6429f84e7101d 0x49c514835314ca)) (q (w 0x34609b813d0276 0x34e29f854710bd 0x102407d852f045d 0x151c05940df86aa) (w 0xd5406f88bb10c2 0x74c10881530652 0x220426c88608167 0x29a074c37b06aa)))) (q (q (q (w 0x3445ae8cd70372 0x37c13f84d501a6 0x19fc1aa837b01d2 0xca206fc13b1a0a) (w 0x2ec452780d10226 0x19404180b301be 0xfc023805f01ba 0x3dc63d4047803e)) (q (w 0x108c0008939022e 0x274408b8b3680cb 0x19428e80011272 0x24e42a4800080cb) (w 0x251c0328609038a 0x41e4893880cb 0x251c3e68cd70846 0x19409e81370106))) (q (q (w 0x20e1a188bc80cb 0x38419440b39082 0x12c536808281a3 0x16e406887cd01bb) (w 0x14bc67f40d18666 0x37e28e8c7b16ba 0x6ec33e802116cd 0x1efc0e785490baa)) (q (w 0x38406f861b01de 0x220c2c980dd0f9a 0x49c4ac8909035e 0xb1c1b68b5712ae) (w 0x218c170893915fa 0x21041aa801f06f6 0x47c28e87fa8043 0x24e401080090806))))))) (q (q (q (q (q (q (w 0xd541bd886305c2 0x7c199894701a2 0x33b404140219082 0x64c04140d195fa) (w 0x1522041ca110f9a 0x4301851d01de 0x3444a380831272 0x210401080d10b72)) (q (w 0x14023895d00ca 0xa4a010c01f007e 0x19443e3871d0c66 0x1a042fe85ff093e) (w 0x1a543488be90ce2 0x1f7c3ee89951492 0x21bc4b8867d0a8e 0x25dc490852312f6))) (q (q (w 0x94457e82c704b6 0x11e1bd835512be 0x128430d823f0415 0x19609d80e3109a) (w 0x223c40781db10b5 0x49c4a980651a0a 0x21bc36c8547066a 0xdec1bc804712f6)) (q (w 0xc9a023c95f06aa 0x3bc29140658066 0x254a041c6030756 0x19404180d18002) (w 0x84002803f008e 0x136c60c4021803e 0x8435980ad06fa 0x11e2178021803e)))) (q (q (q (w 0x190c023861b0249 0x1acc01f86d916ae 0x252a032c3a50742 0xfbc4a340838842) (w 0x844f1842e815b 0x2522032c0650d66 0x11b41ba40dd826a 0x8840578b37027e)) (q (w 0x1d431d84bb00b6 0x28c2e281991a46 0x95412d843b08ea 0xbec023861b1766) (w 0x1941c1898b06e2 0x8418b803f000a 0x150c6b2403f8d66 0xa4c39d839e808f))) (q (q (w 0x196045894680b7 0x28e42f808b10c1 0x20aa057c3a71ab9 0x16142a3882d03fe) (w 0x37e0e985b50b6e 0x137a071c1ef04b1 0x33cc00340e9893e 0x15f42ac40f38116)) (q (w 0x196032893881ef 0x3ee475808b11d9 0x3d64c989a501e9 0x204c1bb83f30ca9) (w 0xa3207fc1d303ea 0xdec00f41258806 0x52e527801e8263 0x4ce29f813316b9))))) (q (q (q (q (w 0x7a0a9c64914f5 0x160416f411d823a 0x43e087801e82b3 0x5864b9802f127d) (w 0x2f620c9c6b303bd 0x65e300819706c6 0x7a0ccc239003d 0xcac00f41af864e)) (q (w 0x6e6194801e836b 0x7a0e1c379003d 0xc9400f4117822e 0x41e083801e838b) (w 0x7a081c103003d 0x44c00f410b8216 0x47e08f801e8227 0xe420e3c23f003d))) (q (q (w 0x90400f41cd862e 0x76e18b824a839f 0x7a0efc317049d 0xe1c00f41eb8646) (w 0x80e4de801e83eb 0x7a105c5bf003d 0x2a4400f420d8572 0x88641c801e841f)) (q (w 0x7a117cc01003d 0x319400f400f801e 0x8e653e801e8463 0x7a0dfc1bf003d) (w 0x33ac00f423f8912 0x9165b6801e8483 0x7a123cc71003d 0x58c00f424b99b2)))) (q (q (q (w 0x93e367801e82c7 0x7a004c009003d 0x335c00f42539a5a 0x9766ba801e84ab) (w 0x7a130cc83003d 0x2ec400f4277929e 0x6560ca801e851b 0x7a0aec15d003d)) (q (w 0x2e2400f428f8dd6 0x926124801e8527 0x7a14ac3171b15 0x8dc00f4297891a) (w 0xa7616a801e846f 0x7a065c0cb003d 0xb3400f40db81b6 0xab61ed801e854f))) (q (q (w 0x7a157cc59003d 0xb5c00f42b59422 0x6160c2801e8573 0x7a009c3170025) (w 0x69400f41c98392 0xa6014801e834b 0x7a0a4c149003d 0x10c00f42bd9786)) (q (w 0x3be077801e8087 0x7a02fc05f003d 0x25400f417f82fe 0xb06221801e812b) (w 0x7a055c0ab003d 0x18400f405180a2 0xb0e528801e80c3 0x7a096c12d003d)))))) (q (q (q (q (q (w 0x93c002401f8a56 0x180c22542c78a9a 0x2522164c0ef051e 0xbd413a82c9058e) (w 0x85c0bd854d0316 0x50c0468937043a 0x462164c293058f 0x5ec1aa854d01f2)) (q (w 0x24dc35b800b1652 0x4661638143011a 0x46608c860f0009 0xb2c52f80250db1) (w 0x2f2012c18b0d6e 0x185c01240bd8a9a 0x62c16381191292 0x254a012c2c905ea))) (q (q (w 0xf4c08d8393184a 0xbd4185821d0a2a 0x254435b80250316 0x182c4a541198286) (w 0x9402b81190237 0x17546ac81b48233 0x7c0a8894901ce 0x33b412d852f024e)) (q (w 0x26341aa80bb16ba 0x1fa43ef89e30de6 0x19f44a9894b0db2 0x19c1a188bb052e) (w 0x87410f883f103a 0x46c08c829303a6 0x940a1805712a2 0x318200fc9470d6e)))) (q (q (q (w 0x22c43f406784ce 0x14541824119805e 0x151c2d98a748237 0x99e19f88ea82a3) (w 0x2dda003c08b000d 0x874149429786ce 0x18f430a85ea8527 0x944a342c787fa)) (q (w 0x2f52164c4ef0a7e 0x45c12581630346 0x151c11c89468497 0x184c5ae42cb8a5e) (w 0xb2c49389531176 0x4c443083550496 0x23b40a580eb12a2 0x57a0a5c117190a))) (q (q (w 0x954514415f8c2a 0x52e054814a8497 0x10b4054802111d9 0xb04036816d0a36) (w 0x8640a58025198e 0x92e12580a911da 0x19fc3948c2d0d21 0x16dc262809512a2)) (q (w 0x15040f785870afe 0x24144a688610086 0x1e8c3ef8995128e 0x2d3401040438fce) (w 0xa344a589530086 0x23b401289370bb2 0x92c40e814b0152 0x20fc1a188ba8087))))) (q (q (q (q (w 0x113403983e28297 0x137402c407388ae 0x1854252822500e6 0x82c21784010a2e) (w 0x67202cc4010a2e 0x2aaa039c5770c76 0x82e19d8367037a 0x212a112c33b1055)) (q (w 0x36b4112820b0676 0x12f402c89dd0c5a 0x22420084e109ba 0x1cc2ad8b370056) (w 0x121426e84e1099e 0x1642008453089a 0x10aa105c52f0c2a 0x1694105802f07f2))) (q (q (w 0x89402c82f4844b 0x92e02c8dac844b 0x1adc0634225844a 0x2cdc0158088818f) (w 0x324c06385d1043e 0x13f426e80590802 0xac59b40898d6e 0xcec04481288057)) (q (w 0x2261058059044a 0x1640448013166d 0x61a009c40109fe 0x302044c015099e) (w 0x22402c8b370212 0x4c38f856b0aba 0x57a063c4010c2a 0x1c7c2ae80c70056)))) (q (q (q (w 0x2cda009c4010026 0x1ca015c013023a 0x119c22684ff09ba 0xabc30a83e308c2) (w 0x1ce01584010026 0x1cc04484d7009d 0x185400982490802 0x147c0de8b9280e7)) (q (w 0x2a040e787551082 0x14bc02784bd09c2 0x1cc293846d09fe 0x4c157802b0492) (w 0x4e30a80590802 0x29c1a1851f1725 0x6f408e810c8057 0x173c3aa805918d2))) (q (q (w 0x173a015c0590056 0x1d54415404f80b2 0x1cc2a3812c80e7 0x14bc0278505023a) (w 0x12f402c84010056 0xae26784d709c2 0x164015802f0295 0x218417f88ec8057)) (q (w 0x2112027c5831a0a 0x2694354833b008e 0x772039c67f0f3a 0x74c1ea883501fe) (w 0x12f402780730b6a 0x196c32f84cf09c2 0x19fc63c87291aee 0xeec1b2835514ea)))))))) (q (q (q (q (q (q (q (w 0x73c0ab80590c5a 0x37c1e9404f8056 0xcdc41f88350db2 0x13c3fb87a30676) (w 0x12f402c865f0cb6 0xac0e7840119c2 0xcc20086150bd6 0x13c42f7404f89de)) (q (w 0xac2248615009e 0x23e2027c0130802 0x212c19d8341032a 0x4c027802b0892) (w 0xbd411b404f80b2 0x112402c804f005e 0x23ba015c0130056 0x13e19d8341032a))) (q (q (w 0x144c01580590165 0xac420804f0026 0x4c28980590892 0x4c289824a8057) (w 0x13c0e785f0809f 0x21043aa86150802 0x13e009851300b2 0x2662039c0590529)) (q (w 0x22633f89cd02a6 0x17c413885730379 0x127419a882d06de 0x17d42888127036e) (w 0x26944c28cef108a 0xd5434887ef1326 0x2240e983cd0376 0x1b6442685830cfe)))) (q (q (q (w 0x212c03988350616 0x185402c883f005e 0x3384297804f0056 0x1642e7833b0802) (w 0x2263aa838a80e7 0x16421680210442 0x1ce039801309f6 0x2ce42582591055)) (q (w 0x2cc0e980cd0379 0x10fc21584b50676 0x2ca063c2f50b06 0xcd46e2827f0676) (w 0x31c228806304e2 0x42417a80350b06 0x4c015805901c2 0x13c27780330c76))) (q (q (w 0x10042f5863f03b6 0x30430a8a81006e 0x1854540803700b2 0xa5453688348027) (w 0x97c03a833b00b2 0xdc31f81db0026 0x18542008a810bd6 0x222009c07319fe)) (q (w 0x4c0108059039e 0x185420085f1085a 0xae08581b48027 0x64201ac3550371) (w 0x4c44840378b06 0x16245d6404f8a12 0x1ce08b824480c7 0x182c136819b1075))))) (q (q (q (q (w 0x2114004883d0002 0x1fdc554884c8167 0x210429f8cf3146a 0xcd2063c007003a) (w 0x61412f82830566 0xd5407380c7107a 0xa3c11081cf0c2e 0x1c2c6e340c7866e)) (q (w 0x14ec2c78a490e46 0x2d745b380030fba 0x186c41d841904d2 0x21341c982b30506) (w 0xf412f882b066a 0x5540c2811d03d6 0x210c422833f108e 0x441e802f1096))) (q (q (w 0xcdc04480c704da 0x3361aa8835107e 0x37e1c98dc516e1 0x20f4106802f1096) (w 0x3fe41a83370002 0xa843e5834f048d 0x3fc19a8a3304be 0x2cc066820d109a)) (q (w 0x31c1368001107a 0x20d419b883f0112 0x213406f83348167 0x6e40cc818504be) (w 0xbc42580b3035e 0x31c1368001107a 0x20d419b8089107e 0x2a413680008167)))) (q (q (q (w 0xbc05440c7906a 0x37e1368b66819b 0x3fe42685930732 0x20b441f80cd1096) (w 0x20f400487cb027e 0x20d40448337018e 0x3fc41641098166 0x212c41f81090282)) (q (w 0x20d4063883d019a 0x12c14340c78166 0xe42f8404b84be 0x185c070804b0f96) (w 0x2cc0638221039e 0xe641a83370112 0x1194325858f05e1 0x136a025c9a51326))) (q (q (w 0x64a044c3a51316 0x162413487e7011e 0xfc42181431082 0x50c420884d028e) (w 0x20b436c80890d66 0x9a402b4089874e 0x20fc5d58801148a 0x210c1d3882d0726)) (q (w 0x15e044884b109a 0x15c420858901bd 0x212c1c983a7105a 0x60202bc84d0112) (w 0x2d5c31f818b0c2e 0xe8436c80570d6e 0x182c260408f874a 0x23c42080131076)))))) (q (q (q (q (q (w 0x21341c98057108a 0x22442583a7105a 0xb1404b880680af 0x20ac11e81e5164a) (w 0x18fc549842f14b2 0x14fc2c4867f16ae 0xe841d28393107a 0x21341d3882d0db2)) (q (w 0xae4044884b00ae 0x2c14b882a811f 0x19fc35587ff132a 0x199c30b842e812f) (w 0x2d5c31f80970c92 0x22415c884b0d6e 0xe4c1d086d9109a 0x23c4208057107a))) (q (q (w 0x20ac14b8148811f 0x19f43ef89950016 0x19fc41e80050c1e 0x9b4099400b9086) (w 0x20f4047800b1082 0x20b4044884b00ae 0x2e0aa83a7109a 0xe202bc28f014d)) (q (w 0x22c4a940898016 0x7bc555408f928a 0x2ce0f7814c812f 0x7f40e58baf13e5) (w 0x206c045881c818f 0x165405081c0819b 0x10c055835e8143 0x252412e80208157)))) (q (q (q (w 0xd45ae40df8086 0x37c49b81170156 0x9dc430403592a6 0x58c021852f0a8e) (w 0xd42d280df126e 0xd404a8950806b 0xa2c0534035803e 0x2ae30587ac812b)) (q (w 0x29a06fc30b014d 0xbec1ea40e1839e 0x8a443740ff8d6e 0x6d2084c9351052) (w 0x184c010410d8206 0x4b621680208253 0x2d9a09fc6b302fd 0x119445141478b06))) (q (q (w 0x15220a4c7dd134a 0x4301851d01de 0x113a077c0351272 0x2d744a2414b825a) (w 0x8840a58001029b 0x3ac0148355006a 0xb640a6414b8372 0xa4069814b06aa)) (q (w 0x5360dc813101d6 0x29c0a681290001 0xd407780d30296 0x6e407580290262) (w 0x3be5ae803281a7 0x34c0b1804f1145 0xa4120895e8253 0x34c0b1804f01d6))))) (q (q (q (q (w 0x1a421b83e50372 0x524094875d0996 0x19f4297853b0fce 0x10644af8b5d0006) (w 0x5544ac886312ae 0x29c0988355028a 0x58c02780eb0052 0xd401081b901a6)) (q (w 0x219c0d5803280d3 0x3bc33e85470fba 0xd4027802100d2 0x3ac014813106aa) (w 0x34c15e816309de 0x59a027c2930372 0x18340004069840a 0x3304097879c81a7))) (q (q (w 0xf3c43f881b0726 0x4fc03082050432 0x64401480eb0d66 0xec430589450b06) (w 0x24fc4fa814502aa 0x45c49c812d140a 0x18601a8293009e 0x82077c1790001)) (q (w 0x18601a806102ea 0x18451e81cf12c1 0x184c05580a700e2 0x13c08181130c1e) (w 0x1c405340ab8c06 0x4055802080e3 0x13c08b893d006a 0x44408d403580c2)))) (q (q (q (w 0x1866608808809f 0x20f2055c287014d 0x32c532411b803a 0x5ec4314129909e) (w 0x202a004c0090196 0x21fa065c1ed03b2 0xd4a096c881003a 0x4f400c8817054a)) (q (w 0x764532412f826e 0x40e08981030032 0x14540bd81d90259 0x7b403b880a827f) (w 0x20220a5c84f14ca 0x7640f1801900ee 0x2a0c0b781370296 0x5ea0a5c1d302d2))) (q (q (w 0x48c0b6806d0196 0x4fc0a581170206 0x7440d40cb83a6 0x5ec0f68103903a) (w 0x1341d6815d022e 0x1b606583b100da 0x139c091c36309d1 0x294510818a827f)) (q (w 0x45c0bd81ed0206 0x2e4213806d02ca 0x32c09d81d30162 0x8fc00e82c080db) (w 0x40c5c2818a814b 0x14c28a817b03da 0x32c09d806d014a 0x74674879480db))))))) (q (q (q (q (q (q (w 0x74c0c581a30312 0x2b94029851501b6 0x296036813b021e 0x2c6026820d1b89) (w 0x2016c02d0369 0x78c43f88811232 0x29411080810206 0x43c0b485190a2a)) (q (w 0x2e60c581d300da 0x2a4065c01d025d 0x32c51440db84aa 0x40c0f1812c8197) (w 0x2e40658077019e 0x1de052806d031e 0x21fc48d85930a0d 0x11a40eb40b9803a))) (q (q (w 0x14bc049899d09c6 0x274c0f1824f0206 0x2e44408949126e 0xa42d280cb04ea) (w 0x4dc09e80a504c2 0x14540c7816501b6 0x74c03b816f0a32 0x2992036c06d021e)) (q (w 0x101a03bc7cd03ce 0x2d9c01440a597a6 0x2b42c983990846 0x79c4af89470012) (w 0x1dc052825503b2 0x1b409d813d026e 0xaf460a82408013 0xa427b800110fe)))) (q (q (q (w 0x22040f881190252 0x294004888f1106 0x4f409b807704aa 0x592004c06d0276) (w 0x240e98113005a 0x2c457287cc805b 0x168203bc10f02ca 0x218c0f6881f170a)) (q (w 0x74c004802d00ee 0x4fc01440b980da 0x45c49c8065128e 0x1dc43180b901ce) (w 0x1b40e9888312be 0x1dd203bc02d0012 0x139c2c180f301ea 0x27d407388610002))) (q (q (w 0x28c014810f10ce 0x7c4087811710de 0x7c432c85a08173 0x32e03b80b903f2) (w 0x2072067c0810b41 0x33c41188190862 0x984014816503f2 0xcc0e981690a2e)) (q (w 0x2406582bd09de 0x1f6a06dc0770172 0x331c05280b115ca 0x2e40b280cb01b6) (w 0x1b40e9807703f2 0x592016c02d0012 0x294431810f019e 0xb40d981d903ce))))) (q (q (q (q (w 0x260e9806d0012 0xec4016c3410071 0xbc3d540098012 0x186c053406d8f4a) (w 0x29619b879a80ef 0x1e94236806d06e9 0x582036c46708c2 0x1f8c00340b1800e)) (q (w 0x32e0c180068173 0xfaa067c7d9000d 0x188c4e140db842a 0x44e3108c2a8207) (w 0xaea039c05900e5 0x181467141198676 0x3b607680068253 0x29a025c41d0095))) (q (q (w 0x664053412d8606 0x4fe17980a6825f 0x29a0a5c309014d 0x1864053414d8c2e) (w 0x55e13780a682a7 0x29a0aec2f7014d 0x21405340818102 0x21e04380a6810b)) (q (w 0x29a03dc07b014d 0x1d4053407980f2 0x57e0e380a680eb 0x29a0b0c279014d) (w 0x8f4053416384b6 0x5d612180a682cf 0x29a03fc07f014d 0x9cc053417f84e2)))) (q (q (q (w 0x60e12f80a68303 0x29a0c3c283014d 0xa2405341898502 0x29e14280a68317) (w 0x17c20c8c2650499 0x37c0c5419381c2 0xcfc01a879a832b 0x1e6a0cdc3390333)) (q (w 0x68e1a0833b0042 0x21603b80851821 0x6ce5328d310f95 0x23c4474805911d5) (w 0x6f60c1879a836f 0x71e043807708a5 0x4820e5c14d0be1 0x2940e7c2110db2))) (q (q (w 0x59c059801902c6 0x62c25e87cd0fb6 0x11446068085012a 0x1e3c3c88193010e) (w 0x1b430186050c16 0x2ce3ca83e307c2 0x1f340ebc4310065 0x145c28a87ab0f22)) (q (w 0x9a20ecc4ef00da 0x1eac3c08a490fba 0xf840ec81c70f22 0x76612883e30f1e) (w 0x1eb20edc51708a5 0xca0eec16703b2 0x19f43ef89950776 0x1e6c0e7801906ce)))))) (q (q (q (q (q (w 0x6740c9862d066e 0x58c3d681d90c16 0x119c236806d03ba 0x76c3c8815709de) (w 0xf841f1817f0302 0x6060c9878e82af 0xf541e9834d0399 0x676152821d0d6e)) (q (w 0x25e1b38547012d 0x79453283a30669 0x6320e6c06d1556 0x32bc1e681a906a2) (w 0x56c29781cd06aa 0x44410885030a0a 0x1f3426380970032 0x2043ed809b033a))) (q (q (w 0xcdc3cd80df0316 0x59c316863d08da 0x72c3c885eb02ae 0x1a241f08013029a) (w 0x10c43d5401980da 0x25e03687ad0f52 0x2920abc517038d 0x2c743d440a581be)) (q (w 0x29920c6c39300da 0xf4c3d5818d074e 0xcdc3cd821d0d6e 0x183c04b87cd014a) (w 0x1e3c1f181570f22 0x6619c83e10032 0x180c0c040978332 0x2961f0867d04d2)))) (q (q (q (w 0xf2c48380810365 0x1f9c3d181ad01b2 0x1f340c78097014a 0x145429785770f22) (w 0x119c28182ad0a2e 0x1e6c3d5846108da 0xf8400c8035022e 0x660a2806d0d12)) (q (w 0x6c433f827d08dd 0x1e44042809b0f52 0x4bc070878f04ba 0xd540cb810f038a) (w 0x119c1f1879b07c2 0xd423684610ae2 0x1e543e6806d0d12 0x7e420440978032))) (q (q (w 0x2143ed87a90f56 0xf8c3cd806d07c2 0x26e0a68192810b 0x25c042825d0f21) (w 0xd400c87950f9a 0xf8404d878f00da 0x11b423080190476 0x8ec3e6408588ce)) (q (w 0x643ca80850a7e 0x119c236846100da 0x21601a879b067e 0x1e6c06f80b30f59) (w 0x1e543d58001066e 0x660cd80850032 0x58c59240858182 0x29606f83d2812f))))) (q (q (q (q (w 0x4a4275826b0fa1 0x225c20c8a4900de 0x3c453240b39326 0x2cc2188b0d0f9a) (w 0x319c21c81d10532 0x264c524806b0eba 0x1f7c3ee87e7131a 0x1e6c307806d07ae)) (q (w 0x10643c785d50682 0x643e581a30f5a 0x1e3c0d182690f56 0x26a036c0190f96) (w 0xf84042806d0686 0x23e2036c0190f96 0x26e19d834100a2 0x23e2059c4190555))) (q (q (w 0x21c0c540c1866e 0x4a604380aa81b3 0x4b6096815d0541 0x3600685170249) (w 0x496043807708a9 0x1b20abc07b07e9 0x606699816d027a 0x20f20c6c137185d)) (q (w 0x1b20c7c84b005e 0x24920c9c18100e2 0x7c4764197805e 0x5aa0cdc3370333) (w 0x344858337022e 0x57c15e419d810e 0x67603b819c8347 0x6a62808ba50371)))) (q (q (q (w 0x242c0c1857902d5 0x6b603b800d032a 0x6720d8c4410301 0x67649c892913a2) (w 0xcdc0d9c0e10579 0x4b437241c792aa 0x2ccc02083470872 0xe3446f8dc70c92)) (q (w 0x10620c867f0f02 0xd8c1dd862d038e 0x29243ef89951272 0xec435c87e70eba) (w 0x264c1f4845d0e1a 0x67420c80030096 0x1f744ac8909067e 0x2b44ae80010cfa))) (q (q (w 0x18b40208112838f 0x71c2a88729187a 0xfa4001845d0e1a 0x433f819d0832) (w 0x29244c987df132a 0x1f743f3875d0096 0x19f448483b10d72 0xcfc056895d12b2)) (q (w 0x5840bf80be8083 0x15e44aa816500ba 0xcd412881830e4e 0x220c4e283a70276) (w 0x117438680b30b26 0x242420c83e90006 0x264c000893912b2 0x1d743ee804b1492))))))))) (q (q (q (q (q (q (q (q (w 0x2b44ae867d0fce 0x6b202ec04111de 0x17449489d1010e 0x10447780011272) (w 0x10447780350672 0x1fdc14b80348083 0x2e40918a3511de 0x139c056895d0cfe)) (q (w 0x2e607081b480bb 0x24e402e80e701f2 0x1524305892900b2 0x23ba02ec0410c1a) (w 0x36c419b8183032a 0x5d403640bf821e 0x2540c18137021f 0x28fc06f819502ca))) (q (q (w 0x2fc05c833711de 0x24a4043805d10c6 0x180c30585490c1a 0x592020c9570082) (w 0x340b9405d8102 0x44e020895e817f 0x98c0f9412395ea 0x2ccc35589b718c2)) (q (w 0x178a0b0c67f0baa 0x6520b9c6310466 0x5fe03a80770306 0x67627280130535) (w 0x1b20a1c14311d5 0x4600b80150022 0x8740c681570325 0x1340c440158a2a)))) (q (q (q (w 0x1c403d8084802f 0x21609781ae80e3 0x212097c33b0071 0xf44475408583ea) (w 0x626089894682af 0x60205ec0f90179 0x146410980871692 0x3ce18e80f28303)) (q (w 0x21020c6c1f10acd 0x3241a541938312 0x144400d867309da 0x49c1a980f70a1a) (w 0xd4421401b927e 0x5d404a40f791e2 0x4e20d6c07f02a6 0x45400c4139866e))) (q (q (w 0x4561ae8afa8033 0x31a0b3c1670129 0x8441e640c782fa 0x219c088884482fb) (w 0x29e0ba80a6838f 0x72e477853f11f1 0x7364b7853f1279 0x25120ecca371079)) (q (w 0x19840ca41db8642 0x1e459280d502c6 0x85406d822b0126 0xac40ef407981be) (w 0x2445f740938316 0x6846bd817708f2 0x1bdc4d2839d033e 0x1fe43f781511526))))) (q (q (q (q (w 0xd9c53a867f0b12 0x35608280708123 0x1c206dc15302cd 0x4060b681690202) (w 0xafc4c2848100b5 0x16e2c58993134a 0x187a090c1ff0241 0x33bc0318b3306ca)) (q (w 0x145c0d340638cfe 0x59e038816482a3 0xf3418780c716ad 0x8441d3813b066a) (w 0x660828018818f 0x4ec0fe876d02cd 0x53405341678222 0x5be00c816e814f))) (q (q (w 0x81c02980d50361 0x4dc03841778a2a 0x1fc03a806c833f 0x1fe0a0806c80eb) (w 0x196045814300c9 0x1be2be858100dd 0x22e41d80131085 0x25ba0a0c29f0b59)) (q (w 0x50c4a140838106 0x188c67789588287 0x69e19d88448343 0x210434986b70149) (w 0x2cc00581ab0b26 0xc1f4871d0e0a 0x106442381550096 0x1f744c98001031e)))) (q (q (q (w 0x69c30582f50cfa 0xcec426833b106a 0x10d423e8694814b 0x2920d3c4c30a86) (w 0x24e2052c339066e 0xfc47641dd8286 0x78e01f88ea83bf 0x2492058c0b11299)) (q (w 0x50a0f3c927000e 0x2b4062801d005e 0x65e0cb8926815b 0x48403a81630315) (w 0xeba090c3a70eda 0xa642da41eb8a86 0x1447441ed8b02 0x23940b088f083df))) (q (q (w 0x7bc00980050186 0x3f43178bfc83e3 0x9601288ec81fb 0x63a005c00b0799) (w 0x14420418f800e 0x7ce19d812f014a 0x1fba0fac33b04d9 0xd54348884501ea)) (q (w 0x160c33f81d30016 0x76442680ed09ce 0x5540fa8013107a 0x20ec0f98689108e) (w 0x63c09780df014a 0x20b2005c33b05ea 0x20ac29980630242 0x19fc53a8b5d0192)))))) (q (q (q (q (q (w 0x20ec03b81550b06 0x22c0c7812f01be 0x26540528001107a 0x1e8c3ee89a50fbe) (w 0x7cc005867d0fce 0x4e19d884505ea 0xd643ea84eb02c1 0x19fc00980c90632)) (q (w 0x17540b9884d0b06 0x29244d287a3108a 0x1f9c045898d132a 0x19f441e87df0fba) (w 0x554052800b0002 0x7cc19d818f108e 0x29fa005c33905ea 0x2c0808a2900f6))) (q (q (w 0x540bb88768027 0x3540b6407b8016 0x23ca045c00b02d2 0x44c0fb8337002a) (w 0x252052c00b0336 0x18206ac0810296 0x27bc10882190b0a 0x8440a840618016)) (q (w 0x814034816e81db 0xcdc07d40698a2e 0x3cc3484101811a 0x44e3f7877501e7) (w 0x14fc4ea899501e5 0x2c108801281e7 0x6c40cf808a8027 0x640b5408b8016)))) (q (q (q (w 0x49c02e88288243 0x223c68287651982 0x540c4811102ce 0x4be4b8800b094e) (w 0x5344be806f12d1 0xd9c06a81a714e6 0x55443781090a8e 0x1f7c4ca800b028a)) (q (w 0x1d743ee8a491326 0x24d420c867d0fce 0x844097406f92e2 0x13bc019893500de) (w 0x19f43f387a30312 0x5e400584a7002a 0x20a2037c02f12f6 0x864682886f0752))) (q (q (w 0x540c485170116 0x1bc043806901da 0x1641d5800b094e 0xbc4bd800b00de) (w 0xcdc479406992a6 0x2de21880b680df 0x14ec02580310165 0x164c0018b5d0fba)) (q (w 0x1ec6df84190cfa 0x5140aa88f511d2 0x14540458213022a 0x62409c83370016) (w 0x2c034806f016e 0x6f404981288063 0x34485816b020a 0x21c02c851700ee))))) (q (q (q (q (w 0xc619b800b0062 0x14cc08184150291 0x37c0dd80598a5e 0x29d40648061038e) (w 0x1f9c16989950f46 0x51c33e80670fbe 0x19fc005814502aa 0x208a030c92d0b06)) (q (w 0x60c071801900ba 0x59c17e820510ce 0xcd203dc00b0276 0xe4c049c17d012e) (w 0x33043ce89a51756 0x2c040815b1046 0x4f408740978b06 0x25c0b28095026e))) (q (q (w 0x7a40e382110116 0x37c03d8887193a 0x24b40308603089e 0x1862c1800b028a) (w 0x24ac0ad80a705dd 0x14cc0b18063066a 0x22c0dd887d164a 0x2174108816702fa)) (q (w 0x26943d18a750192 0x1f7c3ee87e7132a 0x5540a3867d0726 0x160c06f867f028a) (w 0x18e00580610862 0x38c00c805d1031 0xbf4102885d0306 0x66005813b02ce)))) (q (q (q (w 0x26540e080a1013d 0x1ffc2a185330df6 0x2eac5df82a3100a 0x79404983930db2) (w 0x56c072881902e2 0x5140aa80710102 0x18c1f680df125e 0x2174108808b0222)) (q (w 0x160c00c887d193a 0x17600580610862 0x59404a817505dd 0x2174088821100ba) (w 0x113c00c887d193a 0x10c406f80630c06 0x662c1800b00c2 0x5fc006890b0241))) (q (q (w 0x3628b808700ee 0xc400a81890032 0x30400cc00b00d2 0x344994031805e) (w 0x62433e87dd0356 0x20c0ce8031002a 0x1a4005802f0032 0x28a42978078801b)) (q (w 0xe4c0a580930376 0x341466084c1103a 0x218410881671102 0x1f9c4ca87a314ea) (w 0x249c305867d0fbe 0x23b400f894b00d2 0x56006800b066e 0x24403b80e7017d))))))) (q (q (q (q (q (q (w 0x21840e988810a8e 0x21c076808b029e 0x7c00a842d0a2e 0x5140aa833711da) (w 0x252c4a680690016 0x350c4a84015801a 0x5419b88ed0016 0x14b440e4019801a)) (q (w 0x644408d051982 0x31433e87e70f46 0x249c305833711da 0x5400689511296) (w 0xcdc0ef40198016 0x544a88019085a 0x3bc4a2400d801a 0x6607a8112802b))) (q (q (w 0xd9c111401f89ce 0x8b41ec886f0063 0x58c06d8095039e 0xcdc47d819501be) (w 0x21c30183ab03b6 0x5400080070312 0x344a2808f04ea 0x72c00f40158016)) (q (w 0x19fc34488eb02ae 0x1bc19b85830b4a 0xe2200fc015001a 0x3400f8189066e) (w 0x182c0d5401f8016 0x3400f810080bb 0x332c3b583f6803f 0x35ac23580450866)))) (q (q (q (w 0x1e0c3cf87ff130e 0x33c2c1800101e6 0x29449e8b1f039a 0x5433f8689001a) (w 0x6c049885e808b 0x26544c987a314ea 0xe4c3ef87dd0fce 0x37c00681470cfa)) (q (w 0x11400a800b0b06 0x35fc40d401b803e 0x964071809d03a6 0x36c0e7885f058e) (w 0x6c302893b035a 0x21c03b819502c6 0x160c06f800d124a 0x11400a800b0862))) (q (q (w 0x14fc00c401b803e 0x160c00d84e70002 0x6602280150cfe 0x339405983a716f1) (w 0x1c8c35b80df0e16 0x1f744c9804b07d2 0x182c20c867d0006 0x7c00a814502aa)) (q (w 0x62400e893f008a 0x14006800b0032 0x2c00c8189003e 0xfc305807c8007) (w 0x234041800703ba 0x5400f83b10006 0x2f44304003801a 0x249c28d860b0026))))) (q (q (q (q (w 0x94476894b126e 0x4e0068003066e 0x22044308355018d 0x55409980bd16ba) (w 0x2c0c48953028a 0x3e401840158592 0x58c11681cf10c2 0x37c0ca809501b6)) (q (w 0x5430186051292 0x23b41648013010e 0x24dc0058337004a 0x4e001894b001a) (w 0x2c0468d4301f5 0x5600683370026 0x77c2968cc10199 0x220468280fb0016))) (q (q (w 0x19f43f387a3002a 0xc19b80c5011a 0xfa005c013001a 0xcdc07d800b0c16) (w 0xc4a58013011a 0x14bc63f4003801a 0xe341f48b328017 0xe19c8002801b)) (q (w 0xc014802f0085 0x4c04d884a8027 0x10040a985f0802b 0x8ba00cc00301c2) (w 0x2a41a182e901c2 0x13bc00a802f107e 0x20fa009c0030026 0x16200ac0030086)))) (q (q (q (w 0x32441582cf023a 0x51c01b825719de 0x2654423867f0b06 0x1e8c3ee89a50fbe) (w 0xaa00dc0030fce 0x153c394401f8006 0xaf400c883a804b 0x2ca00cc00301c2)) (q (w 0x14cc38681030c16 0x56412b81a103d6 0x160c67780c90b62 0x26943ef89950b4a) (w 0x19fc3f387a30fba 0xcd40c181848053 0xae00180b90112 0x1a3a018c0030365))) (q (q (w 0x19dc53984a308fe 0x26401e8737082e 0xd540c287650832 0x2e4093884505da) (w 0x2924018802b00ae 0x1f7c3ee89951326 0x6421681550026 0xbb2015c003002a)) (q (w 0x10b4015867d0062 0x75c47940198032 0x176401a82bd036e 0xae001801309de) (w 0x183441580371099 0x211c01c8845016a 0xcfc02481930056 0x4c0aa8019002a)))))) (q (q (q (q (q (w 0xacc02640138006 0x660c181870156 0x724036802b829a 0xd0c070801f00ae) (w 0x23b2009c0030026 0xc6001883f006a 0x6e201fc0030369 0xc0e140438006)) (q (w 0x13600181c4808b 0x42a02cc0030239 0xc08f40618006 0x1a6001834480c7) (w 0x80a037c00301d5 0xc0d740718006 0x1ee00180ba80f3 0x83a03ec0030419))) (q (q (w 0xc11740818006 0x3e001800e8113 0x6fa045c0030461 0xc129408f8006) (w 0x24e00182548123 0x98204ac00304b9 0xc14e40978006 0x27600182a68133)) (q (w 0x35e204fc0030569 0xc16740a18006 0x29e00182bc814b 0x14202fc00300bd) (w 0xc01040518006 0x2ae00182c28043 0x2d201bc003006d 0xc0d240b58006)))) (q (q (q (w 0x2ee0018106816f 0x45a05ec003047d 0xc09840bf8006 0x31600180e08183) (w 0x57a01ac0030069 0xc00440c78006 0x33600182388013 0x432039c00300e5)) (q (w 0xc02b40cf8006 0x2e600180b880af 0x6a2042c0030109 0xc0d140d58006) (w 0xe00180f681b7 0x4c41e802b0179 0xae05c8057018a 0x31404980cf00d9))) (q (q (w 0x32c00c884d0127 0x7400081930c06 0x2e40738057018a 0xd04004802b002a) (w 0x23c05d806c8057 0x58c0c3408f8172 0x53405dc0df00f6 0x15c062801311d6)) (q (w 0x22447640cf8056 0x3140098007011a 0x82044c0cf0056 0x64c422884d0862) (w 0x23ea070c031106a 0x39c0708ad30196 0x24c04480cf0172 0x23bc4768019011e))))) (q (q (q (q (w 0x31402b814d0176 0x2ec1c440198056 0x15c0628013029a 0xcfc00cc0190056) (w 0x6406988448057 0x23ac01a883c80af 0x55a044c02b0026 0xd4047c8f30c1a)) (q (w 0xac00c801300ae 0x62009c0150112 0x62a009c0130686 0x18c036401580ea) (w 0x31c01f401980c2 0x2a4476402b80c6 0x1bc06f89a0807f 0x18c063804c80af))) (q (q (w 0x2b5a026c09f00da 0x207468283550412 0x183c114811916ba 0x25344a4802101be) (w 0x151c1d880310686 0x1b6402b40618026 0x1844a88057810a 0xc41a180b510c2)) (q (w 0x25401040618762 0x18449b8949011a 0x15c009803f128e 0xfc1d880310686) (w 0xfe28b80708063 0x18e2008c27b0021 0x2846ce8bfd046a 0xaac209845107ca)))) (q (q (q (w 0x12f437f87070f86 0x1dc04387630e2a 0x65c0c68d070b6a 0x292402e87a303da) (w 0x1f743f3898d1326 0x18141b085d50fbe 0x2405880070b06 0xbc04b80a3026a)) (q (w 0x63c17480830026 0xc402f800702aa 0x17603b80d880af 0x24ac030c16302ba) (w 0x18e00984310116 0x343b481410b61 0x1e8c0648d81008e 0x265410d89931492))) (q (q (w 0x1f9c1ca86230c96 0x2d9c03387df0fba 0x160c30285d50cfa 0xaa4000400d8cfe) (w 0x210c031893a808f 0x344328009008e 0x19fc2c181d502aa 0x4c4b0400d8026)) (q (w 0xa60148268808f 0x58c0ae805d125a 0x11c43380090116 0x18e33f858303aa) (w 0x7345df83b30811 0x18c00486890b06 0x360aa800d108a 0x1dc043890b00e5)))))))) (q (q (q (q (q (q (w 0x55c47489db01b6 0x23c430284310002 0x3441a88f30026 0xcd2006c03100ae) (w 0x26a02bc163075a 0x60c6ae4063805e 0x1c03182dc80df 0x121a031c031001a)) (q (w 0x164045807d02ba 0x19c03b88570c92 0x10c430288e90232 0x23d447886890b06) (w 0x16601888f30026 0xd0402c80c302ad 0x18c34486b9001a 0xbc02f400d8026))) (q (q (w 0x23e2031c03100b3 0x18c19e8071805e 0x1c133800d0062 0x242031c031001a) (w 0x29c03e81910076 0xb4c4ca80a50a5e 0x2d9c01b80670fbe 0x20d430882e3017e)) (q (w 0x55419f88f111ea 0x18c018800d0b06 0xde00683430026 0x3401b833f011d) (w 0x340178050801b 0x6c134402f8062 0xc01084310c1e 0x4c01a83b102aa)))) (q (q (q (w 0xde21680208037 0x4c43288590051 0x137c21e898e8053 0xda44c989a5110e) (w 0x27343ce82d30692 0x151c56e8bbf0812 0x10c433f85830052 0xa600680210062)) (q (w 0x2bc01481e108b5 0x34015806d0306 0xdc290800f016a 0xc400680350036) (w 0x6c1a18013005e 0x6e018800d005e 0x2ac13481d30015 0x23449d81e31612))) (q (q (w 0x341d88583000e 0x2e009801b0062 0x10c402380951279 0xc400d800b0042) (w 0x3744b3400b801a 0x48c477400d8026 0x255a00dc0310016 0x60c0578883161a)) (q (w 0xc40c9802b00da 0x3c1a189930016 0x10b413485210fba 0xc402081930042) (w 0x4c00d800b12aa 0x183c010859c801f 0x24e402089550002 0x4c0058031001e))))) (q (q (q (q (w 0x2e00989488003 0xd8c297832f1109 0x13c43280cd00a6 0xc4218515017e) (w 0x400e893b001a 0x15a001c0130016 0xac045876d00fe 0x4ac3b28960801b)) (q (w 0x3c400288850b26 0x4001834111e2 0x3f2001c0130016 0x3fc02a400b8c0a) (w 0x37c35b82170182 0x16940548198801f 0x1bc05e401b8002 0x2140408dc50086))) (q (q (w 0xa609d8057011a 0x145405f867f01a9 0xd41ef838900be 0x144038402f8002) (w 0x742d28143015a 0xf7469788788063 0x188c1138888806f 0x2eb424080e88077)) (q (w 0x6c2c982270046 0x8c33b821a8047 0x6f400a40239a5e 0x2fa4096852f013a) (w 0x5603b802b068e 0x144c00a805b03e1 0x292400d800103de 0x22aa00ac8f5134a)))) (q (q (q (w 0x19bc0fd86470402 0x4c00084dd00ee 0x104022804c8083 0x407886b702fe) (w 0xd443b404181be 0x18bc0124045905a 0x175410d8160804b 0x6c0118002808f)) (q (w 0x4600881248047 0xec401680b701ae 0x144c024807709ba 0x2dfc01f402d8026) (w 0xfe28980bf010e 0x164344802d0072 0x311a016c3b10092 0xb401c80bf0a2a))) (q (q (w 0x4c024802b0762 0xb6000801b0682 0x26404084710085 0x10e009805f0d62) (w 0x17412887271279 0x2e0440082eb0f7a 0xc00e887f1302 0x49420980090036)) (q (w 0x1240438d4b09ba 0x10c1b180010a32 0x21c0bd8b3b00c2 0x12403b81810a32) (w 0xec401c802d0002 0x1f7415b80828013 0x79c014887f04d2 0x12400d8003000e)))))) (q (q (q (q (w 0xf405e40078002 0x1c1c6e28dc700fa 0xfa41288763066a 0x1064393804b0016) (w 0x400e867f0092 0x264c3ef8995131a 0xc33e87dd1492 0x21fc0fb813b0036)) (q (w 0x19f43ee89a5160a 0x7448d893f124a 0x4c33f80010036 0x55401c8009000e) (w 0x1e1a0802d0762 0x2dc06b803f0021 0x4c289807709ba 0x260008041106a))) (q (q (w 0x211402285930165 0x2654017803901e2 0x9a430787df0fba 0x1cbc381800903de) (w 0xc4344804900d2 0xc000801b000e 0x16c0058b328013 0xe6c4c689950436)) (q (w 0x19c5b387df0fba 0x19fc2ea86050cfa 0x164c47a88e50006 0x5442b40118036) (w 0x265410d800d0016 0x1f7c3ee8877131a 0x23cc33e85d50022 0x12421680410186)))) (q (q (q (w 0x19fc34480070002 0x8a005c0130006 0x642f640118022 0x1b2c013852f007a) (w 0xd6c3cb8be904d6 0x10dc21c804708ba 0x12c1f4889703a2 0x13bc2ea841900d6)) (q (w 0x29244c9898d0c1e 0x1f9c3ae87dd134a 0x9a43ef8995004a 0x23cc00ac0030036) (w 0x4443b800d10ae 0x183c02488e511ea 0x1f744d289930fbe 0x400581ef04d2))) (w 0x6c003000e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1835135),(1,1040484),(2,15101075528),(3,1040449),(4,14295228440),(5,959377230072356889),(6,959372282270031897),(7,123708011421736),(9,229),(10,4320467720130627323502275258982425),(11,7010555472814518886440),(13,1040470),(14,15100207189),(15,14295531667),(16,1581128),(17,8458710694280604210368678251978777),(21,14295277608),(24,123703380336704),(25,11073994836),(26,1581209),(27,12618284584983285227545),(29,115465034057782070812008473),(36,1843241),(50,1139527260400443456),(54,9798992004),(60,1540260),(61,12953559214),(70,16913170556),(83,14295531673),(104,8456568917),(120,15101075615),(141,1013426474592165912),(159,106114751782952),(193,11208286248),(247,123708480487488),(308,25233760329),(328,125352781996117),(452,123709286776896),(1225,3383639),(1234,3383679),(1414,103367843513964111937658905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2755306 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (w 0x1f7c3078b0d0045 0x9a43ee89a51326 0x213a008c0030036 0xec0088887002a) (w 0x3400780f1006e 0x9a43ee8993134a 0x6c001800b03de 0x2400380010092)) (q (w 0x1c000801b0062 0xe2401a811a8007 0x14008887e8013 0x2400d8001003a) (w 0x1941c4808d01e2 0x400d85a50006 0xe4a98001800e 0x29a002c0011099))) (q (q (w 0x427780050066 0x141488944800b 0xe00080130006 0xe9400b40058682) (w 0x1b403d8183027e 0xcc0158079003e 0x400288fb128a 0x8430780d0800f)) (q (w 0x1c00288fb12d2 0xa000c0130002 0x10686 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h60 h64 h81 h91 h120 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755306 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R u1 Z3 1),(R u1 Z3 1)⟩,Z807,Z1752,(R Z2619 u59 59)⟩,⟨⟨Z184,(R Z3971 u107 107),Z184,Z184⟩,(R Z1036 u92 92),(R u37 Z1915 37),(R u57 Z3111 57)⟩,⟨⟨Z486,Z4081,Z486,Z486⟩,Z1220,(R (R Z2166 u105 105) u122 122),Z3496⟩,⟨Z650,Z1541,Z2387,Z3716⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3910,(R u1 Z40 1),(R u1 Z40 1)⟩,Z825,Z1787,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z309,Z3999,Z309,Z309⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1971 37),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z506,(R Z4101 u127 127),Z506,Z506⟩,(R Z1313 u58 58),(R (R Z2274 u107 107) u124 124),Z3559⟩,⟨Z697,(R u91 Z1580 91),(R (R Z2433 u107 107) u127 127),Z3760⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3931,(R u1 Z91 1),(R u1 Z91 1)⟩,Z924,Z1855,(R u120 Z2793 120)⟩,⟨⟨Z374,(R Z4027 u115 115),Z374,Z374⟩,(R u85 Z1111 85),Z2020,Z3321⟩,⟨⟨(R u91 Z555 91),Z4119,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u60 (R u28 Z1413 28) 60),Z2342,Z3613⟩,⟨Z748,Z1640,Z2472,Z3791⟩⟩,⟨⟨⟨Z150,(R Z3951 u107 107),Z150,Z150⟩,(R u91 Z979 91),(R u101 Z1890 101),(R u120 Z2902 120)⟩,⟨⟨(R u65 Z434 65),Z4048,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1168 85),(R u120 Z2056 120),Z3415⟩,⟨⟨Z606,(R Z4141 u115 115),Z606,Z606⟩,Z1515,Z2367,Z3663⟩,⟨Z784,(R u101 (R u65 Z1692 65) 101),(R Z2562 u58 58),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3896,(R u1 Z10 1),(R u1 Z10 1)⟩,Z811,Z1758,Z2651⟩,⟨⟨Z188,Z3975,Z188,Z188⟩,(R Z1040 u92 92),(R u101 Z1936 101),Z3158⟩,⟨⟨Z492,Z4085,Z492,Z492⟩,Z1225,Z2188,Z3503⟩,⟨(R Z668 u69 69),Z1545,Z2392,Z3722⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3917 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 (R u1 Z847 1) 21),(R (R Z1815 u107 107) u115 115),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z333,Z4006,Z333,Z333⟩,(R u21 Z1081 21),(R u101 Z1985 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z516,Z4105,Z516,Z516⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),(R u101 Z2304 101),Z3566⟩,⟨Z718,Z1587,Z2439,Z3769⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3935,(R u65 Z115 65),(R u65 Z115 65)⟩,Z929,Z1862,Z2806⟩,⟨⟨Z399,(R Z4033 u127 127),Z399,Z399⟩,(R u21 Z1130 21),(R Z2034 u56 56),Z3326⟩,⟨⟨Z567,(R Z4125 u107 107),Z567,Z567⟩,(R u21 Z1449 21),Z2346,Z3635⟩,⟨Z772,Z1647,Z2482,Z3821⟩⟩,⟨⟨⟨Z160,Z3955,Z160,Z160⟩,(R u28 Z997 28),(R u101 Z1895 101),(R u120 Z2908 120)⟩,⟨⟨Z463,Z4067,Z463,Z463⟩,Z1180,(R u57 Z2070 57),Z3427⟩,⟨⟨(R Z614 u92 92),(R Z4147 u127 127),(R Z614 u92 92),(R Z614 u92 92)⟩,Z1520,Z2372,Z3670⟩,⟨Z788,Z1724,Z2586,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3901,(R u65 Z23 65),(R u65 Z23 65)⟩,Z815,Z1763,(R u60 Z2662 60)⟩,⟨⟨Z262,Z3981,Z262,Z262⟩,(R u21 Z1057 21),(R u101 Z1940 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z498,(R Z4089 u115 115),Z498,Z498⟩,(R u57 Z1245 57),(R (R Z2195 u44 44) u59 59),Z3515⟩,⟨Z674,Z1551,Z2400,Z3737⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3922,(R u65 Z66 65),(R u65 Z66 65)⟩,Z898,Z1821,Z2771⟩,⟨⟨Z344,Z4019,Z344,Z344⟩,(R u85 Z1103 85),(R u101 Z1995 101),(R u120 Z3304 120)⟩,⟨⟨Z530,Z4109,Z530,Z530⟩,(R u123 (R u91 Z1386 91) 123),Z2330,Z3582⟩,⟨Z723,Z1606,(R (R Z2458 u44 44) u64 64),Z3776⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3941,(R u65 Z125 65),(R u65 Z125 65)⟩,Z936,Z1867,(R Z2830 u56 56)⟩,⟨⟨Z403,Z4038,Z403,Z403⟩,(R u21 Z1142 21),(R u120 Z2045 120),Z3333⟩,⟨⟨(R Z587 u44 44),(R Z4131 u107 107),(R Z587 u44 44),(R Z587 u44 44)⟩,(R u85 Z1487 85),Z2351,Z3644⟩,⟨Z776,(R Z1655 u92 92),Z2486,Z3825⟩⟩,⟨⟨⟨Z175,Z3961,Z175,Z175⟩,Z1018,(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57)⟩,⟨⟨Z472,Z4071,Z472,Z472⟩,(R Z1204 u56 56),Z2135,Z3433⟩,⟨⟨Z618,(R (R Z4153 u115 115) u127 127),Z618,Z618⟩,Z1530,Z2376,Z3694⟩,⟨Z793,Z1729,(R (R Z2591 u113 113) u122 122),Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3906,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z820,Z1773,Z2689⟩,⟨⟨Z288,Z3990,Z288,Z288⟩,(R u85 Z1064 85),(R u37 Z1960 37),Z3204⟩,⟨⟨Z502,Z4093,Z502,Z502⟩,(R u28 Z1289 28),Z2267,Z3524⟩,⟨Z684,Z1563,Z2412,Z3752⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3927,(R u65 Z70 65),(R u65 Z70 65)⟩,Z920,(R Z1843 u44 44),(R Z2777 u56 56)⟩,⟨⟨(R Z350 u69 69),Z4023,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1107 85),(R u101 Z2000 101),(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z543,Z4115,Z543,Z543⟩,(R u60 (R u28 Z1409 28) 60),Z2336,Z3604⟩,⟨Z736,(R Z1630 u64 64),Z2462,Z3784⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3947,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z957 u27 27),(R u37 Z1873 37),(R u120 Z2896 120)⟩,⟨⟨(R u1 Z408 1),Z4042,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1158 85),(R u120 Z2051 120),Z3390⟩,⟨⟨Z598,Z4135,Z598,Z598⟩,Z1507,Z2358,Z3653⟩,⟨Z780,(R u37 (R u1 Z1666 1) 37),Z2541,Z3840⟩⟩,⟨⟨⟨Z179,Z3967,Z179,Z179⟩,Z1025,(R u37 Z1909 37),(R u57 Z2928 57)⟩,⟨⟨Z478,Z4077,Z478,Z478⟩,Z1216,(R (R Z2143 u44 44) u58 58),Z3463⟩,⟨⟨(R Z643 u5 5),(R Z4161 u127 127),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1537,Z2381,Z3710⟩,⟨Z797,Z1737,Z2613,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R u1 Z5 1),(R u1 Z5 1)⟩,Z808,Z1753,Z2647⟩,⟨⟨Z185,Z3972,Z185,Z185⟩,(R Z1037 u92 92),(R u101 Z1932 101),(R u57 Z3112 57)⟩,⟨⟨Z488,Z4082,Z488,Z488⟩,(R u120 Z1221 120),(R (R Z2167 u105 105) u122 122),Z3498⟩,⟨Z656,Z1542,Z2388,Z3718⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3911 u115 115),(R u1 Z43 1),(R u1 Z43 1)⟩,Z827,Z1788,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z323 u5 5),Z4001,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1076,(R u37 Z1972 37),(R Z3210 u122 122)⟩,⟨⟨Z507,(R Z4102 u127 127),Z507,Z507⟩,Z1331,(R u37 Z2278 37),Z3560⟩,⟨Z700,Z1582,(R (R Z2434 u107 107) u127 127),Z3762⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3932,(R u1 Z102 1),(R u1 Z102 1)⟩,Z925,Z1857,(R u120 Z2794 120)⟩,⟨⟨Z376,Z4028,Z376,Z376⟩,(R u85 Z1112 85),Z2022,Z3322⟩,⟨⟨(R Z560 u107 107),Z4122,(R Z560 u107 107),(R Z560 u107 107)⟩,(R u60 (R u28 Z1414 28) 60),Z2343,Z3619⟩,⟨Z749,Z1641,Z2474,Z3810⟩⟩,⟨⟨⟨Z152,Z3952,Z152,Z152⟩,(R (R Z985 u81 81) u115 115),(R u101 Z1891 101),(R u120 Z2903 120)⟩,⟨⟨(R u65 Z437 65),(R Z4049 u127 127),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1169 85),(R u120 Z2057 120),Z3420⟩,⟨⟨Z609,Z4142,Z609,Z609⟩,Z1516,Z2368,Z3665⟩,⟨Z785,(R u101 (R u65 Z1698 65) 101),(R Z2563 u58 58),Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3897,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z812,Z1760,(R u60 Z2655 60)⟩,⟨⟨Z189,Z3976,Z189,Z189⟩,(R Z1041 u92 92),(R u101 Z1937 101),Z3166⟩,⟨⟨Z495,Z4086,Z495,Z495⟩,(R u120 Z1226 120),(R (R Z2191 u44 44) u59 59),Z3505⟩,⟨(R Z669 u69 69),Z1546,Z2394,Z3724⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3918,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 (R u1 Z849 1) 21),(R (R Z1817 u107 107) u115 115),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z334,Z4013,Z334,Z334⟩,(R u21 Z1083 21),(R u101 Z1986 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z519,Z4106,Z519,Z519⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),(R u101 Z2311 101),Z3569⟩,⟨Z719,(R u91 Z1591 91),Z2444,Z3773⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3938,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z930 u81 81),Z1864,Z2823⟩,⟨⟨Z400,Z4035,Z400,Z400⟩,(R u21 Z1131 21),(R Z2035 u56 56),Z3327⟩,⟨⟨(R u28 Z568 28),(R (R Z4126 u107 107) u115 115),(R u28 Z568 28),(R u28 Z568 28)⟩,(R u21 Z1458 21),Z2347,Z3639⟩,⟨Z773,Z1648,Z2483,Z3822⟩⟩,⟨⟨⟨Z161,Z3956,Z161,Z161⟩,(R u28 Z1007 28),(R u101 Z1896 101),(R u120 Z2909 120)⟩,⟨⟨Z466,Z4068,Z466,Z466⟩,Z1182,(R u57 Z2076 57),Z3428⟩,⟨⟨(R Z615 u92 92),(R Z4148 u115 115),(R Z615 u92 92),(R Z615 u92 92)⟩,Z1521,Z2373,Z3680⟩,⟨Z790,Z1726,(R (R Z2588 u113 113) u122 122),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3903,(R u65 Z25 65),(R u65 Z25 65)⟩,Z816,Z1765,(R u60 Z2667 60)⟩,⟨⟨Z284,Z3983,Z284,Z284⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1941 101),(R Z3183 u58 58)⟩,⟨⟨Z499,(R Z4090 u115 115),Z499,Z499⟩,(R u57 Z1254 57),Z2260,Z3517⟩,⟨Z678,Z1553,Z2401,Z3742⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3923,(R u65 Z67 65),(R u65 Z67 65)⟩,Z901,Z1824,Z2773⟩,⟨⟨Z346,Z4020,Z346,Z346⟩,(R u85 Z1104 85),(R u101 Z1996 101),(R u120 Z3305 120)⟩,⟨⟨(R Z533 u27 27),Z4112,(R Z533 u27 27),(R Z533 u27 27)⟩,(R u123 (R u91 Z1387 91) 123),Z2332,Z3583⟩,⟨Z724,(R u28 Z1607 28),(R Z2459 u64 64),Z3778⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3943,(R u65 Z126 65),(R u65 Z126 65)⟩,Z943,Z1868,(R u120 Z2842 120)⟩,⟨⟨Z404,Z4039,Z404,Z404⟩,(R u21 Z1144 21),(R u120 Z2047 120),Z3337⟩,⟨⟨Z592,(R (R Z4132 u107 107) u127 127),Z592,Z592⟩,(R (R Z1496 u89 89) u125 125),Z2353,Z3645⟩,⟨Z777,(R Z1657 u92 92),Z2487,Z3830⟩⟩,⟨⟨⟨Z176,Z3963,Z176,Z176⟩,Z1019,(R u37 Z1906 37),(R u57 Z2924 57)⟩,⟨⟨Z474,(R Z4072 u115 115),Z474,Z474⟩,Z1213,(R (R Z2138 u44 44) u58 58),Z3439⟩,⟨⟨Z619,Z4158,Z619,Z619⟩,Z1532,Z2377,Z3696⟩,⟨Z794,Z1732,(R (R Z2592 u113 113) u122 122),Z3875⟩⟩⟩,⟨⟨⟨⟨Z35,Z3907,Z35,Z35⟩,Z821,Z1774,(R u120 Z2692 120)⟩,⟨⟨(R Z296 u69 69),Z3993,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1066 85),(R u37 Z1961 37),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z503,Z4094,Z503,Z503⟩,Z1294,(R (R Z2270 u107 107) u124 124),Z3525⟩,⟨Z687,Z1569,Z2417,Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3928,(R u65 Z71 65),(R u65 Z71 65)⟩,Z921,(R Z1844 u44 44),(R u120 Z2790 120)⟩,⟨⟨(R Z352 u69 69),(R Z4024 u107 107),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1108 85),Z2009,Z3317⟩,⟨⟨(R u91 Z544 91),Z4116,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u60 (R u28 Z1410 28) 60),Z2339,Z3608⟩,⟨Z738,Z1634,Z2464,Z3786⟩⟩,⟨⟨⟨Z139,Z3948,Z139,Z139⟩,(R u91 Z967 91),(R u37 Z1875 37),(R u120 Z2899 120)⟩,⟨⟨(R u1 Z414 1),(R Z4043 u115 115),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1159 85),(R u120 Z2053 120),Z3399⟩,⟨⟨Z600,Z4136,Z600,Z600⟩,Z1510,Z2361,Z3654⟩,⟨Z781,(R u37 (R u1 Z1672 1) 37),Z2547,Z3854⟩⟩,⟨⟨⟨Z181,Z3968,Z181,Z181⟩,Z1027,(R u37 Z1910 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z479,(R Z4078 u127 127),Z479,Z479⟩,(R u120 Z1217 120),Z2156,Z3467⟩,⟨⟨Z645,(R Z4167 u127 127),Z645,Z645⟩,Z1538,Z2382,Z3712⟩,⟨Z798,Z1749,(R Z2615 u59 59),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3886,(R u1 Z6 1),(R u1 Z6 1)⟩,Z809,Z1754,(R u60 Z2649 60)⟩,⟨⟨Z186,Z3973,Z186,Z186⟩,Z1038,(R u101 Z1933 101),(R u57 Z3117 57)⟩,⟨⟨Z489,(R Z4083 u107 107),Z489,Z489⟩,Z1222,(R (R Z2168 u105 105) u122 122),Z3500⟩,⟨Z657,Z1543,Z2389,Z3719⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3913,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 (R u1 Z836 1) 21),Z1798,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z331,(R Z4003 u115 115),Z331,Z331⟩,(R u21 Z1077 21),(R u37 Z1974 37),Z3226⟩,⟨⟨Z510,Z4103,Z510,Z510⟩,(R (R Z1335 u89 89) u92 92),(R u37 Z2284 37),Z3561⟩,⟨Z707,(R u91 Z1584 91),Z2435,Z3763⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3933 u115 115),(R u1 Z103 1),(R u1 Z103 1)⟩,Z926,Z1858,(R u120 Z2795 120)⟩,⟨⟨Z377,Z4029,Z377,Z377⟩,Z1128,Z2026,Z3323⟩,⟨⟨Z565,(R Z4123 u127 127),Z565,Z565⟩,(R u28 (R Z1415 u27 27) 28),Z2344,Z3620⟩,⟨Z767,Z1642,Z2476,Z3816⟩⟩,⟨⟨⟨Z156,Z3953,Z156,Z156⟩,Z989,(R u101 Z1892 101),(R u120 Z2906 120)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4065,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u85 Z1170 85),Z2059,Z3424⟩,⟨⟨(R Z612 u92 92),Z4143,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1518,Z2369,Z3666⟩,⟨Z786,Z1712,(R Z2565 u58 58),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3898,(R u65 Z19 65),(R u65 Z19 65)⟩,Z813,Z1761,(R u60 Z2656 60)⟩,⟨⟨Z190,Z3979,Z190,Z190⟩,(R u21 Z1045 21),(R u101 Z1938 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z496,Z4087,Z496,Z496⟩,(R u120 Z1227 120),(R (R Z2193 u44 44) u59 59),Z3506⟩,⟨(R Z670 u69 69),Z1547,Z2395,Z3733⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3919,(R u65 Z64 65),(R u65 Z64 65)⟩,Z883,Z1818,Z2753⟩,⟨⟨Z335,(R Z4015 u127 127),Z335,Z335⟩,(R u21 Z1085 21),(R u101 Z1987 101),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z521,(R Z4107 u115 115),Z521,Z521⟩,(R u91 Z1384 91),(R (R Z2325 u105 105) u125 125),Z3570⟩,⟨Z720,(R u91 Z1596 91),(R (R Z2456 u44 44) u64 64),Z3774⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3939 u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z932 u81 81),Z1865,Z2824⟩,⟨⟨Z401,Z4036,Z401,Z401⟩,(R u21 Z1133 21),Z2042,Z3328⟩,⟨⟨Z570,(R Z4127 u107 107),Z570,Z570⟩,(R u85 Z1475 85),Z2348,Z3641⟩,⟨Z774,(R Z1653 u92 92),Z2484,Z3823⟩⟩,⟨⟨⟨Z172,Z3959,Z172,Z172⟩,Z1012,(R u101 Z1898 101),(R u120 Z2910 120)⟩,⟨⟨Z469,(R Z4069 u107 107),Z469,Z469⟩,Z1194,(R u57 Z2080 57),Z3430⟩,⟨⟨(R Z616 u92 92),(R Z4149 u115 115),(R Z616 u92 92),(R Z616 u92 92)⟩,Z1527,Z2374,Z3689⟩,⟨Z791,Z1727,(R (R Z2589 u113 113) u122 122),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3904,(R u65 Z27 65),(R u65 Z27 65)⟩,Z817,Z1770,(R u120 Z2685 120)⟩,⟨⟨Z285,Z3987,Z285,Z285⟩,(R u85 Z1060 85),Z1958,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z500,Z4091,Z500,Z500⟩,(R Z1256 u27 27),Z2262,Z3519⟩,⟨Z681,Z1557,Z2402,Z3743⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3925,(R u65 Z68 65),(R u65 Z68 65)⟩,Z902,(R Z1839 u44 44),(R Z2774 u56 56)⟩,⟨⟨(R Z348 u69 69),Z4021,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1105 85),(R u101 Z1997 101),Z3306⟩,⟨⟨Z539,(R Z4113 u127 127),Z539,Z539⟩,(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2333,Z3586⟩,⟨Z727,Z1609,(R (R Z2460 u44 44) u64 64),Z3780⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3944,(R u65 Z128 65),(R u65 Z128 65)⟩,Z946,Z1869,(R (R Z2858 u115 115) u127 127)⟩,⟨⟨Z405,(R Z4040 u107 107),Z405,Z405⟩,(R u85 Z1156 85),Z2048,Z3339⟩,⟨⟨Z595,Z4133,Z595,Z595⟩,Z1500,Z2354,Z3651⟩,⟨Z778,(R Z1658 u92 92),(R u57 Z2490 57),Z3833⟩⟩,⟨⟨⟨Z177,Z3964,Z177,Z177⟩,Z1021,(R u37 Z1907 37),(R u57 Z2925 57)⟩,⟨⟨Z475,Z4073,Z475,Z475⟩,Z1214,(R (R Z2140 u44 44) u58 58),Z3449⟩,⟨⟨Z621,Z4159,Z621,Z621⟩,Z1533,Z2378,Z3707⟩,⟨Z795,Z1734,Z2600,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3908 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,Z822,Z1782,(R (R Z2697 u115 115) u124 124)⟩,⟨⟨(R Z298 u69 69),Z3995,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1068 85),(R u37 Z1969 37),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z504,Z4099,Z504,Z504⟩,(R u28 Z1300 28),(R (R Z2272 u107 107) u124 124),Z3534⟩,⟨Z693,Z1573,(R (R Z2429 u107 107) u127 127),Z3758⟩⟩,⟨⟨⟨Z88,Z3929,Z88,Z88⟩,Z922,Z1848,(R u120 Z2791 120)⟩,⟨⟨Z353,Z4025,Z353,Z353⟩,(R u85 Z1109 85),Z2011,Z3318⟩,⟨⟨(R u91 Z546 91),(R Z4117 u115 115),(R u91 Z546 91),(R u91 Z546 91)⟩,(R u28 Z1411 28),Z2340,Z3609⟩,⟨Z741,Z1635,Z2465,Z3787⟩⟩,⟨⟨⟨Z141,Z3949,Z141,Z141⟩,Z968,(R u37 (R Z1888 u5 5) 37),(R u120 Z2900 120)⟩,⟨⟨(R u1 Z420 1),Z4044,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1166 85),(R u120 Z2054 120),Z3408⟩,⟨⟨Z602,Z4139,Z602,Z602⟩,Z1513,Z2362,Z3658⟩,⟨Z782,(R u37 (R u1 Z1677 1) 37),Z2553,Z3858⟩⟩,⟨⟨⟨Z182,Z3969,Z182,Z182⟩,Z1028,(R u37 Z1911 37),(R (R u60 (R (R (R Z3073 u44 44) u58 58) u59 59) 60) u64 64)⟩,⟨⟨Z480,Z4079,Z480,Z480⟩,(R u120 Z1218 120),Z2161,Z3471⟩,⟨Z647,Z1539,Z2383,Z3713⟩,⟨Z804,Z1750,(R Z2616 u59 59),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3895,(R u1 Z9 1),(R u1 Z9 1)⟩,Z810,Z1755,Z2650⟩,⟨⟨Z187,(R Z3974 u115 115),Z187,Z187⟩,(R Z1039 u92 92),(R u101 Z1934 101),(R u57 Z3118 57)⟩,⟨⟨Z491,(R Z4084 u107 107),Z491,Z491⟩,(R u120 Z1223 120),(R Z2169 u122 122),Z3501⟩,⟨(R Z666 u69 69),Z1544,Z2390,Z3721⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3916,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 (R u1 Z842 1) 21),(R (R Z1812 u107 107) u115 115),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z332,Z4005,Z332,Z332⟩,(R u21 Z1080 21),Z1983,Z3231⟩,⟨⟨Z512,(R Z4104 u107 107),Z512,Z512⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2299,Z3564⟩,⟨Z713,(R u91 Z1585 91),Z2437,Z3764⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3934,(R u1 Z104 1),(R u1 Z104 1)⟩,Z927,Z1859,Z2804⟩,⟨⟨Z397,Z4032,Z397,Z397⟩,Z1129,Z2029,Z3325⟩,⟨⟨Z566,(R Z4124 u107 107),Z566,Z566⟩,Z1447,Z2345,Z3632⟩,⟨Z771,Z1646,Z2477,Z3820⟩⟩,⟨⟨⟨Z159,(R Z3954 u115 115),Z159,Z159⟩,(R u28 Z991 28),(R u101 Z1894 101),(R u120 Z2907 120)⟩,⟨⟨Z459,Z4066,Z459,Z459⟩,(R u85 Z1171 85),(R u57 Z2067 57),Z3425⟩,⟨⟨Z613,Z4146,Z613,Z613⟩,Z1519,Z2371,Z3668⟩,⟨Z787,Z1723,Z2583,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3900,(R u65 Z21 65),(R u65 Z21 65)⟩,Z814,Z1762,(R u60 Z2661 60)⟩,⟨⟨Z261,(R Z3980 u127 127),Z261,Z261⟩,(R u21 Z1052 21),(R u101 Z1939 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z497,Z4088,Z497,Z497⟩,(R u120 Z1228 120),(R (R Z2194 u44 44) u59 59),Z3512⟩,⟨Z671,Z1550,Z2399,Z3735⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3920,(R u65 Z65 65),(R u65 Z65 65)⟩,Z896,Z1819,Z2770⟩,⟨⟨Z336,Z4017,Z336,Z336⟩,Z1102,(R u101 Z1988 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z525,Z4108,Z525,Z525⟩,(R u123 (R u91 Z1385 91) 123),Z2329,Z3581⟩,⟨Z721,(R Z1603 u127 127),(R Z2457 u44 44),Z3775⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3940,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z934 u81 81),Z1866,(R Z2829 u56 56)⟩,⟨⟨Z402,Z4037,Z402,Z402⟩,(R u21 Z1140 21),(R u120 Z2043 120),Z3331⟩,⟨⟨(R u28 Z577 28),(R Z4128 u107 107),(R u28 Z577 28),(R u28 Z577 28)⟩,(R u85 Z1481 85),Z2349,Z3642⟩,⟨Z775,(R Z1654 u92 92),Z2485,Z3824⟩⟩,⟨⟨⟨Z173,(R Z3960 u127 127),Z173,Z173⟩,Z1016,(R u101 Z1901 101),(R u120 Z2911 120)⟩,⟨⟨Z470,Z4070,Z470,Z470⟩,Z1196,Z2117,Z3432⟩,⟨⟨(R Z617 u92 92),(R Z4152 u115 115),(R Z617 u92 92),(R Z617 u92 92)⟩,Z1529,Z2375,Z3690⟩,⟨Z792,Z1728,(R Z2590 u113 113),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3905,(R u65 Z32 65),(R u65 Z32 65)⟩,Z819,Z1771,(R u120 Z2686 120)⟩,⟨⟨Z287,Z3989,Z287,Z287⟩,(R u85 Z1062 85),(R u37 Z1959 37),Z3200⟩,⟨⟨Z501,Z4092,Z501,Z501⟩,Z1288,Z2264,Z3521⟩,⟨Z683,Z1562,Z2406,Z3746⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3926,(R u65 Z69 65),(R u65 Z69 65)⟩,Z904,(R Z1842 u44 44),(R Z2776 u56 56)⟩,⟨⟨(R Z349 u69 69),Z4022,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1106 85),(R u101 Z1999 101),(R u120 Z3310 120)⟩,⟨⟨(R u91 Z541 91),(R Z4114 u107 107),(R u91 Z541 91),(R u91 Z541 91)⟩,(R u60 (R u28 Z1407 28) 60),Z2335,Z3598⟩,⟨Z730,(R u28 Z1612 28),(R (R Z2461 u44 44) u64 64),Z3782⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3946,(R u65 Z129 65),(R u65 Z129 65)⟩,Z955,Z1870,(R u120 Z2890 120)⟩,⟨⟨Z406,Z4041,Z406,Z406⟩,(R u85 Z1157 85),(R u120 Z2049 120),Z3341⟩,⟨⟨Z596,(R Z4134 u115 115),Z596,Z596⟩,Z1504,Z2356,Z3652⟩,⟨Z779,Z1659,Z2511,Z3835⟩⟩,⟨⟨⟨Z178,Z3966,Z178,Z178⟩,Z1022,(R u37 Z1908 37),(R u57 Z2926 57)⟩,⟨⟨Z477,Z4074,Z477,Z477⟩,(R u120 Z1215 120),(R (R Z2141 u44 44) u58 58),Z3458⟩,⟨⟨Z622,(R Z4160 u127 127),Z622,Z622⟩,Z1536,Z2379,Z3708⟩,⟨Z796,Z1735,Z2606,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3909,(R u1 Z39 1),(R u1 Z39 1)⟩,Z823,Z1785,Z2700⟩,⟨⟨Z308,(R Z3997 u107 107),Z308,Z308⟩,(R u85 Z1073 85),(R u37 Z1970 37),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z505,Z4100,Z505,Z505⟩,(R u28 Z1302 28),(R (R Z2273 u107 107) u124 124),Z3546⟩,⟨Z694,(R Z1574 u27 27),(R (R Z2431 u107 107) u127 127),Z3759⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3930 u107 107),(R u1 Z90 1),(R u1 Z90 1)⟩,Z923,Z1853,(R u120 Z2792 120)⟩,⟨⟨Z363,Z4026,Z363,Z363⟩,(R u85 Z1110 85),Z2016,Z3319⟩,⟨⟨(R u91 Z550 91),Z4118,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u60 (R u28 Z1412 28) 60),Z2341,Z3611⟩,⟨Z747,Z1636,Z2467,Z3789⟩⟩,⟨⟨⟨Z146,Z3950,Z146,Z146⟩,(R u91 Z970 91),(R u101 Z1889 101),(R u120 Z2901 120)⟩,⟨⟨Z429,Z4045,Z429,Z429⟩,(R u85 Z1167 85),Z2055,Z3412⟩,⟨⟨Z604,(R Z4140 u127 127),Z604,Z604⟩,Z1514,Z2366,Z3661⟩,⟨Z783,(R u37 (R u1 Z1678 1) 37),Z2560,Z3859⟩⟩,⟨⟨⟨Z183,Z3970,Z183,Z183⟩,Z1031,(R u37 Z1913 37),(R u57 Z3106 57)⟩,⟨⟨Z484,Z4080,Z484,Z484⟩,Z1219,(R (R Z2164 u105 105) u122 122),Z3491⟩,⟨Z648,Z1540,Z2385,Z3715⟩,⟨Z806,Z1751,(R Z2618 u59 59),Z3882⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
