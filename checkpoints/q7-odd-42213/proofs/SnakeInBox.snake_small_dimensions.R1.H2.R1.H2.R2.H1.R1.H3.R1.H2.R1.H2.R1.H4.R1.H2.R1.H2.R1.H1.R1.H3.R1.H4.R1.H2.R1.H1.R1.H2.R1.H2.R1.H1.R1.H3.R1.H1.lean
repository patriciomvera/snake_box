import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2668260 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (lf 11342766215) (lf 6375989319) (lf 110016382146554406048989228)) (node (node (lf 86321394720901) (lf 123155503644696) (lf 86321394720901) (lf 86321394720901)) (lf 1450033) (lf 990909030104334484) (lf 1859795)) (node (node (lf 6641530511650192507012) (lf 1925283) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819325107) (lf 139103053766813) (lf 141304157634800)) (node (node (lf 855771900802187406) (lf 16913031292) (lf 855771900802187406) (lf 855771900802187406)) (lf 55531042086981) (lf 59930162520133) (lf 3440961))) (node (node (node (lf 872488965) (lf 3424633) (lf 872488965) (lf 872488965)) (lf 128104447402121) (lf 53331750412361) (lf 7584210991)) (node (node (lf 82209907429036952849055752) (lf 116558702215196) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 132503030849681) (lf 123709622509781) (lf 974935)) (node (node (lf 119307280490633) (lf 11275165736) (lf 119307280490633) (lf 119307280490633)) (lf 68723839311901) (lf 1826911) (lf 3482023)) (node (node (lf 35736342732817) (lf 136353669906516) (lf 35736342732817) (lf 35736342732817)) (lf 118211393151111) (lf 15637995687) (lf 3244363))) (node (node (node (lf 13221798021) (lf 3506559) (lf 13221798021) (lf 13221798021)) (lf 3288702989) (lf 1080987069898670284) (lf 141303419363565)) (node (node (lf 14161191059) (lf 10603790366) (lf 14161191059) (lf 14161191059)) (lf 1482805) (lf 104576584825608357357961242) (lf 16846119099)) (node (node (lf 102814874558611) (lf 136351522422836) (lf 102814874558611) (lf 102814874558611)) (lf 35738356146207) (lf 1008928926708973774) (lf 3293467)) (node (node (lf 123705863938193) (lf 15772450916) (lf 123705863938193) (lf 123705863938193)) (lf 1695949) (lf 66528037642281) (lf 3424599))) (node (node (node (lf 40133315338245) (lf 15771762704) (lf 40133315338245) (lf 40133315338245)) (lf 1433647) (lf 14698569875) (lf 1007733)) (node (node (lf 86321931657363) (lf 1597475) (lf 86321931657363) (lf 86321931657363)) (lf 12752142502) (lf 53332555767837) (lf 1153060609606910140)) (node (node (lf 121508719763613) (lf 14227767363) (lf 121508719763613) (lf 121508719763613)) (lf 1597507) (lf 141302345490593) (lf 3195179)) (node (lf 99517413531813) (lf 7315628109) (lf 909419) (lf 3539297)))) (node (node (node (node (lf 9518817198302440767492) (lf 3408241) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368199) (lf 100949364644900102929432590) (lf 132507057823949)) (node (node (lf 112711552966797) (lf 131951596797976) (lf 112711552966797) (lf 112711552966797)) (lf 62125695688721) (lf 12618104422856248672326) (lf 8389599349)) (node (node (lf 47830433718291) (lf 16644333688) (lf 47830433718291) (lf 47830433718291)) (lf 1548349) (lf 139103322218701) (lf 3162371)) (node (node (lf 999903581619609742) (lf 15301640264) (lf 999903581619609742) (lf 999903581619609742)) (lf 117111747289221) (lf 107598678076773038304280612) (lf 3547567))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (lf 1044931881915957384) (lf 62127843418185) (lf 16040714415)) (node (node (lf 114909770817673) (lf 10469859356) (lf 114909770817673) (lf 114909770817673)) (lf 132503030800529) (lf 123709622509721) (lf 17181909224)) (node (node (lf 118757524668552) (lf 138549740404776) (lf 118757524668552) (lf 118757524668552)) (lf 95509714830349899919622172) (lf 6510338127) (lf 3211529)) (node (node (lf 53328528744465) (lf 14362173526) (lf 53328528744465) (lf 53328528744465)) (lf 44535120453701) (lf 130857454813350) (lf 3391821))) (node (node (node (lf 4764803079) (lf 86871082516496) (lf 4764803079) (lf 4764803079)) (lf 7315365933) (lf 1080987069898653840) (lf 132507057856721)) (node (node (lf 46730922074131) (lf 125354929586206) (lf 46730922074131) (lf 46730922074131)) (lf 3557072917) (lf 16846151899) (lf 14020088513050675347516)) (node (node (lf 837756402579759250) (lf 589888) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228243487) (lf 53332690051153) (lf 3359007)) (node (node (lf 303139) (lf 16107044971) (lf 303139) (lf 303139)) (lf 1695939) (lf 16175145189) (lf 3359067))) (node (node (node (lf 40134926082057) (lf 85772107743256) (lf 40134926082057) (lf 40134926082057)) (lf 3154436111) (lf 51132995510293) (lf 974931)) (node (node (lf 117108525670547) (lf 1335368) (lf 117108525670547) (lf 117108525670547)) (lf 3557105689) (lf 68725718556749) (lf 8255299679)) (node (node (lf 8117414157133615939732) (lf 15033172035) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 811075) (lf 141302345474209) (lf 3326251)) (node (lf 125905424130181) (lf 14832771277) (lf 1958123) (lf 3391845)))) (node (node (node (node (lf 1597573) (lf 3506545) (lf 1597573) (lf 1597573)) (lf 3288670217) (lf 14027448463) (lf 139104127590605)) (node (node (lf 87420906365063) (lf 10469269532) (lf 87420906365063) (lf 87420906365063)) (lf 62126769446957) (lf 12618104422856248573974) (lf 8389566565)) (node (node (lf 47830836371463) (lf 11274813480) (lf 47830836371463) (lf 47830836371463)) (lf 33539064504349) (lf 121510330736797) (lf 3227907)) (node (node (lf 53328528793629) (lf 16643981384) (lf 53328528793629) (lf 53328528793629)) (lf 1026932878448541828) (lf 128108474179749) (lf 3375433))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (lf 1433773) (lf 62127843385361) (lf 62129856913457)) (node (node (lf 7674638256168252833928) (lf 138548935098396) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1466419) (lf 136903762026649) (lf 2056315)) (node (node (lf 17044376608787) (lf 12080185396) (lf 17044376608787) (lf 17044376608787)) (lf 103915996946589) (lf 6376054863) (lf 3522833)) (node (node (lf 88521357631641) (lf 138552827412566) (lf 88521357631641) (lf 88521357631641)) (lf 12101532530700077023300) (lf 1908841) (lf 3375445))) (node (node (node (lf 13355786375) (lf 9664200720) (lf 13355786375) (lf 13355786375)) (lf 15906250925) (lf 5704933395) (lf 141303419117745)) (node (node (lf 46731190542357) (lf 138549069316126) (lf 46731190542357) (lf 46731190542357)) (lf 99517749035156) (lf 53332555817045) (lf 141304224768221)) (node (node (lf 85837127663781805736280084) (lf 15301640256) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4362592317) (lf 1585320401457348688) (lf 3326241)) (node (node (lf 1368227) (lf 16912449643) (lf 1368227) (lf 1368227)) (lf 1925339) (lf 16175145129) (lf 3342685))) (node (node (node (lf 92919001325703) (lf 92369177608216) (lf 92919001325703) (lf 92919001325703)) (lf 12819243183) (lf 12544308434414017740820) (lf 1007667)) (node (node (lf 117108525703317) (lf 14362632278) (lf 117108525703317) (lf 117108525703317)) (lf 8120705065) (lf 105180088500219139439820828) (lf 1720442135784570942)) (node (node (lf 34636831121431) (lf 1925187) (lf 34636831121431) (lf 34636831121431)) (lf 1859779) (lf 8302034753247350751392) (lf 3424565)) (node (lf 6641602578041397330052) (lf 15906480325) (lf 68727060930661) (lf 3539301)))) (node (node (node (node (lf 1335443) (lf 3506547) (lf 1335443) (lf 1335443)) (lf 97318121824421) (lf 16040845519) (lf 9298240007368015970476)) (node (node (lf 113810124955783) (lf 10469507100) (lf 113810124955783) (lf 113810124955783)) (lf 62125695639569) (lf 122060287959250) (lf 7852564533)) (node (node (lf 1677910037) (lf 116559507521576) (lf 1677910037) (lf 1677910037)) (lf 35738221977629) (lf 8265136760400524181660) (lf 3326211)) (node (node (lf 53328528793617) (lf 125358553464916) (lf 53328528793617) (lf 53328528793617)) (lf 47833655336967) (lf 1044961022799544484) (lf 3490121))) (node (node (node (lf 10000375941) (lf 3359103) (lf 10000375941) (lf 10000375941)) (lf 1925295) (lf 123709085573265) (lf 13577312605488510992432)) (node (node (lf 3422740499) (lf 98966650126366) (lf 3422740499) (lf 3422740499)) (lf 12148170899) (lf 1117012018962530456) (lf 1007707)) (node (node (lf 10404369013426366930962) (lf 125356405981236) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 851282596235411612) (lf 123710025162959) (lf 3326231)) (node (node (lf 123705863954585) (lf 131956428636256) (lf 123705863954585) (lf 123705863954585)) (lf 12101532530700077006856) (lf 66527500738633) (lf 3490133))) (node (node (node (lf 891803995215036551) (lf 116557896908816) (lf 891803995215036551) (lf 891803995215036551)) (lf 12684992653) (lf 14698586323) (lf 9445818464107209818288)) (node (node (lf 46731190509573) (lf 12080930868) (lf 46731190509573) (lf 46731190509573)) (lf 12752142502) (lf 51133398294557) (lf 141304224653501)) (node (node (lf 121506840682651) (lf 16643981376) (lf 121506840682651) (lf 121506840682651)) (lf 4362575921) (lf 1585320401457250336) (lf 3424553)) (node (node (lf 55528894308389) (lf 138555109113976) (lf 55528894308389) (lf 55528894308389)) (lf 6241787981) (lf 136904835899561) (lf 3440993))) (node (node (node (lf 756683911430455428) (lf 13087473688) (lf 756683911430455428) (lf 756683911430455428)) (lf 16040452263) (lf 121510599237781) (lf 111830139851395718072385586)) (node (node (lf 99516339626117) (lf 15302156388) (lf 99516339626117) (lf 99516339626117)) (lf 12819341499) (lf 139103322218715) (lf 141304224751857)) (node (node (lf 86441664369572614550798350) (lf 16107724912) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 42336097181701) (lf 1859683) (lf 3326269)) (node (lf 1368103) (lf 1695823) (lf 68727060930605) (lf 3309933))))) (node (node (node (node (node (lf 155655) (lf 3309935) (lf 155655) (lf 155655)) (lf 1384615) (lf 7449731143) (lf 110016824881924623630434348)) (node (node (lf 95118293082253) (lf 125354526933016) (lf 95118293082253) (lf 95118293082253)) (lf 35737416622121) (lf 990910679573102740) (lf 1859763)) (node (node (lf 7822122132367603810436) (lf 16107044899) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819325083) (lf 123709890928845) (lf 141304157634784)) (node (node (lf 999887088878043278) (lf 14227767368) (lf 999887088878043278) (lf 999887088878043278)) (lf 55531042021381) (lf 55531981545509) (lf 3473729))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (lf 792726454291169416) (lf 62127843434569) (lf 13503521126143666798638)) (node (node (lf 114908697059469) (lf 117658213859356) (lf 114908697059469) (lf 114908697059469)) (lf 97318390276241) (lf 136903762043093) (lf 2039929)) (node (node (lf 87971199090824) (lf 15771959336) (lf 87971199090824) (lf 87971199090824)) (lf 68723570810925) (lf 6510338139) (lf 3514795)) (node (node (lf 53328528777233) (lf 138552693194836) (lf 53328528777233) (lf 53328528777233)) (lf 13893165191) (lf 15235342503) (lf 3260747))) (node (node (node (lf 7231862348606289805445) (lf 3539327) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315267629) (lf 1008921229322190992) (lf 132507192107185)) (node (node (lf 14161240211) (lf 116558836432926) (lf 14161240211) (lf 14161240211)) (lf 3557187621) (lf 14967087323) (lf 1135045110511911098)) (node (node (lf 120407060603027) (lf 138550545711156) (lf 120407060603027) (lf 120407060603027)) (lf 4362592303) (lf 1008928926708908190) (lf 3326235)) (node (node (lf 123705863905425) (lf 131956697071716) (lf 123705863905425) (lf 123705863905425)) (lf 1679555) (lf 62129453998121) (lf 3473751))) (node (node (node (lf 40134925950981) (lf 131951059927056) (lf 40134925950981) (lf 40134925950981)) (lf 4228259887) (lf 8043744303020015894674) (lf 958547)) (node (node (lf 99516071190675) (lf 1335363) (lf 99516071190675) (lf 99516071190675)) (lf 4362510377) (lf 68725987057741) (lf 1153060609606779068)) (node (node (lf 121508719730829) (lf 14228676692) (lf 121508719730829) (lf 121508719730829)) (lf 565315) (lf 123709890961617) (lf 3244331)) (node (lf 125905692598437) (lf 7315496973) (lf 876643) (lf 3309923)))) (node (node (node (node (lf 1106053) (lf 3441009) (lf 1106053) (lf 1106053)) (lf 1384489) (lf 14027448519) (lf 132507057823917)) (node (node (lf 918828892453707908) (lf 136349643374616) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416605737) (lf 12617996332616565440534) (lf 8121131109)) (node (node (lf 47830836387863) (lf 16912449571) (lf 47830836387863) (lf 47830836387863)) (lf 35738222026805) (lf 123709890863261) (lf 3187075)) (node (node (lf 999903581552459918) (lf 876616) (lf 999903581552459918) (lf 999903581552459918)) (lf 125907840311429) (lf 107598678058756990325784612) (lf 3227973))) (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (lf 1044931881915941000) (lf 62128917192781) (lf 1080995317913600174)) (node (node (lf 6493974569610265067656) (lf 15771861020) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 797232803100295312) (lf 136903762043033) (lf 17181909208)) (node (node (lf 118757994471560) (lf 12080119860) (lf 118757994471560) (lf 118757994471560)) (lf 103916399665309) (lf 6510338079) (lf 3178765)) (node (node (lf 53330676293657) (lf 15772336214) (lf 53330676293657) (lf 53330676293657)) (lf 40136939708425) (lf 127558517047462) (lf 3359055))) (node (node (node (lf 1543626759) (lf 10939924496) (lf 1543626759) (lf 1543626759)) (lf 7315234829) (lf 1728595) (lf 141303419347121)) (node (node (lf 29139004465171) (lf 15771877406) (lf 29139004465171) (lf 29139004465171)) (lf 93091568025196665124454420) (lf 14967070875) (lf 14020088513050675216444)) (node (node (lf 981886983818403986) (lf 14227767360) (lf 981886983818403986) (lf 981886983818403986)) (lf 12819325087) (lf 53332690051105) (lf 3408159)) (node (node (lf 417827) (lf 16108052592) (lf 417827) (lf 417827)) (lf 1794255) (lf 16712016101) (lf 3440987))) (node (node (node (lf 79790579942186610048679940) (lf 86871619387416) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7449600047) (lf 12544308438262509879364) (lf 974899)) (node (node (lf 117110136283283) (lf 14227767331) (lf 117110136283283) (lf 117110136283283)) (lf 8120606761) (lf 51132995575837) (lf 7986864223)) (node (node (lf 8117414157133615939724) (lf 15033983072) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1614019) (lf 141302345441489) (lf 3326257)) (node (lf 99517413499013) (lf 15906513101) (lf 1925347) (lf 3424613)))) (node (node (node (node (lf 1204359) (lf 3359091) (lf 1204359) (lf 1204359)) (lf 7046832169) (lf 14966972615) (lf 139104127590573)) (node (node (lf 96217938927759) (lf 10940022812) (lf 96217938927759) (lf 96217938927759)) (lf 62125695672337) (lf 119311441748167) (lf 8389566549)) (node (node (lf 10256524826167014998022) (lf 11274838056) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 68723570860085) (lf 139103053717661) (lf 3252619)) (node (node (lf 35736342749209) (lf 16912449608) (lf 35736342749209) (lf 35736342749209)) (lf 1026937276495052932) (lf 130307497435301) (lf 3408201))) (node (node (node (lf 10000343173) (lf 3441021) (lf 10000343173) (lf 10000343173)) (lf 1532077) (lf 62128917192721) (lf 62129856716849)) (node (node (lf 1204243) (lf 10603487262) (lf 1204243) (lf 1204243)) (lf 3557187603) (lf 136904298930329) (lf 1024123)) (node (node (lf 32437673631771) (lf 116560312827956) (lf 32437673631771) (lf 32437673631771)) (lf 139100905971885) (lf 52232641437727) (lf 3178773)) (node (node (lf 88521357631633) (lf 125359358771296) (lf 88521357631633) (lf 88521357631633)) (lf 12101424440460528091144) (lf 66528037642341) (lf 3391829))) (node (node (node (lf 11208351879) (lf 9664225296) (lf 11208351879) (lf 11208351879)) (lf 12684992677) (lf 6107619411) (lf 9445818464107210014928)) (node (node (lf 46730922074117) (lf 11274616867) (lf 46730922074117) (lf 46730922074117)) (lf 846776247694688404) (lf 68725987057755) (lf 141304224768189)) (node (node (lf 85837127663781805736230924) (lf 876608) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738356260897) (lf 12986944728738600452128) (lf 3178789)) (node (node (lf 1466531) (lf 16913358972) (lf 1466531) (lf 1466531)) (lf 1053962173398220994) (lf 16712016041) (lf 3318163))) (node (node (node (lf 84122371432581) (lf 98966247473176) (lf 84122371432581) (lf 84122371432581)) (lf 16040468655) (lf 102762974726246480931749908) (lf 811091)) (node (node (lf 99516071190661) (lf 15033172003) (lf 99516071190661) (lf 99516071190661)) (lf 8120705049) (lf 105181121531399715726917660) (lf 1720442135784439870)) (node (node (lf 52229017165847) (lf 1597547) (lf 52229017165847) (lf 52229017165847)) (lf 1613893) (lf 9445746397716005191840) (lf 3473717)) (node (lf 8412526040113757855906) (lf 15906611405) (lf 62129722662989) (lf 3260777)))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (lf 92919941079177) (lf 16040714383) (lf 9298226494919463764140)) (node (node (lf 927837190414786694) (lf 10469531676) (lf 927837190414786694) (lf 927837190414786694)) (lf 62126769446929) (lf 118761685926086) (lf 7852433461)) (node (node (lf 1677910025) (lf 117659019165736) (lf 1677910025) (lf 1677910025)) (lf 68723839311925) (lf 9298167940976811344028) (lf 3350935)) (node (node (lf 53330676293663) (lf 14227955796) (lf 53330676293663) (lf 53330676293663)) (lf 12027628456416746422278) (lf 1062975421309026468) (lf 3539273))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (lf 1532067) (lf 132505178595473) (lf 13577312605488510795824)) (node (node (lf 5570224147) (lf 10603724830) (lf 5570224147) (lf 5570224147)) (lf 1532083) (lf 1117015867454554264) (lf 1007675)) (node (node (lf 87421711769747) (lf 12080472116) (lf 87421711769747) (lf 87421711769747)) (lf 1135011022429847708) (lf 123710025162911) (lf 3162395)) (node (node (lf 123705863954577) (lf 136354475212896) (lf 123705863954577) (lf 123705863954577)) (lf 647245) (lf 66527500738601) (lf 3539285))) (node (node (node (lf 1122313) (lf 117657408552976) (lf 1122313) (lf 1122313)) (lf 15906349229) (lf 14295916691) (lf 9445818464106941382832)) (node (node (lf 46732801187861) (lf 524323) (lf 46732801187861) (lf 46732801187861)) (lf 1556658) (lf 68725718605853) (lf 141304224522429)) (node (node (lf 121508719730843) (lf 16912449600) (lf 121508719730843) (lf 121508719730843)) (lf 4362575905) (lf 1585320401323032608) (lf 3457321)) (node (lf 55528894341157) (lf 7315529805) (lf 136905372803241) (lf 3473761))) (node (node (node (lf 756688309476966532) (lf 10201137176) (lf 756688309476966532) (lf 756688309476966532)) (lf 12819226767) (lf 990910679573217476) (lf 2056419)) (node (node (lf 117108525670533) (lf 876579) (lf 117108525670533) (lf 117108525670533)) (lf 12685107379) (lf 123709890977949) (lf 141304224751841)) (node (node (lf 86441664369572614550765582) (lf 16643981379) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 55531042054213) (lf 13060772240729089523746) (lf 3350935)) (node (lf 11745435815) (lf 5436465223) (lf 62129722466349) (lf 3342701))))) (node (node (node (node (node (lf 286727) (lf 3342703) (lf 286727) (lf 286727)) (lf 11342766215) (lf 5302181903) (lf 110016824868412175078228012)) (node (node (lf 112710479126669) (lf 10201423896) (lf 112710479126669) (lf 112710479126669)) (lf 62125695688745) (lf 1761367) (lf 1728691)) (node (node (lf 7822230220957683957892) (lf 16107462768) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16845889723) (lf 139103322218709) (lf 141304157569248)) (node (node (lf 999903581619609754) (lf 14362001480) (lf 999903581619609754) (lf 999903581619609754)) (lf 97926681079912863791333380) (lf 59930162274341) (lf 3506497))) (node (node (node (lf 4630585349) (lf 3473785) (lf 4630585349) (lf 4630585349)) (lf 1044931881915957412) (lf 62128917192783) (lf 16175194319)) (node (node (lf 114908697059465) (lf 123155772080156) (lf 114908697059465) (lf 114908697059465)) (lf 132503030833321) (lf 119311441764505) (lf 1693419988264583272)) (node (node (lf 972865490711117960) (lf 131952670539816) (lf 972865490711117960) (lf 972865490711117960)) (lf 68723570810909) (lf 6510338135) (lf 3547567)) (node (node (lf 53330676293661) (lf 123159664394326) (lf 53330676293661) (lf 53330676293661)) (lf 14430036103) (lf 16040648871) (lf 3293515))) (node (node (node (lf 1105927) (lf 83572547584016) (lf 1105927) (lf 1105927)) (lf 3020201997) (lf 1080978823360118928) (lf 141303419363537)) (node (node (lf 945853788618653843) (lf 117658348077086) (lf 945853788618653843) (lf 945853788618653843)) (lf 33538661834773) (lf 14832853203) (lf 2072701)) (node (node (lf 102815008776339) (lf 548928) (lf 102815008776339) (lf 102815008776339)) (lf 4362592287) (lf 1008928926440472734) (lf 3440925)) (node (node (lf 1008894837821505680) (lf 136354743648356) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1794253) (lf 66527500509225) (lf 3490135))) (node (node (node (lf 40133852274697) (lf 136349106503696) (lf 40133852274697) (lf 40133852274697)) (lf 3288719375) (lf 1744981) (lf 1007735)) (node (node (lf 117108257235091) (lf 1597603) (lf 117108257235091) (lf 117108257235091)) (lf 4362510361) (lf 53332555702301) (lf 1139548160517701820)) (node (node (lf 6936696433977169445004) (lf 14362001475) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 581699) (lf 141302345474265) (lf 3260715)) (node (lf 99517145063557) (lf 100344827939109294114897932) (lf 1007723) (lf 3342691)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (lf 3288670245) (lf 14966989007) (lf 139104396091597)) (node (node (lf 17043571204103) (lf 138548666662936) (lf 17043571204103) (lf 17043571204103)) (lf 62125695672361) (lf 12618104422856248672278) (lf 8121131093)) (node (node (lf 47830433718279) (lf 16912769148) (lf 47830433718279) (lf 47830433718279)) (lf 35738222026781) (lf 139103322218653) (lf 3195139)) (node (node (lf 1318945) (lf 1925192) (lf 1318945) (lf 1318945)) (lf 125908377182341) (lf 107598678076771388835266596) (lf 3211591))) (node (node (node (lf 4630683653) (lf 3375485) (lf 4630683653) (lf 4630683653)) (lf 483375) (lf 62128917192777) (lf 1974385)) (node (node (lf 7674638247921714299016) (lf 131951865233436) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1080961229026328744) (lf 136904298930389) (lf 16712007896)) (node (node (lf 972865490711117960) (lf 12080144436) (lf 972865490711117960) (lf 972865490711117960)) (lf 139100906021045) (lf 6376087639) (lf 3244303)) (node (node (lf 53330676293649) (lf 131955757547606) (lf 53330676293649) (lf 53330676293649)) (lf 57729796874311) (lf 130857454583974) (lf 3178833))) (node (node (node (lf 4764917767) (lf 92368640737296) (lf 4764917767) (lf 4764917767)) (lf 11879686309) (lf 5839167571) (lf 132507057660081)) (node (node (lf 46731190509587) (lf 131951999451166) (lf 46731190509587) (lf 46731190509587)) (lf 103366241173668) (lf 9224371956933029675162) (lf 14020088513050138345532)) (node (node (lf 1286173) (lf 14362001472) (lf 1286173) (lf 1286173)) (lf 12819226783) (lf 53332689952801) (lf 3440927)) (node (node (lf 811043) (lf 16643981419) (lf 811043) (lf 811043)) (lf 1925327) (lf 15638241449) (lf 3178845))) (node (node (node (lf 84122371432583) (lf 10200834072) (lf 84122371432583) (lf 84122371432583)) (lf 7449468943) (lf 12544200348022960848916) (lf 1007715)) (node (node (lf 86321931657349) (lf 14228414548) (lf 86321931657349) (lf 86321931657349)) (lf 8120606745) (lf 68725718556701) (lf 7449862207)) (node (node (lf 8117414157133615890572) (lf 15301640259) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1630403) (lf 141302345441441) (lf 3375413)) (node (lf 125906229502117) (lf 14027432077) (lf 2056427) (lf 3457381)))) (node (node (node (node (lf 1335431) (lf 3391859) (lf 1335431) (lf 1335431)) (lf 7046766601) (lf 16040714439) (lf 139104127393965)) (node (node (lf 113810124972175) (lf 92369446043676) (lf 113810124972175) (lf 113810124972175)) (lf 35737416572945) (lf 122610110881991) (lf 8389566517)) (node (node (lf 10256777027746147745798) (lf 13087604776) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 68723570860061) (lf 139103053652125) (lf 3260675)) (node (node (lf 53328528793625) (lf 117661971955796) (lf 53328528793625) (lf 53328528793625)) (lf 1630279) (lf 1062977070778040516) (lf 3424585))) (node (node (node (lf 11074084997) (lf 3473789) (lf 11074084997) (lf 11074084997)) (lf 1925293) (lf 101553901283135817486237712) (lf 62129722499121)) (node (node (lf 1543675923) (lf 10940039198) (lf 1543675923) (lf 1543675923)) (lf 1482931) (lf 1117015867454570708) (lf 8389615707)) (node (node (lf 50029859676187) (lf 117659824472116) (lf 50029859676187) (lf 50029859676187)) (lf 139100905971869) (lf 6376054815) (lf 3211543)) (node (node (lf 123705863954589) (lf 15033262176) (lf 123705863954589) (lf 123705863954589)) (lf 12101532526851584983048) (lf 62129454227529) (lf 3424597))) (node (node (node (lf 13355835527) (lf 13087408144) (lf 13355835527) (lf 13355835527)) (lf 11611185293) (lf 5839151123) (lf 9445818464107210014896)) (node (node (lf 46732801155093) (lf 11275624488) (lf 46732801155093) (lf 46732801155093)) (lf 103366241058964) (lf 53332555816989) (lf 139105067180221)) (node (node (lf 88521223397525) (lf 1925184) (lf 88521223397525) (lf 88521223397525)) (lf 4362592289) (lf 1585320401457348640) (lf 3375401)) (node (node (lf 1859747) (lf 136355548954736) (lf 1859747) (lf 1859747)) (lf 1679437) (lf 136905372803301) (lf 3375457))) (node (node (node (lf 92919001325701) (lf 10201071640) (lf 92919001325701) (lf 92919001325701)) (lf 12819226791) (lf 12544308438262509764628) (lf 811059)) (node (node (lf 117108257235077) (lf 15033720928) (lf 117108257235077) (lf 117108257235077)) (lf 8120508441) (lf 105181121517887267174711324) (lf 1720442135247568958)) (node (node (lf 34636696870935) (lf 1925315) (lf 34636696870935) (lf 34636696870935)) (lf 46734412161093) (lf 9445746397716005126304) (lf 3506485)) (node (lf 8412490009117514285188) (lf 15906480269) (lf 62129722662957) (lf 3178861)))) (node (node (node (node (lf 873787397950718084) (lf 3375481) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318121824393) (lf 8781650092566125265038) (lf 1957999)) (node (node (lf 927837191354310790) (lf 13087506460) (lf 927837191354310790) (lf 927837191354310790)) (lf 91882494582086001678942224) (lf 122060287959238) (lf 991351)) (node (node (lf 88520954912905) (lf 123156577386536) (lf 88520954912905) (lf 88520954912905)) (lf 35738221912093) (lf 9298167940976811278492) (lf 3416479)) (node (node (lf 35736342732825) (lf 15772319828) (lf 35736342732825) (lf 35736342732825)) (lf 12027664488512300269574) (lf 1062977070777794724) (lf 3162443))) (node (node (node (lf 11074183301) (lf 3408255) (lf 11074183301) (lf 11074183301)) (lf 1053944579064430754) (lf 132506252353741) (lf 13577312605488242360368)) (node (node (lf 10403094675) (lf 10603749406) (lf 10403094675) (lf 10403094675)) (lf 1466515) (lf 1794139) (lf 16980599003)) (node (node (lf 102815008792731) (lf 15772057652) (lf 102815008792731) (lf 102815008792731)) (lf 1564735) (lf 122610245099679) (lf 3244315)) (node (node (lf 88521223381137) (lf 138553498501216) (lf 88521223381137) (lf 88521223381137)) (lf 745551) (lf 57731139051561) (lf 3359063))) (node (node (node (lf 40133315338247) (lf 123154966773776) (lf 40133315338247) (lf 40133315338247)) (lf 15906218125) (lf 14698602707) (lf 9445818463007429755056)) (node (node (lf 46732801122309) (lf 1335360) (lf 46732801122309) (lf 46732801122309)) (lf 1458342) (lf 53332555767885) (lf 139104127525053)) (node (node (lf 103914654638229) (lf 589891) (lf 103914654638229) (lf 103914654638229)) (lf 4362477601) (lf 123710025212121) (lf 3506473)) (node (lf 55528894275589) (lf 6241755205) (lf 1117024664621449384) (lf 3490145))) (node (node (node (lf 42333143965709) (lf 116558433779736) (lf 42333143965709) (lf 42333143965709)) (lf 16040583343) (lf 990910679573217428) (lf 2056403)) (node (node (lf 117110136348821) (lf 1925155) (lf 117110136348821) (lf 117110136348821)) (lf 12685107355) (lf 139103053766869) (lf 141304224686305)) (node (node (lf 105014166282383) (lf 16644595832) (lf 105014166282383) (lf 105014166282383)) (lf 46734143692805) (lf 1876195) (lf 3375425)) (node (lf 96218610196615) (lf 6376005711) (lf 68726792429645) (lf 3211631))))) (node (node (node (node (node (lf 286739) (lf 3375473) (lf 286739) (lf 286739)) (lf 1433767) (lf 7449731087) (lf 139104396091621)) (node (node (lf 112711552835717) (lf 15771828248) (lf 112711552835717) (lf 112711552835717)) (lf 62126769446959) (lf 52232641372183) (lf 137454121795762)) (node (node (lf 7822230220957885309060) (lf 16643981347) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 9224227824150620029082) (lf 123709890928797) (lf 141303889133792)) (node (node (lf 8191210140627843104910) (lf 15033172040) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 125908377247941) (lf 107598678076773038304280644) (lf 3522881))) (node (node (node (lf 2483134469) (lf 3506553) (lf 2483134469) (lf 2483134469)) (lf 1044928033423917192) (lf 53331750395977) (lf 16175194287)) (node (node (lf 114910844559503) (lf 125354795368476) (lf 114910844559503) (lf 114910844559503)) (lf 132503030833297) (lf 136904298930391) (lf 141303956185305)) (node (node (lf 118757994471572) (lf 136350717116456) (lf 118757994471572) (lf 118757994471572)) (lf 68723570745373) (lf 53332690001951) (lf 3383707)) (node (node (lf 35736342700049) (lf 125358687682646) (lf 35736342700049) (lf 35736342700049)) (lf 963883583311200390) (lf 130857454813382) (lf 3342667))) (node (node (node (lf 1543577607) (lf 85771570872336) (lf 1543577607) (lf 1543577607)) (lf 7315234853) (lf 1080987069898670224) (lf 141303419363505)) (node (node (lf 1220629) (lf 123155906297886) (lf 1220629) (lf 1220629)) (lf 4094074901) (lf 14832853147) (lf 14020088513050675347548)) (node (node (lf 120407194820755) (lf 1597504) (lf 120407194820755) (lf 120407194820755)) (lf 4228341791) (lf 1843297) (lf 3522845)) (node (node (lf 1335331) (lf 138553766936676) (lf 1335331) (lf 1335331)) (lf 1925325) (lf 13282196226605860028456) (lf 3539287))) (node (node (node (lf 40134926016521) (lf 138548129792016) (lf 40134926016521) (lf 40134926016521)) (lf 7449485359) (lf 51132995625029) (lf 974947)) (node (node (lf 99516339626131) (lf 589859) (lf 99516339626131) (lf 99516339626131)) (lf 8120705077) (lf 68725987057693) (lf 1153060608667254972)) (node (node (lf 8117288054694580748428) (lf 14362894422) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 680003) (lf 141302345474257) (lf 3309867)) (node (lf 125906229469349) (lf 14027432133) (lf 1941739) (lf 3375461)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (lf 2751766537) (lf 16040730831) (lf 139104396091565)) (node (node (lf 9961593105863934074886) (lf 86871887822876) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 35737416605713) (lf 12618104419007622332438) (lf 8121131061)) (node (node (lf 47830836371475) (lf 98967321215016) (lf 47830836371475) (lf 47830836371475)) (lf 68723839311931) (lf 139103053717709) (lf 3219847)) (node (node (lf 35736342749213) (lf 16107044936) (lf 35736342749213) (lf 35736342749213)) (lf 954875284410613892) (lf 107598678076773038304034852) (lf 3227975))) (node (node (node (lf 4630814725) (lf 3391869) (lf 4630814725) (lf 4630814725)) (lf 10994736881380318609442) (lf 53331750363153) (lf 62129856946257)) (node (node (lf 7674638256168252850312) (lf 136349911810076) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1080961229026328720) (lf 123709622493337) (lf 140754200363224)) (node (node (lf 1269787) (lf 13087703092) (lf 1269787) (lf 1269787)) (lf 139100906021021) (lf 52232909938719) (lf 3440913)) (node (node (lf 87045020344130017658339344) (lf 136353804124246) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 44535120437257) (lf 130857051930790) (lf 3293521))) (node (node (node (lf 11208302727) (lf 98965710602256) (lf 11208302727) (lf 11208302727)) (lf 12685025453) (lf 6107603027) (lf 141303419314385)) (node (node (lf 46732801122323) (lf 136350046027806) (lf 46732801122323) (lf 46732801122323)) (lf 103366241173652) (lf 1810525) (lf 14020088509751603462204)) (node (node (lf 51129237069845) (lf 15033172032) (lf 51129237069845) (lf 51129237069845)) (lf 105015844126878) (lf 53332555735073) (lf 3522847)) (node (node (lf 1351843) (lf 16644923512) (lf 1351843) (lf 1351843)) (lf 1794243) (lf 16712081641) (lf 3277149))) (node (node (node (lf 92918464454791) (lf 10939990040) (lf 92918464454791) (lf 92918464454791)) (lf 11879702695) (lf 12544308438262509879316) (lf 1007699)) (node (node (lf 99516339658901) (lf 14362001443) (lf 99516339658901) (lf 99516339658901)) (lf 4362412057) (lf 68725718491165) (lf 1720442135784570974)) (node (node (lf 1302559) (lf 15302418532) (lf 1302559) (lf 1302559)) (lf 1728707) (lf 9445746397716005191888) (lf 3391797)) (node (lf 125906229436549) (lf 14832738501) (lf 1941613) (lf 3506533)))) (node (node (node (node (lf 1597575) (lf 3424627) (lf 1597575) (lf 1597575)) (lf 89464347790445215167578120) (lf 13893165199) (lf 8855504637150434525356)) (node (node (lf 96217938911367) (lf 98966515908636) (lf 96217938911367) (lf 96217938911367)) (lf 62126769446953) (lf 999917878962176198) (lf 7852564565)) (node (node (lf 1253401) (lf 11274879016) (lf 1253401) (lf 1253401)) (lf 35738221977645) (lf 9298167940976811344076) (lf 3293443)) (node (node (lf 35736342749201) (lf 123159530176596) (lf 35736342749201) (lf 35736342749201)) (lf 47834058006599) (lf 1062977070778040484) (lf 3457353))) (node (node (node (lf 13221568645) (lf 3506557) (lf 13221568645) (lf 13221568645)) (lf 1532079) (lf 132506252353743) (lf 13577312605488510992464)) (node (node (lf 1812111379) (lf 92369580261406) (lf 1812111379) (lf 1812111379)) (lf 12550840499) (lf 1008925627905638552) (lf 8389615675)) (node (node (lf 50029725442067) (lf 123157382692916) (lf 50029725442067) (lf 50029725442067)) (lf 139100905906333) (lf 123710025195735) (lf 3277079)) (node (node (lf 88521357598865) (lf 15772418144) (lf 88521357598865) (lf 88521357598865)) (lf 12101532530700077023240) (lf 62129454227497) (lf 3473749))) (node (node (node (lf 13356032135) (lf 9664266256) (lf 13356032135) (lf 13356032135)) (lf 15906218149) (lf 14430150867) (lf 8892402629997261095088)) (node (node (lf 29139004465157) (lf 12080021539) (lf 29139004465157) (lf 29139004465157)) (lf 12819259559) (lf 68725718605909) (lf 141304224653533)) (node (node (lf 88521223397517) (lf 16107044928) (lf 88521223397517) (lf 88521223397517)) (lf 35738356162593) (lf 12986944728738600452128) (lf 3408169)) (node (node (lf 1351717) (lf 138554572243056) (lf 1351717) (lf 1351717)) (lf 5436448837) (lf 132506789388457) (lf 3408225))) (node (node (node (lf 92919001391241) (lf 10201096216) (lf 92919001391241) (lf 92919001391241)) (lf 11745419407) (lf 117112149942421) (lf 679987)) (node (node (lf 117110136316053) (lf 15301640227) (lf 117110136316053) (lf 117110136316053)) (lf 4228358203) (lf 123709890978005) (lf 1720439936224313406)) (node (node (lf 86441664369572614550798358) (lf 16107044931) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 55530505183301) (lf 9445746397715736690848) (lf 3522869)) (node (lf 8412526040113556504708) (lf 8707854109071898083468) (lf 68727060930637) (lf 3195245)))) (node (node (node (node (lf 1089541) (lf 3408249) (lf 1089541) (lf 1089541)) (lf 128104984289447) (lf 1712209) (lf 7584211023)) (node (node (lf 82209907429036952849072136) (lf 10469572636) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 132503030849705) (lf 122060220809414) (lf 8121147479)) (node (node (lf 119307817394325) (lf 125355600674856) (lf 119307817394325) (lf 119307817394325)) (lf 68723839311917) (lf 9298167940976408625308) (lf 3449251)) (node (node (lf 53328528777241) (lf 131955623329876) (lf 53328528777241) (lf 53328528777241)) (lf 14430101703) (lf 15638225063) (lf 3195211))) (node (node (node (lf 13221666949) (lf 3441023) (lf 13221666949) (lf 13221666949)) (lf 1417261) (lf 132506252353681) (lf 13577312604388730732592)) (node (node (lf 12013707411) (lf 13087522846) (lf 12013707411) (lf 12013707411)) (lf 12550824083) (lf 6376104027) (lf 16980598971)) (node (node (lf 120407194837147) (lf 131953475846196) (lf 120407194837147) (lf 120407194837147)) (lf 4362592315) (lf 122609976598687) (lf 3277083)) (node (node (lf 123705863938201) (lf 15301697636) (lf 123705863938201) (lf 123705863938201)) (lf 12175328519692063703106) (lf 66528037642313) (lf 3408215))) (node (node (node (lf 40134925950983) (lf 125353990062096) (lf 40134925950983) (lf 40134925950983)) (lf 8707709976289488437388) (lf 14430134419) (lf 974965)) (node (node (lf 83417800140907063963435012) (lf 548899) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1556646) (lf 68725987057749) (lf 1153060609606910172)) (node (node (lf 103914654638221) (lf 1597512) (lf 103914654638221) (lf 103914654638221)) (lf 11806208975238779502624) (lf 123710025179345) (lf 3522857)) (node (lf 88253503491431971867082756) (lf 7315497029) (lf 893035) (lf 3514795))) (node (node (node (lf 9887797121271134789636) (lf 117657945423896) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 16040452239) (lf 972894631594852500) (lf 2056371)) (node (node (lf 117110136283269) (lf 1335403) (lf 117110136283269) (lf 117110136283269)) (lf 16845873339) (lf 121510733455517) (lf 141303956250849)) (node (node (lf 122608365609119) (lf 16912449603) (lf 122608365609119) (lf 122608365609119)) (lf 55530236715013) (lf 1876069) (lf 3408193)) (node (lf 11745435815) (lf 7449747535) (lf 68726792429613) (lf 3244399))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x276e03680730039 0x3e40f5833105a9 0x277e15a82da93bb 0x278607c81e505a9) (w 0x12324f1c6b30de5 0x19bc23549e5889a 0x1c8441987b70d8e 0x163c3f587ed0e3e)) (q (w 0x279e2f8837b0b6a 0x27a6334866f0de5 0x20244f5c8310fd1 0x16dc14c863f0b1e) (w 0x19a424549ed83b2 0x20ec3de448b8922 0x20ba4f7c7910923 0x27ce3eb89f19062))) (q (q (w 0x27de2aa89f58d8e 0x26a4fcc5fd09c6 0x1a0c2d4427f84fe 0x181c01f839093f7) (w 0x1af436f847b08fa 0x2f40a449fd88b2 0x19f423e414982aa 0x113423741558dbe)) (q (w 0x38c079801c93ff 0x280e41d88389403 0x1b2c3798a05905a 0x281e35986a10a6a) (w 0x52a504c9f11011 0x24e2505c2bd0576 0x283649f89430c0e 0x4aa507c6fb129d)))) (q (q (q (w 0x12c44c14a118372 0x261a509c87b1322 0x285643d89910966 0x285e41c883b1039) (w 0x1ec250cc0f708f9 0x1e7a50dc7bd1076 0x20ec3ea4a1d9056 0x1564510c839143f)) (q (w 0x122450d84709447 0x19e2512c44d0d1a 0x233a409c7271026 0x19cc2c54a278372) (w 0x28ae41887b29453 0x154c2368a2d8fae 0x287c3de4553889a 0x1f72517c489143f))) (q (q (w 0x15643c28a318fbe 0x1dfc1af4a3386be 0x28de35986ee946b 0x1d1451cc8230f69) (w 0x12623a2c15308e6 0x19bc3774a3b8a76 0x156a51fc489147b 0x29063d9871d0fae)) (q (w 0x44a512c69f1449 0x3dc4504a438e6a 0x14942ab4a45912e 0x29260d88182948f) (w 0x292e48c80f7121d 0x2682526c83b100d 0x1b9a527c94101ee 0x3dc0944a518c0e))))) (q (q (q (q (w 0x24fc07b899e94a7 0x1d9c3e987a494ab 0xb7252bc22f077e 0xae41674a598402) (w 0x2976075801c94b7 0x10162028407147d 0x11d251fc33d05b5 0x1da2236c46d0cc6)) (q (w 0x1e9c3b4c22f0e36 0x298622b847c94bf 0x298e1ca89e90911 0x1b8a532c20105bd) (w 0x6c40924a67866a 0x3bc078893294d3 0x144c23e4a45948a 0x29b615a82ce94d7))) (q (q (w 0x8f239cc71b0e71 0x20c43b74a6f849a 0x24244be801c8edf 0x29ce30686e694e3) (w 0x29d63dc87df0ee9 0x29de4c884ab1309 0x29e63f6880f0f6d 0x16b253dc58b08e2)) (q (w 0xcd41674a7d8406 0xb2c33b847294ff 0x19de520847488e7 0x253a540c7df0f71) (w 0x6c44634a83837e 0x7441134a85837e 0x208c4104a87839e 0x2a2e515881e9513)))) (q (q (q (w 0x1bca546c1bf0249 0x1a1416e4a8f8d72 0x2a4e33886f29523 0xf4a54ac5090add) (w 0x1d9c1174a978a02 0x293652688389533 0x8141144a9b8de2 0x11840a184cc953b)) (q (w 0x2a7e54586a488c3 0x22d645a88bf0039 0x22fe0e881d305b9 0x20ca53fc2b514fd) (w 0x3fc52e4aa19046 0x2a8e2d086ac94bb 0x1c7c35988330d95 0x2a9e35986ca954b))) (q (q (w 0x252a554c6b30d91 0x72555c6cb09be 0x49c556c0ed01c2 0x2ac64188756955f) (w 0x4b2559c0c70251 0x132c2a04ab581da 0x6060c481810826 0x1222265c6c10d0d)) (q (w 0x66c43545418a4a 0xefc50e87fc956f 0xdcc1d84a1d8c46 0x2aee41187c09573) (w 0x208c3ca4abd907e 0xedc560c7d9157f 0x6b40338ac38ab2 0x2b1e40d8710958b)))))) (q (q (q (q (q (w 0x1862564c5951105 0x2b2e2ca859904ae 0x21c2566c6c30d0d 0xccc11e4acf8406) (w 0x2b4e171887295a3 0x2b56438836d14ba 0xb3c568c32d15a1 0x21cc15a820715af)) (q (w 0x15c0e88ad505c6 0x151c3168705110e 0x6044354ad590e2 0x21d41018ad495b3) (w 0x2b6256ac5a10d52 0x156419e8345031a 0x1c7c41c87d913c6 0xec43c887950e4e))) (q (q (w 0x14943508547072a 0x6340c34ad990fe 0x114c2608555025e 0x1c3c3cf83bf09a6) (w 0xd0c311886b0ffa 0x278c377833d068a 0x22143e587d9107e 0x1acc29286a110ee)) (q (w 0x2456387a0830f 0x114c05d87cb877e 0x1224245805f00c6 0x1c7c3ca87c1076a) (w 0xe5456c8427030e 0x1a8443b888510da 0x188a563c87f0a4a 0x1acc4f186ef0686)))) (q (q (q (w 0x62c0d98a0a95b3 0x2b3256dc2db0312 0x21ac56d82d70696 0x21b444380090222) (w 0x17bc3644adb90ee 0x220c10b859506b2 0x20b456d837f005e 0x1c4456c88390e4e)) (q (w 0x1e8438787130ffa 0x114c05d83bf0f3e 0x1224245844b0cc6 0x211438f87590f82) (w 0x109c21783af030e 0x1a8443b888503f2 0xdcc44686b30a4a 0xedc55f818686b3))) (q (q (w 0x1b1a012c02506f2 0xf741ef8727105a 0x1e8456c83bf1072 0x1c4438787130ffa) (w 0x114c05d8adb0e1a 0x21dc442844b0cc6 0x2ee44686b30d42 0x1f540c383dd0aa1)) (q (w 0x1ef43e087270e3e 0x2ec42243798a4a 0xde42448ac50916 0xe545638359004a) (w 0x223443f85250d42 0x278c1a886c8804b 0x1c9c38e8839105e 0x6b42ac87d50fae))))) (q (q (q (q (w 0x55c06243518d66 0x2b407582b90116 0x7403d81f1015e 0xd4442280bb003e) (w 0x182c325844b0cc6 0x1664244848b0bde 0xdb41b983790b2a 0x1a8402b81d1072a)) (q (w 0x220c44688890a4a 0x2ee43d88710b7a 0x1f640c384e30aa1 0x28c42ac41578a4a) (w 0x1e5410a83b286a3 0xe5405d81570e3e 0x2ee438888d10f6 0x1a1c16d83050d85))) (q (q (w 0x7c00e8157857a 0x1e84389871115b6 0x112c2298455077e 0x1c7c3e084890916) (w 0x109c2178187108a 0xe5443880250176 0x21dc442888703a2 0xfe41e583c110f6)) (q (w 0xe9c209840b082e 0x1494350805706da 0x21d4101888d10fe 0x1aa456a88890df2) (w 0x16842d18aa30946 0x2ee4fa8550804b 0x16220c3c9f30d95 0xad416843598cda)))) (q (q (q (w 0xebe350854086f3 0x2b223acc7270f7a 0x27ce1b9837b0bde 0x27d63d988310f25) (w 0x1214563c4b70d59 0x2b2601285a10a8e 0x80c43882b515a5 0x117435e868710ea)) (q (w 0xdb4443839f07a6 0x2b562d18ac910fe 0x2b6e09f85010999 0xa5c1d889f30c7d) (w 0x18442ca49f38b86 0x2b761b9837b1106 0x1bb4372830906bd 0x202c31f863d0bde))) (q (q (w 0xec43ca871f0f02 0x165a56fc5c3052e 0x124c3564ae18c22 0xe4c1fb4ae38b42) (w 0xb3412a803d03da 0x1b4c368823d059e 0xad416d8687060a 0x221c1b682e310e6)) (q (w 0x18fc2f7820710ea 0xec43ca871f1016 0x80c43885c3052e 0xe5456a8add15c6) (w 0x21f42d185a103a2 0x21d4564887f004a 0x1b4637c8889085a 0xd1443581b30311))))))) (q (q (q (q (q (q (w 0x14ac4354ad5867a 0x2b8e0c681b30ab2 0xcdc572c2070479 0x21a4571816d065e) (w 0x11c423580c709c2 0x1c7438f87b30fb2 0x16d41d887930f2a 0x2b742ca88830d2e)) (q (w 0xf9c1f483eb07da 0xe5436884470882 0x168c2d081d10a8e 0xe7c012887d110e) (w 0x22242168ac910fe 0xcdc11e46d18df2 0x145454b432f865e 0x185401f83f6952f))) (q (q (w 0x2f41e9823d003a 0x5b40b5813f027a 0x11821fbca97065e 0x2041e9801d0d7a) (w 0x21654b83f7010a 0x8f400e803d04bd 0x5b40b586bf017a 0xfac1f680a70dca)) (q (w 0x27419780850882 0x2a5c0e882770136 0x21c40ec858a814f 0x21cc38e82a30fd2) (w 0xf407c879304be 0x16d411e801d0762 0x5ac44186bf017a 0x2b742ca86e502da)))) (q (q (q (w 0x11041f383eb07da 0x2a5c4448395088e 0x5ae443832f06da 0x15641f5ca210de5) (w 0x21ac0cd83ed8a56 0x2164438ad5010a 0x721f6c34507d9 0x4ec11e83d3010e)) (q (w 0x6240c1834b027e 0x18402e8008810f 0x21ac04383f680bb 0x21442281ad07da) (w 0x168c2d081d102d6 0x198c444842d10ea 0x29c339866f0cd2 0x15c443887f073e))) (q (q (w 0x186103836d0a8e 0x174042c71b0e31 0x14a41df83b30f4e 0x156c2ac84dd08ce) (w 0x114422787910faa 0x1cac414879c80bb 0x9141f1807f077e 0x28431f8217004e)) (q (w 0x1c8c397880b0eba 0xedc3ca87990e3e 0x80c43885c300ce 0x7e41ca86f10c3e) (w 0xa6c0a68877110a 0x19fc56e8ade804f 0x4fc56282db07a6 0x21c404d818b0b86))))) (q (q (q (q (w 0x9c19e8203040e 0x211402e87271072 0x6341f6886b0366 0xe541b68a9700c2) (w 0x221c2d185a100ae 0xe7c43b888510da 0x10b443a8ac910fe 0x19bc33486f91112)) (q (w 0x9443e86d1089e 0x20344f98ace804f 0x1f6c38f87210f2a 0x13840d2855b0fb2) (w 0x2224216802710d2 0x16841ca86f910ea 0x9e012887d0b46 0x11ac02ec6730b0d))) (q (q (w 0x18638e87b30fd2 0x8f203fc32106bd 0xb44167834b04a6 0x2b4c043c2b513be) (w 0x1ff456c852b10d6 0x31c1df879f0e1e 0x11ac2368669089e 0x1a4c43b8885110e)) (q (w 0x20f443a862d09be 0x3e4073801c8143 0x21a415a80a7859e 0xc2418d832110e6) (w 0x5ae15d8686827f 0xf4c11e845d0d82 0x220c2ca86090c16 0x62e443837306f6)))) (q (q (q (w 0x1c7421384210141 0x20cc38f87b5105e 0x1a4c43a813f0d96 0xec2050c4df0d66) (w 0x62c05083b3042a 0x1b2c417871d0f26 0x7441ca836d027e 0xe7c2d185a100ae)) (q (w 0x21f426f869310fe 0x2b241018871004a 0x9c44686b310ea 0x151c3824025840e) (w 0x62e51885508143 0x9601380250141 0x1f12013c4911059 0x39c52d42158fbe))) (q (q (w 0xfde0738a7e848b 0x29fa230c2bb0479 0xd4c4f146c181f2 0x20b441f85550d96) (w 0x1f04393871f0faa 0x21ea1a9c4890f7a 0x1a841a94025804a 0x137c34986b3089a)) (q (w 0x1b4635986c686a7 0xdb41d384950d59 0x9420985a100ae 0x12564ef8872804b) (w 0x1a6c27080db08dd 0x1c662d086a88e1f 0x16f42c54025804a 0x28bc2aa471b83b2)))))) (q (q (q (q (q (w 0x25441bd89488e43 0x1cbe216855a8e57 0x194a0c3c1870aa9 0x15523aec65b04a2) (w 0x1d7430d49f3943e 0x17e4364475d8ca6 0x296e3ef8798945f 0x246254bc4330ab1)) (q (w 0xdec2354ac58406 0x2b3e06888969593 0x11ba569ca391065 0x20cc3dc86cb0cde) (w 0x1dc43ba871f0e46 0x1c4c38880088e47 0x1c8e34987228e27 0x1dc638f87b508dd))) (q (q (w 0x2b5623689f50765 0x1a842378a1b0a81 0x16f41da4541889a 0x2b7611986c295b3) (w 0x132a56fc13d0309 0x8f41e984cb88ba 0x2b8e2f3860b0c12 0x24e256cc06915b1)) (q (w 0x2012573c93106f6 0x17bc32b4ae98ed2 0x20cc2ad86c7083e 0x1ed438e871f0fae) (w 0x2bae26f86930f66 0xb6a576c3df0d8d 0x2bbe0e8820708c2 0x2bc648b837b123d)))) (q (q (q (w 0xb5c5714af38406 0x182c0e8820715de 0x2bcc2ca8ae38bce 0x16841b6837305de) (w 0x1b14382839f0b46 0xf1c0ab4af38a8e 0x10400e838f078a 0x2b8c57ac5950b2e)) (q (w 0x7441b686ad0926 0xe7c2d185a100ae 0x151c362870508ca 0x2bde020839295c7) (w 0x24e448785bd0761 0x1b2c1848a6d1262 0x1c7438f882f0f2a 0x3542ad87d70fb2))) (q (q (w 0x2bac32b846d083e 0x8f257cc4df0d26 0x1a1c4ef85ed060a 0x11b257dc1f3056a) (w 0x137c5758af9018e 0x2bee1268afa95f3 0x213a57ec2b50599 0x1b2c18d8931085e)) (q (w 0x11d43da871f1066 0x2bfe26f86930cee 0x2bfc06a82ef121d 0x6ac153824f15fa) (w 0x2bfe1828686854f 0x74411e8aef0576 0xbbc4914b01840e 0x2be457d82a71602))))) (q (q (q (q (w 0x16840e883950926 0x80c0d585a30b4a 0x1c943af42a7840e 0xbbc101890e8ebf) (w 0x7257dc2e515f3 0x2c0e16789e10572 0x1acc2d082a70d59 0x2bcc2a386c50e0a)) (q (w 0x7fc11e42a795c6 0x1a1c182834e960b 0x81c15a89df010e 0x243a583c5a303a2) (w 0x24e410185870b7a 0x31c3f58b071262 0x11b438f844b0ce6 0x1b1c575883308d6))) (q (q (w 0xa9c2f385ef0c96 0x1c145798ae305ca 0x16942d085470356 0x1acc38c86c5004a) (w 0x2bd2153c4df0d26 0x192e1b686ad0926 0x24ac571c2e91221 0x263a579c20315d7)) (q (w 0x170c1db4af586f6 0x1c943bb4b07885a 0x1dde2168ad48e4b 0x2b561538af30049) (w 0x192a579c1ed15f9 0x2c02325c05703a2 0x7b40f7801d08be 0xde2584c1d10b32)))) (q (q (q (w 0xdcc2c9846d018e 0x20cc38f87b51612 0xdb42f385ef0d8e 0x1a4c2d185a100ae) (w 0x192c56a86b309be 0x1b1423285a30b42 0x1c7e560855a8c97 0xec2584c2e5121d)) (q (w 0x1d8c1174b0b885a 0xbbc10189248ec7 0x1b1c569846e961b 0x2c461018916961f) (w 0x2442589c66d0b0d 0x1c743c9820315b2 0x1cac4a484750f66 0x137c349839512a2))) (q (q (w 0x2b662de89c288eb 0x11d258ac7a1077d 0x11d63258025054e 0x2c5e2c581d705a9) (w 0x11ac55586730612 0x1c743d987e9105e 0x16f403483b50f26 0x1a4c23283951222)) (q (w 0x1cac4a880c709be 0xcac11e4aab9292 0x7fc581832b8662 0x2b544aa88991556) (w 0x7441b686b3054e 0x344063864b00ae 0x2262153c02508ea 0x1b2a23ac9550656)))))))) (q (q (q (q (q (q (q (w 0x1ecc417846b0cde 0x203c406464b8e3a 0x18fc555c7db101b 0x2b041d84ad58ab6) (w 0x10b41bd85b50ab6 0xec258cc91f1607 0x19da58dc37b0b6a 0x27ac3c94b1d89c2)) (q (w 0x2c6658c8916963f 0x245c590c2ef1291 0x2c9601e82ce9647 0x1dda593c03500f5) (w 0x2c623bbc4e101a2 0x41c44a81ed09c2 0x94c167410788ca 0xad458081071653))) (q (q (w 0x6ac172890f07ee 0x1dda083c9231222 0xfdc0f688990e56 0xba44aa892b1602) (w 0x7408382ef00d2 0x15c0e8839506da 0x7ac58041078b46 0xba44aa892b03d7)) (q (w 0x7ac487477785de 0x1ddc491891105ca 0x942d18b23020e 0x41e2d086ad0926) (w 0x41c0f5cb0d12ad 0x80c38c86f9004a 0x1dde34b8676820f 0x7aa586c6f90d51)))) (q (q (q (w 0x1b4c34341eb8df2 0x203c3cb46d3859a 0x2b3e06a8ace8f2f 0x1562595c9f508e1) (w 0x215a596cb1b1582 0x11b2597c42d0866 0x1f5c1b9871d0f66 0x34458c855b0b32)) (q (w 0x6ac177889509c2 0x2bf4584471d885a 0x168c38e8207065e 0xbbc0e889230b42) (w 0x124c369471d872a 0x24ac15a86a90d5a 0x168c2d0871d15c6 0x41e1018107004a))) (q (q (w 0x2c8a249c6130b2d 0x41e1018025020e 0x7ae2d081eb0d51 0x1b4e0d5819f1131) (w 0x41e012810703d5 0x220f5c4dd08d5 0x24a2384c70b0e12 0x256c101870b85de)) (q (w 0x41e01282a7020e 0xa9e45884e108dd 0x29e15a832b014d 0x155238ec44d075d) (w 0x14941a94ae389c2 0x2c6619e89de86a7 0x29e0e88207014d 0x2c8e4178693154d))))) (q (q (q (q (w 0x11942d08547158d 0x29c4954107820e 0x24444aa889905d2 0x29c44a4b318406) (w 0xb941778923121e 0x246a598c2031662 0x2cd64a68b3385de 0x27ce29289f3075d)) (q (w 0x9ac311833f15d1 0x27a259bc6ef0de6 0x1ef441c83af1632 0xbbc48c4b398a4a) (w 0x41c4a582031677 0xbbc5844b3d804a 0x2cfe174892a9613 0x80c0128afb15d5))) (q (q (w 0xfbc27e83d295d7 0x128c22b847f08fa 0x2b5a57dc36d074e 0x81c56bc1d1056a) (w 0xdb40e8805714ba 0x25525a0cb3d15d6 0x945a08b4385de 0x1f5441d8b389683)) (q (w 0xe7c59a85250ab2 0x6ac48b8afb085a 0xe544888923124a 0xdb40e8805714ba) (w 0x2cf45758b410406 0x2bae01287190df2 0xbfc343844b13e5 0x94c0cf84e7047a)))) (q (q (q (w 0x29c1bc82cf112a 0x7441ca836d056a 0x81c49185a300ae 0x168435684a31236) (w 0x74402b8a5d004a 0x2bac101892906da 0x2cd61c6859895f7 0x253259ec4a30d59)) (q (w 0x16f44a84b4185de 0x2c84034821705de 0x2d0459c87270eaa 0x7bc30d86570502) (w 0x1a1c382845b003a 0xf34205823d05fe 0x94c25183a70782 0x1aa435682cf03ae))) (q (q (w 0x2bec10382b506f2 0x151c1ca836d14ba 0x168402b81f903a2 0x2bac01285a30b4a) (w 0x2b1417780248c37 0x186c4a581070c36 0x148424c4107820e 0x1c9e414873a8c37)) (q (w 0x122c39dca1f0ab1 0x17b456e8b00958b 0x149448d4add8cfa 0x116c15e868695d7) (w 0xc7c4208b3695f7 0x198c3ee81870fbe 0x149435989f30aaa 0x4ec0624b398d42)))))) (q (q (q (q (q (w 0x116c15e80e91683 0x9457c892a968b 0x80c4884107820e 0x41c17482e515f3) (w 0x1acc3664025804a 0x1b3617c89de820f 0xde41678253047a 0x118a5a3c2b5040e)) (q (w 0x8fc58081830186 0x1aec3e98767045e 0x1bdc37987a50c42 0x66c1aa83bf1172) (w 0x156426884dd031a 0x208c3ea883f0aa2 0x1c743de87c11076 0x24ac21685250d42))) (q (q (w 0x24ec49a86f9127e 0x24cc4a188d7125a 0x1aa42d183951262 0xfe41e583cd0962) (w 0x12ac1d384170826 0x942d086ad06da 0x27bc58340c380ae 0x10b439d4b498e3a)) (q (w 0x28045a3473b8e3a 0x12ac1d383cd0186 0x15c1b681d10d5a 0x1502061c0250b42) (w 0x2d244ab4b4789c2 0x252c488894d1292 0xd40f84b498df2 0xdcc2ca85990c26)))) (q (q (q (w 0x1e4458d83b3123e 0x10b438e87bd1076 0x246448d8917124a 0xb0402d8b4905c6) (w 0x1cec4924b498df2 0x246448d891715d6 0x255c292873a9697 0xb8c4a5894d1292)) (q (w 0x2d24091818d1696 0xb8c4ad473b8df2 0x1aa439d8b499252 0x1a6c5a3473b83a2) (w 0x246c171894c968f 0x252c17189189697 0x22641718894969b 0x2ab45a58b4d168e))) (q (q (w 0xe540e8873b018e 0x1ab239dc05706da 0x1cee39d8b4f8956 0x2d1a5a8c4630d0d) (w 0x5041a74b4781b6 0x80c39d41418276 0x16842d180250186 0x1cee25886ac8187)) (q (w 0x30a050c62d0141 0x30e01285a10e76 0x1c3a32dc6f90cb5 0x2d4e22684e11482) (w 0x61a5aac0c7024d 0x2d5e34a831b0336 0x1c6a391c7230595 0x10d40e688eb06f6))))) (q (q (q (q (w 0x1fdc3d7822f0c02 0x200c41587d30ec2 0xffc31786230ffa 0x92418981990692) (w 0x1bcc37785df07b6 0x1b1c36585550aa2 0x20b43ea87e7107e 0x1ef43e0883b1046)) (q (w 0x1acc34a86a10916 0x6440c347af8a56 0x1b1a3fbc695064a 0xb5c5a848038be2) (w 0x6c452481810276 0x12ac5a5418186da 0x942d082030d5a 0x2ba25acc52516a3))) (q (q (w 0x9ac33c8623039a 0x18bc18982c507fe 0x1bbc4f185df0492 0x206436386cb0aa2) (w 0x1f7c41687d5107e 0x1f043e2883b1046 0x113438e85410f7a 0x137c35986950d42)) (q (w 0xe545ac8b510a83 0x6944a547c58186 0x139c192818715d3 0x105c56e81811142) (w 0x12ac1d383cb0826 0xdb439d86ad1186 0x151c2d185a100ae 0x30c34a86c5004a)))) (q (q (q (w 0x6063e280c30d66 0x1cea20bc4570931 0x265256ec0250b42 0x6042928add169e) (w 0x60601285a10f8a 0x1f161b683cd074d 0x188c2fc83230d91 0xd1c3fe8767045e)) (q (w 0x278c41587d30692 0x20fc3cf87a50dde 0x20ec41183bf105a 0x1ef43e084e309a6) (w 0x1acc34a848b0f5e 0x23ac4b0899b0d42 0x252a1a4c52b0a82 0x109c2a84767868a))) (q (q (w 0x206c3d083bf09c6 0x7400f80090e22 0xebc225845302ae 0x1bcc41f88230f82) (w 0x14ac35986c50ece 0x23ac4b0899b0d42 0x278a00fc111021e 0x1f743ef88410ece)) (q (w 0x24644c18349003e 0xe540e886a10a82 0x60429580c30b46 0xf2c39d82030f8a) (w 0x942d083a707f2 0x253200fc05706da 0x7c4ca84df16ae 0x1acc01285a10e76))))))) (q (q (q (q (q (q (w 0x2d3c0c0852b0186 0x48a00fc0250b42 0x2aec244418180b6 0x942d08b4e8693) (w 0x30c1ca835289c7 0x1684012873b1266 0x24ac00f84e3126a 0xc24536401f803e)) (q (w 0x1ef441d882d0d96 0xe5422686b3075e 0xdb402b81d11402 0x7c4a6869309be) (w 0x150606184e3004a 0x252a3b3c2530675 0x942d0873b0a82 0x30c36280a08a83))) (q (q (w 0x228427381a51672 0xe540e882070656 0xe9c1fc83cd0186 0x26542a0805706da) (w 0x1cec475899b09c6 0x28601285a1003e 0x155429580871189 0x228c41881a50fae)) (q (w 0xd4c26f81d11646 0xc2405082070656 0xe9c1e6854114da 0x744271801f1402) (w 0x9402b836d072a 0x165a00fc7190186 0x1ab2012c59907e2 0x115c23f40a18966)))) (q (q (q (w 0x14d41a286f28187 0x150656986ca89c7 0xc9406d84ed13fe 0x2a0c55747198d2a) (w 0x27613b809c8f5f 0x1aaa3e2ca9b0c71 0x93416647dd894e 0x2abe12886e10cfe)) (q (w 0x13b42a0c54108dd 0x1a4c591c6b315bb 0x24e04980ae9673 0x18f25a8c4ed08dd) (w 0xad416e4b57949a 0x2d6e25686aa96b3 0x2d762e786ff0d51 0x2d7e1188233069d))) (q (q (w 0x172c5b0c57d0b55 0x2d961bc892a96c7 0xee25b3c2b51255 0x27d41dc4b698f26) (w 0xba45b382dc93eb 0x2dae55087ea96cf 0x725b6c58f0d92 0x2bf4167803d0412)) (q (w 0x14ec13a834f05f2 0x126c24e89df08be 0x129c4a382b503a2 0x2c965928afc96df) (w 0x2dbc4a64b71856a 0x2dbe5b382e91256 0x11c25b9c45f0935 0x28a634b837b1452))))) (q (q (q (q (w 0x2dbe17a8b6f12b1 0x1ed25bac20914b9 0x3445914b77954a 0x286c2374b238d26) (w 0xbd44ac4a1b93ca 0x2dee34b847096f3 0x172c5bec9510e56 0x85c3ad880f0f6e)) (q (w 0x252c4a4844d00d2 0x1aa435585b1095a 0xb3c0638afd03ae 0x7b4580475b856a) (w 0x17c44a88b7f8afa 0x7427680c1161e 0x113434982091662 0x2dc44aa894703a2))) (q (q (w 0xad416780c715fa 0x256c35986ff12ae 0xba4495875b141e 0x2dbc5bc854703f2) (w 0x7445ba475b96ce 0x1d6c4a54b0f928e 0x24ac15a82cf161e 0x2b923adc2e916ce)) (q (w 0x25540e8832d0666 0x13b4068854095cb 0x1a4c35982091662 0x24ac4a38ae512b6) (w 0x1506226830905d2 0x1b2410b8ab1105d 0x2d9434885f103ae 0x252452e895100d2)))) (q (q (q (w 0x7440fc82090b96 0x1ab42d8894b128e 0x255c35982e91256 0x1aac50786ff12b6) (w 0xc242a0894b095a 0x151c5b78b790eb6 0x7d4166475b96ce 0xb72558c233056e)) (q (w 0x13b44f34ae580ae 0x2d9620a862a961f 0x16a25b7c34d0479 0x129c3564b798afa) (w 0x3040ab4b818b96 0xf2c1678b71003a 0x25341d3894b0a82 0x1ab450784a7095a))) (q (q (w 0x2d9c2d085a30d52 0x255446e836d0a8e 0xba449582b515ca 0x55e3ad82f512b2) (w 0x25222a0c8231015 0x20ec403863d0862 0x214429a86ef1072 0x4ac50881c31176)) (q (w 0x1d6e35985b10966 0x10c419e8a9b0c79 0x1b44a482df10a2 0x1acc2d8875b009e) (w 0x2a6e403863c8eb7 0x3cc096803505a1 0xc94276847296cf 0x208c3f5447381b6)))))) (q (q (q (q (q (w 0x2e0e53c85868fd7 0x11c25c2c5ef0dc1 0x1b225c3c44d15ce 0xe542d74b898be2) (w 0x31c59c4b8b8c3a 0xdec2f88b6c971b 0x1edc3b9847296db 0x126c2d082dc88e7)) (q (w 0x85c0fc82dc8ee7 0x1d5641c883b0eaa 0xb74027803300f1 0x1aaa5c7c12b024e) (w 0x1c6444c4b918966 0x1fb640787ec9727 0x1cac44c858f08e6 0x115c104894b0f5e))) (q (q (w 0x23744a3877305ba 0x49a239c9510d2a 0x743d7c12b0066 0x126c24c83a50ac2) (w 0x151c2398685057a 0x11f2239c8dd128e 0x226438c8b4d01ea 0x203e3d781bf0ad2)) (q (w 0x11ec218837313d9 0x70c2b4810510a2 0x1440958129037e 0x8243ad861d0b5e) (w 0x251c105880f003a 0x1a5416086b311ba 0x151c507895b0be2 0x1a844a484b30d5a)))) (q (q (q (w 0xaf434286831722 0x2ab45c9894a8eb7 0x203e46e894701ea 0x1c6401b84831699) (w 0x70c2b4889900f2 0x15a60938129037e 0x7438c80e51699 0x15a4556880f1132)) (q (w 0x25343ad82dd0412 0x7642f886ad08e6 0x251c259820b12a2 0x283c4ad86b311ba) (w 0x1ab2239c5471722 0x173c35745698b96 0xbe43b3475b8dfe 0x28043b3c2d1059e))) (q (q (w 0x277c16e8209014e 0x11cc507892b056a 0x23744a385471722 0x1d6c4ab85b712aa) (w 0x29e259856912a2 0x276a239c0ef05a9 0x70c095812701c6 0x15062a08794901f)) (q (w 0x1e542c7820f0771 0x202c41888230fd2 0x1bca107c63f1012 0x19fc16747959632) (w 0x133c06386e313db 0x163a556c46b08e2 0xb3c0eb867f170a 0x81c16c4b8585aa))))) (q (q (q (q (w 0x1b2c55088209727 0x2a8634486b30d4a 0x2a825cac4911039 0x2a825cbc69d09da) (w 0x2e662678aa18d3a 0x123250bca170d49 0x2e5622686a5172a 0x278a09ec13d060d)) (q (w 0x21d2183c69d142e 0xf3c566415782ae 0x27fa50bc36f06e2 0x181c3704acd953e) (w 0x29be1388a6e9737 0x31c0778b51115d 0x1442d54b9d8d26 0x1f7c41386a4973f))) (q (q (w 0x1a7c5ca47998f32 0x2e8607b847e972b 0x18fa5cac68d1729 0xb32504c6c71412) (w 0x10c41dc4ba38d06 0x2e9e34182d0974b 0x225d4c4571741 0x19c1dc4085810a)) (q (w 0x2eb64078b8e9757 0x2ebe095804f05b9 0x21925d8c20905b9 0x202431b4bb3901e) (w 0xefc418861f0846 0x163c27484d70fd2 0x1a4c1bd85f113ce 0x2ed635084e28fd3)))) (q (q (q (w 0x277c13a82f9069d 0x6e45dbc2b505ba 0x281e1a28a069773 0x293c34984ed0d95) (w 0x1dfc418882f059e 0xb04359834506be 0x256419088cf056a 0x22bc0dc818d1772)) (q (w 0x7bc1684bb9837e 0x82c5dc8bac9777 0x5da5d6c2b512fa 0x1d34238846b029e) (w 0x1f0441d88230f62 0x11341bd848d0f7a 0x9e416c47bd8d2e 0x277c13a82dc9773))) (q (q (w 0xcb411e8bbd856a 0x273c5e0c333177f 0x277a5d6cbad13b2 0xad45d84bc396be) (w 0xb3c500ca01178b 0x2eb615a897d175a 0x25f45d682951765 0x2a7c5a84bad92b2)) (q (w 0x2efa5d9c68d089a 0xb3c168825312aa 0x1b3419d4bbf856a 0xb4412981bf177e) (w 0x2522366c2b5059e 0x28043664bc78b8a 0x1b365d682f1128e 0x2e3a594cb2905a1))))))))) (q (q (q (q (q (q (q (q (w 0x251c15a880f0d9a 0x1b361058bad05e2 0x2edc167480f8d56 0x2e3e15a81270372) (w 0x2e3a5d6c69f1765 0xa544314b8f9402 0xbfc3434bb3852e 0x2f2e1908b389793)) (q (w 0xdbc1b88aff142d 0x1bec4ef8b8f12ea 0x1b3640782b50d9a 0x203e2768321140d) (w 0xd7c3c3c7890f0d 0xd141af4a179086 0x81c19e82d895ff 0xb7c13b8188971f))) (q (q (w 0x2f041674277869a 0x11d25e7c2b5179b 0x2ef41678309172e 0x171415a8bbf12b6) (w 0x25644a484af1296 0x18fa5dfc6cd0966 0x214414c8bd18862 0x255c156808b0162)) (q (w 0x15ac37e85ef0c22 0x8f435f86e30dca 0x133c56882cd03da 0x1ecc2378b7d177a) (w 0x207c41188311016 0xad410586a51042 0x1a7c226868d12aa 0x252c254894d0b8a)))) (q (q (q (w 0x12cc4ac8949095e 0x3cc077811f018e 0x15ae3668bbf0242 0x22642b58bad12b5) (w 0x252c5df80c701de 0x1714254894d095e 0x1b3425989591292 0x27644e78bce8ad7)) (q (w 0x12cc4be8a010966 0x138c55e848c8c23 0x208635086b30a6a 0xb3c5de8087176d) (w 0x12cc4e7897d856a 0xc842768aa49403 0x3bc5ce88af0f6a 0x113430886931402))) (q (q (w 0x15ac17889a1135e 0x1b3425984af0952 0x184617a88748ad7 0x113459146cd8ad6) (w 0x13c02980aa8f6b 0x25243498b0e9403 0x29742b4894b12a2 0xa6442881bb1402)) (q (w 0xa0435586ff12ae 0x1ed44a54aa5928e 0x2a9425384ad129a 0xcac19d895b04b2) (w 0x2edc17c8ad108ea 0xad416e89df0612 0x11d64aa897d177a 0x9545528a011661))))) (q (q (q (q (w 0x251c1a581bb047a 0x256c4aa897d13be 0x255c14c88510df6 0x11d416686ab0dfe) (w 0xb745de820d10ea 0xa043668959056a 0x7d2552c56b02ae 0x82c5528b5f0ad2)) (q (w 0x11d41668b7113be 0x15ac0ab820d10ea 0x2a963668959056a 0x15f400e80c10d0d) (w 0xd3c0fa83050412 0x2da255ec94716be 0x1ecc0588831083e 0x28043958b7d00f6))) (q (q (w 0x6ec11e825503da 0xa644288abd0696 0x25242268b5d12ae 0x129c256894d1296) (w 0x11d45b882cd154a 0xa04105897d018e 0x55c109820d0422 0x277c4aa856b10ea)) (q (w 0x25645de82b505ba 0x2d74444407b8d9a 0x15ac178888b052e 0x2e4a0abc07b05de) (w 0x1a4c5b64211869a 0x21a45c68b2888eb 0x2b44195823d111a 0xad444382f9069a)))) (q (q (q (w 0x2edc24ac4950612 0x12b443e844d0582 0x15ac178888b0d56 0x7d2366c07b05de) (w 0x2dc435485cb1786 0x222c366820b15fa 0x15ac03d82f105de 0x1c440318008954b)) (q (w 0x206c0fc82170732 0x14c41df83b10f42 0x1bc42f9862f0a5a 0x1fbc358858f0de6) (w 0x1a1c3ab8793107a 0x2cc06088310fbe 0x11c400e87b30f72 0xdec34b82090b3e))) (q (q (w 0xd2c11e81ed1106 0x2ef44ef82dd067a 0x75c0638aa50d42 0x1b345b88afd059e) (w 0x21f42268b5d1112 0x1aac2d884ad142a 0x21dc43c85470d52 0x222c4368887110a)) (q (w 0xbbc2b582b505e2 0x11c20fcc15700f6 0x1a4c24487550756 0x20e441d87b1089a) (w 0xeae41f88230f82 0x3f4434818f00fd 0x75c06383ab10fa 0x1df45db8afd059e)))))) (q (q (q (q (q (w 0x14d427188391076 0x1a8415a886b068a 0x113424a407f8d66 0x2dd44be43ab8582) (w 0xad4443887905ba 0x12b60eb8378892b 0xeae1d5849510f9 0x297409f847510f9)) (q (w 0x8f40f688830412 0x2ef44ef82dd0696 0xeac57e82cf03ae 0x1acc43d85c300fe) (w 0x1bec37f888d1112 0x222c443887903f2 0xbbc2b582b505e2 0x2ac203fc15700f6))) (q (q (w 0x2ef44ef834f0ad2 0x55e2538bb716e2 0xb740fcc5a10939 0x129c35681570a76) (w 0x222c15a807f10fe 0x15ac03d82f105de 0x11f203dc8bf0416 0x2bbc16f407f8a0a)) (q (w 0xeae027801c82af 0xaf424d80510039 0x1a2418344958d0a 0x4ac3d783aa860f) (w 0x15ae178892a8757 0x2d422cfc07b05d6 0x169a366c69b01b6 0x18742d747118afa)))) (q (q (q (w 0x1d5e2268a1a8eab 0xb6c16f82bd0755 0x1ece01b847e8f43 0xd2641f85350691) (w 0x1ec4a082e312b1 0x1ee65c8859f8b3e 0x21443e0c29912ad 0x138a3efc2e3014e)) (q (w 0x1a841a286b3142e 0x250c5d983211073 0x1f7c49588b9112e 0x70c3dc86fb0dfe) (w 0x1ec0c681b9037e 0x12cc3ad47df8b3e 0x297606d8b389437 0x1d3a552c6b308e9))) (q (q (w 0x2d5459c474f8f12 0x83a55ec44d0642 0x1a4c49c8ae70be2 0x10c42b489310b86) (w 0x4ac07089db109e 0x24c455e8897024e 0x24bc4a1893f052e 0x1f7c259807b1256)) (q (w 0x167c3dc86ff0df6 0x1fa41898a5e841f 0x2542189c6b308ea 0xa344a483130ad2) (w 0x255c1068213050a 0x236c4a2895312b6 0x12cc10782e3014e 0x167c3dc86ff0df6))))) (q (q (q (q (w 0xc4e07289da841f 0x22e44278a11024e 0x20f431f8bb50862 0x49a3f4c92f1012) (w 0x20bc3648321148a 0x1a442f887e91062 0x24e23f4c6b31266 0x16c449887e90ad2)) (q (w 0x24cc49f873b052e 0x12cc03d892b1286 0x1ee437f86fb0fbe 0x4aa3f4c20f0b3e) (w 0xa6442881270626 0x2d34053894712ae 0x1bfc10787e905c6 0x12cc10587df0f72))) (q (q (w 0x2a8c548420f8b3e 0xc4e259849d0932 0x3045b985a31601 0x12545af82dd0756) (w 0x49c09587af0f42 0x1f74189853b0ac2 0x1ec497893d126a 0xeae107859f0966)) (q (w 0x15a4192847512a1 0x3840728899169a 0xa6442889db1292 0x255c093812b0d66) (w 0x1bec37f856112b6 0x1f74189820d0426 0xb8c5a580a7128e 0x167c259820b0756)))) (q (q (q (w 0xbd44a040a7841e 0xba4445420f90e6 0x24aa107c20f05d6 0xa66439821385de) (w 0x21d2189c07b014e 0x29c18982e305d2 0x236417188dc814f 0x138a03dc07b014e)) (q (w 0x17044c740a78d66 0xdec4e343138b8a 0x9540fa43ab9326 0x106c13f403b8076) (w 0x276029809c84ab 0x1b0a01dc1cf0075 0xdb41d3427f8bda 0x118e1b78462874f))) (q (q (w 0xe421c7c36b071d 0xdac1c9439186d6 0x12562f4862a8727 0x1862271c5e70c2d) (w 0x73c0fa459f8bce 0x7c60e781f083eb 0x7ca0fbc1cf03ed 0xdac57b41f3839e)) (q (w 0x185e2528ba88b47 0x2d9230cc1cf14dd 0x177c302462b8bd2 0x180e2ef86028c0b) (w 0xe12300c5df0c01 0xd941ce438586c6 0xe6e1b2839a873b 0x188a0efc1c903bd))))))) (q (q (q (q (q (q (w 0x178c2bd46238bc2 0x1b0e34e86f28af7 0x2d4238dc6990e35 0x1a8405347a18d26) (w 0x1ee61998aae814f 0x2a923efc23b1561 0xf3c4fe47e98b6a 0x20be34889f89013)) (q (w 0x10124edc69113cd 0x139c3fb44058a62 0x11d62da84748fef 0x4fa043cbbd010d) (w 0x1c5c004413f90f2 0x1c3638680088e2f 0x8ba004c7150011 0x1d9411747158ec2))) (q (q (w 0x1d863ce83be845f 0xefa3b2c79f077d 0x1e941df479d8f46 0xefe3d383be8f3f) (w 0x10221f2c7a907c9 0x1f2426044098f56 0x1e8e3f2857a8983 0x19e22bdc7e30af5)) (q (w 0x205c33c47a5902a 0x19e640c86788f4f 0x10223a4c83b0e91 0x20ec26044099076) (w 0xf9641883e48983 0x1e9a3d2c8310f49 0x1e243a347a79046 0x1cc63c487308e8f)))) (q (q (q (w 0x1c323b0c8290ec1 0x20ac38a470d9056 0x1d9641587648e2b 0x1e3a3c4c81b0f15) (w 0x20043f9478b9036 0x2640080088f1f 0x1e72117c801045d 0x1f4c3a0479d9002)) (q (w 0x1c5e3e987168e83 0x1d0a3cfc7d30f3d 0x1dec3bc47438ef6 0x1d463bd87508ef3) (w 0x723b5c77b0ed5 0xf2400e477b92ea 0xdbe1b7801c8793 0x721b5c36b0039))) (q (q (w 0x25cc00e47a991c2 0xd861b0801c8f57 0x721b6c36d0039 0xf0c00e437186e2) (w 0xf3e1e7801c8787 0x723e4c9150039 0x257c00e47d392de 0x1f964b1801c8fc7)) (q (w 0x723f9c9470039 0x25e400e48019302 0x205e4b3801c902b 0x7240cc8790039) (w 0x24bc00e481b92d6 0x20a642a801c9047 0xf4a00ec89d0039 0x23941e9401b8036))))) (q (q (q (q (w 0x4600883d29057 0x20aa00bc01707a5 0x24043bd43d39202 0x1ea60e387a88ef7) (w 0xd823d5c8ff0f55 0x7541b8436191c6 0x1e8e0e687a286e3 0x1f222bdc1cd0af5)) (q (w 0x23e43e947c991aa 0x1f8e47487e28fa7 0x1fca3f2c8ed0fc9 0x243440047f391ba) (w 0x205648288149003 0x206240bc8f1102d 0x23d440d481990de 0x208e46c88229037))) (q (q (w 0x72414c84b1051 0xf14404401d9126 0x101635084049013 0x4fa1f6c19b07d9) (w 0x7642c7413f90de 0x2ca401a81f49057 0x6c538483185a2 0x20ee4e78011002e)) (q (w 0x16aa425c6911711 0xa9419c48558406 0x1b9c36f865d0d7e 0xcea43cc5d70c0e) (w 0xb442cb82b70c16 0x175c0f38ba705aa 0x138c12d86e28677 0x23861f8867d113b)))) (q (q (q (w 0xb42157c271055d 0x1f22472c1e70572 0x2f4247fc0e501ea 0x1c4a480c29b0be2) (w 0x123424584550732 0x16cc2df898888ab 0x26642dc89828917 0xc6c1908896922b)) (q (w 0x2a44100836e925f 0x227644e86de928f 0x24e24afc4370add 0x24e24b1c68b0d1e) (w 0x264a4b3c9310b72 0x215a4b5c9c70b72 0x16a242bc98f0536 0xf4166496f8406))) (q (q (w 0x5b23efc7df056e 0x1f2a4b9c2d50076 0xee23e5c451089e 0x1c7c1dc4975885a) (w 0x25e60eb858a8e3f 0x11ac0638673162d 0x138a4c0c69708da 0x27ac4c049e784ae)) (q (w 0x128c35549819456 0xf412b81f493f3 0x1b8c33f82cd059e 0x1f7c16749fd8dce) (w 0x16c05847df856e 0x29be2918a8e94bf 0x1096212842b077d 0x1462215c67d0935)))))) (q (q (q (q (q (w 0x117456d4aa587e6 0x312557c6bd0a7a 0x2af615c8ab188be 0x18163cf87f90c09) (w 0x148c5378a210aa9 0x134423547f989a2 0x1344291855495b7 0x280c4f4846e95df)) (q (w 0x15543eb87d51456 0x2c0635f86e295ef 0xe42587c24d03e9 0x15041dc4b178082) (w 0x14fc29e883a8a83 0x5c00d87f29647 0x137452b4b318022 0x1bcc2a8861f0d76))) (q (q (w 0xee259cca6f0dee 0x2aa5a8c06906f6 0x1bca5b2c0910106 0x162447b4347868e) (w 0x2bf25b4c1c9039a 0x17c42c34b6d83ae 0xd8c1b4896d12fe 0x179436489d096eb)) (q (w 0x1acc4254b898bbe 0x2e4635b86ca971b 0x17c43684b9d862a 0x99c3784ba78d22) (w 0xd8c235426384c6 0x1fd43014ba986ce 0x90c3fac5df0ec2 0x10d43b087ac975b)))) (q (q (q (w 0x1ce639c83be886b 0x2b423d6c5e30b11 0x2ece0e885e904f2 0x20925c8c30f1721) (w 0x4e40bc4bbf8fda 0xf741f0858e9787 0x2eb61f08bac979f 0x2f462f285e10ddd)) (q (w 0x1bba5e9c3e10b0d 0x2f56294855907fe 0x1b223d6c5df0f59 0x1041b54b139626) (w 0x6c00b87d297af 0x296c4134bd98022 0x2f7619e86f297b7 0x12725ebc1cf17ad))) (q (q (w 0x25545984bdf8a42 0x2f860eb858e9663 0xf5e1eb83db00c1 0x161a5f1c39517bd) (w 0x14725f2c5df0bc6 0x10725f3c47f07de 0x25421d8625073e 0x201431140958a7e)) (q (w 0xa0c1458a98883b 0x189c10385a88507 0x4400b88168517 0xee25f4c9ab0036) (w 0x2c9a560c5591582 0x2fae01d80b11402 0x1bd637b86650de9 0x161a37bc6bf0dc9))))) (q (q (q (q (w 0xbfc3ef4bed96d6 0x11fc1f7839085ff 0x7d457e47df88fa 0x7d25f7c6c1066a) (w 0x16b25f8cafd16e2 0x183c3704bf38c4e 0x2fc25fac23d15a2 0x2fde4ef8bb716be)) (q (w 0x1e7a5fcc4e7030d 0x2c525fdc5290a46 0x2bda5fec5290a46 0x2b6a5ffc4e101a2) (w 0x128c23e4adb889e 0x170c56c4c0188ae 0x300e205844095b3 0x1552602c4df0aa9))) (q (q (w 0x73c1664c0789ce 0xe9424d4c0983a6 0x2604184864a9817 0x137c2f88060981b) (w 0x3fc00e4c0f8d2e 0x2aac2ab4c1181fa 0x3ac6084c138c7e 0x3056516846c9823)) (q (w 0x11ba14ac2950f81 0x305e2aa87c1945a 0x1bba60cc45f06dd 0xb3a510c5551442) (w 0x2aa60dc0fd0656 0x103c24a40ab8122 0x276e26f89da983b 0x1a441bb85fd0b0d)))) (q (q (q (w 0x307e5d489608bfb 0x1fca610c3f10721 0x2bc05880910102 0xd8c1d8895c9847) (w 0x1a446064c2586ca 0x199454486a4981b 0x309e2aa81870fb2 0x1aaa614c31b0d91)) (q (w 0xf1428d4c2b8956 0x28c4413451b8a3e 0x30b607b82ce8a3f 0x2b8a617c0ef14fd) (w 0x1bec3554c31834a 0x17c435987c49867 0x30d637e86de8f8b 0x1f2261bc34f05b5))) (q (q (w 0x2c9659280e30412 0x248c16e8bb712fa 0x2ede0b782b511aa 0x38c61cc04f0f91) (w 0xb744be8b670256 0xad446a89230952 0x3cc5e287c896cf 0x22dc0438c3b81c6)) (q (w 0x2ede46a8923176e 0x1b7a61ec4b31865 0x14447f4c3f8c0e 0x115c093812b0936) (w 0x249c17389109883 0x2edc4878c3d1887 0x1f74407891a988b 0x22dc62289290d26)))))))) (q (q (q (q (q (q (q (w 0x24440df88950372 0x311e3b389de901f 0x2ec43e44c49856a 0x312e62480e301e6) (w 0x249c173890f056a 0x6fc488880f189b 0x292c624480f988a 0x6fc48882e7121e)) (q (w 0x249a627c80f188a 0x203c48c8c4f16b6 0x313e2b4891e901f 0xd7c3bf89f11096) (w 0x249435983450536 0x30ec4874c518dfe 0x314e02081f49877 0x203c2b68c511899))) (q (q (w 0x225442689110642 0x6e40df81c3116e 0x15b66228929031a 0x3bc1678bbd0655) (w 0x243c15a88d51246 0x243c15a8c4b101f 0x246a625cc4505ce 0x20cc51c89ff16ce)) (q (w 0x225419084ed154e 0x31c52580ef0d26 0x2d9e2598127121e 0x2dcc44a87191235) (w 0x1f242d0891901c2 0x313616e804f11fe 0x16bc48f861d0f89 0xa6c48d86a10ad2)))) (q (q (q (w 0xb7c426849b067a 0x1f24027806d00a2 0x31343418685057a 0x1bfc2d886b3124a) (w 0x4ac25986ab0d5a 0x1f165b384b3024e 0x150621885411201 0x249c25987af0f89)) (q (w 0x15b462289291896 0x1f162548a3a8adb 0x244251dc04f173d 0x10bc426456d8ada) (w 0x2d9e02d806d076e 0x1bd25cfcbaf11fd 0x1f5450187558eaa 0x10bc622c5250ab2))) (q (q (w 0xb7c426833d0346 0x13c0368051122e 0x2e7c48d812b0d06 0x23fc2b6891d1882) (w 0x2e7e09380f1112a 0x11f41f785690721 0x13c0944c4188fe 0x116c3e48c4b85ba)) (q (w 0x105a620cc410d0a 0x15b448e8aeb0a42 0x314601b8128989b 0x225262acc4108fe) (w 0x17c418c89290a26 0x10bc14d8c131466 0x173c48b884d124a 0x4a416d8073067a))))) (q (q (q (q (w 0x314424184cf0d0a 0x1232628c73b0b62 0x244250fc555143e 0x313c48e818d18a2) (w 0x31346208b9f0ada 0x193c6014c4198aa 0xf140458271015a 0x150c5af81c5069e)) (q (w 0x15415d82df02fe 0x126457283a100ae 0xe5c56240558936 0x92c1a0817514ae) (w 0x10b46098a3307c6 0xa40108ac08117 0xa615d834e8043 0xb7c16e817d04f6))) (q (q (w 0xec41ca820900b2 0xa1c1488a988497 0x4d4098808b0e2e 0x8621680210266) (w 0x28cc19e820905bd 0x22dc0db884d0536 0x244c469842d0042 0x860c680451242)) (q (w 0x247c4948699154d 0x8449285d50df2 0x1d1c4f8815302a2 0x6342aa87e10fae) (w 0x246c48b85b10632 0x244439d80550043 0x474063856d123a 0x225447f80f5173e)))) (q (q (q (w 0x1cea045cc4101e2 0x22c48884570042 0x31c2b6891d0d56 0x3c444a88ff173e) (w 0x115c02a40219882 0x1f6455f824a80ab 0x10b423d855906e6 0x249410489171522)) (q (w 0x1cec35585b10df2 0x139c494818d123a 0x15b448e8021099e 0x225447f8b9f023a) (w 0x866268c4101e2 0x1a92045c49b1235 0x147c2ac411d8d3a 0x31c16541318d4a))) (q (q (w 0x860108c428267 0x4c20a8c5bf0d49 0x2bda098c5bf085a 0x138457b4153858e) (w 0x313a125c89501b6 0x1ab21a0c47106f6 0x10b449283e38b9e 0x1be435547478ab2)) (q (w 0xd144f4834091ff 0x280c3eb8a2b0d36 0xd060cd87470faa 0x2494562c29b15fd) (w 0x22540de884d07c6 0x31c06d82c7024e 0x1d1c3f087870682 0xb9c49380211232)))))) (q (q (q (q (q (w 0x24442b6891d0336 0x2bfe548849a8683 0x24742958341122d 0x30e409543418ada) (w 0x1a1416d817f0f5e 0x7c24e8b730936 0x4ac02887c8973f 0x126415e817f0f5e)) (q (w 0x2bfc54882dd05be 0x2d9c3e44b9f973e 0x1e5c3d7812b122e 0x122444a87c30362) (w 0x2d9e350844d168e 0x1a6c0c681b10495 0x10bc0d68c448497 0x1f240368917109a))) (q (q (w 0xe5412587af0256 0xcf435685b116ce 0xb7c5758683057a 0x2d9e5cf891b05ba) (w 0x13840d2833d15ed 0x38405f889505b6 0x49c02780c70f92 0x304e57587af0256)) (q (w 0x28ac3eb8aeb0aa9 0x6c444a84e10e1e 0x11345b38c13031a 0xd0445b8b9f1236) (w 0x247448882e7124e 0x8448c869b0ada 0x49a1a0c80f0043 0x6dc095480f836e)))) (q (q (q (w 0x14ac3a34b6780da 0x249421683ec8e8f 0x11ac334866f07c6 0xdec3a387d71456) (w 0x138448c8697122e 0x22542b4891f034a 0x24642b6891d0682 0x2e7e07187c88e8f)) (q (w 0x22dc5b3880f01e6 0x84487884d0e8e 0x18f4555855a8e8f 0x246434b8c4e9557) (w 0x245c1bd86769827 0x10cc48c8569123e 0x246427083e3124a 0x245a61cc0c7034a))) (q (q (w 0x1a1424d83951606 0x4a42b4891f1062 0x11ac2b48af09883 0x28ac620891b089a) (w 0x2494219855b0fae 0x24642708c3907c6 0x22542b6891d034a 0x1d1c010890f0682)) (q (w 0x1cc09447479826 0x7163d780f3038a 0x117c04380f30f91 0x248c2908aeb0932) (w 0x278c4944af191aa 0x1f540638a0315ae 0xcf45788ae315ee 0x248c16d82dd177a))))) (q (q (q (q (w 0x1a7427082b50d1a 0x2bdc24e8aea95e3 0x312c09580c702fe 0x2bc419e804f00ae) (w 0xad434682db05ba 0x11340454af189c2 0x2b94063846f0896 0x2b5c624408b9896)) (q (w 0x28ac04587c901c6 0x2ef42958ae30fae 0x1a340d2892305ba 0x13840e288b7056a) (w 0x249c578891d112a 0x2464010890f0e8e 0x22542b6891d034a 0x2f02045c9110682))) (q (q (w 0x8448788d51246 0x95c2c98c52838b 0x19fc34286e11742 0x3dc0e282cf05aa) (w 0x716010890f0116 0x22c1a0c0f714d9 0x2f5a3a3c021121e 0x1a1422d82d11896)) (q (w 0x1b6c578ca190906 0x22c07b81c50e8e 0x7d20e2c021121e 0x311a609c0410b22) (w 0x49c609848302c2 0x2ca416882cf0e76 0x15b438180f7056a 0x714010890f0116)))) (q (q (q (w 0x61c0cd891082c3 0x49a381c6b30a56 0x10bc2ad8c39831a 0x1c0c45b880f109a) (w 0x1acc36588371462 0x24a434480f70612 0x5843558927038a 0x2474010890f0116)) (q (w 0x133c57841618ada 0x84487808b01ee 0x840b087468043 0x2ca40fa4021922e) (w 0x295a0b0c2d10117 0x1bcc20186210d76 0x124450184890dea 0x26e04d8188838b))) (q (q (w 0x1542381c9df121d 0x1a7c29386a50a3e 0x203e4fd82d88e8f 0x2bc630581ed0b2d) (w 0x602620c7d50aa1 0x10b423883b9018e 0x247c492869706f6 0x28ac55f85cb0b9e)) (q (w 0x1a84379883d107e 0x113435886a90b62 0x1a5c1bd80609887 0x1aa42d885cb123e) (w 0x183c5b74c458fae 0x10b40cd8925116e 0x235449185510aaa 0x244448b856d123a))))))) (q (q (q (q (w 0x1b8c2f784cf188a 0x246c48c8c430dc2 0x15b448e84ab0962 0x2dbe19e89170042) (w 0x1a3427081a515ed 0x31c0778a4b112a 0xb9c48782b5059e 0x15b448e8b6f124e)) (q (w 0x2bda5b7c33d1222 0x292c0cd84cf0d1a 0xb3c45b86e3018e 0x2474173890f0696) (w 0xc1419e89110ada 0xd2c45b43018602 0x15b448e85550336 0x17bc2678c451222))) (q (q (w 0x12c448c86e10dc6 0x2dbc1828301124e 0x1aa2180c9170042 0x10b44928b6f8b9e) (w 0x17bc2678c450aa2 0xb6a621c6e10dc6 0x12c448c8c430cfe 0x245c010856d123a)) (q (w 0xb9c3814c458602 0x24441808c45124e 0xb9c536890e8603 0x1afc125834e988b) (w 0x243c13a833d1886 0x92e16782db05ba 0x2464125867f1885 0x47c62289270962)))) (q (q (w 0x842b6891d0602 0x2baa125c911122e 0x2a9437143018956 0x127c33e845d0dc2) (w 0xad457587c915ca 0x3bc07180f701e6 0x249c1738c45121e 0x247412585210602)) (w 0x92e48880210ada 0x249c1738c3b1889 0xaa59222 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372529668),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(15,136902553690209),(16,118758531342376),(18,1044961022799618212),(19,3121495),(20,105015374364830),(29,125355601207437),(42,349848991503896582417714721490458547118212),(46,107598678076773038304157764),(48,1032477055597741123325957677124),(61,1843241),(63,9335065929974743187604),(66,15089733908562725355524),(67,1053941829479948436),(69,68915450241121649538793604),(73,62870636662092569238446216),(74,1085485721589112977),(77,549707644132965457774102315142),(78,113260906135695),(80,136904768757913),(83,1720443782971269151),(85,53198639737299335484866695),(93,309521886338974382107604516944),(97,972895731307806868),(131,1711436585126035516),(142,206716307144808),(152,299617157098894243277373513760),(153,93092785762510957579747364),(158,75564874335441879278280861),(159,5608413749481610649624),(160,860283196876742803),(164,837758051981418645),(168,13872496543863466238025),(169,2352999702804366477644617023397920),(170,77380587570808037050065044),(171,15705030828),(176,8412530547011919970436),(181,137454121795771),(192,87971199090697),(195,309521886338924840862301519904),(197,1932097572764876880),(226,37726326911395888908875659220119012957561662308386),(239,10773132750418941878276),(245,102762974748764479068676164),(248,810742502202318980),(249,1026919682631073957),(250,1026915284316102788),(251,1026919682631049348),(252,1049460773465284775),(263,136351522684969),(264,11946811551),(265,98959536496665),(266,3514711),(279,14794766160564486242338),(290,103366241001619),(293,9445872479810383716392),(298,131401304367238),(305,1720442135784071215),(315,122057536045215),(319,138555311210682),(321,122105418783587037975224354),(325,132506722255023),(330,131944684003345),(332,98966247473193),(339,6896643234174050055772321172045844),(343,1080968925809049744),(383,1130528863346401448),(384,75263638914627512618967080),(387,563016480854884414),(393,131949516365865),(405,8633927506343123763357),(407,9335106447525364908189),(413,76171218997788997823201428),(416,117110606307481),(419,14093861976346131390495),(420,14130737433051805564959),(424,1932097572764778528),(425,4612122915425703477313),(428,107598936367221066481573924),(432,80273342496835),(437,887298196832829572),(438,896305396087570564),(439,950348591616016516),(440,124804368744580),(444,12148048020),(450,11953940561512800755716),(455,116561924366468),(456,125358017388676),(457,125358554259588),(461,1468216364308684806),(462,1468220762757849094),(467,117661570228358),(469,1135032458745126981),(471,1540284404713799750),(479,15053020595190753755202),(481,923326993851793540),(484,932334193106534532),(487,986377388634980484),(489,119860593524899),(491,1032477055450153654989127032909),(497,16712081624),(498,126034501605920164077404172),(501,1589837746590695486),(502,4501537032072843501599),(507,139100368904339),(514,1720563079982997519),(516,124825649582289029129879566),(523,122060287959253),(526,1837530228068040750),(530,123314603042287727034376258),(533,138003206561990),(538,2271892346101135253292025345753104),(554,65969876167093161302309371872576454660),(560,1053940730773733538),(561,981902380739747986),(566,1531274456545656852),(569,846776246755106969),(570,309521886228262385869476298788),(581,125352446664809),(584,3383639),(585,9335097462319832473764),(586,131957436039342),(598,12147916837),(608,124826092304153396034289690),(613,1017933926738911410),(625,1080994217999302828),(653,1135030266232471708),(655,3088737),(672,2535581006341135180018942040219656),(681,1967626492090101650069814245589012),(692,16711983320),(693,98964167098409),(694,123706333667368),(701,222108060508226),(719,1135039063399170220),(721,125358554259621),(766,107599010100150317097787465),(768,13429734148748914294828),(769,13429788193594314162220),(770,2515288693821595319438654726225964),(776,83571004407849),(779,968391031027835033),(780,1053947328648847525),(781,118761685925983),(785,1648379043718479918),(789,131957435981998),(805,126035128903311658865688636),(813,76473745654672370307825840),(827,287231408959917638049996210196),(828,129359564235807841105625138),(864,139100368904325),(865,1720442135985766462),(870,12544348966810663952413),(872,1711436585663037532),(873,85768416796697),(890,210014103650366),(891,1139540462862303419),(897,104464879353896),(900,14351864145614343290884),(901,1134999473396129817),(902,14499438098204019703812),(903,12544222866021097578525),(904,130857454837958),(905,14647012050793696116740),(906,14499618255385133416482),(907,14942159955973048942596),(908,4612235505416387600413),(909,107598124629397786098835497),(910,1540284404713824326),(911,257520848017045989605989679112),(912,292183169190877664491053039648),(913,2535588430354003079091302705692692),(914,3547445),(915,3186971),(917,125350030385216),(919,12987016787981905764384),(920,3547409),(924,10293760624173689438274),(925,136904768659609),(928,3318043),(929,3350811),(930,19275672131039408277628379748389519372),(931,299616552193190517850470219807),(932,3383583),(935,3547423),(936,3350817),(938,14094330394692675158078),(939,292188911588520833979833827348),(940,1860039978257104966),(941,136905372737752),(942,5192920853161189796119410466488524),(943,3547433),(944,14352044320389790793794),(945,14610298719827390726178),(946,14499618272979467206722),(947,9298019300196190748820),(948,15089914065743839068194),(949,3350833),(951,3416373),(952,15532680978203457241108),(953,1049457474863251634),(955,250093207781356229803022483476),(956,3350845),(957,129202415255684),(963,3547457),(964,3252549),(965,3252551),(967,3285353),(970,1720474571646091358),(971,3481929),(972,1481750805778169960),(974,14794766178158820032578),(975,14942340130748496445506),(976,12544348966810663755796),(977,224307083763778),(978,126035018231867610875183154),(979,127243944051482240049889330),(980,80273342496803),(981,80273342496875),(982,13134604256868827963428),(983,118757994471557),(985,7969952822021810364549),(986,4612077878328240087065),(988,1153060604975915181),(990,160630060596891669320068071977207424327702),(992,13023923784178958221332),(994,1013428127752511641),(996,756685010740740136),(997,2150145892881844370974053398265860),(1001,1026900988382969956),(1006,140754200305879),(1007,8412688192243149996164),(1009,80273342496840),(1010,954843394345042004),(1012,37783101282028116576272420),(1013,3449189),(1014,3481957),(1017,80273342496832),(1018,307042983687519092713074475052),(1019,37783433305411991298629661),(1020,4353868500592792944672),(1024,1134987379439861884),(1025,114852565098911132782731356),(1028,77380587593326035388268757),(1030,3481969),(1031,130857454518438),(1033,124826092412252981700476978),(1034,1080944183911415920),(1035,963850593599782998),(1036,684627416702812184),(1037,1008886589873487968),(1040,4612077876679308206102),(1041,810728206269186100),(1044,657604719426961424),(1045,881448370804924729786653646889),(1047,37783433323428041827393568),(1048,8412530547011919970441),(1052,37782141889192951520952351),(1053,1117012568181407864),(1061,14020088513050473963580),(1066,127558517047465),(1067,1080943080238489649),(1084,5192923329040936262423041348542620),(1102,77380587633869427754893516),(1114,711649014467035166),(1119,163),(1136,633901773527709959895014596805),(1138,1031423831812767891),(1151,139104932995288),(1152,911161652015335430037306875921),(1162,1026937271394050132),(1175,810733703222796349),(1187,950352440980553860),(1199,77380144799411771899838671),(1201,125356406153333),(1203,1026919679208005684),(1205,1135032458745421929),(1207,130857454813353),(1209,564567155771003225575670390932),(1210,99136086640987943144554504),(1212,107600485893721058859302980),(1214,128655008481428),(1216,1032498818955718821412696924228),(1261,37783101282034714451451940),(1262,99517413433477),(1263,1556661),(1264,846776247090651269),(1265,1720443785051881534),(1266,12618104422856248696854),(1267,1080994217999302821),(1268,210013029818430),(1269,3416421),(1270,138001327235220),(1271,2810185),(1272,3416445),(1273,3579082729299630407712),(1274,12581147876616525348872),(1275,309521886338974382107604516896),(1276,140754200223957),(1277,130857454428326),(1278,77380587534779238151790760),(1279,12544308438262644121620),(1280,6494006103054195196039),(1281,3383679),(1282,3137917),(1283,37783211921961261162004511),(1284,2535603292889062655211326757535792),(1285,119858781192347),(1286,8744567407048492089396),(1287,1157564209166024768),(1288,1013428674085724296),(1289,977347095474798616),(1290,977347096280104984),(1291,14130498728526183006240),(1292,8117540287063797440665),(1293,136905372737689),(1294,277332120402534598015944507438),(1295,292183169190877664491052728342),(1296,36876591425296876916408352),(1297,1724931989905735712),(1298,36573474423088291454156820),(1299,9150598458997050638366),(1300,881516070503235676836121051156),(1301,3416405),(1302,2892117),(1303,114852565098911132782395437),(1304,3514721),(1305,240188780329896536974230421536),(1306,15347983837391013412896),(1307,1720443785052012638),(1308,3449173),(1309,127558516547719),(1310,1720439936224313427),(1311,1458239),(1312,1535780805421957152),(1313,14462382474972792766470),(1314,689132662241525788),(1315,12986944727638753280032),(1316,8191070527389791625358),(1317,6198795141428650868776),(1318,3137905),(1319,9150274193224595308596),(1320,9445872508951536042172),(1321,972894629648343176),(1322,8855126288044705611828),(1323,2150158270771006118241827568320546),(1324,11946762375),(1325,3514697),(1326,4612068869479718101021),(1327,7674638256168252833801),(1328,990910679707459732),(1329,115465034242424706859458622),(1330,12752068743),(1331,9445872513898734067869),(1332,7969709598505209856136),(1333,9335025395928627650708),(1334,12617949332),(1335,1720439935351873598),(1336,1116972980930379896),(1337,9445872508950931939516),(1338,2793781),(1339,977365239832690760),(1340,2924885),(1341,2353017036080758018233946767392788),(1342,130857454583977),(1343,139100368904340),(1344,3514709),(1345,725165861937872960),(1346,725165861937872926),(1347,127554691555464),(1348,3449209),(1349,3088725),(1350,8302007697010741903496),(1351,1720439935150547006),(1352,1728678),(1353,1720439935150309427),(1354,77380587521269540660576461),(1355,12987016787982039646225),(1356,14905446625006743552034),(1357,15200626083974682902576),(1358,1044931881915711623),(1359,1535794001306615912),(1360,563016480854868028),(1361,136903694803111),(1362,1116996072956436520),(1363,1711436585662906428),(1364,1711436585663037500),(1365,279807698175895011507852148768),(1366,6896653167013176940455133813817412),(1367,1139531116677685405),(1368,968371786755506323),(1369,118757524570133),(1370,7969714102104837128325),(1371,5829855727766254919704),(1372,12101951378660031799366),(1373,3449175),(1374,968373436022947987),(1375,3449161),(1376,257520848090832965900827885576),(1377,257520848090832965900962103304),(1378,96718234826097955610812433),(1379,9187523506980572004504),(1380,102762974766782726070222921),(1381,623994323983129723818510745796),(1382,299617157098853708131478446100),(1383,810733700538114069),(1384,9335106447525834768546),(1385,3121493),(1386,279807093712985204193264795680),(1387,9335106443127318438036),(1388,1080989261941514281),(1389,12544308441011691626564),(1390,309521886338870791067555569684),(1391,8191210155471317229725),(1392,9335097462319832735908),(1393,12986944728738130296861),(1394,13356122247),(1395,1026919676791791668),(1396,954816452953907229),(1397,963862685744357416),(1398,114852565098911131373248581),(1399,1585320401255964704),(1400,8892375604550803300525),(1401,125906699329709),(1402,1080925489998766149),(1403,287231409033736142290602426388),(1404,11207704616),(1405,137454121820307),(1406,12617949348),(1407,118761685827750),(1408,1153060607593251003),(1409,279804977834523939713378205728),(1410,8633913990596103823522),(1411,99136086609449551411879944),(1412,98967321321497),(1413,99136086640987943144570948),(1414,139104932995304),(1415,1026918033095172228),(1416,11207770152),(1417,7708197100478817945883887129886780),(1418,14610298737421724516418),(1419,125358017388709),(1420,1482815),(1421,99136086627470547662479430),(1422,287231408701640696420439924756),(1423,2924873),(1424,4832174105),(1425,9150589481488032718968),(1426,465520165232438132129714577448),(1427,756695457309204614),(1428,99517749108884),(1429,12138480064792407605268),(1430,2292162378420493901112137591865376),(1431,79172421296209),(1432,119860593524800),(1433,963862685005914137),(1434,8560320698775009263749),(1435,63473111544889081540380588062842126370),(1436,285878490587646388175543575564503618852823269055496226),(1437,954855485616955417),(1438,136904768676053),(1439,98960341803033),(1440,7748434239113395339411),(1441,15770918937),(1442,117108659953811),(1443,3579060210201176481821),(1444,138549740404789),(1445,117659019165749),(1446,116559507521589),(1447,136904768675993),(1448,812120101569144593535388164121),(1449,29319661241973535297241117),(1450,118757994471445),(1451,14130714927699528908848),(1452,1482918),(1453,140754200305877),(1454,16712081633),(1455,12819210398),(1456,127558718374054),(1457,136904567210150),(1458,435807185773826451725500874887),(1459,972864940955279495),(1460,13135108664975164244003),(1461,3121509),(1462,12617949221),(1463,17181909233),(1464,12617949317),(1465,118761685827731),(1466,107603696131599640461901891),(1467,1535796200195457084),(1468,130857454837926),(1469,12544240880419607183380),(1470,12544812837572283203604),(1471,8634107666271606988965),(1472,136904567431383),(1473,103065206253218178899132484),(1474,59155838735741777242160202555335680068),(1475,841868142127126952721036771348),(1476,1711506404651393084),(1477,124255954919495),(1478,1711436585461653564),(1479,11946811455),(1480,14020088509750529499195),(1481,12752142511),(1482,4464580491881843695638),(1483,4612231011162609123357),(1484,995364245246640188),(1485,9445872513900143747260),(1486,14020088509750529450013),(1487,54710092132703402162421800),(1488,7969952822025031950489),(1489,124807187701924),(1490,99136086640974748669059080),(1491,1711436585461653596),(1492,1531287651155091523),(1493,99135754491495030840434705),(1494,307042983687532610109160570929),(1495,972875386785570951),(1496,1458311),(1497,1139542110049312935),(1498,1720442133703827487),(1499,99517077856296),(1500,131404391661743),(1501,1031423832416747653),(1502,1482927),(1503,3088741),(1504,1139539361270243490),(1505,389329884951174371177438968872876080513038),(1506,1482887),(1507,66527500435497),(1508,1017928977191755954),(1509,4612068869480053448724),(1510,9335106443127586832532),(1511,107598678058756989990314020),(1512,210014640627806),(1513,881448370657337264750505599044),(1514,115465402830529009944223776),(1515,108312969494662),(1516,8634103167071704154212),(1517,3088713),(1518,1720480069204230238),(1519,118761685827679),(1520,107600485893723258083909700),(1521,118761684983879),(1522,13134604256868827963460),(1523,5111721884059016084216892993274004),(1524,981902380337037398),(1525,4624904425887858496098639644131473),(1526,115154464449364470646194244),(1527,9335079421529420005533),(1528,1026924081281597608),(1529,1085495066834100390),(1530,5192923331761462141452026243301538),(1531,125356473647262),(1532,309521886338924840860153806877),(1533,14942340134597927993410),(1534,14610298741271156064322),(1535,287231409033704604446813823001),(1536,1121517267924459668),(1537,1080987069898653895),(1538,12987070831177568526368),(1539,12987070831177568092189),(1540,12617949347),(1541,118761685926023),(1542,1032496701269499159556171407428),(1543,1032479775865302696979031826500),(1544,959366236432547868),(1545,1049447026616762533),(1546,1589821251701473300),(1547,287231409033736142291944603668),(1548,968389929234120836),(1549,70730019575680607756501149),(1550,131957436063918),(1551,1531340429323894851),(1552,130307430326404),(1553,4219177000816275458383814962774080),(1554,180326886932547),(1555,2535600817008651993512356727980064),(1556,114852565098911132446892085),(1557,140754200223897),(1558,959370086871089305),(1559,139100368904345),(1560,12986944728738130567197),(1561,139104932864216),(1562,9335178533710866424028),(1563,102266528186526),(1564,118757524668449),(1566,139104932864153),(1567,9445872513900143747292),(1568,1855536379099578448),(1573,972875386315767943)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2668260,get4 s2668260 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2668260 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d4a5cfcb71173d 0x3b43e44b53834a 0x243c5a9889501c2 0x66c2ac4b9f973e) (w 0x21045248a31116e 0x187424a86f50836 0x50406286810b4e 0x21320a0c33d1222)) (q (w 0x6340d6812300e6 0x11c4164858a9877 0x247c1bd85b51887 0x19b430e85a70afa) (w 0x27ac50186f30dea 0x15643eb87d51456 0x22540a087c91876 0xb3c487869b16a6))) (q (q (w 0x9d400f8209173e 0x244416d82dd067a 0x12c448c844d15d6 0x84255891b0d42) (w 0x247448b8925085a 0x6c40c441418ada 0x12541a2841b116e 0x187416b82790dea)) (q (w 0x1c741ca85a70b56 0x225434184911406 0x10b415a890f16a6 0x7c2d44c3b924a) (w 0x18ec30e8c458b4e 0xd7426786e50bde 0x1f5440385590aa2 0x50433f86831876)))) (q (q (q (w 0x246457586a71222 0x84255891b0962 0x2a9437c8925085a 0x15b448e89170496) (w 0xd761a681568283 0x106424a85450462 0x27ac6214545988a 0x48a31dc6971456)) (q (w 0xee42ac805b031a 0x243c31d87930fae 0xdec2da8b9f059e 0x15f416e891f0412) (w 0x5042a286830af2 0x2bac492844d085a 0x1a9c37c891b1232 0x92c55284ab0962))) (q (q (w 0x842b6891d1246 0x15620a0c911122e 0x18ea125c19b0a4e 0x15f448f837b0b6a) (w 0x84445b824b0fae 0x248c5a98895065e 0x10b4488814111aa 0x1a0c2b6891d122e)) (q (w 0x1a5c56445458af2 0x15e42be891e8af3 0x6942ad87d71456 0x243c19a889509c2) (w 0x10b448881410a8a 0x15162b6891d122e 0x1c72552c48515d5 0x311413c85ab072a))))) (q (q (q (q (w 0x2b443ea84910b96 0x1c3c0d2890f0ab6 0x2b2646a892309c2 0x55c2e5827d1889) (w 0xcdc2b6891d1246 0x248c5648895065e 0x119425a814111aa 0x10b448884850042)) (q (w 0x15142b6891d122e 0xd341f688b68a8b 0x18ec333866d02ae 0xcd41978337121e) (w 0x16d42bc84e1112a 0x28ac2a2891f06f6 0x24440a088d51246 0x15b448e8917085a))) (q (q (w 0xcbc19b835c8a8b 0x248c2a884e1112a 0x92c45b814111aa 0x245c21685450fae) (w 0x2a942b6891d1222 0x2dba1aec56d123a 0xd7449285458df2 0x842b68465096a)) (q (w 0x2f04487435d890a 0x12c4333c92705ce 0x248c1ae8aa59232 0x504488802111aa) (w 0xd742268aa486bb 0x244401088d51246 0x12ac333435d8282 0x248c0a0835d1236)))) (q (q (q (w 0x506488802111aa 0x247c1aec57d0b2d 0x96c12985b10b72 0xbe444a823d172e) (w 0x235449183090656 0xad459282ce8ccf 0x306c3b346678cce 0xb7433389191496)) (q (w 0x23544918bbd13be 0x199e48782b51252 0x199a525c4910919 0x50448b892705ce) (w 0x175435446679222 0x3b40398122954b 0x199c18080209593 0x1652180c56d123a))) (q (q (w 0x17bc592c5cb0afa 0x15e43678373123e 0x1a4c51589f10c96 0x2e5e35089e296a7) (w 0x1f5c41e855506aa 0x2edc487831b16a6 0x246422684df0602 0x199c25584b11236)) (q (w 0x245c48881411252 0x862b6891d0042 0x139c44a8bbd1835 0x301448c85550283) (w 0x6ac46a89230fae 0x21c4172890f056a 0x9f45dc43018042 0x235449181408adb)))))) (q (q (q (q (q (w 0x21c4172890f056a 0x2ef448741418042 0x199e010887105ca 0x2eec48f8691154d) (w 0x306c44a832101fe 0x2d4e49182b511aa 0x15543ea8a03172d 0x243c0d589df067a)) (q (w 0x504010887105ca 0x2ede22b849a973f 0x2b945cf891b0946 0x277c3b380eb0f92) (w 0x5043338c1b16a6 0x243c15a88d51246 0x21c4179892705ca 0xc044f886c50042))) (q (q (w 0x4c08187668283 0x31c57b41038016 0xcf4081832b059e 0x235449189df177a) (w 0x137c34986c50356 0x243c15a81411232 0x40e010887105ca 0x199e44a80e70f91)) (q (w 0x1b2c184832116e2 0x1a4c063846f0cde 0xb3c195876696a7 0x40c4ef8bbd16a6) (w 0x27c40a0891909be 0x248c36283011456 0xb9448782b511aa 0x2f32081c02110e2)))) (q (q (q (w 0x243c15a88d51246 0x24a4010887105ca 0x3ac3e441418206 0x2f045b8430181fe) (w 0x40c49488d51246 0x8443882e5121e 0xdec5bf891e96a7 0x1f5c515846d122e)) (q (w 0x2b442708afd0aaa 0x3045de82dd112a 0x24645a987c901ce 0x248c0a080c70602) (w 0x243c15a81ab11aa 0x24a4010887105ca 0x8245b141038206 0x2a925a9cae50283))) (q (q (w 0x19bc5254b7f8df2 0x1a842ac83ed0faa 0x243c5e281029497 0x40e010887105ca) (w 0x31121f5c3eb0aa9 0x18745cfc5cb0afa 0x2f062e586a89773 0x1154084810d0109)) (q (w 0x1022084cb15077e 0x124430f8397080a 0x2ee4377410d9406 0x10265268636880b) (w 0x2dda081c1031221 0x24a427387a10d26 0x27741848ad1112a 0x112c06087c916e2))))) (q (q (q (q (w 0xc0448c801f093e 0x31c1a5823d178a 0x25f45de89df05ba 0xad4575852b116e) (w 0xb94179890f124e 0x21c446a89231222 0x40e08185210042 0x11c23d0c791076d)) (q (w 0xcd444a4a4d9706 0x28ac2388aad01a2 0x15041dc89290f26 0x247c218869706f6) (w 0x16c45ae85cb124a 0x1f7448d844d0d52 0x245c0328b5b1232 0x40c48e82e5121e))) (q (q (w 0x21c448882f3124e 0xcc457940658042 0x1bcc35c81c48663 0xed41dc84870852) (w 0x280c3cb823f0d42 0xd2c3d887b7047a 0x2ef445b8471067a 0x42c08c811b13be)) (q (w 0x248448988d31246 0x246c22685b111aa 0x1a5c5ae89250fba 0x1aa42e5891f06f6) (w 0x2464172890f122e 0x249c081891d16b6 0x84438891105e6 0x17bc56886e08237)))) (q (q (q (w 0x19b435985871252 0x16c446a89230d62 0x11c43db87ed0462 0xdec15a8b29018e) (w 0x172c48f8697122e 0x1f7448d844d0d52 0x2d6c48c82e5121e 0xbcc4938103123a)) (q (w 0x150601088711222 0x2bf44fe856317d5 0x23544918ad10f72 0x2134081891d0d56) (w 0x243c35485cb00ca 0x2444179892705ca 0x1ee6118802110e2 0x212c2c7830916d9))) (q (q (w 0x15043dc89290be2 0x19442685b10376 0x1edc3f68b5d124a 0x31c2388a81106e) (w 0x245c1bd82b51652 0x1aa42e5891f0d2e 0x243c3ee891b089a 0x24745ad891905ca)) (q (w 0x244417989270206 0xb745fb802110e2 0x243c15a86a90b96 0x2444179892705ca) (w 0x2252032c02110e2 0x20843de892917de 0xd3445b81930a6a 0x2fc417c823d0d42))))))) (q (q (q (q (q (q (w 0x2354491833d00ca 0x24643ee891b089a 0x40c48e891716b6 0x243c35485cb123e) (w 0x2444179892705ca 0xb6c08d802110e2 0x2444172890f056a 0x1c0a032c02110e2)) (q (w 0x84438891105ca 0x150607c8bba8237 0x15043e480e712f9 0x243c15a88d51246) (w 0x84438891105ca 0x1ed45c0891a8a83 0x1d9c19083011232 0x243c15a8541112a))) (q (q (w 0x19437d892905ca 0x21c448882f3124e 0x46c081891d0042 0xb9448782b516a6) (w 0x21c448882f3124e 0x2f14487411b8042 0x84438891105ca 0x2dc433382ce8a83)) (q (w 0x243c15a83090642 0x19437d892905ca 0x21c448882f3124e 0x1504081891d0042) (w 0x16d402e84708ccf 0xc0448c891706f6 0x28e43f5897d018e 0x150433386c91066)))) (q (q (q (w 0x46c48f86910be2 0x1bec49289290d66 0x243c49380650dfe 0x247448882e505e6) (w 0x248c01088710206 0xdec236402191aa 0x2dd45df86a480bb 0xb72032c96d0b66)) (q (w 0x15f434341038406 0x11ec01f847c8237 0x150603a8ab48603 0x199e26f86931751) (w 0xb5416782b917ad 0x138423642b98902 0x2ee44b6470381a2 0x1e5c4208b1b0dea))) (q (q (w 0x1ed62928c308ecf 0xd8c1b285bf1615 0x1ef62dd858a8f73 0xed23eec1e705a9) (w 0x441b0484d97b6 0x1acc40948718036 0x1e4245bc7b1112b 0x7643de47598eb2)) (q (w 0x1ef6347836906c6 0x1c7246ac25703e1 0x11ac4b287b10922 0xd8c1b383650956) (w 0x5b401881249237 0x18cc37a412581da 0x1264209849a956b 0x2bce251849895d7))))) (q (q (q (q (w 0x6dc5a9c0770245 0x11f41f7847e96db 0x2ea65f3847c96ef 0x2dd25dcc19b0aa9) (w 0x15a45bac96d0d22 0xd945854bbf92fe 0x115c5794b0b86c6 0x2f161c7859895e7)) (q (w 0x1c6a48dc4df1235 0x244c4b68b0b163e 0x173c2e985cb12ee 0x1c6e1b483630b62) (w 0x2c7e1b38365075d 0x25825edc0f71259 0x3c45354a25944a 0x2fae22b84a517cf))) (q (q (w 0x2fbe3dc85bf0f31 0x28920cac1950aa9 0x226a512c0c701ee 0x258261dc0f1064a) (w 0x38c55e4c4388e2 0x311e0dc88bc957b 0x21c2624c3211541 0x1662438c971002e)) (q (w 0x21343524c4d8afa 0x21c2426c36306ca 0x28ba627c5370a72 0x10c431e4a2f863e) (w 0x214c4a28c518536 0x3941b04c538386 0x1bfc2ed86ae98ab 0x2dd65ba897e98af)))) (q (q (q (w 0x1d9a62cc2970c79 0x25843e18215085a 0xd94258848912ba 0x1bd23b3c52506ce) (w 0x3d462a4a239446 0x316e0788c0098ab 0x3176038807506c1 0x298262fca9f08d5)) (q (w 0x1262630c0f7094a 0x3dc6214c6388ba 0x31961cf849c9887 0x181c515866712fd) (w 0x319e3528977103e 0x104c24d86810b4d 0x214a632cc650832 0x2b8c217889b037a))) (q (q (w 0x209c52d8a310762 0x1a341b183650d4a 0xaec30c4c69831a 0x89c11482dd05be) (w 0x25c42e289130406 0x31b6634812a98d7 0x1a74636847b12c1 0x148462784c312d2)) (q (w 0x3194438845d0932 0x1ab44bd895d18d6 0x25fc1928aa098cb 0x11ec44d84cf0a1e) (w 0x185c23f80f1125a 0x1a042ca4c6d88ae 0x28ac559847098df 0xd9c352881f1567)))))) (q (q (q (q (q (w 0x31b44b0868d06c6 0x1ab44bd8c6b18ca 0x1ab44bd869d12ba 0x239607188e498cb) (w 0xb9c489892d18ba 0xaf416e4c7185e2 0x31d61018c5d18e7 0x251263bc5c51226)) (q (w 0xaf40814c7998e2 0x25ec63c8c6498f7 0x23542ca4c658d5a 0xb4246ac6810b32) (w 0xbc448981e7144a 0xb9c49682b50a4a 0x31944b2836306ca 0x89a512c969128a))) (q (q (w 0x2f6c4b04c7d8406 0xd9c3d8847105ce 0x12225edc0c706c6 0x25145ed84910a6a) (w 0xd940948a11117a 0x31944b2869f06ce 0x31c6214a25944a 0x28925edc36306ce)) (q (w 0x31ba512c94518e2 0xb3c5d084830dba 0x258449682b501ee 0x1a24346868f12fe) (w 0x1ab44bd46dd944a 0x1a3435246dd8dba 0x207c02d8ab2944b 0xd8c1b38a25109a)))) (q (q (q (w 0x16c434e8ab38d1a 0x130c20988709887 0x31b423d849b0932 0x21c636e85b108ae) (w 0x319609581c310a5 0x1b744388c4312c1 0x21c64ae856912f6 0x4a422d8075128d)) (q (w 0x214a4a3c8e308fe 0x296c0e18c250862 0x1a945f7882712d2 0x3174496812b0d1e) (w 0x25844a380e501ee 0x25a24a3c95d1566 0x2fbc02d806718ca 0x3dc5e64c43909a))) (q (q (w 0x1a3c4bf892d056a 0x251c4898c430d12 0x25c44718ab312c2 0x251e4ae897b0b62) (w 0x1b744a385c912ed 0x25942b4897b0d3e 0x1a844b246dd90e2 0x251e36e84ab10e3)) (q (w 0x251c559c69d12f5 0x25dc19e8766928f 0x311412b864102ae 0x16644b489650d52) (w 0x12cc25585cb164a 0x15f44a386dd12e2 0x80c2e089128ecf 0x181c2d486a512ee))))) (q (q (q (q (w 0x1bcc4bf861d0cc2 0x20744208b970dea 0xebc2928491042a 0x2f362be836706ca) (w 0x31e45f78c6b18cd 0x12944b0895d0d1a 0x251c36e8bcd12ca 0x48a5e6c76712f6)) (q (w 0x11c40dc8c43818e 0x16c29a8a2b117a 0x1a944268307103e 0x3196346836306ce) (w 0x214a633cc7718d5 0x10c409188bd036e 0x122461280c70a6a 0x28ac2488a5b08e2))) (q (q (w 0x207c40e882700b6 0x181c4bb86a5109a 0x1a346338c6512fe 0x12bc4b2896112ba) (w 0xcf45e689690952 0xd9c4b8836502ae 0x25ec4a386dd06c6 0x16542cc82570ece)) (q (w 0x70c6214bcd8afa 0x19c515885308e2 0x2fbc426881f12d2 0xd8c1b3868d144a) (w 0xebc4f787b897df 0x12bc252896912ca 0x21323dcc36706ca 0x25843468bef00b6)))) (q (q (q (w 0x25dc489895d0f72 0x2f342d885c90b9a 0x251c36e876712f6 0x1d9e17389448dbb) (w 0x2dfc4bf83531289 0x1d64585494792ee 0x25b41b383650b6a 0x25723acc6dd12ba)) (q (w 0x124440e86a50b72 0xd9c1b285250912 0x1aaa4f7c68b0d3e 0x246c4bf4bcd8962) (w 0x258434b83e3161a 0x27bc4bd85cf0e76 0x1b744b6875912ee 0x259425280c28eb3))) (q (q (w 0x130c2a140c38eb2 0x4ac23d817f1237 0x315402b805105be 0x126424d84130186) (w 0x25942a384a508ae 0x207c08e40c38eb2 0x1b94197889a93df 0x133c270897f0bde)) (q (w 0x27ac60f86670b0e 0xd8c4b888e31456 0x28925f7c96106d2 0x29fc44d4c438d3a) (w 0x1384063897f125a 0x307c23886670f7a 0x310c40f8a2b13d6 0x2584345836306ce)))))))) (q (q (q (q (q (q (q (w 0x80c48947bd8b72 0x18ec40f47bd8f7a 0xad4496811d0c77 0xd8c1b387bd05ba) (w 0x16e44b0868b06d2 0x1b744b680c312ba 0x1ab42d0849a8f7b 0xb7c60fc2db0d0a)) (q (w 0x1c6c4ae4c658956 0x31ae00f849a8e37 0x19f45858bef0f25 0x25742e7877312ee) (w 0xb5c13a86ad0b62 0x258463286970956 0x1b744b687bd12f6 0x24b25f7c75912ca))) (q (q (w 0xb7415a86ad0e36 0x1ef44bd84ab17de 0x30e061875912ca 0x24b444d80ef12f9) (w 0x20d4425831b0642 0x25143598b750fda 0x1ab437f85b112ee 0x25b44b888e30d56)) (q (w 0x30f44bf84b30dba 0x25ea36ec0c312d2 0x11ea36ec6dd0ece 0xad4081471b8a0a) (w 0x244c36e892d0eb3 0x1ef607b82d08dbb 0x30c4b4807b0db9 0xdc01f81288187)))) (q (q (q (w 0x70c63a80788dbb 0x30c36e8129024e 0x13c0288afe80f3 0x31961e2854297df) (w 0x131c0ac80791751 0x116c093847d018a 0xe341b08c55057a 0xbc44bd40798186)) (q (w 0x244c3c989eb177e 0x4a402d8071076a 0x2efa0acc36306ca 0x21343c9897b13d6) (w 0xd8c1b2805b076a 0x2ed462389689753 0xd942488a03075e 0x314c4b44bbf86ce))) (q (q (w 0x1b2461284e70c5e 0x20b43c88807154e 0x1a845d4812b177e 0x2ea6359895d0d8a) (w 0x4ac4b4818d17f1 0x12645f78521189e 0x226c34a8ba912ca 0x3c423b892d125e)) (q (w 0x1b1403c815901ee 0x1acc061895d070e 0x12c43dc897a80f3 0x25ea03cc95d00f2) (w 0x5662d885bf0e76 0xb9c6388a531259 0x25740ac807888ef 0x1a7c0324079928a))))) (q (q (q (q (w 0x12c4252897b12ca 0x19634e806482b3 0x31846008c3b1259 0x212c36384cf10e2) (w 0x1ee62f886910cca 0xd8462a845b16ed 0x21c606182090722 0x2252529c49912c9)) (q (w 0x1ee443882dd0562 0x2dd43f387ed106a 0x1944bd873b0b62 0xda41b381590dba) (w 0x25b434886c50186 0x176c39d406580f2 0x215434182dc80f3 0x25ec03c891282b3))) (q (q (w 0x1944bb82e705c6 0x24b407b897c80cb 0x25c4471894500ca 0x1e6248848880cb) (w 0x1ef23dcc5b118cd 0x244c44ac2b503ce 0x1a2c178892d12da 0x124440e86a505ce)) (q (w 0x25a44b2869f163e 0x25e25d4c4af094a 0x25b415a87bd0d16 0xd8c1738477125a) (w 0x27ba4bccba906d2 0x25e44b689eb0d16 0x11de4a28ba908ee 0xd8410082e31225)))) (q (q (q (w 0x24b406186dd057a 0x25e62588945056a 0x28cc290852514a5 0x2d9c429829b0866) (w 0x25e416f833d16be 0xd8444d8319034a 0xad415e8be7125a 0x25a406186dd0d0a)) (q (w 0xf8c4bb8945187a 0x214e032897f0962 0x1b74258856910e1 0x11dc4bd84b10186) (w 0x2fbc02a812a90e3 0xd7c55a824a80ab 0x8543c387d51082 0x25941d787c70922))) (q (q (w 0xd3445e852b00aa 0xd8411e8319034a 0xaf4429889b125a 0x2f9c19e82b50576) (w 0x21c454882df05ba 0x1b744b4894512ee 0x1cec61e8bcd07c6 0xd9423b897b0962)) (q (w 0x30c1b3897111c6 0x257202ac06512fe 0x16c439d897b0f72 0x174c39d405580aa) (w 0x1b742b4839280cb 0x214e02a80c308ef 0x2c2c4bf854512ed 0x12cc333c9690cce)))))) (q (q (q (q (q (w 0x258452d8a8110a6 0x25da438c95d00aa 0x12cc2b4875b16ea 0x2c7c4b4875b987a) (w 0x199a3f7c8710fde 0x28ac02a89610eb6 0x1f0c3cb87bf13d6 0x11da333c95d0fde)) (q (w 0x30c33389650956 0x31f4489447780aa 0x168c2de80370ccf 0x16c4061896d0726) (w 0x1d6e02a847712ba 0x19044bb85c30ccd 0x16c401b80410b2e 0x9f411e46678afa))) (q (q (w 0x78c16e82df0576 0x1fbe4b888e30406 0x1fbc48985c3128d 0x199c1c783f10b2e) (w 0x1d6c5cf857d0d52 0x12cc4b2896912ba 0x11dc2d888530956 0x1544b080c306ca)) (q (w 0x1524634812288ef 0x11c42358c25018e 0x209c02d8a2b14b6 0xd9c352884d103e) (w 0x1544b0868d06c6 0x11dc4bd895d0f72 0x199e23b897b0d3a 0x199e333807b12d1)))) (q (q (q (w 0x1fbc15e8c5d044d 0x244c10185a905ba 0x2582333c57d0cce 0x199a3adc055144a) (w 0x2f6c16847b98b9a 0x1e4c4968a2b056a 0x1ec4b48b0b05d6 0x244c2e4895d12ee)) (q (w 0x199c2d885910f72 0x11dc4bd868d0186 0x2aca2c8c05512c2 0x168c1bc466788ee) (w 0x1542c88393007e 0x199c3ad40c38186 0x11dc4bd895d0b72 0x24b431d859112da))) (q (q (w 0xda41b183670186 0x25ec4ae85b912c2 0x1542c8896d08ee 0x30e0f3837880ab) (w 0x5c008801b0fc9 0x3cc3f24379933a 0xe9460c439381c6 0x1f9223bc49d0932)) (q (w 0x2d3a2c8c0e101da 0xadc16645a38baa 0xa7c32a45d583ce 0x18ee373832f0c4e) (w 0x199e0ff829f0451 0x1a4c26f86b313ed 0x1ee602081f08eb7 0x21523f7c3351131))))) (q (q (q (q (w 0x6ac55b484d8afa 0x8f419786f690a7 0x33c06e80848def 0x192e26f864a90e3) (w 0x4400b801b1031 0xbe411e489b910e 0x1b8c36f825b117b 0xf4019822291c7)) (q (w 0xc8e19186ca8067 0x244e21781990ab1 0x49a4a3c0f31651 0x1734426495d896a) (w 0x137c4098c40909b 0x113435085250d26 0x239c47788eb085a 0x7340e584ab0962))) (q (q (w 0x8544f249618d66 0x113435085250cf2 0x1ce233cc1cd0396 0x137426881130c3e) (w 0x1f5441f85510dde 0x72c40987a70cf2 0x237c0e68007000a 0xfb4226852511f6)) (q (w 0x280c05346798d42 0x25963fe86228f4f 0x25a62738321030d 0x236a4b8c0f31775) (w 0x1ea4071886d05de 0xb3c16e820311a6 0x23f45de8ad116e2 0xb7410482b5038e)))) (q (q (q (w 0xbbc4694977856a 0x25fe10182d892f3 0x25e646d875912f1 0x2842e9807b11a5) (w 0x2e824f7c97910da 0x31c4ff49f78962 0x1134409897d0f62 0x23bc34984df0d42)) (q (w 0x1ab439d84ab11d6 0x73447e81c70396 0x242c359897910da 0x71e4f788f312ee) (w 0x258447ec7050d55 0x23cc0e385cf1206 0x242c4bc886d13de 0x2dac36341c792ee))) (q (q (w 0x258647b85f116d2 0xb3c1848b990901 0xdec2c5497781ee 0x234c17888da92f3) (w 0x71e0e389070eb2 0x4aa4f7c20716f1 0x7b42494a5397de 0x2ad61ef83b09567)) (q (w 0x258255bc3f1071d 0x1bba4b0c8f70d22 0x27fa585c6b30a4a 0x207c5124b1f89be) (w 0x2ca61bd85b9181a 0x2da25b5c1ff17e5 0x22425b4c8f70be2 0x31c07882cb064a))))))) (q (q (q (q (q (q (w 0x235c34a81c90396 0x10541d34b75838e 0x1c40914b798b52 0x1d415e87a89733) (w 0x80c5cc812305ba 0x2ea62e882288f53 0x2efe0e382e511ad 0x1a545b44bdb91b6)) (q (w 0x21b25b4c1c711ae 0xb8c46b4bf397b6 0xb9c46d4bf9838e 0x30660e388d7181b) (w 0x204c267844b08f9 0x1c945ba86b312c2 0x172c5b487f10fce 0x1a540e681cb0e76))) (q (q (w 0x241c25881c711ae 0x1cea3f3c8eb1832 0x1f9c48187f18b9e 0x2fcc4758c19120e) (w 0x2f6c39d886c8fcf 0x241c3f385b112c3 0x15e23f3c8eb1832 0x80c16f48b7916e)) (q (w 0x36c276872296d3 0x1a540e481cb064a 0x1c8a5bac1c711ae 0x235c34a81c90396) (w 0xb8c4694723838e 0x235c3548bdb8ba6 0x306448388db038e 0x72c26f88b6984b)))) (q (q (q (w 0x71c46b8695039a 0x1bfc3f48902839b 0x11340e481cd11e6 0xc6c60c89070fce) (w 0x30940e388d711b6 0xe5442641cd91ce 0x22cc29387210fd3 0x23dc226818d0362)) (q (w 0x234c5ba8891039a 0x12cc47984df05c6 0x236c60c89070fce 0x234c3d481c711ae) (w 0x137c39180c705c6 0x235c18d84b311e6 0x241c3f388db038e 0x2f6c35641cd9832))) (q (q (w 0x306448388db039a 0x7365f981c711ae 0xfd61fa825d09c5 0x4aa0d7c1af0ab1) (w 0x241a390c071096a 0x14942a847239832 0x1aa2448c42d0fcf 0x137439c48b38ba6)) (q (w 0x279412585510226 0x1dd4248810d1462 0x237c00380050eda 0x19e435c852511f6) (w 0x2fcc08b88e7085a 0x1a6c46d86f91206 0x1bec47981c711ae 0x1c8c0e6890b184a))))) (q (q (q (q (w 0x1c741ca8158800b 0x4cc3d440078406 0x1f542ac818d06b6 0x10b400280070922) (w 0x234c2e98bf311ce 0x236c481852517f2 0x309437d86f911e6 0x235c34d81c90396)) (q (w 0x7344858723038e 0x144b088ea800b 0x71c5ed88d6800b 0x13d2002c8db000a) (w 0x19bc1d7400787b2 0x4f2099cbd507f6 0x3034483413d8576 0x71c46b800502b3))) (q (q (w 0x176c35440058d42 0x235c5ed88da8393 0x21b425586ad038e 0x1447788db177e) (w 0x115c250807e800b 0x235c00281588397 0x15443b4005838e 0x5661b4857a80ab)) (q (w 0xe4a0e3c3690f45 0x174433341cd81ee 0xda62e88b6a86b7 0x20aa1c9c4fd1011) (w 0x16d4480457b8d32 0x19e62de8b508ccf 0x182302c5df0c09 0x1a5c1eb40618d2e)))) (q (q (q (w 0x1c8e34f8acc87af 0x308a39cc6911625 0x14c4086476d8366 0x1e8e0cf8bfe821b) (w 0x292a3d4c689184d 0x174431d48098a4a 0x11241e084468c77 0x11261788020888f)) (q (w 0xf5a415c6a11615 0x1a3439143d787b2 0x436211810c8e47 0x21b626884dd077d) (w 0x3f419a89ed14cd 0xfd40b648778a26 0x27d423543f58dce 0x234e226837b116f))) (q (q (w 0x1b9a46bc5db1619 0x21c443643f187e2 0x1434d857908e2 0x237e4e08bd891b7) (w 0x239e30783330dcd 0x89a475c79f02b1 0x156a477c0710402 0x41228fc6a50a3e)) (q (w 0x161a479c0130016 0x19cc33183770be6 0x13a4576846a91ef 0x37a47dc9f11456) (w 0x240600287090e66 0x22e07b808b0f79 0x122c4e185b9131d 0xd661ac884a8917)))))) (q (q (q (q (q (w 0x240e219842f131d 0x15d2483c50d0dc9 0x1812285c43d0a16 0x242e31b863d0486) (w 0x2f324b0c31f0d95 0x96445e49ed8e0a 0x29240b3816904f6 0x14424e4167830a)) (q (w 0x9ee5ab86f484b3 0x16241ef85f514ad 0x1bba2c4c0050b16 0x155245ec6b90a5a) (w 0x2cda4fac55907b2 0x1459c4a4b800a 0x1c260028708959b 0x1c32004c0050011))) (q (q (w 0x143e5470d800a 0x21600280848f97 0x1c5a389c0050e25 0x1454c4717800a) (w 0x1da600287689533 0x1c523b1c0050ec5 0x141174715800a 0x11560028454845f)) (q (w 0xa0a52bc00514ad 0x140e24283800a 0x4260028108838b 0x2a4a002c00510e1) (w 0x176c32d466b8cd6 0x222c25289ae8cb7 0x128c258887e90e3 0x168c1d5487190e2)))) (q (q (q (w 0x26c44d189d708e2 0xffc50e4a93911a 0x17842ac89f50c66 0x155a576c26700aa) (w 0x18cc30f876910da 0x2c2e13385e10522 0xd7a54ec0711539 0x1dbc518877f15da)) (q (w 0x29bc37a819b0eea 0x823bac3450a56 0x2c4e1718aed8406 0x26564ca84ab10f9) (w 0x2cde4d186f9133d 0xb8c0108b130449 0xb2c0eb85d30502 0xb9417180210eea))) (q (q (w 0x14ac37986610cd6 0x174c0104b13868a 0x10b45194b3985c6 0x267a5a8c6ad1426) (w 0x22325abc8890962 0x1aa25b5c4b111ae 0x2d5c59bcb6b166e 0x278c59c8b510d5a)) (q (w 0xb8c01082e505ce 0x2c4c1a2819b0a56 0xea61d4871c96a3 0x11c423289931526) (w 0x263c1d489ac8e3b 0x1c7458688890956 0x12441728a3308e2 0xd7c3bf8a2b0efa))))) (q (q (q (q (w 0x19844f189e90d5a 0x76c1c243a98de6 0x2c5452b802f0f12 0x28cc4fa8471085a) (w 0x27a41d486210c3e 0x1aec53786f50bc2 0x1bcc33082e500aa 0x1e14518877f1456)) (q (w 0x2c4c5a885d306be 0xb8c01087750596 0x1984335819b05ca 0xbe1a2852b0de6) (w 0x155c31f83e114ad 0x26444e2842d03b6 0x1784310861f0b9a 0x28c43c1880d0b62))) (q (q (w 0x27521c2c35f0f0a 0xe161c283a98ba2 0x219403b82030445 0xe1414083a90536) (w 0x15435d8a6f0dea 0x843ba82cb03ae 0xbc172888b05c6 0x19ac379866105ce)) (q (w 0xbe1a2819b0a56 0xe1607080ed14e1 0xb7238ec9131321 0xbc101877593f6) (w 0x1bd430e82e30042 0x2192017c3450a56 0xba38ec0770e3a 0x12c04247838592)))) (q (q (q (w 0x53c065817702f2 0x12c0bc40cb81ae 0x35e09c804b82ee 0x1c0678789800a) (w 0x1d843a187cd0196 0x15644fa83ff077e 0x1df43a485e10aaa 0x8a23c2c7851462)) (q (w 0x271403b82030b9a 0x18c430f858910ca 0x198453785e10536 0xa0437986bb0cda) (w 0x14ac1a286f504ce 0x4e404681789527 0x1d3c046c7410e2e 0x244c14787e11532))) (q (q (w 0x48c53b81bd10ca 0x2c4e457819b0252 0x6f43b1828f10c9 0x123408881230e26) (w 0x2a625a8c8af1626 0x21943a7828f011a 0x2d4438e80770fc2 0x66c06d80cf01ba)) (q (w 0x101c311408d818e 0x1da4097880502f2 0xaf422d828f018a 0x1f8453888650e9e) (w 0x1c7403a807100ee 0x99c44585e10336 0xe542e88a7c825f 0x4bc0948871075e))))))))) (q (q (q (q (q (q (q (q (w 0x2a4c4ea808d1342 0x222c3c2835f04ce 0x66c55d87eb05ce 0x1bd42f0861d13d2) (w 0x31c35d8a6f13c6 0x1e0c1728055005e 0x2361a2852b0de6 0x4e4589811102ed)) (q (w 0x1c06780dd000a 0xefc3e6873f0196 0x27d41ff87610f3a 0x222c38e85550ab2) (w 0x1f641af826705ce 0x15404687810e9a 0x1bd42f0819b05ca 0x1bcc35d8a6f13c6))) (q (q (w 0xbc06383450a56 0x2361718020800f 0x126423e84131235 0x1c046412f88ae) (w 0x1c7638b8a98800f 0x2de05a80b702ed 0xefc3a6c40702f1 0x1784272814f0196)) (q (w 0xefc3a187888197 0x1d8409c874c829f 0x178427a87cd0e4e 0x4e408a817689cb) (w 0x1c4c386873d0e6a 0x174c356411580aa 0xebc1ca8a7c82ef 0x27d41ff814e89eb)))) (q (q (q (w 0x12443a787d50ab2 0x33c06d85e10f8e 0x12ac27a89ac829f 0x1ffa27ac8890d5a) (w 0x100c1cc86230e26 0xffc4364727875e 0x1d243ea85550ab2 0x1542f08005022a)) (q (w 0x45606e80cf01b6 0xecc3c7837b0b8d 0x4e4023873f076e 0x1d3c55f804b02f6) (w 0xffc2ac87e10fb2 0xece2958403080e 0x109c1ba83e50fad 0x21b4121824113ea))) (q (q (w 0x1cfc3a1822f0f3a 0x26c42d189c6845f 0x107c2c6865b111a 0x15542ac8469175a) (w 0x1d2c3a489eb0faa 0xecc11781390096 0x18744f48727022a 0x99c14086a30bc2)) (q (w 0x53c06e80cf01b6 0x12e29586f500aa 0x27d421a828f14ad 0x2c3444641158ab2) (w 0x1a8c53b86ac845f 0x1540a784f5045e 0x66c53786f30d76 0x278c4f486f50c3a))))) (q (q (q (q (w 0x5e2120c3450a56 0x1d3c09c828f011e 0x1f84396873d0ec6 0x100c02681150e26) (w 0x12c12083af091a 0x18744f485d309ea 0x19b433089e30bc2 0x37406780db04ce)) (q (w 0x1bcc35d8055029e 0x14ac0cd86f514de 0x35c38b404b868a 0x1f8454c874f0e82) (w 0x3740258b0b0522 0x17840cd80db019e 0x15437986bb14de 0x14ac1a286f504ce))) (q (q (w 0x23e088848c8097 0x35e35188711329 0x1c4c011802d1581 0x5dc50980d7011e) (w 0x1f543a78491016e 0xa442ac87630fc2 0x27a40cd86330c62 0x1a8c37986bb0bc2)) (q (w 0xd1437a826700aa 0x2cdc27a408f8a56 0x139208ac5d30d5a 0x2dc2aa89f50196) (w 0x1f1c248874f0faa 0xd7c025808f022a 0x154171808d0f0a 0x18744f4819b05ca)))) (q (q (q (w 0x1aec53789e30dea 0xbc1a2852b0de6 0x1e01782c9000e 0xe9415e80f506d9) (w 0x22fc57f82dd025e 0x2684445820310e2 0x35c0bb402f935e 0x5bc172808d005e)) (q (w 0x1c34e86a10a8e 0x80c2e98774805f 0xd1429586f50c3a 0x10b4596404b811a) (w 0x16bc2e8839513aa 0x80c16e868313f6 0x17342d4408f811a 0x23405bc57d0406))) (q (q (w 0x12c4c8808f138a 0x1bd430e819b005e 0x1c34e852b068a 0x9940598bc2800f) (w 0x1bc14e8819045a 0xefc42287430ed6 0x90c43d8421085e 0x1fdc26986c90c6a)) (q (w 0x15429586950d66 0x10b443d402f910a 0x27d4017822f1112 0x8a411280350ab2) (w 0x1554171874f0406 0xa04172808d1672 0xd14421878706be 0x20f44f888411462)))))) (q (q (q (q (q (w 0xbe295819b000e 0x2ce4025c2030451 0x1e1c1af8281011a 0x66c1a280071086) (w 0x264c2178866811f 0x215c21688628197 0x1dc0658b0d1206 0x21045188559011e)) (q (w 0x23459c802f0a56 0x1c421878706be 0x272047c19b068a 0x6f411480af0836) (w 0x267c42c865700ee 0x260c2f78635085e 0x1fdc26f86c91142 0x107c04786950d66))) (q (q (w 0xa0404685550ab2 0x27c44208a3106be 0x1cec0b7852b107a 0x210c3c38b39005e) (w 0xbe0cd8345000e 0x244c43280770095 0x2104518852b1322 0x222c046835f0502)) (q (w 0x1e1c17282e7005e 0x66c1a280071086 0x264421683a88097 0x234017804b0ab2) (w 0x1c4208a3105ce 0xb72003c19b0a56 0xbe33f86bf160a 0x9ea025c4a71865)))) (q (q (q (w 0x10b431e408f885a 0x2be2928af6813b 0x150453880710255 0x4400b881a81af) (w 0xefa08ac9b70036 0xe5c1d8412f810a 0x69460341398842 0x5e61f783f0829f)) (q (w 0x8b611480350449 0x82117c67f0dbd 0x96c0b6420f841e 0x1f34278424184ba) (w 0xe5c24442438ec2 0x71a132c69d0a62 0x290a0e3c399000a 0x8dc19c42678e1a))) (q (q (w 0xe942d5427b8462 0x2d4480428f840a 0xea63508a6e853b 0xb7c16d81fb08c1) (w 0xf961ba812e8767 0x26da1f8c1d913b5 0x1441d3443580f6 0x17ac2f4896e88c3)) (q (w 0x13c65458a2489cb 0x17a41048ae50b5d 0x10d449144f58bd6 0x16363c5839a886b) (w 0x171e2f385ed0dc1 0x295a318ca2b08d5 0xdc1c845f98bf2 0x12c40788483025a))))) (q (q (q (q (w 0x137c273899d1156 0x17c435980bb099e 0xf1c1e888df0d22 0x1ee42ca43d1879a) (w 0x3b409146338b2e 0x38c079877a8c6b 0x1c9e03d80208cb7 0x4a2396c44912a9)) (q (w 0x10fc329473581ca 0x17a462289b70dfe 0x273a39ec5eb0bce 0xab439e873f8892) (w 0x255411c82350556 0x22e15a808a8557 0xab415585cf0e7d 0x8e64aa8239046a))) (q (q (w 0xaae28284570601 0x24f2156ca910931 0x40c15a873d85ce 0x13942e989cf12aa) (w 0x79411342398472 0x3843bd473f80ea 0x87c10c859c8e83 0x87e27289228433)) (q (w 0x13962f585e91889 0x139627280a1136d 0x221c4aa82ef043d 0x10b40c5421f89ca) (w 0x3c428e418b8a4a 0x248a272c47b08fe 0x272a2f4c21f0ba6 0x17a22f5c21f0b9e)))) (q (q (q (w 0x12ac09447439686 0xb8c49e47499356 0x17a44aa833d13be 0x263421682971466) (w 0x24f45f883090bd6 0x255410f85cb05c6 0x8d62f4820b046a 0x20c411a85250e91)) (q (w 0x24f415a84f50cb6 0x255410f85cb05c6 0x1d0c44385e90416 0x17d42f98a56846b) (w 0x49c3d7874089eb 0x297c469465b96ce 0x267426781630d2e 0x1a9c25885c70dbe))) (q (q (w 0x179c2f689ab0cb6 0x110410f85b10472 0xf342a3862d078e 0x221c2f5898d085a) (w 0x6b4430818d0e86 0x694455819b1196 0x196a0b1c955046a 0x6343a188870956)) (q (w 0x66c46581ad10c2 0x255411a81a51156 0xf440b189d28473 0x17ac4c6842d1382) (w 0x8d40c68743110e 0x172c11c89ab0a4a 0x2b4c2bc4163843e 0x11da11ac6c7043f))))))) (q (q (q (q (q (q (w 0x10d211cc1b90f5e 0x58e2f4820b02c6 0x2ca21e3c44b08dd 0x187c31e43cd89be) (w 0x1a41dc43d187fa 0x295c18a824287fb 0x1ad425f86c68487 0x171e3108762886b)) (q (w 0x18fa2f3c4dd0ab5 0xcfc54c45e987b2 0x113447d433f8686 0x17b601b84828bd7) (w 0x18d232dc4cf1121 0x3d4094474180ea 0x1d2601b838e8e87 0x2d023a5c33d16d1))) (q (q (w 0x1cb44e7474d857a 0x255439e875902c6 0x105a0b1c163139e 0x39c3e94417894a) (w 0x2f4c235472d81f2 0x1f3c279473d8702 0xef4279476b8f3a 0x1dee35c8812877b)) (q (w 0x27223c0c2f50041 0x17ac1df46378c6e 0x1a3429685310d66 0x824071881a8f07) (w 0xdf41cb812e8f0b 0x256c61788988f13 0x138426f878f90ea 0x11244a787811256)))) (q (q (q (w 0x16aa3cec72300f6 0x2f7416d47b98412 0x13ac09747c78d62 0xefa3e7c0d909b2) (w 0x11244a747f786ea 0x1aec1a347ff80f6 0x100c35c83be868f 0x1dea402c6f50de6)) (q (w 0xdec1ba8789038e 0x1620e3c0cf089a 0x64413340918122 0x2d402a8ae301b2) (w 0x1e3e3c7892a8ef7 0x20141fd81710ab1 0x1aec17b86f282e3 0x13740b8886c87f7))) (q (q (w 0x137c3c7417197a2 0x2d4480802d08d6 0x1124175879d0ef6 0x12445188489009a) (w 0x207c40e88271456 0x1a343ff86a5172a 0x1e0402a844d0d3e 0x1e761cb88ea8ef7)) (q (w 0x1d8a0acc1591025 0x2c52142c28d050a 0x227a146c4e909ae 0xef23b1c9870a1a) (w 0x143444743bb8776 0x1fdc23543bd91a2 0xdd41cc87888fef 0x123c08880048fff))))) (q (q (q (q (w 0x11341ba87ff077e 0x6e44474831819e 0x215e37e894e9087 0x12fc3b583e10bd1) (w 0x12fc27943d187a2 0x44c24743e1979e 0xefc39b84010a66 0x15422680050012)) (q (w 0x1dea004c0cf01ba 0x112403d894f0a4a 0x24dc37e893e8227 0x56637481588803) (w 0x165225fc0cd0f9d 0x24fc279c57d0b92 0x8f22f4c939141a 0x58c0ab423d82c6))) (q (q (w 0x21e0b1808682af 0xcaa197c163065d 0x58c565432b82c6 0x1cde0b1875c8dd3) (w 0x18623aec16315ad 0x58c568461982c6 0x1f3e0b1897c8ef7 0x5a008c1630021)) (q (w 0x58c00d401782c6 0x21860b18bf48037 0x238a431c1631835 0x58c31d488782c6) (w 0x1bde0b186f68c77 0xeca0b3c16302cd 0x58c01743b382c6 0x15405a8266805f)))) (q (q (q (w 0x22ae008882282c7 0xa72089c20b0225 0x18fa465c0550222 0x38c3f948d3852e) (w 0x23ee25f847091c7 0x22ae00d80171155 0x24060f1860b0b2d 0x73c16849038bae)) (q (w 0x182c2ce492383a6 0x22e249ec5d703c6 0x1b3a4aac86b01aa 0x173462646cf8636) (w 0x220406a893692df 0x175c303859c92fb 0x26561cc848e931b 0x267644480d5127d))) (q (q (w 0x2b3c43480db10e5 0x24e406a88829357 0x2a1442188a4935b 0x6c40db88469087) (w 0x223c0de8848936f 0x1dc09649b7936e 0x163e2f8858e9383 0x8f24e5c1e712dd)) (q (w 0x22ea4e7c29f054a 0xa6c1e849d38362 0x28360df889893eb 0x2bf24cac1111329) (w 0xd2c11e4a1383ce 0x3740b14a43869a 0x29de2808b3094bf 0x6f42ac843310a1)))))) (q (q (q (q (q (w 0x5c00e4433831a 0x59a53ec0110036 0x3e440c4a858276 0x20a2545c86901ce) (w 0x1dc03a885f11ca 0x4ec411482980e2 0x48c0b3807500e2 0x15e4464416791b2)) (q (w 0x1ffc47d4a939182 0x1364346844d072e 0x160e2c1881289b3 0x23ee081868310a9) (w 0x2262565c1130041 0x2b2a567c95b14fe 0x2b464958acb8eb2 0x12fe25f80850fed))) (q (q (w 0x12fa3cec79d1025 0x2a1225fc0d9019a 0xf923fbc1b90a1a 0x34c04243e586fa) (w 0x645424ad78192 0xee2582c7e315c7 0x11c1da41818302 0x20742488399091e)) (q (w 0xb7a585c82714b6 0x17341134b0d9486 0x135c3ce4b13840a 0x1a7c346844d0d66) (w 0x59c487479d86ca 0x24e40ef83e09653 0xe541e8884d0522 0x1d4c4a183b10802)))) (q (q (q (w 0x1c243e88783083e 0x34c56b85710ae6 0x2ca443984b90192 0x2c2c25f8897036a) (w 0x27ac351848508ca 0x2094406882714b6 0x1484089890f125a 0x149449b85310a5a)) (q (w 0x31c56585351172 0x28ac23584cf08e2 0x1a7c56886a5103e 0x21ca064c68d089a) (w 0x32449840d385e6 0x31ec41140c99596 0x31c0918b9900ea 0x22e429289370372))) (q (q (w 0x2b2c089890f0a6a 0x290c0f18b1283bf 0x384411807114ca 0x13b444b816701da) (w 0x15d20b3c4cf11b2 0xedc20f84310802 0x1d441180b30ffe 0x48c5cc884f00b6)) (q (w 0x6e4498892d16da 0x18ac05b4291926e 0x15d437e83d1909a 0xf9402383b7083e) (w 0x243c496882714b6 0x123c56589370226 0x1a34352881d0922 0x862023c44d0d3e))))) (q (q (q (q (w 0xa8c31c8b0d0bde 0x107c42780b10502 0x24fc0ac890b18a2 0x1d401c803d131a) (w 0x11c05980b91046 0xa4447987e9091e 0x59c4a1876b029a 0x1e7c0ef8723099e)) (q (w 0x24c4573837506f6 0x113423281b904ee 0x209c52d881d0922 0x2b443528825101a) (w 0x243c496869f0d1a 0x14b429088d90226 0x22e429289370a62 0x3241b98acb0a6a))) (q (q (w 0x11e5658ad101a6 0x162c19e866d0d85 0x80c49c802b05be 0x27ac26c87e9053a) (w 0x2b2c487892d1406 0x20742488489009a 0x113423880b508d6 0x1a7c352881f1456)) (q (w 0x45c0238b950d1a 0x34c56589310226 0x2b9a015cad11596 0x124422684890fd2) (w 0x1a7c34686a5103a 0xac5658113121e 0xf640c0402b808e 0x31c06d80091086)))) (q (q (q (w 0x28ac2488a5b08e2 0x207c40e88271616 0x1a7c346844d0d4a 0x14b429a85250056) (w 0x27d44444047822e 0xee403586fd10ea 0xf643948573111a 0x2438681b509d2)) (q (w 0x3744d5897d12aa 0x11c406a80cf01b6 0x28ac2488a5b101a 0x207441388251616) (w 0x11343528767103e 0xb04089869f0d1a 0x14d429285210056 0x121425c84cf0a5a))) (q (q (w 0x2602384650d46 0x1a0c4ab85d110a9 0x317a023c3950206 0x1a7c346844d0012) (w 0x48c03a8b048013 0x210c5cc889f1182 0x11c2035c0c701b6 0x1a34226806b153e)) (q (w 0x1494290802b0d3e 0x2d600484cf0a6a 0x31c06d88430245 0x113405a8c5e8173) (w 0xaa05ac69f0d1a 0x35443d40c985ce 0x1a9440f8a2b08e2 0xac34f868d089a)))))))) (q (q (q (q (q (q (w 0x44c01080b50012 0x290c56f823c8013 0x22645be893d016b 0x2da0b3c27711ba) (w 0x2df43808575183a 0x207c51582e702ce 0x113436284ed0d4a 0xac34f868d0d46)) (q (w 0x9dc23484cf06e6 0x1bf44ad41678372 0x23cc521809a8303 0xedc02d8123150e) (w 0x15d420f8437087e 0x9dc2eb893d0302 0x11c4a889570372 0x26e31683d0808f))) (q (q (w 0x148434f8799008d 0x534064872b0136 0x11941bd81670ed6 0x149401582c10d1a) (w 0x14b41ee84cf06e6 0x9dc00483630a62 0x2522023c5210372 0x3244a4409b85ce)) (q (w 0x32445d4047808e 0x23aa023c0470a6a 0x27c42f586d10b02 0xb1440f881d1026) (w 0x1acc55086a50e46 0xac34f868d089a 0x1bf4400416786c6 0x6060dc8a850aea)))) (q (q (q (w 0x24f409d8a430309 0x60428683ab1002 0x6060dc8b9906e6 0x73c486898d11f1) (w 0x20520c0c3730302 0x6044eb89050fee 0x2c320c0c1b91732 0x22b449e898d0436)) (q (w 0x60444988b1114e 0x217a0c0c07506e6 0x604316843107a2 0x1ffc02d83b7083e) (w 0x36c05c8a5b16da 0x1c8c41380c7019e 0xac34f868d0d4a 0xdec0dc827706c6))) (q (q (w 0x59c29a85250a42 0x14b42988009008e 0x36c3b1806a8303 0x59c0c089930e46) (w 0x14d429285210056 0x11c00485310a5a 0x2a8418d88ba80d7 0x1bf446641678056)) (q (w 0x212420f84310aea 0xef402d8077076e 0x36c05c8a5b0ffe 0x1a943918827019e) (w 0xd8c015869f0d1a 0x36c42188c111a2 0x11c03581670e46 0x14d429285210056))))) (q (q (q (q (w 0x253a004c0090a5a 0x24015804785ce 0xacc3ce40098a4a 0x1ae1bd83630ffe) (w 0x18e20b3c2ed0055 0x59c43a41818c42 0x44c01080090192 0x374389828c8013)) (q (w 0x326238846b019e 0x135c146806b0b19 0x100c06486b30bd6 0x12240268a03146e) (w 0x1a7c3b38a2b0922 0x1c72035c44d0d1a 0xc8c1fd80cf01ba 0x9ac0358aa108de))) (q (q (w 0x280c2448a37009a 0x207451589f10922 0x1a943b38b95103e 0x1a3422686b3060e) (w 0x1ae004802b0d3e 0x20141ec83b90735 0x2834091805b0e96 0x1e343e683bb05ce)) (q (w 0x1343868709010a 0x31c06780db01ba 0x280c52d84710912 0x20744138a2b0922) (w 0x11343528b95103e 0x24015869f0d1a 0x151c08b805500d6 0x59e0e9810280d7)))) (q (q (q (w 0x2a0a0c2c5d111f5 0x2140b888a505ce 0x374026895d04ce 0x122406380cf01b6) (w 0x12445018a3108e2 0x207c40e88271456 0x121423286a5172a 0x1a7c34686a3089a)) (q (w 0x45c02a80090056 0xb9c43a406b80d6 0x28ac23880d501bb 0x1a3422686a5103e) (w 0x1ae035802b0d3e 0x11a422687e916f9 0x28ac248848905ce 0x1134352881f103a))) (q (q (w 0x24015869f0d1a 0xbb443a406b80d6 0x2a741a5861882e3 0x13c20e9ca6511de) (w 0x5d426041df8d3e 0x71c1f288050ce2 0x33c235837504ca 0x122402680051406)) (q (w 0x1a34237869f0922 0x13452f809b089a 0x2e5440e84910912 0xbb402a80090d4a) (w 0x1a340ef846f0d3e 0x84015806b089a 0xf641d840098226 0x1bc419e897e8057)))))) (q (q (q (q (w 0x1a7c352881d1406 0x1e9415885e10bca 0x178c22685e5103e 0x44c490868d0d4a) (w 0x49a004c69f0012 0x15e4498406b8372 0x2de42d541139472 0x16a20e3c5d302eb)) (q (w 0x34444541df8c56 0x2b942d54219915e 0x6fc25981268437 0xa36216893084cb) (w 0x11343da84e10f81 0x1acc1908adc8523 0xe0403e87448563 0x6c45cc407d89d6))) (q (q (w 0xc8e2308228858b 0x18ac20a823d054a 0x174c4fd885504fa 0xb7415d868305be) (w 0xd261a480a68703 0x250446c84850701 0xe6e10180090eb2 0x12141c0c2030701)) (q (w 0xef60f184928777 0x8a21ecc6270b51 0x29020fec29f03fa 0x29c21f0c579085a) (w 0x1d4538443180e2 0x2d9225ccb990246 0xe5c3d044bf80de 0x1bf461f44d9821a)))) (q (q (q (w 0x181c2eb859689d7 0x9d613a823c89e3 0x8f2239c33508e5 0x124c11e452d8c26) (w 0x15c61f7838e8a63 0x1dec2ea8ba30a61 0x9be113822b04de 0x284210fc21f0d95)) (q (w 0x1c4400453180e2 0x2adc2cb458180ea 0x3bc19582d48b1b 0x13840d283e08bab) (w 0x2e1453c8aac87c3 0x28b42bc45eb8d2e 0x19c627087b50c73 0x1c2622688ad12ae))) (q (w 0x15e4386ca2d1121 0x79c543826e8e3b 0x1c8e34b8a4c84df 0x17aa131c2630301) (w 0xfc55b45eb866a 0x8f2394c5990b2e 0xb3c16a82b703c2 0x3a2c32b056f)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089819494550180372486),(3,436884902009806879),(4,66527433515093),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(15,136902553690209),(16,1376296),(18,1044961022799618212),(19,3121495),(20,105015374364830),(21,99135754550044025355288644),(23,1139548705978130594),(25,792726454291046533),(29,125355601207437),(35,123153423269941),(37,139104932864215),(42,548888),(46,12544240884268099248148),(48,126034501659974905484714052),(50,136903493230745),(53,1013428674085724308),(60,15237542081323005001798),(61,1843241),(62,19275854672725841474703588600423022609),(63,9335065929974743187604),(66,1842008532686258180),(67,99516675252372),(69,8412674663849263308932),(70,11274821685),(71,279807698175895012606894129200),(72,7305658338148032249991),(73,62870636662092569238446216),(74,1085485721589112977),(77,8120762421),(78,111225344864159682557190192),(80,136904768757913),(83,1720443782971269151),(85,53198639737299335484866695),(87,287231408959926647997627367444),(90,67101803230257777208451229),(91,15973785769),(92,46246430547039911959314453),(93,309521886338974382107604516944),(97,125906229469332),(100,462804790552932432625325142045798500311046),(101,1134986279256858705),(105,810731503931105332),(107,614083547715527965501539106936),(110,83571004317720),(129,1458345),(131,1711436585126035516),(132,3813588059840100953665745196412329075820142596),(134,1860048774350102601),(137,127246083797220401680629812),(138,1008926177124515936),(141,137454323122354),(142,206716307144808),(146,66498889919009148548358277),(151,262470492037476332790507159556),(152,299617157098894243277373513760),(153,7748752081750106455210566913482784),(156,99135754568063921825587268),(158,9224227824150619873437),(159,5608413749481610649624),(160,136904567210119),(164,837758051981418645),(167,12987070831177568362525),(168,13872496543863466238025),(169,2352999702804366477644617023397920),(170,77380587570808037050065044),(171,1556652),(172,8377635457527474295563535138832434),(176,8412530547011919970436),(177,1106912743459423043588),(179,1384611),(181,137454121795771),(184,83571004407861),(186,1044959372726550662),(187,16711876777),(188,1153060606586691772),(192,13577312604388730470447),(194,16174858409),(195,309521886338924840862301519904),(197,15827815375333176827977),(202,12986944728738600050713),(215,58491873388690930418741623240974860304),(226,4605264515551255970321735744643434198921101356),(227,9187496479882229366918),(228,140754200436905),(229,1139534415213011092),(230,815235655193903188),(233,1044928032954065031),(239,8855482114752304758950),(245,102762974748764479068676164),(248,810742502202318980),(249,1026919682631073957),(250,1026915284316102788),(251,1026919682631049348),(252,1049460773465284775),(254,8892375574860163776647),(263,136351522816152),(264,11946811551),(265,98959536496665),(266,3514711),(268,9150287705672744869909),(269,1044959370310631559),(271,2535603292888619861285517658759228),(278,1044931881915957381),(279,1153060608667254963),(282,2535603292888878156238794730913865),(284,68010268680587346003091609),(286,102266259734690),(288,8744747577974843482260),(289,1393940870584360860621218334683927534438301740),(290,103366241001619),(293,12986944724889504325663),(298,131401304367238),(300,999917878961578119),(305,945897415690972116777819766831),(306,1121520012810723476),(307,19948382936384840604368900),(311,9335097462316812542088),(314,860289794953240738),(315,122057536045215),(317,103915929854108),(319,138555311210682),(321,14905446628855839596585),(322,14610330271413866733609),(325,132506722255023),(326,810710061843882036),(327,1044959372793684103),(328,35062427829034446907219988),(330,131944684003345),(332,98966247473193),(334,163423802254450953630540414980),(339,6896643234174050055772321172045844),(341,9335065929974877429893),(342,122060287959206),(343,1080968925809049744),(344,37783211890433314991087636),(347,6936791018916199809172),(348,66498779337639292866560134),(354,6235715655576512004231),(383,1130528863346401448),(384,990910679573217413),(387,563016480854884414),(393,131949516365865),(401,70125593671962976278880422),(405,851279847053607069),(407,1139514621251829917),(408,125906229502109),(413,76171218997788997823201428),(415,1819512527936544812),(416,117110606307481),(419,1720439935150284831),(420,37783285686416809419874335),(424,1932097572764778528),(425,4612122915425703477313),(428,63145550647122476797166260155119534116),(429,132502896582792),(430,129757943210148),(432,80273342496835),(436,132504440135849),(437,887298196832829572),(438,896305396087570564),(439,950348591616016516),(440,124804368744580),(444,981901280825409620),(448,136903560339618),(450,9150292209824074612856),(455,116561924366468),(456,125358017388676),(457,9445872508950864920789),(461,761165517469425716),(462,1468220762757849094),(467,117661570228358),(468,1720428390077095998),(469,1135032458745126981),(471,1540284404713799750),(473,104465148747938),(477,136900540383319),(478,9335097462319832473769),(479,15053020595190753755202),(481,923326993851793540),(483,12544736293421719396372),(484,932334193106534532),(486,448172077617814162800781205577),(487,986377388634980484),(488,131956764688553),(489,119860593524899),(491,15385052987366054699085),(492,1085495068713148582),(496,279804977834492412866719129629),(497,16712081624),(498,2150158272886700121074969509773318),(501,36876591366748432358686752),(502,4501537032072843501599),(504,309519165702428380786294431785),(506,5192923328738667914020240177209492),(507,139100368904339),(509,1720439935150301243),(510,99135754491495030840434713),(512,9482765963555997745204),(514,115461603283137186337923166),(516,14130714927699797540944),(523,122060220833945),(526,1837530228068040750),(530,123314603042287727034376258),(533,138003206561990),(536,74959636504734939191738488),(537,871558452714113954369969569856),(538,14020088509751603486811),(547,131956429430928),(548,11275280449),(554,8052963399303364416785811996065796),(560,117661570228361),(561,981902380739747986),(566,1531274456545656852),(569,1139510222534189209),(570,309521886228262385869476298788),(571,999917878961782916),(581,131956697145449),(584,3383639),(585,9335097462319832473764),(586,131957436039342),(598,12147916837),(604,74959636536263985612341368),(607,435807186105872349752217182343),(608,124826092304153396034289690),(613,1017933926738911410),(620,34155991718737759120728072),(625,1080994217999302828),(626,5111721883152247919017177722159257),(629,9335178533710396661980),(632,9335137994716478775460),(633,132506990715076),(634,2292182188181463838263381710028846),(645,77380144799411770892746909),(653,1135030266232471708),(655,299617157098853710880593018912),(662,9335119980315284979874),(664,8302007703608214364295),(672,7969754636151019479173),(674,16980582641),(681,1967626492090101650069814245589012),(692,16711983320),(693,98964167098409),(694,16040476847),(696,121510263562372),(700,12544240884268099321929),(701,107598382910851808959569961),(704,9297920205609078169724),(705,8376937259345317296042598409322533),(708,32519705027659348935003224510071125509804759826468),(710,70126147164364328347664516),(711,881451091183207301929778053156),(712,7822126636516986896468),(719,1135039063399170220),(721,1121528813736091801),(739,14610330274165867102252),(746,6678505071188846551193),(755,12986944723789992796192),(756,7231934393004308856884),(757,42540427762928781825971294002452512836),(758,8117540287059636330629),(764,20771479616327491572077834781940203566),(766,107599010100150317097787465),(768,13429734148748914294828),(769,13429788193594314162220),(770,307042076661112988414421516332),(776,83571004407849),(779,968391031027835033),(780,105015844151461),(781,118761685925983),(785,1648379043718479918),(789,131957435981998),(792,15385107025613780828228),(793,71335183677961894102401192),(794,720662262310830213),(795,111230030337156604477898832),(796,13023856230184547663945),(797,633901773564598940041336864925),(805,126035128903314407644758076),(813,12987503185538090459209),(819,111225787599526599590420497),(821,210013029646387),(824,250093207596888790165774409757),(827,287231408959917638049996210196),(828,99135643833552435346219033),(864,139100368904325),(865,1720442135985766462),(870,12544348966810663952413),(871,114852565071885135562416181),(872,1711436585663037532),(873,85768416796697),(878,118760477499525),(884,76171182117838041390874820),(890,210014103650366),(891,76473265944715673285705885),(897,12544222866020157857817),(900,594258371096473091894850265161),(901,1134999473396129817),(902,12581188418360295743561),(903,12544222866021097578525),(904,130857454837958),(905,1787965337157812228),(906,1769972931565568044),(907,1823994134176776196),(908,4612235505416387600413),(909,9335065929974743187652),(910,279804977834523940813695238217),(911,257520848017045989605989679112),(912,614085967227608355171911016583),(913,267426484283635822124312592404),(914,3547445),(915,1843368),(916,8560320698774942154901),(917,125350030385216),(918,8412530535465772695652),(919,12987016787981905764384),(920,3547409),(922,972894627769245832),(923,633901471333153050184327495884),(924,940942028867007175288410374204),(925,136904768659609),(926,7221379653189394876021174654615629),(927,8560104494653659881605),(928,761196308493181061),(929,972894627769155717),(930,6678505073937625620628),(931,299616552193190517850470219807),(932,116561924366473),(934,945843343459516563),(935,3547423),(936,3350817),(938,14094330394692675158078),(939,292188911588520833979833827348),(940,1482921),(941,4612172460519766794272),(942,1139510223205359764),(943,3547433),(944,14352044320389790793794),(946,14499618272979467206722),(948,1842030525603495980),(950,515036254945552998896938057792),(951,3416373),(952,15532680978203457241108),(953,1049457474863251634),(954,15973810342),(955,250093207781356229803022483476),(956,3350845),(957,1139514621721690274),(960,11275280409),(962,67706524371959177051930720),(963,3547457),(964,144294679154210597108698960016868626284550),(965,3252551),(967,558481541655920664),(970,1720474571646091358),(971,3481929),(975,14942340130748496445506),(977,35062427860559644097486873),(979,1860055371419754527),(980,309521583664748079435978604576),(981,80273342496875),(982,13134604256868827963428),(983,118757994471557),(985,7969952822021810364549),(986,12986944724889839869981),(988,127558517047431),(990,959366238378950809),(994,1013428127752511641),(995,1720513058311159902),(996,756685010740740136),(997,262468981064678267941168398340),(999,12148031636),(1001,1026900988382969956),(1006,1031427680908943508),(1007,8412688192243149996164),(1009,80273342496840),(1010,954843394345042004),(1011,1585320401323090000),(1012,15369314375),(1013,3449189),(1014,3481957),(1015,1139514621720789020),(1016,136905372639385),(1017,80273342496832),(1018,307042983687519092713074475052),(1020,4353868500592792944672),(1023,2150158273491421285300415744196626),(1024,1134987379439861884),(1025,114852565098911132782731356),(1026,8276168940147118375255839714328638),(1028,29319661219447289413885974),(1030,3481969),(1031,130857454518438),(1034,1080944183911415920),(1035,963850593599782998),(1036,684627416702812184),(1037,1008886589873487968),(1040,4612077876679308206102),(1041,810728206269186100),(1044,6678482547141717557264),(1045,1720443784515035223),(1047,37783433323428041827393568),(1048,31240913386209442337579711619850496613808230096917),(1052,37782141889192951520952351),(1053,1117012568181407864),(1057,725163659088871452),(1061,14020088513050473963580),(1062,15369552041),(1065,711652310518341665),(1066,127558517047465),(1067,1157564208629153856),(1072,633901773896662832675353378978),(1073,7859128224801036189853),(1078,123314344747336099095494722),(1080,977398225181523992),(1083,1153060607123431581),(1084,5192923329040936262423041348542620),(1091,77380587633858430155210914),(1096,12987016787981905879113),(1098,1031441424804290713),(1101,981897982155882520),(1102,77380587633869427754893516),(1109,981897982156111924),(1113,17181909161),(1114,711649014467035166),(1115,2353017033360195295243216618029064),(1118,1720439936224288855),(1119,163),(1125,215417284015135404566960578564),(1129,111225344855152482161532969),(1130,70126147096801536703266948),(1131,139104932995241),(1133,3791270980257251462960290220463081835398078470),(1135,1026940575633997924),(1136,633901773527709959895014596805),(1137,6678410487348455309376),(1138,1031423831812808851),(1139,9445872508950931742893),(1143,1044928033289609351),(1145,954862087519248519),(1147,107598567378292547061915721),(1149,15570878633),(1150,1135044011402985688),(1151,139104932995288),(1152,8892375604550803234985),(1153,1085493419445690537),(1155,9335178530961348853917),(1157,500916249433740747871160036878566971506754),(1161,12986944728737324982289),(1162,1026937271394050132),(1165,1008928926910234782),(1169,12148039828),(1175,810733703222796349),(1182,1085493417432424617),(1187,815249400700018821),(1198,74961665921338909939409044),(1199,77380144799411771899838671),(1200,114852565098911131373150253),(1201,125356406153333),(1202,1765472634030112814),(1203,1026919679208005684),(1204,309521886338924840860489351197),(1205,1135032458745421929),(1207,125907236102308),(1208,1031423832416788613),(1209,564567155771003225575670390932),(1210,99136086640987943144554504),(1211,4320673239638349344212589275455592),(1212,881448370657337264749968695332),(1216,1032498818955718821412696924228),(1226,103367511400510442348732423),(1230,8855247886883912065045),(1237,810733705034899477),(1238,8412526029114077519893),(1243,725163654659670032),(1248,7969754636150751002769),(1253,125907236200617),(1255,1085469776657326242),(1257,725165861937610782),(1261,37783101282034714451451940),(1262,99517413433477),(1263,1556661),(1264,846776247090651269),(1265,1720443785051881534),(1266,12618104422856248696854),(1267,1080994217999302821),(1268,210013029818430),(1269,3416421),(1270,9298280541413258731673),(1271,130857454837935),(1272,3416445),(1273,3579082729299630407712),(1275,9187437930889862357145),(1276,140754200223957),(1277,130857454428326),(1278,77380587534779238151790760),(1279,12544308438262644121620),(1280,6494006103054195196039),(1281,3383679),(1282,3137917),(1283,37783211921961261162004511),(1284,2535603292889062655211326757535792),(1285,119858781192347),(1286,1013398437112578076),(1287,1157564209166024768),(1288,1013428674085724296),(1289,125906699329705),(1290,977347096280104984),(1291,14130498728526183006240),(1292,8117540287063797440665),(1293,136905372737689),(1294,277332120402534598015944507438),(1295,292183169190877664491052728342),(1296,36876591425296876916408352),(1297,4058720597062372016160),(1298,1693419988264484949),(1299,9150598458997050638366),(1300,881516070503235676836121051156),(1301,3416405),(1303,114852565098911132782436397),(1304,3514721),(1305,240188780329896536974230421536),(1306,15347983837391013412896),(1307,1720443785052012638),(1308,3449173),(1309,127558516547719),(1310,1720439936224313427),(1311,1458239),(1313,105014904504479),(1314,689132662241525788),(1315,12986944727638753280032),(1316,8191070527389791625358),(1317,7748182561631967961472239753764908),(1319,9150274193224595308596),(1320,9445872508951536042172),(1321,972895727750684807),(1322,8855126288044705611828),(1323,262470492037476332793191841836),(1324,11946762375),(1325,3514697),(1326,4612068869479718101021),(1327,25691629156803867679301638),(1328,990910679707459732),(1329,115465034242424706859458622),(1330,12752068743),(1331,9445872513898734067869),(1332,7969709598505209856136),(1333,9335025395928627650708),(1334,12617949332),(1335,1720439935351873598),(1336,1116972980930379896),(1337,9445872508950931939516),(1338,2793781),(1339,9335047910078071152704),(1341,2353017036080758018233946767392788),(1342,981897982155915292),(1343,139100368904340),(1344,3514709),(1346,4503239674595355770091976715829395),(1348,3449209),(1349,6678405983748827086872),(1350,8302007697010741903496),(1351,1720439935150547006),(1352,1728678),(1353,102767107094160415769903134),(1354,77380587521269540660576461),(1355,12987016787982039646225),(1356,1819512527466643500),(1357,15200626083974682902576),(1358,1044931881915850887),(1360,563016480854868028),(1361,136903694803111),(1362,140754200436965),(1363,1711436585662906428),(1364,1711436585663037500),(1365,279807698175895011507852148768),(1367,1139531116677685405),(1368,968371786755506323),(1369,9335097462319832539309),(1370,99135939067026007887781958),(1372,12101951378660031799366),(1373,3449175),(1374,968373436022988947),(1375,3449161),(1376,257520848090832965900827885576),(1377,257520848090832965900962103304),(1378,96718234826097955610812433),(1379,9187523506980572004504),(1380,720662262310903941),(1382,34897276683062303244084909126526320660745027960876),(1383,815232904736538652),(1385,3121493),(1386,279807093712985204193264795680),(1388,1080989261941514281),(1389,12544308441011691626564),(1392,9335097462319832735908),(1393,549711874266461908909560070291),(1394,13356122247),(1395,1026919676791791668),(1396,954816452953907229),(1397,118761685926095),(1398,1368104),(1399,1585320401255964704),(1400,8892375604550803300525),(1401,136904097587413),(1402,1080925489998766149),(1403,287231409033736142290602426388),(1404,11207704616),(1405,137454121820307),(1406,12617949348),(1407,118761685827750),(1408,1153060607593251003),(1409,279804977834523939713378205728),(1411,99136086609449551411879944),(1412,98967321321497),(1414,94569141387423),(1415,1026918033095172228),(1416,11207770152),(1418,14610298737421724516418),(1419,125358017388709),(1420,1482815),(1421,99136086627470547662479430),(1422,287231408701640696420439924756),(1423,102763306875732796166021140),(1424,4832174105),(1425,9150589481488032718968),(1426,136905037226180),(1427,756695457309204614),(1429,12138480064792407605268),(1431,79172421296209),(1432,119860593524800),(1433,963862685005914137),(1434,8560320698775009263749),(1437,954855485616955417),(1438,136904768676053),(1439,98960341803033),(1442,117108659953811),(1443,3579060210201176481821),(1444,138549740404789),(1445,117659019165749),(1446,116559507521589),(1447,136904768675993),(1449,761196308224704657),(1450,118757994471445),(1452,1482918),(1453,140754200305877),(1454,16712081633),(1455,12819210398),(1456,127558718374054),(1457,136904567210150),(1459,972864940955279495),(1462,761195758468890769),(1463,17181909233),(1464,12617949317),(1465,118761685827731),(1467,972894631594926228),(1469,12544240880419607183380),(1470,12544812837572283203604),(1471,139104932995301),(1472,136904567431383),(1473,103065206253218178899132484),(1475,841868142127126952721036771348),(1476,1711506404651393084),(1477,124255954919495),(1478,1711436585461653564),(1479,11946811455),(1480,14020088509750529499195),(1481,12752142511),(1483,1720443783441211454),(1484,761196308224704647),(1485,9445872513900143747260),(1486,14020088509750529450013),(1487,136905171443809),(1488,7969952822025031950489),(1490,99136086640974748669059080),(1491,1711436585461653596),(1492,1085464278562291848),(1493,99135754491495030840434705),(1495,972875386785570951),(1496,1458311),(1497,1139542110049312935),(1498,1720442133703827487),(1499,118761685950662),(1500,12986944728738600329247),(1501,1031423832416747653),(1502,1482927),(1504,17181909221),(1506,70126147164364328817426564),(1507,66527500435497),(1508,1017928977191755954),(1509,4612068869480053448724),(1510,140754200207513),(1512,210014640627806),(1515,108312969494662),(1519,118761685827679),(1520,107600485893723258083909700),(1521,118761684983879),(1522,13134604256868827963460),(1523,9335025395928627650713),(1524,981902380337037398),(1525,1139528917520195737),(1526,115154464449364470646194244),(1527,118761685328007),(1528,1026924081281597608),(1531,125356473647262),(1533,14942340134597927993410),(1534,14610298741271156064322),(1536,1121517267924459668),(1537,1080987069898653895),(1538,12987070831177568526368),(1540,12617949347),(1541,118761685926023),(1543,1032479775865302696979031826500),(1544,959366236432547868),(1545,1049447026616762533),(1546,1589821251701473300),(1547,287231409033736142291944603668),(1551,1121515068901015719),(1552,130307430326404),(1556,114852565098911132446892085),(1557,140754200223897),(1558,959370086871089305),(1559,139100368904345),(1560,12986944728738130567197),(1561,139104932864216),(1562,9335178533710866424028),(1563,102266528186526),(1564,118757524668449),(1566,139104932864153),(1569,206716307046485),(1570,1121527164670066785),(1572,4612231011163078926365),(1573,972875386315767943),(1579,1121528813467664553),(1580,111225344864159681416273961),(1581,9187469458837173674137),(1585,122060489294039),(1586,1008928925903593630),(1589,9187451444438462947425),(1593,1360019),(1597,1384595)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2668260 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17e225fc2a3097d 0x2e0c23545f78bee 0x1d2e33685888bf3 0x4e608687910271) (w 0xe3a3a9c29b109d 0x1764354476383d2 0x1d403883708ecf 0x23942eb826f09e2)) (q (w 0x1734394476b83ce 0x15f427847838afa 0x17ae07785ea8f33 0x22aa2fcc37b0bf1) (w 0x29c23cec4f90a12 0xa9415e8a9d045a 0x80c4848b0d0206 0x1e96172888a8f43))) (q (q (w 0x27ec20a89cf0645 0x80c08181850576 0xc8e4848485030b 0x1f3600487c18ba2) (w 0x13b454088370d9d 0x2d4a366c69b0d9a 0x199c2388865018e 0x11344c881bf06f6)) (q (w 0x20344198a390d36 0x1f3438046cf906a 0x36c13288ac8f9b 0x1c440a47d1818e) (w 0x1504035812b01c2 0x2bd423847f7837e 0x23345da883d1456 0x1f4415888ad0fee)))) (q (q (q (w 0x1f46259869b089a 0x2ed4259806b1525 0x31c164858f08d2 0x20b4501844d0d36) (w 0x212c41987eb1472 0x3843f1458f8636 0x1ebc093889f00e2 0x151c05388430256)) (q (w 0xdec226839b0d9a 0x12cc34d858f08e2 0x20b4501844d0be2 0xc6c42588331472) (w 0xa1c0c0458f8736 0xe6c2c787d08303 0xb9444442878d66 0x21ea2c7c39b0dfe))) (q (q (w 0x11c223ac6b308ea 0x11d416482c30b06 0x212c41688331472 0x1a6c22682e50d66) (w 0xa1c2c7839b0636 0x5da143c6a10dfe 0x18742d642c38966 0xb0c172888c8593)) (q (w 0xa1e3e682870736 0x36c4d68265114d 0x1f4a132c2c1018e 0x49c0708a1100e2) (w 0xb0e0df85411192 0x11c424487891311 0x13a426b8a2b1576 0x43c088883d107e))))) (q (q (q (q (w 0x2ed44108a070a6a 0x1a844b684b30586 0x113415888a70d66 0xac417288828563) (w 0xe6c34d82650636 0xac6172839a84cb 0x1f341438265138d 0x242454284b884cb)) (q (w 0xb0e2eb8322850f 0x11d600482650e02 0x1d41108c7314e1 0x4ba110c1231732) (w 0x80c0e3412f8732 0x21bc1c041c78afa 0x13a61cd82e5090a 0x13a21d9ca430765))) (q (q (w 0x9942ec86ad0966 0x9c4f2426588ea 0x9e26f8525154e 0x11d624288f50701) (w 0x13a634d831b004e 0x1344198a5f0ee1 0x11341a98007154e 0x150626f831b0d36)) (q (w 0xe6c35084e908ea 0x15040134475822e 0x1f341328474804f 0x13a62938bb888eb) (w 0x11d413282b11101 0xc6c34d802684cb 0x994350839b05ca 0x11d6572836c84cb)))) (q (q (q (w 0x149e34d80db0521 0x9942a0c90d0775 0x18c441e42658f9a 0x163e00489588b07) (w 0xeea318c61f14ad 0x996132858f11ba 0x12141ddc9050701 0x59e0b383808b1f)) (q (w 0x273c5d446cd890a 0x29c453282010696 0x1d04484812301c2 0x1bfe46789bb037e) (w 0x158c12a893d0e6d 0x142c5428a49071e 0x142e09d80e1037e 0x15742af82410cb9))) (q (q (w 0x88410e8a430a16 0x49c0628a9105b6 0x29c415e80e10276 0x119437f807100ee) (w 0x26ec0df87411212 0x1b3c425421d919e 0x1acc38c88af0636 0x29941a683d08483)) (q (w 0x1d0409180e114e2 0x157663d8a708a17 0x9044e2850b00e2 0x1d04467821d13aa) (w 0x26ec38c88af037e 0x87600489d90d66 0x12241cb87ff0191 0x20fc26b8a2b1576)))))) (q (q (q (q (q (w 0x281c0878111107a 0x87441080a70a6a 0x99434d844d1322 0xe6c4ec831b12f6) (w 0x222c4ac86a10012 0x105423040c98012 0x1a6c3508026843b 0x27644ac80c90636)) (q (w 0x2564158839b0012 0x174c35740278012 0x9c13288b28193 0x76e0ed8a56804f) (w 0x9060e781d10449 0x36c45781bf0441 0x244dd839b018e 0x95c090822284cb))) (q (q (w 0xcdc48380d704a2 0x94412786e481af 0x4143d780330aca 0x88433f82bd01ae) (w 0x24240dc8b0d0206 0x1a0c2d740d78406 0x1bd41ca861d0206 0x233c29a83450912)) (q (w 0x1ec42488a0301ae 0x1194101826508e2 0xe6c34d82c1089a 0x2564350899106f6) (w 0x35e00480271376 0x1a0c4fd862b10a9 0x80c58681030462 0x1572110c0091212)))) (q (q (q (w 0x22bc0df8b990e82 0x24127c0c701b6 0x1bd41ca82c884a3 0x1ec42488a030912) (w 0xd14101825108e2 0x35c11088cf0a6a 0x26ec37e86a112b2 0x9c1cd869b089a)) (q (w 0x35e004899106f6 0x35c2a385d10e0d 0x2419187068443 0x222c06b82210a8e) (w 0x2cac4ba40d78012 0x78c15182228443 0xb7a128c077161a 0x80c05b83d104fa))) (q (q (w 0x1c1a132c6fd04af 0x271400482650586 0x35e004802701ae 0x1d0407081d314e1) (w 0x25620e9c1b112ba 0x35c004826585ca 0xa1c46740d78736 0x6fc28685210a6a)) (q (w 0x222c127839a850f 0x60a127c0091376 0x23cc50582a304aa 0x13e408280330b5e) (w 0x221c25c83950a1a 0x19fc34182bd091e 0x40c2488b0d05be 0x9dc23887b10406))))) (q (q (q (q (w 0x14d4467899106f6 0xb0422684650d42 0x9c06b85211212 0x289c004839b0d36) (w 0xb2a12ac0090a6a 0xac634d8a7b0cea 0x244dd82551115 0xa1c4574255849e)) (q (w 0xa1e00480c701b6 0x233c43282a31619 0xa041af81730342 0xc6415881d70446) (w 0xcf42ba850d115e 0xed416f841f00b6 0x1c943cb82030762 0x11c43dd87b70f0e))) (q (q (w 0x1a6c226899106f6 0x121c29080091212 0x29d41584173850e 0x2141c181dd08e2) (w 0x14cc088810f077e 0x233c18c807d0a5e 0x70c0dc88af10ca 0x1a6c226818d037e)) (q (w 0x256203ec00912f6 0x2444589bb02e6 0x256412a828700fa 0x35c013839b1376) (w 0x1f629280091116 0xcf408186830ea9 0x1224101839505be 0x11c43d884911406)))) (q (q (q (w 0x5ce350844d06f6 0xe6c0eec69b1322 0x93e127807d0012 0x6c446782c7000d) (w 0x31c4ae8527115e 0xa1e242846504ab 0xb0e004839b0a8e 0x2574070872114e1)) (q (w 0xe6c29388af0e82 0x119424285470012 0xb6c118834e8593 0x1b8c33f86bf005e) (w 0xd141848af7099e 0x6340d888cf000e 0x149c45782c30592 0x2424013839b0d36))) (q (q (w 0x93c4ac80d70012 0x1f6004888b00fa 0x93e275867b09e1 0x30d412781e3005d) (w 0x1894329402f8c0e 0x13e4284883b086e 0x95c2eb8607005e 0x244dd80091212)) (q (w 0x9c03e89c501ae 0x175c12b402f8012 0x1da20e9c48503a6 0xfb411e842504c2) (w 0x1ac435f89d50c26 0x25ec3718a510dce 0x954057424f9212 0xc5c185824f099e))))))) (q (q (q (q (q (q (w 0x1c1a287f90612 0x22bc0e988cf0336 0x121423286a10a4e 0x35c013839b0d36) (w 0xbc2a3807d138a 0x244ac80091116 0x2564013c39b05ca 0xb94440402f8012)) (q (w 0x2be366802e80fb 0x2b1a06bc1ad152d 0xe641d841d38bb2 0x1f0c515879711b6) (w 0x93e1bd844d0f7e 0x29da12ac4b70d55 0x13c448242618a2a 0xfec19442c3839e))) (q (q (w 0x18e42a842498492 0x21b43eb88908593 0xe6446d80051456 0x10b409c824f075e) (w 0x2e92191c37b089a 0x10bc5d5432980ce 0xe0e33f87c6866f 0xfb6226870d08dd)) (q (w 0x173c4a8832312ad 0x1de412443fb8b96 0x138443682b10af6 0x1c9450187ed021a) (w 0x1eec3d887b707da 0x1cac5be895703b2 0x172c2e783fb12a2 0x253c35485251292)))) (q (q (q (w 0x1a8443a8911187a 0x15405786c5089a 0x113438e42498d36 0xfee27088988563) (w 0x254439582b10bd6 0x15144ab844d0b96 0x30f44a786a91292 0x92612488751256)) (q (w 0x12343eb810f035d 0x93c5158751010a 0x19c02f806310da 0x88409c8b7d09c2) (w 0x254439583230562 0x1a842928055089a 0x4e64a4842d0d36 0x184c2498bd70b29))) (q (q (w 0x106452480b50276 0x15f42e586290836 0xe9c13c8b62835f 0x13841f6424f892a) (w 0x93a191c69b01b6 0xd3431541af835e 0x6bc104814105be 0x19fc35f8c36835f)) (q (w 0x25d445e87fe882b 0x8543cb8841160e 0x22f220dc6a10f86 0x22dc3ea88311406) (w 0x2654002886d1122 0x1a8422680cf0836 0x1621684d90d36 0x166412e803103e1))))) (q (q (q (q (w 0x133c1b9816d0dca 0x105400283ed0442 0x28ec1278629065e 0x1a6c226812300b6) (w 0x6bc30e857d0b96 0x502002c485173e 0x7c43f982310c56 0x172c39480ed01c2)) (q (w 0x1445d40318afa 0x237402a8485035e 0x2e7c19188990062 0x283c4a489110272) (w 0x1be443a892b12ae 0x1623280af0492 0x1f6c14a880d0139 0x140de843310a2))) (q (q (w 0x2e7c30e83231132 0x255c49589490272 0x2bc48888750df2 0x161248a0f0a4a) (w 0x6f4560806710a1 0x22640778973031a 0xac426784e10fde 0x149448889510e56)) (q (w 0x238a018c949085a 0x15b431587cf0282 0x2e7c46e82b512e2 0x283c37c89570062) (w 0x9240578875000a 0xc61748020800b 0xf9209cc005015e 0x130c45541af86c6)))) (q (q (q (w 0x85442084048443 0x926350852513ca 0x1214232872704a9 0x93e0578005022e) (w 0x198434b824912a1 0x8241fb87f28493 0x254434b87a31132 0x1dec57e8b7103da)) (q (w 0x2b3a12ac33d1486 0x2542068c0c701a2 0x19b435d81410b12 0x1bd4379861f0c42) (w 0x75c57289df067a 0xfdc3608afd0fe6 0x138426888990fde 0x15144ab89450eae))) (q (q (w 0x4e449580d1056a 0x21043df89eb000a 0x149435089e5042a 0x9241278a0f0d8a) (w 0x22ea068c24f141e 0x2ef44ef82dd04aa 0x149415a80d10216 0x4e4495824f141e)) (q (w 0x1c8a002c8dd000a 0x42e4df80d186f6 0x1aa2002c9530009 0x85600281398b62) (w 0x1448885c31291 0x12141c086f912ae 0xc2002c21511ba 0x188452b42158416)))))) (q (q (q (q (q (w 0x188430f874a8493 0x93e1a386f50de6 0x1f543308a030f29 0x27142da89d484ab) (w 0xc8e175802084bb 0x1e621b1c2410309 0x1f5c2a843e583ce 0x138451583ad07db)) (q (w 0x1494226870f168e 0x9ce13989ee875b 0x2cc20efc1df0b55 0x2e6c32a86bd0c4a) (w 0x1654129824d02f2 0x181c2be85970c66 0x16ec2e0895112ae 0xb620bcc5b10416))) (q (q (w 0xb664e782fb05f2 0xf9c1f7863b10f1 0x13c42ca81e9071e 0x255c4a886070afa) (w 0x16c446e85bf0b72 0x11944a481791222 0x5e600289590012 0x2417dc5b91291)) (q (w 0xd7220ac00512b2 0x181c5e3891103ce 0x242d8841512a2 0x106e0bc800512b2) (w 0x1dec0ff82730449 0x24444a881e71426 0x106c4ab85c10b66 0x242d888dd02f2)))) (q (q (q (w 0x25620bcc00512b2 0x106e495800505d6 0x1bdc313829f0cad 0x7a41c783ef07ce) (w 0x15f41de84f10b2a 0x24444a483ad1132 0x119442b86070836 0x256400485b111ba)) (q (w 0x25444958179000a 0x16fc4a443ad882a 0xeb44ac800912ae 0x2f1c00443ad800a) (w 0x25421f3c00512b2 0x244a485b907ca 0x24441d6800512b2 0x1b6450943e587ce))) (q (q (w 0x25440f3857d0b2e 0x24441f289570b66 0x16c40bc83ad07ce 0x1600289590012) (w 0x183c11e417985de 0x19ec35f828b0dce 0xa8404943ad8dc6 0x4f609e823c8127)) (q (w 0x24c4150c2e30009 0x18cc129859687cb 0xf961f2802084a7 0x19ec35f828b0479) (w 0xfbe393893687cf 0xa864a082a1124d 0x17241ae44158a8a 0x106e521815686bb))))) (q (q (q (q (w 0x14b2212c6210c61 0x290c09e44338d7e 0x1209ec6e50c26 0x19845104461811a) (w 0x10cc3734471982e 0xce2219c32f0dc6 0x1854373448785f2 0x2a6a247c32f047a)) (q (w 0x124e211810d0c3e 0x12e62bf8697170d 0x18842fa833f1599 0x20343eb809d11a6) (w 0x1edc515879f1406 0x12e426e84d10f62 0x1a84496893b0562 0x149414b85c30926))) (q (q (w 0x236420d44b9885a 0x25d40e2879089af 0x48c11f805b067e 0x1a84496893b09ae) (w 0xd420e2c8730a4a 0x274047881106aa 0x6c40e2409d885a 0x18c46541c590e6)) (q (w 0x22e40cd88091582 0x31c44b879f038a 0x12e427084dd09a2 0x2e7c49c8ae70562) (w 0x10b4177809d0c3a 0x24b449d844d0a4a 0x24fc14b85c30926 0x118448783ef000a)))) (q (q (q (w 0xa840e2c41507ca 0xac607885908543 0xaaa1a8c2b512e1 0x16d447b42ab8942) (w 0xf96252873486ab 0x1b421f7c69d146d 0x75416144158d12 0xd9e1b387ca8587)) (q (w 0x99a0a8c68902a1 0x15414e426780aa 0x118634f8488853b 0x200a250c6c50bd1) (w 0x1a5461444b98d16 0x13c6348880289af 0xca2285c9230e89 0x302415b43298b86))) (q (q (w 0x1436349864a856f 0x17da11cc53b0471 0x177c27a45278bbe 0x14b649187ce89eb) (w 0x1cf2297c69714f5 0x108c26c45338d2e 0x6162e881848847 0x5621b2c3651009)) (q (w 0x2f4452541598dd6 0xae40058c2089b3 0x1b9434284810b26 0xb5428982cf0cfe) (w 0x2d6a15cc33501fa 0x6cc25f455d8df6 0x8e62548238897f 0xd922afc0e115c5)))))))) (q (q (q (q (q (q (q (w 0xcbc09e436597a2 0x15961bd8b7a827b 0x21a453f8bb11515 0xad444186970522) (w 0x227c34b82908aeb 0x15ee2ba8c2f1312 0x1afc0b580c10791 0x1d745d9823d16e2)) (q (w 0x12540a08b6303a2 0x2e7c559856d0c56 0x5e42bd85cb0afa 0x5062a282b5000a) (w 0x5e450a8c33130d 0x4b20a0c1c50282 0x504010416b837a 0x15b638489b88283))) (q (q (w 0x14b416e89470f09 0x15ee47a82b50836 0x11c22bac5751101 0x2e7c0d284e10c3a) (w 0x11344dc88ad0a4a 0x28fc04744718d42 0xad42928b9f0c3a 0x15b62b689c2811f)) (q (w 0x19b435c84f501a1 0x280c37a86f30c42 0x18122bfc5650f62 0x1fe45198ad5063a) (w 0x10b424981a509c2 0x30bc4d989c3114e 0x1a84362837b06ea 0x11cc2b64589800a)))) (q (q (q (w 0x1aec297857f03ae 0x122437983970cda 0x15943d884911406 0x154a239c6a1089a) (w 0x10b445381a509c2 0x11cc4d989c3185e 0x231a239c0050b12 0x14be29285350af6)) (q (w 0x11cc14b8c2f0ad9 0x1542ba852f1632 0x1c9c2a28ad902f2 0x30bc2384179800a) (w 0x2ec440d4471800a 0xd443e782b501c6 0x170c14b808f11ea 0x11942b484b708e2))) (q (q (w 0x143938545090a 0x7140a0802102f2 0x5061728004811f 0x5e624288e90701) (w 0x178c0854471811e 0x16c42ec80af0bbe 0x1be41dd410b889a 0x42c24285b50d52)) (q (w 0x121447c83808217 0x71c00a83808777 0x42c24283bb038f 0x3440e389be8217) (w 0x42c05785df0bc6 0x24fa068c44d090a 0x344238410b8a8a 0x504445408f811e))))) (q (q (q (q (w 0x2752068c08f1282 0x5062d885b50f42 0x27142be83bd0835 0x34448489910282) (w 0x1415080270b62 0x2502013c08f139a 0x233c29a82a103ba 0x612013c08f004e)) (q (w 0x1f0415040d1890a 0x9f45324141811e 0x21341e88629074e 0x27140a081dd816e) (w 0x23c1508485004e 0x506177888a804f 0x1ed21dec005011e 0x30bc457829104aa))) (q (q (w 0x23c29286a1004e 0x1a5c0b94255800a 0x79c3c180c282e7 0x11944c88173138a) (w 0x249c013808f0a4a 0x23c4dd8255077a 0x1c9c3ac8026811f 0x7f45384027811e)) (q (w 0xcd44f08245056e 0x9bc5708748811f 0x15f40f381739396 0x7f62d885b5138a) (w 0x9560d281ab10d1 0x714137c0c70a59 0x50449341c5804e 0xa0c1af43bd800a)))) (q (q (q (w 0x99c38b8345068e 0x287c3c38a03009a 0xc243f087d513e6 0x3343da81a509c2) (w 0xad445782cf01b2 0x9c063844d185e 0x14292897b139a 0x1a841de82a1022e)) (q (w 0x1c9c0e289271376 0x21ec06a8930819b 0x23fc4ce40d9804e 0x9c1cd81c58b6a) (w 0x7140574283819a 0x12dc14180d5110a 0x119424289ad01b2 0x12140e980cd004e))) (q (q (w 0xe6a06cc0cd08ca 0x1bec06680d50272 0x2ba0e2c02701b2 0x1bec0e288850272) (w 0x33206cc0cd01b2 0x5e406641399166 0x33424281c682f3 0x3342c785b50776)) (q (w 0x7160bc81390df2 0x1494216840917a1 0x177c2f089b51392 0x5e40e286a1015e) (w 0x30f409c86f9019a 0x9bc01340d981b2 0x222a06cc0d90273 0x5e64dd80d5050e)))))) (q (q (q (q (q (w 0x9c0638a7f0431 0x1dec15b41c581b2 0x74e06c8990838f 0x3640028179004d) (w 0xfdc4f084308433 0x22ba047c335011e 0x1dac4e2808f0ce2 0x9c063844d038a)) (q (w 0x33401785b1000a 0x25040e989bb139a 0x2502047c0d90432 0x364002802702f2) (w 0x74c04789d503fa 0x2734066802f08ca 0x1f04066408f81b2 0x18a41d3417981b2))) (q (q (w 0x2e6442680b707a2 0x26444ea85b5138a 0x36c45781bf02f2 0xbc04780d51116) (w 0x9c06380cd139a 0x4e406c8941090a 0x9c2248004804f 0xb8419e86f4805f)) (q (w 0x16ac2d686830c3a 0x124450183af072a 0x259c004408f8a4a 0x9c00282e7004e) (w 0x18b416180d0819b 0x336066802f01a3 0x3360668759005d 0x3563bd8b010479)))) (q (q (q (w 0x36647c85b911d1 0x122a09cc67b0dc5 0x5e60138009019a 0x34a0e2c27d07a1) (w 0x16fc49840d385ce 0x1417381d3927e 0x1606680270012 0x16c4232857d02e5)) (q (w 0x140f380270012 0x24e2002c02f02f2 0x2272013c90f0b7a 0xbbc439402f8d7a) (w 0x29aa066c08d0042 0x2cfa074c0e908b6 0x33443a8021019a 0x5e645f841a82e7))) (q (q (w 0x3ee04080fb02d9 0x25620b6c6a3041d 0x25020fec48502ce 0x12140fe82e502ce) (w 0xb9c4a541fd82e6 0x34c176892a841f 0x15f40f48b348433 0x7f610c81fc83d3)) (q (w 0x1bbc19e861d101d 0x1494047866f13d2 0xdb442a408f9406 0x71405b421986e2) (w 0xc3418e8a98838b 0x114c1aa8b148507 0x1494086848d08aa 0x1bc04842878922))))) (q (q (q (q (w 0x7f406988748123 0xa840b3888a8543 0x5ce242817303fa 0x5520fec5d1127d) (w 0x144c535848311c2 0x187451e846082ab 0x1a8442680b7072a 0x5c00d836a8543)) (q (w 0xade1c6838707a6 0x23a132c2ed04c9 0x1744047c6a10406 0xedc1bb812e863b) (w 0x34c495412f8772 0x263c2db8988866b 0x6ac495435595b2 0x13f428788aa870f))) (q (q (w 0x18f42fd85c68737 0x2c5414284290c7e 0x1c4c0888454850b 0x1bd45c584888223) (w 0x2d7c19c43af93d2 0x308403886e51422 0x2f9c38d81c506d6 0xb7c33f82bb0602)) (q (w 0x141445f81031522 0xce663d8203095e 0x1c9a157cb5f055d 0xeee0b983398672) (w 0xeec1dec0471375 0xeec19c89368777 0xb641b1433982e6 0x14142e88203075a)))) (q (q (q (w 0xb9c46e82d98dfa 0x242416c43638e4e 0xce4242872706c6 0xeb63b4841c86c7) (w 0x1c9a1b1c3630779 0xd8c46c893705b2 0x23216cc4850672 0x157449b894f02ee)) (q (w 0xb660b982d90962 0xb644d082e71265 0x1416c894b000a 0x1416c8997187a) (w 0x23443a433982e6 0x279c37043638062 0x11e416782d50cfe 0x24aa1ddc9fd0a1e))) (q (q (w 0x239c06a43bd85e6 0xf4e07b852c87a3 0x1dea1fbc7ef1255 0xc8c4958409977a) (w 0xd0443a441b91ba 0x244419182f51256 0x21a191c4490836 0x43c088408781ee)) (q (w 0xdfc4ba410f88aa 0x9ac311406380c6 0x43c14241118dde 0x1124495410f868e) (w 0xd0607a8822850b 0xb143a08b450fe5 0xb1645d889901e2 0xd1e4238b6d111d))))))) (q (q (q (q (q (q (w 0x106e048833d14c5 0x7220ec8951255 0x94407a80e50402 0x224c4478847068e) (w 0x10a6345895084a3 0x1a9440e831d12ad 0x4c434f83230852 0xc8a218c69f0852)) (q (w 0x20a41ad4455863a 0x1a2c07b8923038e 0x115440e86a512c6 0x156421783230d3e) (w 0xc8c3ac893e838f 0xb9c2ac842d038e 0x1d644b141c78862 0x71c3ec8a890d4a))) (q (q (w 0x20720e3c3230d3e 0x2d4a18ec6a5063a 0x66444c885101e2 0xc8c0e3818d0322) (w 0x80420d8a6486b7 0x2db407a80e50fe6 0x71c0d188bb10a2 0x1a9440e8a030922)) (q (w 0xd6c34f83230852 0x634191835b058a 0x2db442742c5838e 0xd1c1adc2b91172) (w 0x6940d682e7148a 0x140e382c50336 0x1a3c18e41c78646 0xc8c34f876b1256)))) (q (q (q (w 0x280c15042c5838e 0x1a3c352881d0922 0x1f543f480788543 0x4c421686630ab2) (w 0x4c4347841c80f3 0xc8c34f82c512ae 0xb0c0c242c5838e 0x24fc52a80c28587)) (q (w 0xb1417380d100f2 0x71c191869f000a 0x1f745a9884e80f3 0x6440cc8a4507ee) (w 0x1e40cd82a1031a 0x1a7c0028323038e 0xc8c34f82a08187 0x71c191841d038e))) (q (q (w 0x29141ad825081a3 0x3440d281ad05ce 0x140e380790186 0x30e4a480798646) (w 0xb9c068c7591261 0x1e619180790186 0x30e2ef85e10c6d 0x1e60b9852500f1)) (q (w 0x1e603c87590645 0x6120e3c2fb12a1 0xc8c03c848501b2 0x18b419184850586) (w 0x2f605e810081b3 0x77406c848b00f1 0x1e6242832301b2 0x206206cc0f511a9))))) (q (q (q (q (w 0x1e44a7410181fe 0x24da128c44903bb 0x77412882e70eb2 0x1e416c41dd80f2) (w 0x77639381dc80f3 0xf42128c0e50fe5 0x1e211bc23b046e 0x94a03cc1dd0eb2)) (q (w 0xbbc4ac41dd8db2 0x222c07b87ce8477 0x256404682ef1282 0x94e03c89271212) (w 0x280c0848b190751 0xddc1bf87d50922 0x42656084230ab2 0x4d409b839904cd))) (q (q (w 0x1ae426a84c113e6 0x94a09ac52508a6 0x6b442341378a8a 0x3c40aa42a1834a) (w 0x55643b81730962 0xb0e1298bcd02e5 0xa5c3bd8b8f1465 0x21ec444886f085a)) (q (w 0xc2415a802105de 0x95429286ab0776 0x4dc1618155179a 0x2f34440415584a6) (w 0x94c0aa891d05de 0x10436d848282ab 0x12c407b87bd059e 0x24dc045c2b50116)))) (q (q (q (w 0x2474177808d1102 0x93e547824e8587 0x1a145d08b77162d 0x3dc25882d5059e) (w 0x1a1460987bc858b 0xccc36d8a190906 0xb1625880f7058a 0xb0e12982c302a9)) (q (w 0xb3e19e89df02e5 0x203453784f511a5 0xc343ea87db1406 0x124c51985590c42) (w 0x149414b842d013a 0x222444188690d42 0xbbc1aa805510f6 0xae412a82cf0042))) (q (q (w 0xcfc1af42cf82e6 0x17cc09a879f0506 0x18c46982870bea 0x1e1c4f58abf101a) (w 0x1f5c3ea87d90fb6 0x1540d285590fc2 0x124c21685250d42 0x1b744114283852e)) (q (w 0x3a424186851896 0x291444b851317ce 0xa5c04e86210506 0x24e449d89310a4a) (w 0x1cec1aa82c50216 0x45c0028021011a 0x55416182cf0962 0x49a04ec253026e)))))) (q (q (q (q (q (w 0x4ac5b3807304a2 0x6440d188bb10a2 0x1fca085c4b1031a 0x120c3428c4b0dba) (w 0x144c0788be701d2 0x85c13484f4826f 0xa54033809f0c7e 0x2d9c3d787f280cf)) (q (w 0xc440338851036e 0x58c05982b30596 0x45c4ab894504ce 0x19e45d869903b2) (w 0x19c001805f025d 0x18c1438135021e 0x280c0868abf101a 0x1c9439889eb0922))) (q (q (w 0x1f543ec87db0ebe 0x42c2ac87e10fae 0x22c49581371132 0x25444a281170962) (w 0xd5429286a112a6 0x25244ab842d1222 0x422033c09d04a6 0x21d415c86d300d2)) (q (w 0xd54216806702e6 0x254c4ab86a10a4a 0x24444a4894512a2 0x10241dd4067813a) (w 0x2740b988dd0d56 0x19c5e6825300ce 0x2742a2894f04a6 0x22e2ae806784a6)))) (q (q (q (w 0x303a033c72700cd 0x30a04ec5b506f6 0x22a204fc9c9085a 0x137c273899b18b6) (w 0x2fbc3d540b3899e 0x49c3d7812b01c2 0x135c19288a9141a 0x30e25485e50bbe)) (q (w 0xad449d82e712a5 0x11244a9410985ba 0x262a084c1090406 0x42e2d8809f813e) (w 0xab419e85210de9 0x14840fc410f85be 0x24ea097c5e10dea 0x4bc19e89df011a))) (q (q (w 0x201c50185d3021e 0x26d435689530216 0x12ac2f08c3d07c6 0x4be2558c1e8217) (w 0x1a445f2837b1335 0x1dcc4df898b08ae 0x20f44f585b10ad2 0x12ac35685e10dea)) (q (w 0x274409782d7067a 0x2a8c24e412f8216 0x4be255812f0a42 0x1b1c06180b31369) (w 0x43c41e89f11712 0xb7415a893b0d2a 0x12ac08589d1025e 0x2ce2f085e50bbe))))) (q (q (q (q (w 0x2ce05981091399 0x1c9a061c6250e21 0xbbc4a9410982ee 0x127a085c7591242) (w 0x42c442410f8896 0x24ec17289528217 0x4d648d8300825f 0x2cc442810b025d)) (q (w 0x36423d410b9352 0xf7c30040d98906 0xf2c1c98444825f 0x5564d08137878a) (w 0x5540028c63135d 0x13e42b981bb0ade 0x111432486ae82ab 0x13e436f83c50796))) (q (q (w 0x15bc0aa81638d7a 0x55627c85730376 0x64643e82f31295 0x21fa0d1c00500f2) (w 0x318c0ddc94d05e6 0x15cc0dc81550346 0x27ac5f0415589f2 0x112440f81fb044a)) (q (w 0x1934324869d144a 0x239c06a86df0bde 0x16e41bd82e7126a 0x23c44a68985134e) (w 0x70c22284eb18c6 0x15bc35e83c50796 0x1a3400284f90ae6 0x318c00281ba81ab)))) (q (q (q (w 0x10fc0b140d581aa 0x138c3b3872682c7 0x1b8c36f825b02c6 0x1af41e28c63135e) (w 0x35400284f90ade 0x8dc5de886081ab 0x23b44a582e71266 0xf2c0e18137088a)) (q (w 0x15bc2b986bd078a 0x6420b1c0d509f2 0x1e44a64137826e 0xcb40a441919296) (w 0x116403f8935099a 0x68e27c86bd00f2 0x1b8c0d182f310f9 0x5540b181910d7a))) (q (q (w 0x35463184f90ae6 0x68e176887c8323 0x1fc18080bd0999 0x64416081a308b2) (w 0x1af40b181370382 0x35427c85730ade 0x133417e8148817b 0x13e435e845900fe)) (q (w 0x4dc61989a0826f 0x15cc35e80bd0dc6 0x2f606a815509f2 0x35649980051269) (w 0x4de03c80050fc9 0x5265f4800506f1 0x24ca05ec5370179 0xa20aac68d0d1e))))))))) (q (q (q (q (q (q (q (q (w 0xa616f82dd04e2 0x58e15b850308f5 0x3120c8c68516ed 0x2532062c45f057a) (w 0x174c39341a38012 0x23b43e740a18142 0x6ec5d881cc8377 0x2d3449941bb856a)) (q (w 0xc6400341c18376 0x24cc0bb8b4c83b3 0x59c0e041bb8376 0x1dd20ddc1bb0956) (w 0x8c4103815704fa 0x70618d800682af 0x252a0fcc5db0d59 0x17f452b41fb85de))) (q (q (w 0x12dc0bb8b3a842f 0x6ec43e84850a8e 0x1ec4cb42259296 0x1d6448c4225844a) (w 0xb944a54225844a 0x89449981bb10fa 0x8c62538c56844b 0x89c47780750431)) (q (w 0x265a11bcc7b0406 0x21fa128c00500f2 0x9c1fe42539666 0x24cc5738931121e) (w 0x7440ea85aa804f 0x24d403c80d484cf 0x9c6303835c84d3 0x5d2141c2b70721)))) (q (q (q (w 0x560ea81d1002a 0xd9a015c3dd0055 0x133c083417580be 0x41e1b985850906) (w 0x720a5c14b0305 0x73c0124287864a 0xbbc3e4402583aa 0x137c04e83ec83ab)) (q (w 0x30542a84295885a 0xb0e17a88188573 0x125a162c2f314e1 0xbcc40c42cf894e) (w 0xdbc1678a710952 0xdb424b88bf06da 0x126a167c8bf06de 0x22d40c9889b0952))) (q (q (w 0xdb41e782cf0a76 0x22fc1b783c30792 0x299c1738822859f 0x1b0c2a886b1099e) (w 0x209c4008a031462 0x16fc5128307103a 0x29c43f1869d085a 0x129425587070fca)) (q (w 0xdb424f849b0a42 0xf0c1e4811506de 0x29f431688bf079e 0x4540d581a51136) (w 0xf0c1e483cf059e 0x84419742cf917e 0x17bc400822f0dce 0x154431f84cf09be))))) (q (q (q (q (w 0x209c4128a31101a 0x1a7421685bf144a 0x1f9453887070fc6 0x226c53e84a50956) (w 0x14ec08a81ab034a 0x22d424f849b0a42 0xdb41e7862d068a 0x22fc1b783c30792)) (q (w 0x862167c2cf06ae 0x75416bc8bf0ba6 0x1a3409841d5858a 0x29c43f287e30d3a) (w 0x12a425584a5022a 0xf0c0ea889b059e 0x75645f83cf0792 0xb161b7836d0935))) (q (q (w 0x14840ea82cf917e 0xdbc1b6849e83ab 0xf2459888bf03aa 0x75645f83c3079e) (w 0x16ac2d382790929 0xb6617a8a7084f3 0x29c217dc4a308fd 0xba440c42fd85da)) (q (w 0xb5c03d87c8861b 0x1f241778b308623 0xdbc4fb881905ae 0xf3c1e183c906d6) (w 0x2c9446f431d917e 0xbfa191c5ef0be2 0x1a1c13c827f0b96 0xdb41b8862d056a)))) (q (q (q (w 0xc740a482d706de 0xf241e183cf03aa 0x1a4c11a4149917e 0xb8c05787c8846b) (w 0xf240ea8be90f56 0x16d445f83cf0786 0x172c37440af8fc6 0x141b583710c5a)) (q (w 0xf0c1e481d517d2 0x2cc217fc8bf079e 0xf2417f87d3015e 0x208c45f83cf0786) (w 0x1940b940af8292 0x11ec258830c80cb 0x1acc19180bb099e 0x1f4c03386991002))) (q (q (w 0x18b429282790b96 0xdbc1b6836b06e2 0x2bc3f281491046 0x7545f482d70f92) (w 0xf241888115085a 0x1f8c45f83cf0786 0x52625884e4815f 0xb5e40c80af05f9)) (q (w 0xc54193826314ad 0x120460884ef09b6 0x12e42f8884b099e 0x1acc08689cb0fa6) (w 0xdbc1b583610f56 0x27c42df80090fca 0x203440e8a03103e 0x4dc4008151104a)))))) (q (q (q (q (q (w 0xf240ea8be90d3e 0x29c445f83cf0786 0xb5c41187e3015e 0x2bc53882f50f92) (w 0x80c2ee42639032 0x122216bc5af0b4e 0x209a17ec453086a 0x4dc40081510316)) (q (w 0xf240ea8be90d3e 0x29c445f83cf0786 0x12020c5c7e3015e 0x133c2738a7d0562) (w 0x1f941b7836b0316 0x4dc40085bf0012 0xf0c1e481d517d2 0x2bc53888bf079e))) (q (q (w 0x11ea0c5c2630fc6 0xdbc0c58115095e 0x16fc00487e504c6 0x2fa40578a710fc6) (w 0xf3c1e183c903aa 0x1b2a17fc8bf06d6 0xbfc2678507050e 0x4542578ba11046)) (q (w 0x1a241b7836b0316 0x27c42df80090fca 0x4dc4008151103e 0xf240ea8be90d3e) (w 0x29c445f83cf0786 0x1acc13187e3015e 0x2bc53881371002 0xf241e181d517d2)))) (q (q (q (w 0x17e2057c8bf079e 0x456337866d0cc2 0x205a09bc2b514b1 0x24d20c5c0e301e6) (w 0x98e22482e70eb2 0x30a143c5bb0d49 0x18242ca40c3873e 0xc3629e8c6285ff)) (q (w 0xb8217dc45705f5 0x2bec101823d060a 0xada188c28b057a 0x11dc24d84c30826) (w 0x2f8c2a8431d88ae 0x6c42af43238762 0x9c43b184f2864b 0xf405f836c84e3))) (q (q (w 0xd5e0388726868f 0xd6e1e083cb0a39 0x130c20683e91155 0xd8608a823486bb) (w 0x24fc27881131065 0x11344a186b30b9e 0x44e242893301aa 0x1cea1b3c2bd0ee5)) (q (w 0x121406a81730b96 0x19404543779286 0x250c24280d506ee 0x22e255817680cb) (w 0xdde0ab862b0ee9 0x23ea1bcc6830205 0xdfe2e9820306ee 0xdfa1c8c3730941))))) (q (q (q (q (w 0x243a1c9c9430a8a 0x208a1d4c3930426 0x300418080e5074a 0x115c24d8aeb0736) (w 0x250c1d488730956 0x25d21ddc065126a 0x18c2f9817582ea 0x2e7c49c8ae707c2)) (q (w 0x1f6430e861f157e 0xa5c2ad8aab15aa 0x23fc49f85c3085a 0x6941dd893309c2) (w 0xea443984ab1256 0x24c44a1893b112e 0xe4c4878065126a 0x2b9c0ba85788777))) (q (q (w 0x170c49c80631276 0xea45f5887280c7 0x17cc03181759266 0x28ac55f8b9f1272) (w 0x1f5c3ec861d0c3e 0x250c2ad8aab15aa 0x170c1dd8065126a 0x24fc2168393121e)) (q (w 0x17cc03143a99262 0xc8c3eb8a2b00c2 0x2b9c49c842d0b86 0x1544225861a80c3) (w 0x1e5c51587db0af2 0x2e7c49c80610f26 0x19449a861d0c3e 0x24c42168393121e)))) (q (q (q (w 0x77436b812480c3 0x2c942be85cb08ee 0xdcc57385210d56 0x2afc51883230aa2) (w 0x18462c880b1022 0x21cc2558beb1266 0x23641d4818d0356 0xeec03289351286)) (q (w 0xa5c498842d0b86 0x1861c9890f127e 0x4aa031c4ab0ad1 0x25d4427805b037a) (w 0x18c4998ae70652 0x2afc06684ab17d6 0x24d44a18c591016 0x10b42e183bb00ca))) (q (q (w 0x18e1c9890f1262 0x2c6c4ba805f0739 0x159202fc42d0b86 0x17d419f89e916aa) (w 0x28ac501881111a6 0x17c3c9879114b6 0x2b9c3cf87650f1a 0x2fac49984d109ba)) (q (w 0x6ac2a588730956 0x250c49d892d031a 0x170c1dd8065126a 0x24c42168393121e) (w 0x49423b41dd9272 0x33418484ab0362 0x14ac37688b906be 0x1e1c3ed85590a42))))))) (q (q (q (q (q (q (w 0x49646c879b0f2e 0x2b9c3b2878d00bd 0x24ec49684d109ba 0x77409281751272) (w 0x18c30e861f173e 0x24d44a18061099e 0x24c421683bb00ca 0xe4c487893f052e)) (q (w 0x17e49589430a8a 0x18621b843d1155 0x17c49b804b1285 0x12c2ae80d48097) (w 0x12e02f89371286 0x11aa02fc2310e4d 0xe5408740638cd2 0xdcc031840480cb))) (q (q (w 0x1f545928a2b1406 0x154449c85ef0fae 0x137c34982950176 0x18e216804b0d66) (w 0x280c27884051271 0x2ee3eb87d513e2 0x276c08a820d1411 0x1a4421685c309be)) (q (w 0xe945db40d58be2 0x12c35980ba821f 0x18e03189328177 0x13c408ac67317d9) (w 0x2b9c2f885b50af2 0x882092c6931272 0x167424c8aeb0c12 0x11fc06c80f503e2)))) (q (q (q (w 0x278a06cc457094a 0x58c4554175942e 0x1264264868683bb 0xc7423f40bf817e) (w 0x15f422b80bf08fa 0x208c4808310817f 0x16c40f4c28f03d2 0x16fc49f85c5121e)) (q (w 0x23644b3857d1262 0x88600680be83e3 0x25bc118c2f5121d 0x11fc07a803d10e6) (w 0x8840878823071a 0x208a110c45711b2 0xbd443942959816 0xf4487829501ca))) (q (q (w 0xfcc2ca859b0b9a 0x22ac15b8b7708f6 0x2bac2be84570442 0x12940b6403d88ae) (w 0x7a201ec257007a 0x23642be803d0b92 0x2fc15b847e82db 0x2fe22b84a501ca)) (q (w 0xf3a0f4c16d0461 0xe3415b80bf1816 0x36205fc45711b2 0x3662e484f30c16) (w 0x21cc06c84a5017d 0x1724061816d03d2 0xd14183403d807a 0x2fe290853d1172))))) (q (q (q (q (w 0x12bc49a80091265 0x3423b40c38952 0x51c09d851c801b 0x1e9c3ea40d98306) (w 0x24ac267813b89d2 0x51e49b89410096 0x2a403680d91045 0xfa41ae80a500e6)) (q (w 0x311434081488153 0x1b1438f83730b9e 0x24dc49889410096 0xf2c2078517035a) (w 0x107c42784470886 0x24dc49583e9099e 0x3664a0804b0d8a 0x36405481471171))) (q (q (w 0x250402586c500b6 0x2364255800c81b3 0x51e03680731046 0x24ac0a3813b1269) (w 0x24dc1ae84cf1282 0x145c0a180c48277 0x3409084a50a36 0x1a242e28747126a)) (q (w 0x243c41188b90276 0x1dc039806d0152 0xd74267841f11b2 0x250c49b893107d2) (w 0x184c13a85ae801b 0x207c515846b15ce 0x236449f85bf144a 0x55449989310d3a)))) (q (q (q (w 0x213c0d6892a8153 0x1a0437080a90876 0x56c181867d0896 0x133c0c18189093e) (w 0x102c207818d06ba 0x129424b40a98822 0x1c444b340c588ae 0x1c1c054413b8b62)) (q (w 0x213c44b843b0a26 0x151c35181ad034a 0x107c28f892b04d2 0x103c205813b099e) (w 0x50e2b1849c8153 0xd7434e80a9126e 0x50a054c2690816 0x50e134840b06ba))) (q (q (w 0x24cc0a3c03d12c5 0x1f645448a250d4a 0x133c20f852b0aa2 0x50c49b840b0276) (w 0x4ee34e8269081e 0x2a40aa8457093d 0xd74205813b1172 0x15e41c840a984d2)) (q (w 0x1f5c3348a2b08d6 0x24ac0d2855b0a3e 0x107c49884410c5a 0x140444b8155099e) (w 0xe6c49983e91156 0x4ee054879d126e 0x17143038271121d 0x4ec498844112ce)))))) (q (q (q (q (q (w 0x2a43ce839b07d2 0x4ee25d8c628153 0xd74237844d126a 0xfa428b86890d46) (w 0x133c2ad87d71456 0x250c49b8933083e 0xd7409d41438152 0x1a8c05483e90a2e)) (q (w 0x24d429289e48277 0x12440a181190276 0x133c20f855b0faa 0x4ee4398933126e) (w 0x24dc09d838710e5 0x13414e413b8d3a 0x11ac24489e5005a 0x1f54515849108de))) (q (q (w 0x113429285510fae 0x1d0463d8218809b 0xe942e281bd121e 0x24d424f89310886) (w 0x133c20f88d9009a 0x250c2d8868906ba 0x45c0a689370152 0x131409d83e90d3a)) (q (w 0x146c1f485170796 0x24fa09dc9330152 0x16fc4878143830a 0x52646c89310b8a) (w 0x16fc49f8c6300c1 0x4ec2b181491262 0x1840e9413b86ba 0x1f520a4c13b09ee)))) (q (q (q (w 0x243c2928551011e 0x133c20f89310b8a 0x24d40a489370b62 0x1f9a09dc13b03e2) (w 0x52635288271462 0x24cc00484991269 0xd7445584f7098a 0x5562b1813b07d2)) (q (w 0x1adc1448293042d 0x12e431f866d0d6a 0x207c4f889eb0be2 0x24e20adc825101a) (w 0x24ec496815b016e 0x213c20783f9083e 0x554393811d0872 0x24fc09d8689099e))) (q (q (w 0x47649880a91286 0x1a7c0aac0c51269 0x24dc32d893082b7 0x56c35288271462) (w 0x300c22083cb0a2e 0xd7419a83e9023a 0x250c344893f0276 0xf2c28b81550152)) (q (w 0xd7408e84411806 0x47619a80a907d2 0x2a840aac92f1255 0x250c267806109f6) (w 0x56e08e813b0152 0x59407080ed079d 0x127c0c183a50146 0x28c42a8852b1172))))) (q (q (q (q (w 0x2a843528309104e 0x131c34488d90d3a 0x131424c84bb037a 0xd744a1813b126e) (w 0x110c351841f099e 0x146c1f485170796 0x1262051c15b0152 0x225c0cf8873094a)) (q (w 0x21ca0b2c45709fe 0x254062884f0352 0x22e40b288ab0816 0x209c51885510a56) (w 0x107c34e86a50a3e 0x1a241f4835d099e 0x56c49b811d0276 0x25605180a91286))) (q (q (w 0x25449a869f0291 0x4ec34484cf083e 0x2a44a1815b126e 0x25040648726812b) (w 0x24dc2b18567012a 0x11040e480cc8147 0x45c1e5854707d2 0x2544a0892b0146)) (q (w 0x1c5429389648153 0x9b45c886c712c2 0x278c37a865f080e 0x1d3c4f88a0302f6) (w 0x155c3f087d70faa 0x316359852b068a 0x2a9435481131271 0x149405d893f179a)))) (q (q (q (w 0x126205dc8730d42 0x156c05d89350956 0x12ac63140c990e6 0x24d4350804c8227) (w 0x13fc49986930226 0x21cc06481a5112e 0x133c20f84c50152 0x250402580a306ba)) (q (w 0x2ea054c0951256 0x2544a080a3099e 0x133c20f81ad148e 0x4b205dc0a31256) (w 0x2ec42781bd001a 0x21cc28e80f10962 0x28c2a380a90a2e 0x250402586c507d2))) (q (q (w 0x115c24b400d812a 0x12c400689350177 0x151c28b835d10e6 0x250402586c50146) (w 0x2a4455840b012a 0x128c05d400d87d2 0x250445980cc8153 0x25400681171256)) (q (w 0x1f540478b08801b 0x6ac20f84cf0ab6 0x2504353892b0146 0x243a05dc00d012a) (w 0x2ec10980c982ee 0x111a05dc0951282 0x3c425880d902d6 0x1cec32785b106b6)))))))) (q (q (q (q (q (q (w 0x28c2a383cb0a2e 0x250402586c507d2 0x3405d8873012a 0x151c1f4844081b3) (w 0x534026411d8146 0x1a84499851b0d26 0x36408e864f0e76 0x133c20f80bb10e6)) (q (w 0x12c05185470d8a 0x13600680951282 0xf2c054c0a90a2d 0x2ee1f484411806) (w 0xfa41e5840b0151 0x7c11480268153 0x6cc0c180a5173e 0x1f6455f86450ca2))) (q (q (w 0x127c26384430a36 0x156c24c84ab10e6 0x3405d864f167a 0x22ac262841f099e) (w 0x1b1405185470152 0x25041f4835d0096 0x9e0268935012a 0x3141a2811915ed)) (q (w 0x21cc01388b90a56 0x24ec49684990956 0x1a4c26284bd099e 0x2ec3278b3d1266) (w 0xfa405488ab001a 0xd74495804d126a 0x250402586c5083e 0x360518547012a)))) (q (q (q (w 0x340d5811310e5 0x13449a80a91156 0x24ac36280a30a8e 0xfa404a89410096) (w 0x105c069400d86ba 0x1362768c48804f 0x1b2c332828d0a3d 0x69427383210d12)) (q (w 0x1a7c0138934812b 0x2544198a890d4a 0xc8434487a90a42 0x694273804d1266) (w 0x1b9432086e2809b 0x14f429f88aa812b 0x2961e08c648147 0x1da2054c37503d5))) (q (q (w 0x1bbc35d892b0686 0x1fec1d884030dea 0x1fd430185290842 0x1a74316893b125a) (w 0x1b1402589411262 0x14841ca849e8177 0xf5c22585510762 0x91c05d853309ba)) (q (w 0x27ac13489790b0e 0x28c452d881d1406 0x207c5158adb104e 0x24c42dc869d0d4a) (w 0x2ee362804b1282 0xec42a481110de5 0x1ff406f8003073a 0x2c543b287330f16))))) (q (q (q (q (w 0x100c1d840038ec2 0x31629484210dde 0x4011839d0769 0x31458a80030f16) (w 0x2a42bc856509c2 0x2b6c05d866d0ce6 0x121449d892d15ce 0x207c515862d04d2)) (q (w 0x209c52d881d1406 0x24e42dc869d0d4a 0x12c4a0893112c6 0x39414a40018d8a) (w 0xe6c23e83010007 0x44998457094a 0x12c4a0811704d2 0x40c39340a98d8a))) (q (q (w 0x2f4455860d045e 0x24dc20080c30f3a 0x24e449885b90152 0x1b14025894104d2) (w 0x1241ce40a98c5a 0x154205dc3b10772 0xa3a062c5290842 0x15ca06cc57d0b9a)) (q (w 0x1eca006c577001a 0x3d42f640df81ea 0x208c07287de8223 0x77445585030222) (w 0x115c20b85390a6e 0x24aa089c357094a 0x22e41cd853f004e 0x115c0518498804f)))) (q (q (q (w 0x14440aa4119894a 0x133c0f88aa10232 0x9e01389431172 0x105c5b9839f1235) (w 0x4662a3816f094a 0x244c42780770509 0x14841da87970fb6 0xdcc24d8499072a)) (q (w 0x208c07281190906 0x7c402d84a508ae 0x1445db41199262 0x1484561411d894a) (w 0x4b624d8499072a 0x1cc427842f0332 0x115c498811d0232 0x4660f8805b094a))) (q (q (w 0x44e08c8113126d 0x39441180510935 0x44c013811114c2 0xa0a013c4a508ae) (w 0x300417d8b770986 0x2bac028882301ca 0x250457980df0936 0x9e2528457004e)) (q (w 0x1461f283410251 0x2a206fc0f11519 0x7c405f403d807a 0x642054c16f0a86) (w 0x28c4170814f148a 0x1a941838827067a 0x51c0f8846500ae 0x22e405185210936)))))) (q (q (q (w 0x1a7449585470152 0x115c575803d1286 0x29a202bc417094a 0x142051c897148a) (w 0x146252802700ae 0x196415d827d069d 0xdb42f78ae514ca 0x27c407a85610d92)) (q (w 0xa041f281290256 0x278c0ba8449107a 0x225c4978345031e 0x14dc06f88b900c2) (w 0x24ac02889370f8a 0x148401e89430d66 0x236420b849b15d6 0x1a7401384a508ae))) (w 0x3d828e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,626470506071560199383233757208),(1,4381532852988701862812830032494644),(2,16979255381),(3,436884902009806879),(4,66527433515093),(6,77379554490087313092378676),(8,119860593524869),(10,15571009699),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(15,136902553690209),(16,1376296),(18,127558718431395),(19,7933059317382052388916),(20,11879628958),(21,12101532537847171063878),(23,77380587588826833874542796),(24,11274723353),(25,792726454291046533),(29,125355601207437),(30,72845713691098789828304948),(35,123153423269941),(37,136901278269492),(38,3651143250241297497310112829046813),(42,548888),(46,12544240884268099248148),(47,136905372737751),(49,616558219273895778871977517108),(50,122060219768903),(51,1139536064345866327),(53,1013428674085724308),(60,139102516093015),(61,1843241),(62,1008889885857685557),(63,9335065929974743187604),(66,1842008532686258180),(67,959366237305168025),(69,136903627448473),(70,11274821685),(71,1860114200795029591),(72,7305671852796144656519),(73,72845455265533977341075592),(74,9335178533711067709628),(77,8120762421),(78,126035128889805808591347785),(79,1657456611449176161),(80,16711950489),(81,534844504499920678024336801820),(82,123160269267102),(83,1720443782971269151),(85,53198639737299335484866695),(87,80273342496881),(89,14429659243),(90,67101803230257777208451229),(91,15973785769),(92,46246430547039911959314453),(93,812187197062818173496804843588),(94,9445872500154771898583),(97,68010084050982934709862452),(98,1585320401323024457),(100,1121515066551074856),(101,1134986279256858705),(102,98967322034241),(104,11341987892),(105,98966248038465),(106,37783101282034714451451945),(107,12987016787982039916561),(108,125908511170695),(110,83571004317720),(111,8302007727797335957640),(116,1139529467276009619),(125,66498779238544706290983045),(128,64381978300462753186365464),(129,1458345),(131,7707850503865366739109016880250917),(132,16711950552),(133,876630),(134,1860048774350102601),(135,118761685950599),(138,115154464449364470646071364),(141,137454323122354),(146,56496814655944754755382827486865334324),(150,4381532852078096414519325379264520),(151,13429734148748914237484),(152,299617157098894243277373513760),(153,7748752081750106455210566913482784),(154,554664543184246700757000372357),(155,12148088967),(156,1153060608063275196),(158,626473226191728006767756697757),(159,5608413749481610649624),(160,1116976278525190185),(161,7896017204400219881524),(163,7933059317379904741428),(165,549711270762787298127209709710),(168,13872514559911377379401),(169,2352999702804366477644617023397920),(171,1900719),(172,1022660578237649764254533435442),(176,8412530547011919970436),(177,567044548113810799563835556045),(179,16711860393),(184,83571004407861),(185,12080840791),(186,309520676601304354207497060384),(187,16711876777),(188,1409183),(192,13577312604388730609711),(194,132505513828514),(195,309521886338924840862301519904),(197,7896021699202881994838),(202,12986944728738600050713),(209,963836847690784832),(215,262470492295739760873408970758),(221,136903425990740),(224,563003284097769503),(226,131956764827817),(227,125352446599232),(229,1139534415213011092),(230,815235655193903188),(233,1080962874736451636),(234,968354193227153521),(236,436884901539864605),(237,17614319690372888063741565640496234533),(239,1080991469085769894),(248,7933059317379904643124),(249,1026919682631073957),(250,1026915284316102788),(251,1026919682631049348),(252,136905372663977),(253,116553870024729),(254,1049437680566140980),(263,116556353404981),(264,11946811551),(266,3557105689),(268,8560050447608498405508),(269,1044959370310631559),(270,131406002446473),(271,2535603292888619861285517658759228),(274,136903425450068),(278,1044931881915957381),(279,1153060608667254963),(282,309521886043794948981476966473),(283,1044928033289683097),(284,1013428124531286169),(285,136347495243801),(286,102266259734690),(288,127555161366691),(289,1393940870584360860621218334683927534438301740),(290,103366241001619),(292,2292187139941215097370564656316460),(293,12986944724889504325663),(295,34897321284553198907828764710588942595021013811231),(296,1139533859148005463),(297,963862689435271233),(298,702645111263600673),(299,16108003497),(300,999917878961578119),(302,9150666049822886010953),(304,1139532215585316928),(305,117655865049153),(306,16643432473),(307,15570878627),(308,1139528365549494324),(311,1482773),(313,127558718202031),(315,122057536045215),(316,1080991469086032070),(317,103915929854108),(319,138555311210682),(323,13872496543863466139689),(325,132506722255023),(328,35062427829034446907219988),(332,98966247473193),(334,15717068780757343856017412),(336,702640713217089569),(339,6896643234174050055772321172045844),(341,1139534415213011077),(342,122060287959206),(343,1080968925808935056),(344,707149264137011284),(347,1031444175731146949),(348,29319919527918515213860884),(353,5608467797629438205993),(354,7969961802832651796612),(356,250093207855174734044971270217),(359,972895726811005060),(363,9150666055327692898502),(364,9150242659781671460889),(381,1121514519011033236),(382,7708162438157791778243480163901510),(383,8892375604550803497156),(384,990910679573217413),(387,563016480854884414),(390,120411020517535),(393,131949516365865),(402,8191345248066774179987),(405,851279847053607069),(407,1139514621251829917),(408,125906229502109),(410,98966248038452),(411,99135754568056224505733137),(412,139100301295703),(413,76171218997788997823201428),(419,7342610376390283010182),(420,37783285686416809419874335),(424,125906229338245),(425,4612122915425703477313),(426,131956697014313),(428,63145550647122476797166260155119534116),(432,309517654655852345189689081929),(433,11275534389),(434,123324527444640928094543934),(435,1049457474863251603),(436,132504440135849),(437,887298196832829572),(438,896305396087570564),(439,950348591616016516),(440,124804368744580),(443,131956966219942),(444,1859753),(447,16712073385),(448,136903560339618),(449,210023566196830),(450,9150292209824074612856),(455,116561924366468),(467,117661570228358),(469,1135032458745126981),(470,33854018603818425759678508),(471,945889561510283564549724102718),(473,94569342714015),(478,98964167098393),(479,15053020595190753755202),(481,923326993851793540),(483,12544736293421719396372),(484,932334193106534532),(486,448172077617814162800781205577),(487,986377388634980484),(489,14295670937),(492,1085495068713148582),(499,9335183037310224924834),(501,36876591366748432358686752),(503,1720443785253339230),(504,309519165702428380786294431785),(506,5192923328738667914020240177209492),(509,702614874425565248),(522,1711436585998581852),(523,122060220833945),(530,279808000481105357465559973932),(533,138003206561990),(537,77380587539282836839481501),(548,11275280449),(561,981902380739747986),(566,1531274456545656852),(570,896314193254432900),(579,860291444757594268),(581,131956697145449),(583,633901772789696058665725083805),(584,3383639),(586,131957436039342),(598,12147916837),(607,6383334645262242160775),(613,1017933926738911410),(620,945823066605464832448760651820),(625,1080994217999302828),(645,815247201408360596),(646,15385147560759206117436),(655,299617157098853710880593018912),(662,1482900),(664,8302007703608214364295),(665,881516070503235683983752314957),(672,1135044006637437015),(690,12544240880419607224340),(692,16711983320),(693,98964167098409),(696,121510263562372),(700,12544240884268099321929),(704,9297920205609078169724),(705,14130728428601531318340),(710,70126147164364328347664516),(719,1135039063399170220),(721,1121528813736091801),(746,6678505071188846551193),(755,12986944723789992796192),(776,83571004407849),(779,968391031027835033),(780,105015844151461),(781,118761685925983),(789,131957435981998),(793,71335183677961894102401192),(794,720662262310830213),(819,111225787599526599590420497),(821,210013029646387),(827,287231408959917638049996210196),(828,99135643833552435346219033),(873,85768416796697),(878,118760477499525),(890,210014103650366),(897,12544222866020157857817),(901,1134999473396129817),(915,1843368),(916,8560320698774942154901),(917,125350030385216),(918,8412530535465772695652),(919,12987016787981905764384),(924,940942028867007175288410374204),(925,136904768659609),(927,8560104494653659881605),(929,972894627769155717),(934,945843343459516563),(937,6641476447008549404721),(940,1482921),(941,4612172460519766794272),(947,140754200338601),(948,1842030525603495980),(950,515036254945552998896938057792),(951,3416373),(953,1049457474863251634),(954,15973810342),(955,250093207781356229803022483476),(957,1139514621721690274),(960,11275280409),(965,3252551),(967,558481541655920664),(978,1116976278525190197),(982,13134604256868827963428),(983,118757994471557),(986,12986944724889839869981),(988,127558517047431),(996,756685010740740136),(999,12148031636),(1001,1026900988382969956),(1006,1031427680908943508),(1007,8412688192243149996164),(1009,80273342496840),(1010,954843394345042004),(1013,3449189),(1016,136905372639385),(1017,80273342496832),(1024,1134987379439861884),(1030,3481969),(1034,1080944183911415920),(1035,963850593599782998),(1036,684627416702812184),(1037,1008886589873487968),(1041,810728206269186100),(1045,1720443784515035223),(1047,37783433323428041827393568),(1052,37782141889192951520952351),(1053,1117012568181407864),(1061,14020088513050473963580),(1062,15369552041),(1065,711652310518341665),(1066,127558517047465),(1073,7859128224801036189853),(1080,977398225181523992),(1114,711649014467035166),(1119,163),(1131,139104932995241),(1150,1135044011402985688),(1153,1085493419445690537),(1157,500916249433740747871160036878566971506754),(1162,1026937271394050132),(1175,810733703222796349),(1198,74961665921338909939409044),(1199,77380144799411771899838671),(1203,1026919679208005684),(1204,309521886338924840860489351197),(1205,1135032458745421929),(1211,4320673239638349344212589275455592),(1212,881448370657337264749968695332),(1216,1032498818955718821412696924228),(1237,810733705034899477),(1243,725163654659670032),(1248,7969754636150751002769),(1253,125907236200617),(1257,725165861937610782),(1262,99517413433477),(1263,1556661),(1268,210013029818430),(1269,3416421),(1270,9298280541413258731673),(1271,130857454837935),(1272,3416445),(1276,140754200223957),(1279,12544308438262644121620),(1280,6494006103054195196039),(1281,3383679),(1282,3137917),(1293,136905372737689),(1294,277332120402534598015944507438),(1296,36876591425296876916408352),(1297,4058720597062372016160),(1298,1693419988264484949),(1300,881516070503235676836121051156),(1301,3416405),(1303,114852565098911132782436397),(1304,3514721),(1306,15347983837391013412896),(1307,1720443785052012638),(1308,3449173),(1311,1458239),(1313,105014904504479),(1314,689132662241525788),(1319,9150274193224595308596),(1321,972895727750684807),(1325,3514697),(1326,4612068869479718101021),(1334,12617949332),(1336,1116972980930379896),(1337,9445872508950931939516),(1344,3514709),(1348,3449209),(1349,6678405983748827086872),(1352,1728678),(1354,77380587521269540660576461),(1360,563016480854868028),(1363,1711436585662906428),(1364,1711436585663037500),(1367,1139531116677685405),(1368,968371786755506323),(1369,9335097462319832539309),(1370,99135939067026007887781958),(1372,12101951378660031799366),(1373,3449175),(1374,968373436022988947),(1377,257520848090832965900962103304),(1378,96718234826097955610812433),(1379,9187523506980572004504),(1380,720662262310903941),(1385,3121493),(1394,13356122247),(1396,954816452953907229),(1397,118761685926095),(1398,1368104),(1399,1585320401255964704),(1400,8892375604550803300525),(1401,136904097587413),(1403,287231409033736142290602426388),(1404,11207704616),(1406,12617949348),(1407,118761685827750),(1409,279804977834523939713378205728),(1415,1026918033095172228),(1416,11207770152),(1420,1482815),(1421,99136086627470547662479430),(1422,287231408701640696420439924756),(1423,102763306875732796166021140),(1424,4832174105),(1425,9150589481488032718968),(1427,756695457309204614),(1431,79172421296209),(1434,8560320698775009263749),(1438,136904768676053),(1442,117108659953811),(1444,138549740404789),(1445,117659019165749),(1447,136904768675993),(1452,1482918),(1454,16712081633),(1455,12819210398),(1456,127558718374054),(1462,761195758468890769),(1463,17181909233),(1464,12617949317),(1465,118761685827731),(1470,12544812837572283203604),(1471,139104932995301),(1472,136904567431383),(1478,1711436585461653564),(1481,12752142511),(1483,1720443783441211454),(1486,14020088509750529450013),(1491,1711436585461653596),(1495,972875386785570951),(1496,1458311),(1501,1031423832416747653),(1502,1482927),(1504,17181909221),(1506,70126147164364328817426564),(1508,1017928977191755954),(1509,4612068869480053448724),(1510,140754200207513),(1512,210014640627806),(1515,108312969494662),(1519,118761685827679),(1525,1139528917520195737),(1528,1026924081281597608),(1531,125356473647262),(1533,14942340134597927993410),(1534,14610298741271156064322),(1538,12987070831177568526368),(1541,118761685926023),(1544,959366236432547868),(1557,140754200223897),(1558,959370086871089305),(1560,12986944728738130567197),(1564,118757524668449),(1569,206716307046485),(1570,1121527164670066785),(1589,9187451444438462947425),(1593,1360019),(1597,1384595)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2668260 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14840e1875302e9 0x24bc0c784170256 0x9c25280df112e 0xd1401e893f0d3a) (w 0x134522812880a3 0x12942328051126e 0xf449f81f1004e 0x14ec0dc800c80a3)) (q (w 0x22e4051804d126e 0x1294232870100a2 0x24fc0f886a3004e 0x3649586c5007a) (w 0xe5423d8a5b1571 0x1a945ef84cf104e 0x69421681310a3e 0x1a740f884a508ae))) (q (q (w 0x24c401e893f028e 0x344a18beb112e 0xc03f40279256 0x250c01389370556) (w 0xe2528457001a 0x1b14006c70513f1 0xc4a0804b0142 0xe00189410fe2)) (q (w 0x1b144fc81090e09 0x7e406640278096 0x9e4958003004e 0x65201ec1451561) (w 0xc19a404d8a56 0x9e01380519282 0x9e01384a300a1 0x1ce2028c6891551)))) (q (q (q (w 0x125202bc9eb13e2 0x1a84099406184fa 0x14942ac8a030922 0x2a634f86a48147) (w 0x105402882fd0485 0x207c4f886890d3e 0x25a2028c81d0922 0x96c16640bf834a)) (q (w 0xb8206fc1ed0b2e 0x42610389ef04fa 0x3044ef82f914d9 0x1a1c18289de8183) (w 0x30615a857d0182 0x4464a583211141 0x15f410380df0479 0x2d640608019056a))) (q (q (w 0x165c12d82d28033 0x1ca45dd40c183da 0x8241e440df83de 0x37c23a85ab04f2) (w 0x44e00c82b50afa 0x1fcc40083531035 0x2f2208cc7e5102e 0xf2c169823d08c6)) (q (w 0x165c1d387290c16 0x462005c00b03de 0xad42be80df1762 0x15c42ca41198032) (w 0x1dec30383e7012a 0x16a41d18109092a 0x2acc15a82090b56 0xdac2ca40958afa))))) (q (q (q (q (w 0x37c08980950c0e 0x6415a857d117e 0xbc453840958232 0x82406f87f30f92) (w 0x2541ca85ab109a 0x25600c82b50afa 0xb4c2cf832d0479 0x165c394838b0182)) (q (w 0xdb40f7800b0b32 0x169c4f781d10412 0x6415a857d0b52 0x7b439480c08017) (w 0x86a060c2b50afa 0x44e15a857d0412 0x190435487270129 0xf241b582790b2a))) (q (q (w 0x15f4089821906da 0x15f406f800b0032 0x5a005c015056a 0x1a1c22c82b705fe) (w 0x16941d382e1060a 0xa2c578823d056a 0x189400580150afa 0x166459a836a812b)) (q (w 0x17144bb82c281bf 0x1904354880114e2 0x1f243f18bd70c0e 0x37c0f7836f109a) (w 0x6404a85ab0412 0x2c00a857d056a 0x82406f8bd70b2a 0x642be80950b56)))) (q (q (q (w 0x37a04ac00b002a 0x169c104836d03de 0x5400c857d0b52 0x2bc40a41138016) (w 0x47606f81ef0233 0x8242d581090c55 0x6415a857d023a 0x254089800b002a)) (q (w 0x1aa416c400b8226 0x16542d388190c82 0x2f5c3e4836d0c2e 0x37c08e81e703de) (w 0x22fc2be800b0032 0x37e1d287b8812b 0x4419686250b3d 0x2f5c1c582d30b2e))) (q (q (w 0xfe2be836b007e 0x105426f87271035 0x1714512881f13e2 0x29c43f1869d0f92) (w 0x181c32088010d52 0x17bc0ea87e5102a 0xfc2cc859503de 0x81c060823d0996)) (q (w 0x16ac42685a704ce 0x37c04a8019056a 0x167a01fc57d0016 0x1a1c10383d90daa) (w 0x44265845d047a 0x165c394838b05a6 0x3041b681ef0b32 0x37c04a8019056a)))))) (q (q (q (q (q (w 0x2c01f839f0afa 0x73c0128bc48033 0x37c04a8019001e 0x2d62005c57d0016) (w 0x1122007c00b0b42 0x244200cc00b0b9a 0x1064030402585ea 0x222c2248874807f)) (q (w 0x25617a823a80c3 0x172449282f112ad 0x462060c00b0b9a 0xad41a881099762) (w 0x44e071800b0b92 0x47607380f90231 0x6400585cd0049 0x44e089852c804b))) (q (q (w 0x6600c802510ea 0x249c4ac81130281 0x2c2e685cb0032 0x663fd812e8017) (w 0x1862012c0c31281 0x3ac08040c38576 0x16a40ff832a8203 0x79c39487dd0676)) (q (w 0x2ad2089c5d10afa 0x27c4015841507b6 0x1a944138a5b103e 0x28da015c6890d3a) (w 0x4aa097cb9704d6 0xd1a099c1b90966 0xafc01e413b839e 0x40607b8100807b)))) (q (q (q (w 0x123a012c0a10049 0x1a5c4bc40a18a2a 0x51634582868283 0x93a0a3c5e10759) (w 0x4dc3e941498f5a 0x80c63d89670e7e 0x3442dc85b1109a 0x16e40608882826f)) (q (w 0xbcc069887b0b7e 0x79457287d28183 0x259c15a823718f6 0x34e06885b90b62) (w 0x16fc069800f0285 0xb9c060813701a2 0x1c9c0048485117e 0x23740c28256801f))) (q (q (w 0x1c9c0048485038e 0xda4285400f801e 0x264c2df89d68183 0x34e008811881a3) (w 0x15f44e581e70b19 0x264c2e28928826f 0xdc321822a8287 0x79c09b81130b2e)) (q (w 0x179a01bc57d1396 0x3c4a64113884e 0x51a09bc9591296 0x1544135862f07fe) (w 0x8f20a7c30707de 0x55634182bb1206 0x15920adc2f7028d 0x24341c04165889a))))) (q (q (q (q (w 0x70c4e0416b9252 0x5ac253817682db 0x28a20b5c07b1252 0x27620baca2b13d6) (w 0x256a0bbc16b001e 0x220bdc9d905e6 0x3020c1c9d901a2 0x1cfc07782b508ea)) (q (w 0x1ed417388b11286 0x23c1018c7b0faa 0x223400485b1121a 0x5dc4de89d902f6) (w 0x60c4ad89d90892 0x3cc0718800811f 0x5ee21682c88183 0x60e06380ef054d))) (q (q (w 0x6940c4c66107d5 0x31c07788b10522 0x23a0c8c177137a 0x3bc29641958b9e) (w 0x26f427088b1033f 0x64429641a982ee 0x1ab425b8a3f0352 0x256c2328485032a)) (q (w 0x1494350804b056a 0x6460bb89bd011e 0x6420cac2ef1119 0x646494895b05c6) (w 0x264c25b81a902f5 0x1194242800b138e 0x26f429289d7089a 0x644382804b0d56)))) (q (q (q (w 0x5de5a4808f02ee 0x23e0bb8541011d 0x20020bbc44912b5 0x26f20bdc07300da) (w 0x38c23a41918e4e 0x25aa0d4c2b501e6 0x24342d880d1006e 0x6f40b4403787a6)) (q (w 0x22c426780cb01de 0x268c61885550ab2 0xdc0a140d187a6 0x3443ec8a89144a) (w 0x2d7c11e830305f2 0x243415a82db177a 0x5bc34e83d31346 0x346295895b0336))) (q (q (w 0x271c1d5842d0eed 0x176c2ec84e113ae 0x26c40b58b4f137a 0x264c1e989a3011e) (w 0x14b407788b1018e 0xdcc4e583aa82d3 0x23420e4c68d0cee 0x72406581b701a2)) (q (w 0x6340b489d9018e 0x22c41e989a309c2 0x27a2068c52d01de 0x6de1a2844b0c36) (w 0x6dc2b280d9138d 0x207c40e8a2b1406 0x26c4063869d144a 0x5a44ec8037011e))))))) (q (q (q (q (q (q (w 0x14c44688993031a 0x47c07980e31002 0x14b406889bd12b6 0x6ba068c3d31346) (w 0x31406cc44f08a2 0x28ac518818308da 0xdc621881f104e 0x26f44ec84e10d1a)) (q (w 0x34409584a90956 0x22c42c08801008a 0x31c07780f301c6 0x26c44e889930a5a) (w 0xde1e989a3011e 0x34623680d908dd 0x32c28f81ad12b5 0x31c091817b10ce))) (q (q (w 0x28ac51880c501a2 0x2744621881f104e 0x1a7401b81430d1a 0x268c4c980450026) (w 0x4e01b819107a6 0x12a445884e11379 0x26c4091812b01de 0x3661e989a3011e)) (q (w 0x4c06c804f16b1 0x4c060852c8027 0xae42b483aa8027 0x96406584e10a42) (w 0x3bc060806d1162 0x26f4093812b018e 0x4c4ec84ab02d6 0xf4c4d1808f1362)))) (q (q (q (w 0x1c142d18bf68027 0x6a44ef849d02fe 0x5ac61584ab0a5a 0x23c4d8890d13b2) (w 0x4c01b83d31346 0x4c01b81768027 0x9e01389328027 0x24c201bc525025d)) (q (w 0x24dc5e6893301aa 0x82c066804b0e4e 0x1b1431687051256 0x13e10587270096) (w 0x13c036c56b1281 0x9e26f8026809f 0xe02060c3890905 0x121403d890f11b2))) (q (q (w 0x35614c890e8197 0x17e065805f1269 0x3660658b811269 0x1acc0928ad3174d) (w 0x13c06441259272 0x24fc25380d91272 0x17e065893500be 0x3260cd852b07d5)) (q (w 0x17c49b80270095 0x1cbc04e87d6804f 0x3261a280c8813b 0x12c36281f911f9) (w 0x172c49c40cb80be 0x24fc065890f009e 0x27b2027c6ad0b9e 0xb414e40cb8fe2))))) (q (q (q (q (w 0x2aec4ff846b091a 0x136441e883f1456 0xe5c45c8179047e 0x2fc06480630732) (w 0x1acc350852506a6 0x1a4c08b89311256 0x17c49b804b09be 0x24d42588933089a)) (q (w 0x243a016c04f0956 0x21cc46c82ef0702 0x1da400c40d99256 0x19a41a1857908d6) (w 0x311430e8a370dea 0xc7c2e78a2b1406 0x24fc3eb87d5061e 0x18c602875b030e))) (q (q (w 0x17c49b81ab1276 0x1acc49986931256 0x8b441140198096 0x80c1d98c73054a) (w 0x334031c5cf11b2 0x27449f85cf01be 0x12c499892b0356 0x9c00c852b1172)) (q (w 0x24dc439804f0946 0x18c06a409d80be 0x24dc06f852b1172 0x128c013801900be) (w 0x24e42e58873009e 0x1d9c0664019813a 0x27449c80190e0a 0x24ac025805f0d8a)))) (q (q (q (w 0x2b0a00cc0d91262 0x332013c421072e 0x24ac00c86830206 0xef44a04019805a) (w 0xac028402d8032 0x3ec4118091072a 0x60442781b5168a 0x199c2678309125e)) (q (w 0x24ec5d3884b0be2 0x24dc0078933125a 0x203440e810d0b7e 0x207c4f88a2f104a) (w 0x2504344869d02a2 0x1b2015c6b30032 0xcf45cb404b8032 0x7f2027c52505be))) (q (q (w 0x187405b8775024a 0x137c498833d0de2 0x24d4001893305be 0x1a9440e8a03009e) (w 0x21cc34e86890d66 0x12c4878203005a 0x552027c0191282 0x23642e8800102ae)) (q (w 0x9a408180031266 0xb443980191282 0x127a000c04b121e 0x2c6c1ca82d7007e) (w 0x24fc0e2842d1272 0x1a0c4138a5b0002 0x40c16f8a91144a 0x9a449880031266)))))) (q (q (q (q (q (w 0x250434e804f1286 0x80c01688730032 0x4a2000c04b121e 0xe9441180750066) (w 0x236411c8aff0052 0x12c487820318f6 0x21cc0008937004a 0xac45c4003805a)) (q (w 0xc1c49c85351256 0x61419e893f038a 0x80c46c82df1262 0x24d4000804b121e) (w 0x250400182691286 0x5544b340018032 0x16c4081815703a6 0x2364025890f0002))) (q (q (w 0x2872000c0191282 0x10b428f400389a6 0x2c6c03285648033 0x209c52d881f1456) (w 0xa632f8188804b 0x2a52015c4e11345 0x302c08c402d8dfa 0xaac07281188067)) (q (w 0x302025c45700fe 0x38c08c404f8a06 0x23c4d1405182c2 0x14ac57b405f9362) (w 0x228c00788a080c7 0x1b61e3849880cb 0x1052009c0131119 0x27c45018a31029e)))) (q (q (q (w 0xc5440f881d104e 0x1a7455086a5064e 0x2282048c4e70d12 0x269204ec4df09ce) (w 0x23400040c184a2 0x1cec255805e81ab 0x55408140d98d5a 0xa2c3b386470482)) (q (w 0x207dc57d0b96 0x6ec43e410d85ca 0x311407d808c824b 0x2c000857d0b96) (w 0x151c3828bc08287 0x36444641438286 0x80c1bb884c81b3 0x4046814f8b96))) (q (q (w 0x50e0a18b7f0016 0x2f5c15e845f0235 0x46e2e5857d01be 0x253422685831055) (w 0x8cc1e2827f0236 0x18cc1b98041071e 0x2f0432085950b2e 0x15f42e58c450c3a)) (q (w 0x137c00580010d36 0x1064a58b7f12b6 0x4020873b06c5 0x15f462280fb0016) (w 0x5ca020c1430b96 0x1c1208dc00b022e 0x1cec0dd8bc1000a 0x151c2e5811b10ea))))) (q (q (q (q (w 0x2c01880008237 0x25345a78875029e 0x50c02085cb0236 0x46e171894e8083) (w 0x1c9c0a1c001123a 0x53a020c0410016 0x10602080b701f6 0x2de2f885b506c1)) (q (w 0xb1207dc37f0e4d 0x53e22b87df01ca 0x53c36e80f505f5 0x115c25880411816) (w 0x5465d880ae829f 0x55615a80f301c6 0xcac5b882450211 0x42615a88bf0422))) (q (q (w 0x2ec402880f30a59 0x55e4448051856a 0x55c49282ef12ad 0x4046895682af) (w 0x55e020837f02ae 0xca0a7c8bf029d 0x3a628980e90602 0x3a20b4c3670065)) (q (w 0x31aa074c4570946 0x12ac16d82df0d0a 0x5ce1bf802082d7 0x5de5b9801f18e5) (w 0xcc05782091521 0x254416489488067 0x14640de8b2f011a 0x138c00086e5099e)))) (q (q (q (w 0x2fdc38280a505f2 0x30ac16d834f16be 0x1a14225845d0a42 0x7c24d842b093a) (w 0x5dc01987af040e 0x2b0c0038948815f 0x6f40218b2f00b6 0xc2413d815f02ba)) (q (w 0x130c0f984e30dca 0x1c14052854316be 0xe7c2908c2b069e 0x433f82bb072a) (w 0xb7457f82df055a 0x1b740c680af16b2 0x4940bb80330f5e 0x55c07d837f029e))) (q (q (w 0x5cc020835502de 0x2965fb80cc8087 0x5a2057c16f10ea 0x2cf45798aeb026a) (w 0x10c057413588ae 0x292021c37f0082 0x21d4020816f06fe 0x2c72021c0430956)) (q (w 0x404092869706f6 0x21d44348255018e 0x424216852d1762 0xad4441886b10f6) (w 0x2940aa87ce814b 0x23445d40a5917e 0xab400f849c815f 0x5fc0b5401f8956)))))))) (q (q (q (q (q (q (q (w 0xcc3d780af003e 0x41bf84ab02ee 0x1040ab8043014a 0xcc22f8168803f) (w 0x41bf83628067 0x10c0ab8041014a 0x4d40fd401f803e 0x4d4461404382de)) (q (w 0x3a4369812c814b 0x10b403481fb08ae 0x2bac2878010815f 0x2bc4c184570602) (w 0xce1aa86ad0066 0xc34019800d03f5 0x2542006c043014a 0x112c2b2403385de))) (q (q (w 0x1ab45158773018e 0x43c982b50a5a 0x2c8421682150cf2 0x55c07d800d0066) (w 0x360b98041003e 0x2ec408e87031131 0xad4177852d1456 0xdec33c80010f26)) (q (w 0x55c590842d042a 0x1040198173003e 0x128c0fd801f02e6 0x3600f8173001a) (w 0x252200fc37f0061 0x19c5a5403185c6 0x32c43a4033824a 0x3ec006803305c6)))) (q (q (q (w 0x7c092804106fe 0xce0468950803f 0xfc402f80051695 0xc400f84650066) (w 0x1041bf8157001a 0x54200fc37f0042 0xc615a816101d6 0xc601880ff0a59)) (q (w 0x21fc019c1550a59 0x892021c94d05de 0x12dc3558705000a 0x84018804300a2) (w 0x104006801f0002 0x360ab80fb06fe 0x1a444f589f106b1 0xbbc440401f8be2))) (q (q (w 0xbbc01988808063 0x55c0a1891d129e 0x3600680fb06fe 0x23d41c0808b00f9) (w 0xce4a7811b123a 0xc2021c0f30061 0x2ec4021881b01c6 0x24744a782b50a5a)) (q (w 0xc601980010eb2 0xce34986911331 0xc60188b5d0019 0x10e22685250591) (w 0x28c2aa882f0005 0x1494350882b006e 0x28c44168a030d66 0x2dbc0064003906e))))) (q (q (q (q (w 0x14607e852c806f 0x20cc51c826f00b9 0x2c40be89de80cf 0x107c42888bb015a) (w 0x19e419b804d164e 0x9343c987d71762 0x2bf45f889810076 0xdec03386cb0612)) (q (w 0x1acc348894b09be 0xc408b86f912b6 0xdc4a885bd0416 0xba400082b50082) (w 0x9ac0a3403b801a 0x28841f58b9d064e 0x139c0018187004e 0x149435088990da6))) (q (q (w 0xec59e894d00a2 0x1a42de82e90002 0x254c4a285cf0c5a 0x1acc02089510d22) (w 0x3401b86f912b6 0x2cf41c040038062 0xc48888dd0b9e 0x173c5634027801a)) (q (w 0xee00680310a8e 0x37c323822d06d9 0x342e78c4510aa 0xde463980370062) (w 0x2be4013803b009b 0x45c46e80031222 0x56c36540039292 0x20dc5cb882b025e)))) (q (q (q (w 0x17fc3d88a811406 0x113421082350af2 0x1a4429286a10086 0x2532013c4df0d66) (w 0x6ec4a48027169e 0x256c00188750fe2 0x173c316804112a2 0x3401b86f90062)) (q (w 0x342e78b4e8007 0xad40b380d48087 0x62c29640678006 0x10c101808d0002) (w 0x19c00182dd1762 0x119401d40678086 0x31c256858a8077 0x1fac2bc805d0ce6))) (q (q (w 0x4fc36588331472 0xbbc06682b51762 0x1a4c01884df0b7a 0x1acc001802106f6) (w 0x80c45f804c80d3 0x247c177888280fb 0x19c01d807d00d2 0x245a034c0410006)) (q (w 0x1f4034887b05de 0xee00180670076 0x2462033c2ef0005 0x342e78067167a) (w 0x2cf409240678076 0xec00685cf00ce 0xe02033c00304a6 0x23b4026406991e2)))))) (q (q (q (q (q (w 0x173c1018069167a 0x6ea026c03b001a 0xec02680670fe2 0x10c0ca403b801a) (w 0x3401b86f91362 0x24a43ac810c809b 0x26c4021888d009a 0x3401b86f90076)) (q (w 0x541c0403b8006 0x342e7803b090a 0x173c06c870b002b 0xc00680370df2) (w 0xc00a808c806f 0x151c02884b6802b 0x342e786ad0062 0x2fc44f819f0087))) (q (q (w 0xc02089890d22 0xec0188525090a 0x5400080370d66 0x229c396852c809b) (w 0x4943498027017e 0x10408b87f11762 0xec29280030c5a 0xad401b86b30062)) (q (w 0x13400680150002 0x14b45d88c10804f 0x2c641f54041856a 0x10c12a804109ce) (w 0x43568027096e 0x1a8401b86b3002a 0x173c01d84850a4a 0xc00680310a8e)))) (q (q (q (w 0x23c3498b1e8007 0x1a4c10f400d800a 0x15c083801e802b 0x143200fc9f10be2) (w 0x9e26f89810612 0xc600d801701a5 0x1a5c5d38115016d 0x187c51140378be2)) (q (w 0x252c002894c8077 0xdec2da80368083 0x1454018403789be 0xf1401740318a02) (w 0xb621e802c805f 0x2021c0ef0001 0x3d4027404d93be 0x784000404f895e))) (q (q (w 0x15e168800080a3 0x2033c9dd0001 0xb54000406981ee 0x22e07c800080fb) (w 0x2046c2c10209 0x38c00040a381ce 0x2b60758000814b 0x2057c0f30001)) (q (w 0x79400040b781fe 0x33615a80008197 0x2069c2c103ed 0x2bf400040d58666) (w 0x38e195800081b3 0x2073c77b0001 0x2ef400040e98a5a 0x3be431800081d7))))) (q (q (q (q (w 0x2079c3310001 0x73400040f7957a 0x3ee1e6800081f3 0x207ec2c11355) (w 0x91400040ff9516 0x4162ea80008203 0x121a083cc2d0001 0xb0419c41098582)) (q (w 0x21e0438000821b 0x2005c00b0001 0x6a4000411596b2 0x4e00980008237) (w 0x208ec18b0001 0x14cc0ed4001804e 0x28ac34685b30292 0x19b44f4881f13d6))) (q (q (w 0x1bd4310861f0de6 0x252a013c81d1406 0x14047412585e2 0x19603288ae800b) (w 0xf0a047c44d14b9 0x2532096c0ed01c2 0x1e04030412f85ce 0x246292809080c3)) (q (w 0x127a024c0490109 0x1424539413588be 0x50e001883a827f 0x3a20a3c5371075) (w 0x5b4432406980d2 0x52614b829b0042 0x334351810300c1 0x2814053406185ce)))) (q (q (q (w 0x8c0244103971a 0x22c2011c3b90762 0x82015c09d0056 0x82408a404991ae) (w 0x53e0018990813b 0x50a038c0710041 0x89c010414382c6 0x230c00788ce82a3)) (q (w 0x64c4404155918a 0x720abc853118e 0x22d20adc81b034a 0x2bc052801d031e) (w 0x1940c78154803b 0x55625784b30952 0x55461c8baf0039 0x216200ec18d019a))) (q (q (w 0x55642d8865001e 0x12a4538800f0239 0x4cc05780a501f2 0x20ea099c1230256) (w 0xf3c50d811d001e 0xf0c08c83c9059e 0x2bc052812101f2 0x2db4393400f917e)) (q (w 0x12a403281a102aa 0x3c03584af0966 0x63400e809d0266 0x3c02180e8801f) (w 0x21740d088a4801f 0xd407581050542 0x634057812300e6 0x56a00ec00f117e))))))) (q (q (q (q (q (q (w 0x33402180a51762 0x3e074801d001e 0x6ac42e401d80c2 0x6b44404035908a) (w 0x18645004065834e 0x38c041881b01b2 0x290c1a5808b0146 0x13407482dd01d6)) (q (w 0x362039c0cd11ea 0x20c25f8a01161e 0x22c07f80e301e6 0x3a416e80eb1486) (w 0x1cc0d588bf009a 0x55c0a6818d019a 0xd60078065006a 0xb7407f82010e4d))) (q (q (w 0x53400780cd01d2 0x4045384035806a 0xd3452180e300ce 0x233c5d8804d1212) (w 0x7401a81930006 0x6744454035819a 0xd400e8003115e 0x1bf409f400f801e)) (q (w 0xd60de8ac8803b 0x2b12025c4af0095 0xa8c0104065832e 0x1ce152802080cf) (w 0x82028c0510041 0x1734010408b8bae 0x28e2e88020813b 0x82071c2a90041)))) (q (q (q (w 0x1dc01040f3853e 0x1d603a802080ef 0x82037c06f0041 0x81401040cb8196) (w 0x3fe0f1802081f3 0x82080c2230041 0x82c0fa40218452 0xdc457685aa823b)) (q (w 0x4fe17887f28267 0x41a0aac0f90fe5 0x28c0994107819a 0x22fc08cc36d0232) (w 0xc5384133827e 0xb7a099c133027f 0x31cc099415795da 0x3cc11e415b80ea))) (q (q (w 0x14e40a340f380e6 0x27bc10e8020828f 0xc4c2458b6104e6 0x5c20aec2070b62) (w 0x1a0c1d7415f85ce 0x2bb416f82dd067a 0x20740b0ca030922 0x1a3c2df80a98152)) (q (w 0x58e29a82eb0d3a 0x122c0ae857d03bd 0x1a74054415d8b62 0x14d40b18b1102ba) (w 0xbac242862d0d1e 0x294c07081328153 0xb7a0aec1270f5e 0x1dc095416381f2))))) (q (q (q (q (w 0x5a603a874282cf 0xb7401082bb01e5 0x2bc065807c81e7 0x5b6576815a82d7) (w 0xb7c16e80c30041 0x5c657681148187 0x11e00189bb008e 0x2a0adc07102b5)) (q (w 0x5ce0a289b305d6 0x231c0048087132d 0x253c4d980a70b76 0x207450188f50016) (w 0x3044de804702e6 0xc4dd869f090a 0xc4dd804705d6 0x2bb405180208013))) (q (q (w 0x2bb404e8b608043 0xbcc00189ba808f 0x2aa043c0091102 0x30c0a840a780de) (w 0x30629c895e8157 0x6c00b80110265 0x1c403a81328023 0x6e02880d8802f)) (q (w 0x40203ac0a501d1 0x452037c0f900de 0x35400d40c381f2 0x3560d1894a8037) (w 0x8e06784690045 0x2aa006c2c70019 0x15f406f8aed02da 0x19c05840ab813a)))) (q (q (q (w 0xac2067c1b30106 0x3d409940a7814e 0x255c26f801881bf 0x6634e82e71296) (w 0x256c0558261005d 0x1a8c38383cb05ce 0x6634780190a8e 0x2ec1bd80ab1191)) (q (w 0x230c26e8bfd0f16 0x14ac294842d090a 0x13841738898805f 0x1a7428f820f01eb) (w 0x270a0b9c68f085a 0x207c515805d0156 0x22b462184e101b6 0x6600c8173133e))) (q (q (w 0x21ac4468aaf10d1 0x147c29584df09c2 0x222434e842d0262 0x66347801910fa) (w 0xe8407c8a91093d 0xedc1ca813480bb 0x16ba02dc05b002e 0x2a44341849f0832)) (q (w 0x441cf8aed05ba 0x17408c40198032 0x6404d413581da 0xbc098401985da) (w 0x147c352882714b6 0xbe216868f0d3a 0x48c04280450259 0x119c48581590566)))))) (q (q (q (q (q (w 0x5c05d802506fa 0x12144e9802f064a 0x133c2958521103a 0x2fec1738825101a) (w 0x8c26f8bfd0f16 0x148c1df842d0a3e 0x296c098852907aa 0x1a3c34e86a5104e)) (q (w 0xb9c43a88bf00aa 0x1a94412880d013e 0x252c00c868f0d3a 0xb9c4ab401985ce) (w 0x26c1768019004b 0x640b980248033 0x56c07940198136 0x48a012c0a315da))) (q (q (w 0xc9400888bf026a 0x148445d895b155e 0x14ac4e984df099e 0x3fc0ba8950805f) (w 0x1cc044825f03ae 0x183413b832f016a 0x207c45d895b005e 0x1484347869d0d4a)) (q (w 0x22fc29584df13a6 0xefc01182e700b6 0x44c5778a5b00aa 0x148435288271462) (w 0x1a74347851f0a52 0x38401e402f8166 0x33c3b68093047a 0x22ec428807701c6)))) (q (q (q (w 0xf645f814d136e 0xbc217841f05ce 0xbe00c80dd0a56 0x1bc079808b01a5) (w 0x48c070811902aa 0x22fc07181bd00ee 0x2c4040808300df 0x214403b81bd01c6)) (q (w 0x209c5188559083e 0x21d4347869d0d4a 0xbc2ac842f05ce 0x1a944138a310032) (w 0xbb4107868f0d3a 0x3d42ad402f8136 0x1ce62188271462 0x214403b80e30041))) (q (q (w 0x1cc21782e710ea 0x83c1768019005e 0x18d409940198136 0x58c16d82bd002e) (w 0x34402281188043 0x1a3c06380e101da 0x2ac4a8402f917e 0x1aec5e88957004e)) (q (w 0x1a7440e8a030de6 0x634010833d09a2 0x310c00c88bb0a96 0x8fc35d8424804f) (w 0x290c37986f512ae 0x6340138021067a 0x137426882e700aa 0x280c34e854b17a2))))) (q (q (q (q (w 0x22fc00c8c43103a 0x2d7c01a806e804f 0x22ec0cc802110a2 0x27a45be4035831a) (w 0xe0c19e834d027a 0x11645f895b0042 0x11a419e83650761 0xd402280210046)) (q (w 0x28ac34e8055031a 0x296c40e8a03103e 0x133c1738c43104e 0x137c00c854b0a9e) (w 0x48a011c02709ba 0x14842a6802780b6 0x5bc01e4045831a 0x10bc2168957006a))) (q (q (w 0xbc0228551083e 0x207c51584850216 0x209c51880c514b6 0xb9c00c80231886) (w 0xbb404d82e710ea 0x19c05381228047 0x216452180770106 0x6340cd81ad1186)) (q (w 0x634010894b117e 0xbb4011801910fa 0x11b4055872a8047 0x207c5158027018e) (w 0x1a3c352882714b6 0x12ec07e806c804f 0x6342a386a3004e 0x1a74352881f1456)))) (q (q (q (w 0x152c2a685210d1e 0x2524011801905ce 0xaf451f402785ce 0xe4237808d13d2) (w 0x1dc09180b1018e 0x28ac428895701c6 0x107c40e8a03103e 0xfec2a8842d085e)) (q (w 0x1a944138a31031a 0xb9c013868f0d3a 0xb9c43a80190046 0x6436982e71292) (w 0x2ba445040278046 0x6600c8023004e 0x5b2011c0ab038d 0x8c43a402780e2))) (q (q (w 0x66176801905ce 0xe12011c5290075 0xfd4591883b00ba 0xd2c19784330142) (w 0x2abc0d88021069a 0x8e01182488043 0x288a010c8bf0041 0xc5c18583450046)) (q (w 0x233c29580070336 0xc44587070042 0x13442a384cf085a 0x154242810b09ba) (w 0xc4ea402185ca 0x92010c14f0042 0xb944458023917e 0x1e92010c0210092))))))))) (q (q (q (q (q (q (q (w 0xc01089a117d6 0x121417288708043 0x55c0bf812a804b 0x9601289a0805f) (w 0x39400b802f082d 0x11f43d281d9119e 0x268422b88af004a 0x394605813e804b)) (q (w 0x1384012402f88ae 0xc01084cf115e 0x21c4078847c8043 0xb9422b84851116) (w 0x268427388af099e 0xc01089d909be 0x6c4093402185c6 0xc3d24025919e))) (q (q (w 0x12a40df815c806b 0xd401089bb0073 0x2d7c084403b8006 0x2f40608010807b) (w 0xb6a008c6fd005a 0x7401e860d045e 0x4437e853b028e 0x302c02540118952)) (q (w 0x59a00ec4a908ae 0xabc080402d8386 0xb7c63981d7002e 0x1dbc576866b0596) (w 0x1943be877f1406 0x1a6c03d802d10ca 0x12a418c801d1342 0x233c1a2852113aa)))) (q (q (q (w 0x72c4d0401d8a76 0xab201ec0c701b6 0x74254807b15da 0x22bc2678011007a) (w 0xc4dd80350076 0x1ec01140118042 0xc01a80211376 0x7c0a48a34803b)) (q (w 0x50c01789c504ba 0x233c027818f068a 0x14e429b853b028e 0x264422b84a90632) (w 0x268400e841713aa 0x22bc00889d909da 0xc4dd80350076 0x137c4ad40118042))) (q (q (w 0x256200ec94b129e 0x22fc11c40118022 0x460018010803f 0x222a010c34500c5) (w 0x22fc11e402f84ca 0xee45f832e806b 0x3ba01ec8bf01cd 0x22fc5214045917e)) (q (w 0x12e45f81048093 0x5a027c8bf0235 0x21c40b4405581ca 0xe9458181331342) (w 0x16e08b8485072a 0x16c24f803f0b5d 0xb7c16e8a910d06 0x2ac57689c518e6))))) (q (q (q (q (w 0x6944ea802f0022 0x26444dd8959115e 0x40201fc95905c6 0xabc1d281290276) (w 0xb7c16e8aff002e 0x2bb400f802d18e6 0xfc017801f8952 0xba016c03f00f6)) (q (w 0xb8c016803f8046 0x38400b402d92b2 0x9202dc12b024e 0x2fac07889d90382) (w 0x54a012c02d005e 0x233c2958007068a 0x1e34d818d0362 0xec24a81390b5d))) (q (q (w 0x16404c80970062 0x4841c283a501f2 0x9e013802e8063 0xc4467819b0041) (w 0x48c25289a1018e 0x2684003869b0e0e 0x44017802d094a 0x864dd8959004e)) (q (w 0x276401b80ab1389 0xbc25289a10042 0x864ea89bb1322 0x944d0800700b5) (w 0xb401780110042 0xb8c01f89bb12b2 0xe4016400792b2 0x1e001802f000e)))) (q (q (q (w 0x4609180f10969 0x15643ea82e302c1 0x862168525034a 0x26dc0b380770021) (w 0x1f5406b824b10ca 0x10b42a3852502c2 0xb8c4578991135e 0x1a8401789d50042)) (q (w 0x1c4d7899112b2 0x8607280de8023 0x2564171803f0021 0x1ac02a812a8023) (w 0x432012c4af0372 0x9e00389af0022 0x9c016c83913b1 0x4ac0e188650536))) (q (q (w 0x1c25789d5135e 0x233c457818f0632 0xbc4d08959004a 0xb2013c0111376) (w 0x39422d814900fe 0xc640c78027002e 0x275400389af115e 0x944678959095e)) (q (w 0xbc00889bb1342 0x9c0df805a804f 0x444dd89a1095e 0xc6c0474027805e) (w 0x26bc013800512b2 0x2740a8402d800e 0x2b4c0b2403181fe 0x12401889c5171a)))))) (q (q (q (q (q (w 0x2e41c280f905be 0x26bc002831b0246 0x444dd81bf000e 0x2a42018c02f02de) (w 0x5c090874d15da 0x26ec0df805b0062 0x11a00bc02f0022 0x40c1a489c5072a)) (q (w 0x11343508017119e 0x1c4d780050636 0x9c4ac802d115e 0xbc01189d51322) (w 0x1e00889bb00f6 0x1a008c087129d 0x16fc4ab40078006 0x9e0af8006802f))) (q (q (w 0x1a016c2e7000d 0x8c013402f825e 0xc401689568063 0x18b400f80268063) (w 0x253a00fc02f0062 0x22ea00fc01f005a 0x1c0548027004a 0x7c01680270012)) (q (w 0xb409b40258062 0x2424286a3004a 0x26003801f004e 0x43c010816d0251) (w 0x8c00b401f894a 0xb401380071292 0x1a3c0b0881d0d4a 0x2429280070d3a)))) (q (q (q (w 0x5c00f894c802f 0x10200bc027005a 0x34365401f85ce 0x740b0882d0f62) (w 0x1a3c29282e71296 0x1c00485470d3a 0x4bc00b805f0d66 0x1c00b801f000e)) (q (w 0x1c00480170032 0x1a4003c00705d6 0x2e003800a8013 0x132006c00700ad) (w 0x1c03e4017800e 0x7600380a48033 0x2ba00fc0070159 0x1c05b4021800e))) (q (q (w 0x9600380cc8047 0x362013c007149d 0x1c01e402d800e 0xc600380ea805f) (w 0x3da01bc0070089 0x1c07d4039800e 0xf6003878e8077 0x3a201fc0070095)) (q (w 0x1c08a4041800e 0x11e003804e808b 0x2009c0070025 0x1c0214001800e) (w 0x12e00380ca8087 0x142007c007001d 0x1c083404d800e 0x146003816a809f))))) (q (q (q (q (w 0x6a02ac00700e9 0x1c061401b800e 0x1e003817080af 0x22ba014c02915ed) (w 0x16606380431796 0x4ca02dc00900c1 0xe4178805700a2 0x2d7c01a82f90606)) (q (w 0x17603080170062 0x268c01581111541 0x13400d8915007e 0x124178800b0062) (w 0x17402d8061002e 0x8c025800c8037 0x4cc00f8040801b 0xbbc006c057001a))) (q (q (w 0x6c4d080091116 0x98c4d7401b804a 0x3200dc01b003f 0x16c4dd400d804a) (w 0x3200dc01b132e 0x252c4ac80090c22 0x7c4a640098036 0xc0c0268034801b)) (q (w 0x4cc00e80390032 0x11740a5401980a2 0x14c1198b5f023e 0x4cc08e849d093e) (w 0xbc0108047005a 0xc402280550082 0x1a00dc00b002e 0x10c020401d85e2)))) (q (q (q (w 0x8601d8012803f 0x15c00c8949005e 0x21d4018801712a2 0xec4a440198016) (w 0x254434e814d007a 0x15e44a440238016 0x2c270895113d2 0x6c01089488057)) (q (w 0x8c44c802b0a42 0x207c40e8a2b1406 0x5c19e8019028a 0x2c4a8869d10ea) (w 0xbd457c80448033 0x2400e894f0032 0x7600f888a8033 0x10429080c70051))) (q (q (w 0x5c19e80130036 0x1fac10681408037 0x1dfc339883306be 0xc840008015154e) (w 0xdec2de801b0d66 0x7445784e11322 0x222c00b833d000e 0x271434b8959001e)) (q (w 0xbbc00340018016 0x644ac89bb0002 0x6001800d0012 0x222c0278031005d) (w 0x26000801300f2 0xbbc4ac807912b5 0x2600380010012 0x1400481251341))))))) (q (q (q (w 0x102002c001000e 0x1194178888b004e 0x945c980368013 0xc1c048833d1132) (w 0x244a889590b76 0x1400080070a4a 0x2600380950016 0x233c45781b112b9)) (q (w 0x137c02c80c9017e 0xbc44d0888b089a 0x429286a1090a 0x3600580330d66) (w 0x25444ac85bb01a9 0xbbc006400b8016 0x121400280090016 0x4400180070002))) (w 0x1ec00340018002 0x2 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h63 h64 h75 h91 h96 h100 h115 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u91 Z3040 91) 115) 121)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2668260 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u91 Z970 91),(R u37 Z1969 37),Z2776⟩,⟨⟨Z284,Z3931,Z284,Z284⟩,Z1182,(R Z2168 u122 122),(R u121 Z2942 121)⟩,⟨⟨Z506,Z4008,Z506,Z506⟩,(R u85 Z1484 85),Z2365,(R (R Z3312 u96 96) u127 127)⟩,⟨⟨(R Z771 u75 75),Z4100,(R Z771 u75 75),(R Z771 u75 75)⟩,Z1729,Z2547,Z3616⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1025,Z2016,(R u63 Z2815 63)⟩,⟨⟨Z379,Z3950,Z379,Z379⟩,Z1218,Z2250,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z606,Z4028,Z606,Z606⟩,Z1516,Z2382,Z3335⟩,⟨⟨Z791,Z4121,Z791,Z791⟩,Z1809,(R u115 Z2630 115),Z3665⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1079 21),(R Z2058 u100 100),Z2887⟩,⟨⟨(R u65 Z441 65),(R Z3969 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1288,Z2299,(R u121 Z3150 121)⟩,⟨⟨Z650,Z4047,Z650,Z650⟩,Z1561,(R Z2429 u127 127),Z3447⟩,⟨⟨Z818,Z4143,Z818,Z818⟩,(R u101 Z1889 101),Z2665,Z3719⟩⟩,⟨⟨⟨Z154,Z3913,Z154,Z154⟩,Z1129,(R u121 Z2109 121),(R u57 Z2915 57)⟩,⟨⟨Z486,Z3990,Z486,Z486⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2342,(R Z3206 u122 122)⟩,⟨⟨Z713,Z4081,Z713,Z713⟩,Z1659,Z2471,Z3519⟩,⟨Z920,(R u37 Z1913 37),(R u37 (R u21 Z2716 21) 37),Z3764⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3827,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u115 (R u91 Z982 91) 115),Z1983,Z2791⟩,⟨⟨Z293,Z3936,Z293,Z293⟩,Z1192,(R Z2191 u44 44),(R u57 Z2947 57)⟩,⟨⟨Z516,Z4012,Z516,Z516⟩,Z1500,Z2369,Z3317⟩,⟨⟨(R Z775 u75 75),(R Z4106 u100 100),(R Z775 u75 75),(R Z775 u75 75)⟩,Z1756,Z2563,Z3620⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1040 u92 92),Z2023,(R u115 Z2851 115)⟩,⟨⟨Z397,Z3955,Z397,Z397⟩,Z1227,Z2256,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R (R Z615 u75 75) u92 92),Z4032,(R (R Z615 u75 75) u92 92),(R (R Z615 u75 75) u92 92)⟩,Z1524,(R u63 Z2390 63),Z3352⟩,⟨⟨Z795,Z4127,Z795,Z795⟩,Z1819,(R (R u115 Z2642 115) u123 123),Z3672⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3897,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1085 21),(R Z2063 u100 100),Z2897⟩,⟨⟨Z463,Z3973,Z463,Z463⟩,(R u28 Z1302 28),(R u101 Z2316 101),(R Z3180 u64 64)⟩,⟨⟨(R Z665 u69 69),(R (R Z4067 u96 96) u100 100),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u63 Z1573 63),Z2437,Z3460⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4154,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u101 Z1894 101),(R u115 Z2674 115),Z3733⟩⟩,⟨⟨⟨Z161,Z3918,Z161,Z161⟩,(R u21 Z1141 21),Z2135,(R u57 Z2921 57)⟩,⟨⟨Z492,(R Z3994 u100 100),Z492,Z492⟩,(R u28 Z1408 28),Z2346,(R u63 Z3225 63)⟩,⟨⟨Z720,Z4085,Z720,Z720⟩,(R u37 (R u1 Z1678 1) 37),Z2477,Z3525⟩,⟨Z925,(R u101 Z1933 101),(R u101 (R u85 Z2742 85) 101),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3831,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u28 Z1006 28),(R u101 Z1988 101),Z2796⟩,⟨⟨Z331,Z3941,Z331,Z331⟩,Z1197,(R Z2195 u44 44),(R u57 Z2951 57)⟩,⟨⟨Z530,(R Z4019 u96 96),Z530,Z530⟩,Z1506,Z2373,Z3321⟩,⟨⟨Z781,(R Z4111 u100 100),Z781,Z781⟩,(R Z1761 u100 100),Z2583,Z3652⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1060 85),Z2030,Z2866⟩,⟨⟨Z405,Z3959,Z405,Z405⟩,Z1235,Z2265,Z3105⟩,⟨⟨Z619,(R Z4038 u100 100),Z619,Z619⟩,Z1543,(R u63 Z2399 63),Z3399⟩,⟨⟨Z804,Z4131,Z804,Z804⟩,(R Z1839 u44 44),Z2647,Z3707⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3903 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1106 85),(R u57 Z2074 57),Z2905⟩,⟨⟨Z472,Z3979,Z472,Z472⟩,(R (R Z1338 u92 92) u122 122),Z2330,Z3187⟩,⟨⟨Z694,(R Z4071 u96 96),Z694,Z694⟩,(R u28 Z1607 28),(R (R Z2456 u44 44) u64 64),Z3475⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4158,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u101 Z1901 101),(R u115 Z2680 115),Z3749⟩⟩,⟨⟨⟨Z175,Z3922,Z175,Z175⟩,(R u85 Z1157 85),(R Z2141 u44 44),(R u57 Z2925 57)⟩,⟨⟨Z498,Z3998,Z498,Z498⟩,(R u28 Z1412 28),Z2351,(R (R u63 Z3233 63) u64 64)⟩,⟨⟨Z730,Z4092,Z730,Z730⟩,(R u101 (R u65 Z1704 65) 101),Z2483,Z3566⟩,⟨Z930,(R u101 Z1937 101),Z2764,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3840,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1016,(R u101 Z1998 101),Z2803⟩,⟨⟨Z344,(R Z3946 u96 96),Z344,Z344⟩,Z1201,(R (R Z2219 u75 75) u123 123),(R u57 Z2955 57)⟩,⟨⟨(R u28 Z568 28),Z4023,(R u28 Z568 28),(R u28 Z568 28)⟩,Z1512,Z2377,Z3327⟩,⟨⟨Z786,Z4116,Z786,Z786⟩,Z1774,(R Z2591 u122 122),Z3658⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1068 85),Z2046,(R Z2881 u64 64)⟩,⟨⟨(R u1 Z420 1),Z3964,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u121 Z1271 121),(R Z2273 u100 100),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R Z643 u5 5),Z4042,(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1547 u96 96),Z2413,Z3430⟩,⟨⟨Z810,Z4137,Z810,Z810⟩,(R Z1844 u44 44),Z2661,Z3713⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3907,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1110 85),(R u121 Z2096 121),Z2909⟩,⟨⟨Z477,Z3984,Z477,Z477⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2336,Z3199⟩,⟨⟨Z701,(R Z4076 u96 96),Z701,Z701⟩,(R u28 Z1617 28),(R (R Z2460 u44 44) u64 64),Z3510⟩,⟨⟨Z898,Z4165,Z898,Z898⟩,(R u37 Z1907 37),Z2688,Z3760⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3927,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1168 85),Z2156,(R u57 Z2929 57)⟩,⟨⟨Z502,Z4002,Z502,Z502⟩,(R u85 Z1475 85),Z2358,Z3301⟩,⟨⟨Z748,Z4096,Z748,Z748⟩,Z1725,Z2488,Z3604⟩,⟨Z936,Z1958,Z2768,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3824,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u115 (R u91 Z971 91) 115),(R u37 Z1970 37),Z2777⟩,⟨⟨Z287,Z3932,Z287,Z287⟩,Z1187,(R Z2169 u122 122),(R u121 Z2943 121)⟩,⟨⟨Z507,Z4009,Z507,Z507⟩,(R u85 Z1487 85),Z2366,(R (R Z3313 u96 96) u127 127)⟩,⟨⟨(R Z772 u75 75),(R Z4103 u100 100),(R Z772 u75 75),(R Z772 u75 75)⟩,Z1732,Z2551,Z3617⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1036 u92 92),Z2017,(R Z2829 u51 51)⟩,⟨⟨Z383,Z3951,Z383,Z383⟩,Z1220,Z2252,Z3052⟩,⟨⟨(R (R Z612 u75 75) u92 92),Z4029,(R (R Z612 u75 75) u92 92),(R (R Z612 u75 75) u92 92)⟩,Z1518,(R u63 Z2385 63),Z3337⟩,⟨⟨Z792,Z4122,Z792,Z792⟩,(R u115 Z1810 115),(R u115 Z2636 115),Z3666⟩⟩,⟨⟨⟨Z87,Z3886,Z87,Z87⟩,(R u21 Z1080 21),(R Z2059 u100 100),Z2889⟩,⟨⟨(R u65 Z450 65),Z3970,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u28 Z1290 28),(R u101 Z2304 101),(R Z3155 u127 127)⟩,⟨⟨Z651,Z4048,Z651,Z651⟩,(R u63 Z1562 63),(R Z2432 u127 127),Z3449⟩,⟨⟨Z821,Z4144,Z821,Z821⟩,(R u101 Z1890 101),Z2666,Z3721⟩⟩,⟨⟨⟨Z157,Z3914,Z157,Z157⟩,(R u21 Z1131 21),Z2112,(R u57 Z2917 57)⟩,⟨⟨Z488,Z3991,Z488,Z488⟩,(R u28 Z1405 28),Z2343,(R Z3207 u122 122)⟩,⟨⟨Z717,Z4082,Z717,Z717⟩,(R u37 (R u1 Z1666 1) 37),Z2472,Z3521⟩,⟨Z922,(R u37 Z1915 37),(R u37 (R u21 Z2719 21) 37),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3828,(R u65 Z19 65),(R u65 Z19 65)⟩,Z989,(R u101 Z1985 101),Z2792⟩,⟨⟨(R Z298 u69 69),Z3937,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1193,(R Z2192 u44 44),(R u57 Z2948 57)⟩,⟨⟨Z519,Z4013,Z519,Z519⟩,Z1501,Z2370,Z3318⟩,⟨⟨(R Z776 u75 75),(R Z4108 u100 100),(R Z776 u75 75),(R Z776 u75 75)⟩,Z1757,Z2565,Z3635⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1041 u92 92),Z2025,(R Z2856 u127 127)⟩,⟨⟨Z400,Z3956,Z400,Z400⟩,(R Z1229 u96 96),Z2259,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R (R Z616 u75 75) u92 92),(R Z4035 u96 96),(R (R Z616 u75 75) u92 92),(R (R Z616 u75 75) u92 92)⟩,Z1532,(R u63 Z2392 63),Z3372⟩,⟨⟨Z796,Z4128,Z796,Z796⟩,Z1822,(R (R u115 Z2644 115) u123 123),Z3680⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3899,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1086 21),Z2064,Z2900⟩,⟨⟨Z465,Z3976,Z465,Z465⟩,Z1313,(R u101 Z2317 101),(R Z3181 u64 64)⟩,⟨⟨(R Z669 u69 69),(R Z4068 u96 96),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u91 Z1591 91),Z2439,Z3462⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4155,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u101 Z1895 101),(R u115 Z2675 115),Z3737⟩⟩,⟨⟨⟨Z162,Z3919,Z162,Z162⟩,(R u21 Z1144 21),(R Z2138 u44 44),(R u57 Z2922 57)⟩,⟨⟨Z495,Z3995,Z495,Z495⟩,(R u28 Z1409 28),Z2347,(R u63 Z3228 63)⟩,⟨⟨Z721,Z4086,Z721,Z721⟩,(R u101 (R u65 Z1692 65) 101),Z2478,Z3551⟩,⟨Z926,(R u101 Z1934 101),(R u101 (R u85 Z2745 85) 101),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3833,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u28 Z1007 28),(R u101 Z1995 101),Z2797⟩,⟨⟨Z334,Z3942,Z334,Z334⟩,Z1198,Z2198,(R u57 Z2952 57)⟩,⟨⟨(R Z533 u27 27),Z4020,(R Z533 u27 27),(R Z533 u27 27)⟩,Z1507,Z2374,Z3322⟩,⟨⟨Z783,(R Z4112 u100 100),Z783,Z783⟩,(R Z1762 u100 100),Z2586,Z3653⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1062 85),Z2031,Z2869⟩,⟨⟨Z406,Z3961,Z406,Z406⟩,(R u57 Z1245 57),Z2268,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z621,Z4039,Z621,Z621⟩,Z1544,Z2400,Z3412⟩,⟨⟨Z805,Z4133,Z805,Z805⟩,(R Z1840 u44 44),Z2658,Z3708⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3904,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1107 85),(R u57 Z2076 57),Z2906⟩,⟨⟨Z474,Z3981,Z474,Z474⟩,(R Z1339 u122 122),Z2332,Z3188⟩,⟨⟨Z697,(R Z4073 u96 96),Z697,Z697⟩,Z1609,(R Z2457 u44 44),Z3488⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4159,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u101 (R Z1904 u69 69) 101),(R u115 Z2682 115),Z3756⟩⟩,⟨⟨⟨Z178,Z3923,Z178,Z178⟩,(R u85 Z1159 85),Z2142,(R u57 Z2926 57)⟩,⟨⟨Z499,Z3999,Z499,Z499⟩,(R u28 Z1413 28),Z2353,(R (R u63 Z3234 63) u64 64)⟩,⟨⟨Z731,Z4093,Z731,Z731⟩,Z1712,Z2484,Z3568⟩,⟨Z931,(R u101 Z1939 101),Z2765,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1018,(R u101 Z2000 101),Z2804⟩,⟨⟨(R Z349 u69 69),Z3947,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1202,(R (R Z2220 u75 75) u123 123),(R u57 Z2956 57)⟩,⟨⟨(R u28 Z573 28),Z4024,(R u28 Z573 28),(R u28 Z573 28)⟩,Z1513,Z2378,Z3328⟩,⟨⟨Z787,Z4118,Z787,Z787⟩,(R Z1788 u51 51),(R Z2592 u122 122),Z3660⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1069 85),Z2047,(R Z2883 u64 64)⟩,⟨⟨(R u1 Z421 1),(R Z3966 u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u121 (R u91 Z1274 91) 121),(R Z2275 u100 100),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z645,Z4044,Z645,Z645⟩,(R Z1550 u96 96),Z2415,Z3441⟩,⟨⟨Z812,Z4138,Z812,Z812⟩,(R u37 Z1873 37),Z2662,Z3715⟩⟩,⟨⟨⟨Z141,Z3908,Z141,Z141⟩,(R u85 Z1111 85),(R u121 Z2100 121),Z2910⟩,⟨⟨Z478,(R Z3987 u96 96),Z478,Z478⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2339,Z3200⟩,⟨⟨Z707,(R Z4077 u96 96),Z707,Z707⟩,(R u28 Z1618 28),(R (R Z2461 u44 44) u64 64),Z3512⟩,⟨Z901,(R u37 Z1908 37),Z2691,Z3761⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z3928 u100 100),(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1169 85),(R Z2164 u122 122),(R u121 Z2939 121)⟩,⟨⟨Z503,Z4005,Z503,Z503⟩,(R u85 Z1478 85),Z2359,Z3302⟩,⟨⟨Z749,Z4097,Z749,Z749⟩,Z1726,(R Z2511 u51 51),Z3613⟩,⟨(R u91 Z967 91),(R u37 Z1959 37),Z2769,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3825,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u115 Z972 115),(R u37 Z1971 37),Z2778⟩,⟨⟨Z288,Z3934,Z288,Z288⟩,Z1189,Z2170,(R u121 Z2944 121)⟩,⟨⟨Z510,Z4010,Z510,Z510⟩,(R u85 Z1488 85),Z2367,(R (R Z3314 u96 96) u127 127)⟩,⟨⟨(R Z773 u75 75),(R Z4104 u100 100),(R Z773 u75 75),(R Z773 u75 75)⟩,Z1735,Z2560,Z3618⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3862,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1037 u92 92),Z2019,(R u115 Z2838 115)⟩,⟨⟨Z386,Z3952,Z386,Z386⟩,Z1221,Z2253,(R (R Z3073 u44 44) u64 64)⟩,⟨⟨(R Z613 u75 75),Z4030,(R Z613 u75 75),(R Z613 u75 75)⟩,Z1519,(R u63 Z2388 63),Z3339⟩,⟨⟨Z793,Z4124,Z793,Z793⟩,(R u115 Z1811 115),(R u115 Z2639 115),Z3668⟩⟩,⟨⟨⟨Z88,Z3895,Z88,Z88⟩,(R u21 Z1082 21),(R Z2060 u100 100),Z2893⟩,⟨⟨(R Z455 u75 75),Z3971,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1294,(R u101 Z2307 101),Z3158⟩,⟨⟨Z656,(R Z4065 u96 96),Z656,Z656⟩,(R u63 Z1563 63),(R Z2433 u127 127),Z3454⟩,⟨⟨(R Z827 u96 96),Z4145,(R Z827 u96 96),(R Z827 u96 96)⟩,(R u101 Z1891 101),Z2667,Z3722⟩⟩,⟨⟨⟨Z159,Z3915,Z159,Z159⟩,(R u21 Z1132 21),Z2117,(R u57 Z2919 57)⟩,⟨⟨Z489,Z3992,Z489,Z489⟩,(R u28 Z1406 28),Z2344,(R Z3209 u122 122)⟩,⟨⟨Z718,Z4083,Z718,Z718⟩,(R u37 (R u1 Z1672 1) 37),Z2473,Z3522⟩,⟨Z923,Z1931,(R u37 (R u21 Z2720 21) 37),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u28 Z1000 28),(R u101 Z1986 101),Z2793⟩,⟨⟨Z305,Z3938,Z305,Z305⟩,Z1195,(R Z2193 u44 44),(R u57 Z2949 57)⟩,⟨⟨Z521,Z4014,Z521,Z521⟩,Z1503,Z2371,Z3319⟩,⟨⟨Z777,(R Z4109 u100 100),Z777,Z777⟩,Z1758,Z2566,Z3644⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1050 21),Z2028,Z2859⟩,⟨⟨Z402,Z3957,Z402,Z402⟩,(R Z1230 u96 96),Z2261,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z617 u92 92),Z4036,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1533,(R u63 Z2394 63),Z3385⟩,⟨⟨Z797,Z4129,Z797,Z797⟩,Z1824,(R (R u115 Z2645 115) u123 123),Z3689⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3900,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1103 85),(R u57 Z2067 57),Z2901⟩,⟨⟨Z466,Z3977,Z466,Z466⟩,(R (R Z1336 u92 92) u122 122),Z2325,(R Z3182 u64 64)⟩,⟨⟨Z671,(R Z4069 u96 96),Z671,Z671⟩,(R u91 Z1596 91),Z2444,Z3463⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4156,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u101 Z1896 101),(R u115 Z2677 115),Z3742⟩⟩,⟨⟨⟨Z172,Z3920,Z172,Z172⟩,(R u21 Z1145 21),(R Z2139 u44 44),(R u57 Z2923 57)⟩,⟨⟨Z496,Z3996,Z496,Z496⟩,(R u28 Z1410 28),Z2348,(R u63 Z3231 63)⟩,⟨⟨Z723,Z4087,Z723,Z723⟩,(R u101 (R u65 Z1698 65) 101),Z2480,Z3563⟩,⟨Z927,(R u101 Z1935 101),(R u101 (R u85 Z2746 85) 101),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3835,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u28 Z1009 28),(R u101 Z1996 101),Z2799⟩,⟨⟨Z335,Z3943,Z335,Z335⟩,Z1199,Z2201,(R u57 Z2953 57)⟩,⟨⟨(R Z536 u27 27),Z4021,(R Z536 u27 27),(R Z536 u27 27)⟩,Z1510,Z2375,Z3323⟩,⟨⟨Z784,Z4114,Z784,Z784⟩,Z1765,(R Z2588 u122 122),Z3654⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1064 85),Z2034,Z2875⟩,⟨⟨(R u1 Z408 1),Z3962,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 (R u91 Z1265 91) 121),(R Z2270 u100 100),(R u57 Z3111 57)⟩,⟨⟨Z622,Z4040,Z622,Z622⟩,Z1545,(R u63 Z2401 63),Z3424⟩,⟨⟨Z807,Z4135,Z807,Z807⟩,(R Z1842 u44 44),Z2659,Z3710⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3905,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1108 85),(R u57 Z2080 57),Z2907⟩,⟨⟨Z475,Z3982,Z475,Z475⟩,(R (R Z1340 u92 92) u122 122),Z2333,Z3193⟩,⟨⟨Z698,(R Z4074 u96 96),Z698,Z698⟩,(R u28 Z1612 28),(R (R Z2458 u44 44) u64 64),Z3508⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4162,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1905,Z2684,Z3758⟩⟩,⟨⟨⟨Z181,(R Z3925 u96 96),Z181,Z181⟩,(R u85 Z1166 85),(R Z2143 u44 44),(R u57 Z2927 57)⟩,⟨⟨Z500,Z4000,Z500,Z500⟩,(R u28 Z1414 28),Z2354,(R (R u63 Z3235 63) u64 64)⟩,⟨⟨Z736,Z4094,Z736,Z736⟩,Z1723,Z2485,Z3569⟩,⟨Z932,(R u101 Z1941 101),Z2766,Z3810⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3858,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1021,Z2009,Z2806⟩,⟨⟨(R Z352 u69 69),Z3948,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1205,(R (R Z2221 u75 75) u123 123),(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨Z602,Z4025,Z602,Z602⟩,Z1514,Z2379,Z3331⟩,⟨⟨Z789,Z4119,Z789,Z789⟩,(R Z1791 u51 51),(R Z2593 u122 122),Z3661⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2051,(R Z2884 u64 64)⟩,⟨⟨(R u65 Z437 65),Z3967,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 (R u91 Z1277 91) 121),Z2276,(R u121 Z3137 121)⟩,⟨⟨Z647,Z4045,Z647,Z647⟩,Z1553,Z2421,Z3445⟩,⟨⟨Z814,Z4139,Z814,Z814⟩,(R u37 Z1879 37),Z2663,Z3716⟩⟩,⟨⟨⟨Z148,Z3909,Z148,Z148⟩,(R u85 Z1112 85),(R u121 Z2102 121),Z2911⟩,⟨⟨Z479,(R Z3988 u96 96),Z479,Z479⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2340,Z3204⟩,⟨⟨Z709,(R Z4079 u100 100),Z709,Z709⟩,(R u28 Z1623 28),Z2462,Z3514⟩,⟨Z903,(R u37 Z1910 37),(R Z2699 u100 100),Z3762⟩⟩,⟨⟨⟨Z262,Z3929,Z262,Z262⟩,(R u85 Z1170 85),(R Z2166 u122 122),(R u121 Z2940 121)⟩,⟨⟨Z504,Z4006,Z504,Z504⟩,(R u85 Z1481 85),Z2361,Z3304⟩,⟨⟨Z758,Z4098,Z758,Z758⟩,Z1727,(R u121 (R u115 Z2516 115) 121),Z3614⟩,⟨Z968,(R u37 Z1960 37),Z2770,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3826,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u115 (R u91 Z980 91) 115),(R u37 Z1974 37),Z2790⟩,⟨⟨Z292,Z3935,Z292,Z292⟩,Z1191,Z2188,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z511,Z4011,Z511,Z511⟩,Z1496,Z2368,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z774,(R Z4105 u100 100),Z774,Z774⟩,Z1755,Z2562,Z3619⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1039 u92 92),Z2022,(R u115 Z2839 115)⟩,⟨⟨Z389,Z3953,Z389,Z389⟩,Z1224,Z2255,Z3095⟩,⟨⟨(R (R Z614 u75 75) u92 92),Z4031,(R (R Z614 u75 75) u92 92),(R (R Z614 u75 75) u92 92)⟩,Z1520,Z2389,Z3341⟩,⟨⟨Z794,Z4125,Z794,Z794⟩,(R Z1813 u100 100),(R (R u115 Z2641 115) u123 123),Z3670⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3896,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1083 21),(R Z2062 u100 100),Z2894⟩,⟨⟨Z459,Z3972,Z459,Z459⟩,(R u28 Z1300 28),(R u101 Z2311 101),(R Z3179 u64 64)⟩,⟨⟨Z657,(R Z4066 u96 96),Z657,Z657⟩,(R u63 Z1569 63),Z2435,Z3458⟩,⟨⟨Z830,Z4146,Z830,Z830⟩,(R u101 Z1892 101),(R Z2669 u51 51),Z3724⟩⟩,⟨⟨⟨Z160,Z3916,Z160,Z160⟩,(R u21 Z1133 21),Z2122,(R u57 Z2920 57)⟩,⟨⟨Z491,(R Z3993 u100 100),Z491,Z491⟩,(R u28 Z1407 28),Z2345,(R Z3210 u122 122)⟩,⟨⟨Z719,Z4084,Z719,Z719⟩,(R u37 (R u1 Z1677 1) 37),Z2475,Z3524⟩,⟨Z924,(R u101 Z1932 101),(R u101 (R u85 Z2736 85) 101),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u28 Z1003 28),(R u101 Z1987 101),Z2794⟩,⟨⟨(R Z323 u5 5),Z3940,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1196,(R Z2194 u44 44),(R u57 Z2950 57)⟩,⟨⟨Z525,Z4017,Z525,Z525⟩,Z1504,Z2372,Z3320⟩,⟨⟨Z780,(R Z4110 u100 100),Z780,Z780⟩,(R Z1760 u100 100),Z2567,Z3645⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 (R Z1059 u5 5) 21),Z2029,Z2862⟩,⟨⟨Z404,Z3958,Z404,Z404⟩,(R Z1232 u96 96),Z2262,(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z618,Z4037,Z618,Z618⟩,Z1536,Z2395,Z3394⟩,⟨⟨Z798,Z4130,Z798,Z798⟩,Z1831,(R (R u115 Z2646 115) u123 123),Z3694⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3901,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1104 85),(R u57 Z2070 57),Z2902⟩,⟨⟨Z469,Z3978,Z469,Z469⟩,(R (R Z1337 u92 92) u122 122),Z2329,(R Z3184 u64 64)⟩,⟨⟨Z678,(R Z4070 u96 96),Z678,Z678⟩,(R (R Z1603 u96 96) u127 127),Z2450,Z3467⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4157,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u101 Z1898 101),(R u115 Z2678 115),Z3746⟩⟩,⟨⟨⟨Z173,Z3921,Z173,Z173⟩,(R u85 Z1156 85),(R Z2140 u44 44),(R u57 Z2924 57)⟩,⟨⟨Z497,Z3997,Z497,Z497⟩,(R u28 Z1411 28),Z2349,(R (R u63 Z3232 63) u64 64)⟩,⟨⟨Z724,Z4088,Z724,Z724⟩,(R u101 (R u65 Z1703 65) 101),Z2482,Z3564⟩,⟨Z929,(R u101 Z1936 101),Z2753,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3837,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1012,(R u101 Z1997 101),Z2802⟩,⟨⟨Z343,Z3944,Z343,Z343⟩,Z1200,(R Z2217 u123 123),(R u57 Z2954 57)⟩,⟨⟨Z565,(R Z4022 u100 100),Z565,Z565⟩,Z1511,Z2376,Z3325⟩,⟨⟨Z785,Z4115,Z785,Z785⟩,Z1770,(R Z2589 u122 122),Z3656⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1066 85),Z2045,(R Z2880 u64 64)⟩,⟨⟨(R u1 Z411 1),Z3963,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u121 Z1268 121),(R Z2271 u100 100),(R u57 Z3112 57)⟩,⟨⟨Z625,Z4041,Z625,Z625⟩,Z1546,Z2409,Z3427⟩,⟨⟨Z808,Z4136,Z808,Z808⟩,(R Z1843 u44 44),Z2660,Z3712⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3906 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1109 85),(R u121 Z2093 121),Z2908⟩,⟨⟨Z476,Z3983,Z476,Z476⟩,(R u91 Z1378 91),Z2335,Z3198⟩,⟨⟨Z699,(R Z4075 u96 96),Z699,Z699⟩,Z1614,(R Z2459 u64 64),Z3509⟩,⟨⟨Z883,Z4163,Z883,Z883⟩,(R u37 Z1906 37),Z2686,Z3759⟩⟩,⟨⟨⟨Z184,Z3926,Z184,Z184⟩,(R u85 Z1167 85),Z2152,(R u57 Z2928 57)⟩,⟨⟨Z501,Z4001,Z501,Z501⟩,(R u21 Z1449 21),Z2356,(R (R u63 Z3236 63) u64 64)⟩,⟨⟨Z747,Z4095,Z747,Z747⟩,Z1724,Z2486,Z3570⟩,⟨Z934,Z1957,Z2767,Z3811⟩⟩⟩,⟨⟨⟨⟨Z35,Z3859,Z35,Z35⟩,Z1022,Z2011,(R u63 Z2814 63)⟩,⟨⟨Z378,(R Z3949 u100 100),Z378,Z378⟩,Z1215,(R (R Z2222 u75 75) u123 123),(R u57 Z3002 57)⟩,⟨⟨Z604,Z4026,Z604,Z604⟩,Z1515,Z2381,Z3333⟩,⟨⟨Z790,Z4120,Z790,Z790⟩,(R u115 Z1808 115),(R u115 Z2624 115),Z3663⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1076,Z2057,(R Z2885 u64 64)⟩,⟨⟨(R u65 Z440 65),Z3968,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1280 121),(R u37 Z2278 37),(R u121 Z3138 121)⟩,⟨⟨Z648,Z4046,Z648,Z648⟩,(R u63 Z1557 63),Z2426,Z3446⟩,⟨⟨Z816,Z4142,Z816,Z816⟩,(R u37 (R Z1888 u5 5) 37),Z2664,Z3718⟩⟩,⟨⟨⟨Z151,Z3910,Z151,Z151⟩,Z1128,(R u121 Z2106 121),(R u57 Z2914 57)⟩,⟨⟨Z480,Z3989,Z480,Z480⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2341,(R Z3205 u122 122)⟩,⟨⟨Z711,(R Z4080 u100 100),Z711,Z711⟩,(R Z1630 u64 64),Z2466,Z3515⟩,⟨Z904,(R u37 Z1911 37),(R u37 (R u21 Z2710 21) 37),Z3763⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3930,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1171 85),(R Z2167 u122 122),(R u121 Z2941 121)⟩,⟨⟨Z505,Z4007,Z505,Z505⟩,(R u85 Z1482 85),Z2362,Z3307⟩,⟨⟨Z760,Z4099,Z760,Z760⟩,Z1728,Z2541,Z3615⟩,⟨(R u115 Z969 115),(R u37 Z1961 37),Z2771,Z3821⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
