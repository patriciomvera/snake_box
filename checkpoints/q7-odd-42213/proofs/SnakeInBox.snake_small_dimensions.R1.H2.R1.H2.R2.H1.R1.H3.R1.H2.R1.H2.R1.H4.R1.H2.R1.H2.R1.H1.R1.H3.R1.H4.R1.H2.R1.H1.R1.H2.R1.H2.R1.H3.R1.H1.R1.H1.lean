import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2696085 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (node (lf 8265006124671624773776) (lf 138549740404776) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 141300197744817) (lf 123710025097375)) (node (node (lf 15944059559941) (lf 3227975) (lf 15944059559941) (lf 15944059559941)) (node (lf 10994736881380318609442) (lf 15772418144) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 1695949) (lf 1044962122311188646)) (node (node (lf 86321931657349) (lf 3219847) (lf 86321931657349) (lf 86321931657349)) (lf 132504104607919) (lf 123709085556881) (lf 7449927759)) (node (node (lf 121506572181645) (lf 125354795368476) (lf 121506572181645) (lf 121506572181645)) (lf 9224227824150620029082) (lf 14832853203) (lf 2040040))) (node (node (node (lf 4630618117) (lf 3293467) (lf 4630618117) (lf 4630618117)) (node (lf 88253503491431971867082756) (lf 116561118134336) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1630403) (lf 12986944728738332016672)) (node (node (lf 9961593105863934074886) (lf 3408215) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 11879686309) (lf 16108052592) (lf 11879686309) (lf 11879686309)) (lf 7315628109) (lf 136904835915945)) (node (node (lf 47830836387863) (lf 85771570872336) (lf 47830836387863) (lf 47830836387863)) (lf 3557187603) (lf 14698602707) (lf 13577312605488510992432)) (node (node (lf 999887088878043278) (lf 123155906297886) (lf 999887088878043278) (lf 999887088878043278)) (lf 95507501207548606221221916) (lf 68725987057741) (lf 14020088513050675216444))) (node (node (node (lf 4765048839) (lf 3522857) (lf 4765048839) (lf 4765048839)) (node (lf 56628003282983) (lf 15301640259) (lf 56628003282983) (lf 56628003282983)) (lf 125908377182341) (lf 15504023779)) (node (node (lf 7674566190327676371080) (lf 3514795) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3154436111) (lf 5436465167) (lf 1007723)) (node (node (lf 10738671764) (lf 16644177936) (lf 10738671764) (lf 10738671764)) (lf 93091568025196665124454420) (lf 120960574963908) (lf 974965)) (node (node (lf 18143888220177) (lf 1597603) (lf 18143888220177) (lf 18143888220177)) (lf 139100905906333) (lf 139103322218709) (lf 1720442135784570974))) (node (node (node (lf 84122371432583) (lf 3522875) (lf 84122371432583) (lf 84122371432583)) (node (lf 3288670247) (lf 14227955796) (lf 3288670247) (lf 3288670247)) (lf 15637995717) (lf 1062977070777794724)) (node (node (lf 46731190509587) (lf 3211631) (lf 46731190509587) (lf 46731190509587)) (lf 1450033) (lf 62128917192783) (lf 139104396091597)) (node (node (lf 837756402579759250) (lf 10201423896) (lf 837756402579759250) (lf 837756402579759250)) (lf 4362412057) (lf 103367511432038389123694614) (lf 2056371)) (node (node (lf 123705863954585) (lf 2031779) (lf 123705863954585) (lf 123705863954585)) (lf 106115691307167) (lf 6510338139) (lf 1157563659344281824)))) (node (node (node (node (lf 1106053) (lf 3227913) (lf 1106053) (lf 1106053)) (node (lf 417827) (lf 116560312827956) (lf 417827) (lf 417827)) (lf 141300197728417) (lf 1008928926708973726)) (node (node (lf 9887797121270329483268) (lf 3244363) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1925293) (lf 126459138850916) (lf 1925293) (lf 1925293)) (lf 1695939) (lf 62129454243941)) (node (node (lf 117108257235077) (lf 3441021) (lf 117108257235077) (lf 117108257235077)) (lf 106114751766673) (lf 16174948497) (lf 132507192058063)) (node (node (lf 1302559) (lf 131951865233436) (lf 1302559) (lf 1302559)) (lf 33539064504349) (lf 14967070875) (lf 1024123))) (node (node (node (lf 10000343173) (lf 3522845) (lf 10000343173) (lf 10000343173)) (node (lf 99517145063557) (lf 126456722931776) (lf 99517145063557) (lf 99517145063557)) (lf 55531042086981) (lf 141302345490593)) (node (node (lf 96217938927759) (lf 3539287) (lf 96217938927759) (lf 96217938927759)) (node (lf 12684992677) (lf 16913358972) (lf 12684992677) (lf 12684992677)) (lf 15906513101) (lf 132506789388457)) (node (node (lf 10256524826167014998022) (lf 92368640737296) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12550840499) (lf 51133264076883) (lf 141303419363565)) (node (node (lf 999903581552459918) (lf 15771877406) (lf 999903581552459918) (lf 999903581552459918)) (lf 103916399665309) (lf 51132995575837) (lf 141304224768237))) (node (node (node (lf 11208351879) (lf 3309867) (lf 11208351879) (lf 11208351879)) (node (lf 96218610196615) (lf 1597547) (lf 96218610196615) (lf 96218610196615)) (lf 56630687883271) (lf 59930162274341)) (node (node (lf 7674638256168252833928) (lf 3391845) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449468943) (lf 7449731087) (lf 2056427)) (node (node (lf 1269787) (lf 10200834072) (lf 1269787) (lf 1269787)) (lf 99517749035156) (lf 120960574849172) (lf 1007735)) (node (node (lf 53328528777233) (lf 14362632278) (lf 53328528777233) (lf 53328528777233)) (lf 1564735) (lf 139103322218653) (lf 1720439936224313406))) (node (node (node (lf 10268778631) (lf 3244351) (lf 10268778631) (lf 10268778631)) (node (lf 128104447402149) (lf 138552693194836) (lf 128104447402149) (lf 128104447402149)) (lf 15638077637) (lf 108203214782563847118798886)) (node (node (lf 29138736029701) (lf 3408241) (lf 29138736029701) (lf 29138736029701)) (lf 35737416605737) (lf 62127843418129) (lf 139104127590573)) (node (node (lf 1286173) (lf 138548666662936) (lf 1286173) (lf 1286173)) (lf 4094124083) (lf 14899929286) (lf 137454121795762)) (node (node (lf 88521223381137) (lf 105564391079976) (lf 88521223381137) (lf 88521223381137)) (lf 1581121) (lf 6510338127) (lf 1157561459784024256)))) (node (node (node (node (lf 1335431) (lf 3391763) (lf 1335431) (lf 1335431)) (node (lf 1466531) (lf 126455917625396) (lf 1466531) (lf 1466531)) (lf 1153027620231053472) (lf 1843297)) (node (node (lf 95118293049477) (lf 3178833) (lf 95118293049477) (lf 95118293049477)) (node (lf 1925307) (lf 16644866148) (lf 1925307) (lf 1925307)) (lf 1925339) (lf 1621357445551800360)) (node (node (lf 117110136348821) (lf 3359103) (lf 117110136348821) (lf 117110136348821)) (lf 132504104607913) (lf 5839167571) (lf 1080995317913600174)) (node (node (lf 34636696870935) (lf 10940039198) (lf 34636696870935) (lf 34636696870935)) (lf 35738221977629) (lf 68725987057755) (lf 1007675))) (node (node (node (lf 11074117765) (lf 3178789) (lf 11074117765) (lf 11074117765)) (node (lf 125906229502117) (lf 16644571200) (lf 125906229502117) (lf 125906229502117)) (lf 11953940561512599404548) (lf 1153045214564942032)) (node (node (lf 927837190414786694) (lf 3490139) (lf 927837190414786694) (lf 927837190414786694)) (lf 15906349229) (lf 15906611405) (lf 16712081641)) (node (node (lf 2214797335) (lf 13087408144) (lf 2214797335) (lf 2214797335)) (lf 12550824083) (lf 102762089264516544363790356) (lf 141303419347121)) (node (node (lf 35736342749213) (lf 11274616867) (lf 35736342749213) (lf 35736342749213)) (lf 106115557138589) (lf 105181121517887267174711324) (lf 141304224522429))) (node (node (node (lf 1122313) (lf 3227955) (lf 1122313) (lf 1122313)) (node (lf 127004935774343) (lf 2031683) (lf 127004935774343) (lf 127004935774343)) (lf 15503843527) (lf 128108474425509)) (node (node (lf 10403094675) (lf 3539301) (lf 10403094675) (lf 10403094675)) (lf 16040468655) (lf 14966972615) (lf 62129722662957)) (node (node (lf 10404224882845128286226) (lf 105563317338136) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12752142502) (lf 48934106587159) (lf 1007699)) (node (node (lf 53330676293657) (lf 15302156388) (lf 53330676293657) (lf 53330676293657)) (lf 4362592287) (lf 139103053652125) (lf 141304224751809))) (node (node (node (lf 92919001325701) (lf 3408193) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318121808009) (lf 14362173526) (lf 97318121808009) (lf 97318121808009)) (lf 114362498449544) (lf 108203214782563297027211302)) (node (node (lf 46732801187861) (lf 3506545) (lf 46732801187861) (lf 46732801187861)) (lf 62126769446953) (lf 16174948559) (lf 9298240007368015970476)) (node (node (lf 85837127537679366701088780) (lf 92369446043676) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 8254873627) (lf 53332287348761) (lf 7852564565)) (node (node (lf 123705863938193) (lf 117659019165736) (lf 123705863938193) (lf 123705863938193)) (lf 4362592305) (lf 52232909938719) (lf 3195139)))) (node (node (node (node (lf 873787397950718084) (lf 3375385) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894308389) (lf 16644472884) (lf 55528894308389) (lf 55528894308389)) (lf 581699) (lf 12986944728738600517712)) (node (node (lf 1171471) (lf 3473749) (lf 1171471) (lf 1171471)) (node (lf 4094042157) (lf 131956831289446) (lf 4094042157) (lf 4094042157)) (lf 6241787981) (lf 136905372803303)) (node (node (lf 7822230220957885309074) (lf 3473791) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 8855234388183685070992) (lf 5839151123) (lf 62129856913489)) (node (node (lf 105014166282395) (lf 10603749406) (lf 105014166282395) (lf 105014166282395)) (lf 33538661785629) (lf 68725718605853) (lf 1135045110511911098))) (node (node (node (lf 7231862348606289805445) (lf 3326247) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412490009117514285188) (lf 14362001475) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14295801989) (lf 1153045214564843680)) (node (node (lf 44533509398541) (lf 3375457) (lf 44533509398541) (lf 44533509398541)) (lf 3288719399) (lf 1695823) (lf 9150666052579048063144)) (node (node (lf 84628054144109948558278664) (lf 125353990062096) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 29140480991253) (lf 102762974726248130400518164) (lf 8892402629997261095088)) (node (node (lf 53328528793625) (lf 12885426211) (lf 53328528793625) (lf 53328528793625)) (lf 139101174472861) (lf 139103053766869) (lf 1153060609606779068))) (node (node (node (lf 22541666164741) (lf 3473717) (lf 22541666164741) (lf 22541666164741)) (node (lf 8486285992611741450374) (lf 117661971955796) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 15503777927) (lf 1062977070778040516)) (node (node (lf 1220629) (lf 3457383) (lf 1220629) (lf 1220629)) (lf 12819226767) (lf 14966972559) (lf 68726792429613)) (node (node (lf 120407194837147) (lf 117657945423896) (lf 120407194837147) (lf 120407194837147)) (lf 12752142502) (lf 103366625961301253300994070) (lf 679987)) (node (node (lf 106113677910173) (lf 1925283) (lf 106113677910173) (lf 106113677910173)) (lf 12953575611) (lf 9298154428528259072156) (lf 141303956250849))) (node (node (node (lf 10268844169) (lf 3178821) (lf 10268844169) (lf 10268844169)) (node (lf 8560081976655523119240) (lf 138552827412566) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127557309071496) (lf 131407143526599)) (node (node (lf 117108257235091) (lf 3506547) (lf 117108257235091) (lf 117108257235091)) (lf 106114751783081) (lf 15101206733) (lf 62129856897103)) (node (node (lf 121506840682651) (lf 13087506460) (lf 121506840682651) (lf 121506840682651)) (lf 16845873339) (lf 6376087579) (lf 974935)) (node (node (lf 123708011454617) (lf 11275165736) (lf 123708011454617) (lf 123708011454617)) (lf 106115691421873) (lf 123710025195735) (lf 3293443))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 105565196386356) (lf 1335331) (lf 1335331)) (lf 141300197744801) (lf 122610245099679)) (node (node (lf 24740957921293) (lf 3342663) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433773) (lf 131956428636256) (lf 1433773) (lf 1433773)) (lf 1679555) (lf 1071984270166769830)) (node (node (lf 99516339658901) (lf 3375485) (lf 99516339658901) (lf 99516339658901)) (lf 106114751766697) (lf 132505178579089) (lf 7449927727)) (node (node (lf 8117414157133615939732) (lf 126454307012636) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1548349) (lf 14832853147) (lf 17181909224))) (node (node (node (lf 4630683653) (lf 3375389) (lf 4630683653) (lf 4630683653)) (node (lf 99517413531813) (lf 117660629778496) (lf 99517413531813) (lf 99517413531813)) (lf 1728707) (lf 12986944727638820388896)) (node (node (lf 87420906365063) (lf 3424599) (lf 87420906365063) (lf 87420906365063)) (node (lf 12685025453) (lf 2031723) (lf 12685025453) (lf 12685025453)) (lf 7315496973) (lf 15638257833)) (node (node (lf 47830433718279) (lf 86871082516496) (lf 47830433718279) (lf 47830433718279)) (lf 3959840787) (lf 14430134419) (lf 13577312605488510795824)) (node (node (lf 999903581619609754) (lf 125354929586206) (lf 999903581619609754) (lf 999903581619609754)) (lf 106115557187765) (lf 53332555702301) (lf 14020088513050138345532))) (node (node (node (lf 9597689991) (lf 3162411) (lf 9597689991) (lf 9597689991)) (node (lf 56627600613383) (lf 15302418532) (lf 56627600613383) (lf 56627600613383)) (lf 8412670172895966150788) (lf 8634112179769926238370)) (node (node (lf 7674638247921714299016) (lf 3539297) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7449468967) (lf 6375989319) (lf 1941739)) (node (node (lf 10268868744) (lf 138548129792016) (lf 10268868744) (lf 10268868744)) (lf 103915996881045) (lf 120960574963860) (lf 1007733)) (node (node (lf 35736342732825) (lf 14227767331) (lf 35736342732825) (lf 35736342732825)) (lf 7084401006900703232156) (lf 123709890928797) (lf 1720442135784570942))) (node (node (node (lf 92918464454791) (lf 3178813) (lf 92918464454791) (lf 92918464454791)) (node (lf 7046832169) (lf 15772319828) (lf 7046832169) (lf 7046832169)) (lf 13356277897) (lf 1892455)) (node (node (lf 46732801122323) (lf 3285391) (lf 46732801122323) (lf 46732801122323)) (lf 35737416622121) (lf 53331750412305) (lf 139104396091565)) (node (node (lf 981886983952629915) (lf 15771828248) (lf 981886983952629915) (lf 981886983952629915)) (lf 171528109228056) (lf 122060220809414) (lf 1859795)) (node (node (lf 106113677910161) (lf 16912449571) (lf 106113677910161) (lf 106113677910161)) (lf 12819325087) (lf 53332690001999) (lf 1157563659344281792)))) (node (node (node (node (lf 1204357) (lf 3326221) (lf 1204357) (lf 1204357)) (node (lf 811043) (lf 117659824472116) (lf 811043) (lf 811043)) (lf 869299194305052832) (lf 1008928926708908190)) (node (node (lf 86321394720901) (lf 3260747) (lf 86321394720901) (lf 86321394720901)) (node (lf 1532079) (lf 15301697636) (lf 1532079) (lf 1532079)) (lf 1794255) (lf 57731273498665)) (node (node (lf 117110136316053) (lf 3473789) (lf 117110136316053) (lf 117110136316053)) (lf 132504104607917) (lf 132506252353681) (lf 132507192058031)) (node (node (lf 18144022454295) (lf 16644276252) (lf 18144022454295) (lf 18144022454295)) (lf 68723570860085) (lf 9224371956933029675162) (lf 8389615707))) (node (node (node (lf 11074084997) (lf 3359007) (lf 11074084997) (lf 11074084997)) (node (lf 125906229469349) (lf 12885778496) (lf 125906229469349) (lf 125906229469349)) (lf 55530505150469) (lf 123709890896033)) (node (node (lf 113810124972175) (lf 3359067) (lf 113810124972175) (lf 113810124972175)) (node (lf 11611185293) (lf 16644964464) (lf 11611185293) (lf 11611185293)) (lf 14832738501) (lf 16712016101)) (node (node (lf 1253401) (lf 98965710602256) (lf 1253401) (lf 1253401)) (lf 12148170899) (lf 51133264076869) (lf 132507192107217)) (node (node (lf 1318945) (lf 131951999451166) (lf 1318945) (lf 1318945)) (lf 139100906021045) (lf 68725718556701) (lf 141304224768221))) (node (node (node (lf 13355835527) (lf 3326251) (lf 13355835527) (lf 13355835527)) (node (lf 127005338443943) (lf 1925315) (lf 127005338443943) (lf 127005338443943)) (lf 12027664488512300269574) (lf 107598678076773038304280644)) (node (node (lf 1204243) (lf 3424613) (lf 1204243) (lf 1204243)) (lf 91277957943850287122137102) (lf 14027448519) (lf 1941613)) (node (node (lf 17044376608787) (lf 10939990040) (lf 17044376608787) (lf 17044376608787)) (lf 846776247694688404) (lf 1761367) (lf 974931)) (node (node (lf 53330676293661) (lf 15033172003) (lf 53330676293661) (lf 53330676293661)) (lf 4362592315) (lf 139103053717709) (lf 14093861976347205419070))) (node (node (node (lf 11342520455) (lf 3309887) (lf 11342520455) (lf 11342520455)) (node (lf 97318121824393) (lf 123159664394326) (lf 97318121824393) (lf 97318121824393)) (lf 15637979273) (lf 108202919607636519910162470)) (node (node (lf 46730922074117) (lf 3441009) (lf 46730922074117) (lf 46730922074117)) (lf 62125695672361) (lf 62128917192721) (lf 130307497500845)) (node (node (lf 33537051025421) (lf 86871887822876) (lf 33537051025421) (lf 33537051025421)) (lf 4094124059) (lf 122060220809414) (lf 8389566565)) (node (node (lf 106113677893785) (lf 11274838056) (lf 106113677893785) (lf 106113677893785)) (lf 4362592317) (lf 53332689936415) (lf 9482761497348356702400)))) (node (node (node (node (lf 1597575) (lf 3522835) (lf 1597575) (lf 1597575)) (node (lf 1859747) (lf 12080472116) (lf 1859747) (lf 1859747)) (lf 1153027620096835744) (lf 53332690051153)) (node (node (lf 112711552966797) (lf 3375445) (lf 112711552966797) (lf 112711552966797)) (node (lf 1053944579064430754) (lf 138553766936676) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 1053962173398220994) (lf 136904835916005)) (node (node (lf 117110136283269) (lf 3383707) (lf 117110136283269) (lf 117110136283269)) (lf 132503030800529) (lf 6107603027) (lf 1076488969238724782)) (node (node (lf 86441664234464075638292494) (lf 92369580261406) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 68723839311925) (lf 53332555816989) (lf 16980599003))) (node (node (node (lf 11074183301) (lf 3227941) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565637) (lf 138551351017536) (lf 125905692565637) (lf 125905692565637)) (lf 14295867589) (lf 1013431976714698912)) (node (node (lf 927837191354318991) (lf 3178845) (lf 927837191354318991) (lf 927837191354318991)) (lf 15906218125) (lf 14832738445) (lf 136905372803241)) (node (node (lf 1677910025) (lf 116557896908816) (lf 1677910025) (lf 1677910025)) (lf 1482805) (lf 102762974726248130400632852) (lf 132507057660081)) (node (node (lf 53328528793629) (lf 11275624488) (lf 53328528793629) (lf 53328528793629)) (lf 139101174472885) (lf 123709890978005) (lf 139104127525053))) (node (node (node (lf 13745036271623) (lf 3375413) (lf 13745036271623) (lf 13745036271623)) (node (lf 11745419399) (lf 2031811) (lf 11745419399) (lf 11745419399)) (lf 13893165191) (lf 130307766132901)) (node (node (lf 12013707411) (lf 3359079) (lf 12013707411) (lf 12013707411)) (lf 12819226791) (lf 16040714439) (lf 68727060930637)) (node (node (lf 10404369013426501148690) (lf 10201096216) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1556658) (lf 52232775721031) (lf 1007667)) (node (node (lf 53330676293649) (lf 15435874339) (lf 53330676293649) (lf 53330676293649)) (lf 4228341791) (lf 8265136760400524181660) (lf 141304224686305))) (node (node (node (lf 10268778629) (lf 3506497) (lf 10268778629) (lf 10268778629)) (node (lf 128104447385737) (lf 15772336214) (lf 128104447385737) (lf 128104447385737)) (lf 1044949476048404616) (lf 128108608643239)) (node (node (lf 46732801122309) (lf 3359091) (lf 46732801122309) (lf 46732801122309)) (lf 62125695639569) (lf 14027448465) (lf 9298226494919463764140)) (node (node (lf 85837127663781805736280084) (lf 98966515908636) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 94905178124558541550665754) (lf 53332287332377) (lf 7852564533)) (node (node (lf 123708011454621) (lf 123156577386536) (lf 123708011454621) (lf 123708011454621)) (lf 4362575921) (lf 6376087583) (lf 3227907)))) (node (node (node (node (lf 1089541) (lf 3408153) (lf 1089541) (lf 1089541)) (node (lf 55528088969221) (lf 138550545711156) (lf 55528088969221) (lf 55528088969221)) (lf 680003) (lf 106389051217826615441096736)) (node (node (lf 17043571204103) (lf 3490133) (lf 17043571204103) (lf 17043571204103)) (node (lf 3288702989) (lf 16644882534) (lf 3288702989) (lf 3288702989)) (lf 5436448781) (lf 16175145191)) (node (node (lf 7822230220957683957892) (lf 3506559) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8855301943827497320592) (lf 14430150867) (lf 62129856716849)) (node (node (lf 122608365609119) (lf 13087522846) (lf 122608365609119) (lf 122608365609119)) (lf 68723570810925) (lf 53332555767885) (lf 2072701))) (node (node (node (lf 1105927) (lf 3375401) (lf 1105927) (lf 1105927)) (node (lf 8412526037914533249156) (lf 14362894422) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 15369543813) (lf 1153045214430625952)) (node (node (lf 82209907429036952849055752) (lf 3408225) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4228259887) (lf 5436465223) (lf 893035)) (node (node (lf 88520954912905) (lf 126453501706256) (lf 88520954912905) (lf 88520954912905)) (lf 4094074917) (lf 121510330785941) (lf 9445818464107209818288)) (node (node (lf 35736342749201) (lf 12886237248) (lf 35736342749201) (lf 35736342749201)) (lf 103915996946589) (lf 121510733455517) (lf 1139548160517701820))) (node (node (node (lf 22541666230281) (lf 3506485) (lf 22541666230281) (lf 22541666230281)) (node (lf 1384489) (lf 123159530176596) (lf 1384489) (lf 1384489)) (lf 127007486173319) (lf 1062977070778040484)) (node (node (lf 29138736029715) (lf 3506535) (lf 29138736029715) (lf 29138736029715)) (lf 16040583343) (lf 16040714383) (lf 139104396091621)) (node (node (lf 102814874558611) (lf 123155503644696) (lf 102814874558611) (lf 102814874558611)) (lf 4362510377) (lf 103367511432038939215151126) (lf 111830139851395718072385586)) (node (node (lf 123705863954589) (lf 16107044899) (lf 123705863954589) (lf 123705863954589)) (lf 106115691405471) (lf 9298167940976408625308) (lf 141303956250817))) (node (node (node (lf 11342585993) (lf 3227973) (lf 11342585993) (lf 11342585993)) (node (lf 1044928033423917192) (lf 125359358771296) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 647245) (lf 127008828350631)) (node (node (lf 99516339626131) (lf 3252619) (lf 99516339626131) (lf 99516339626131)) (lf 97318524493969) (lf 16174948557) (lf 62129856897071)) (node (node (lf 88521223348365) (lf 116558702215196) (lf 88521223348365) (lf 88521223348365)) (lf 12819325107) (lf 8255135771) (lf 7986798679)) (node (node (lf 123708011454609) (lf 15771959336) (lf 123708011454609) (lf 123708011454609)) (lf 106115691421857) (lf 123710025195679) (lf 3326211))))) (node (node (node (node (node (lf 155655) (lf 3547567) (lf 155655) (lf 155655)) (node (lf 303139) (lf 12080144436) (lf 303139) (lf 303139)) (lf 106115557105825) (lf 122609976598687)) (node (node (lf 42333143965709) (lf 3162443) (lf 42333143965709) (lf 42333143965709)) (node (lf 1417379) (lf 16644833376) (lf 1417379) (lf 1417379)) (lf 1794253) (lf 1071983720075411622)) (node (node (lf 117108525703317) (lf 3391869) (lf 117108525703317) (lf 117108525703317)) (lf 97318390276241) (lf 16175079633) (lf 7449731119)) (node (node (lf 8117414157133615939724) (lf 10469859356) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738222026805) (lf 14967070931) (lf 17181909224))) (node (node (node (lf 4630814725) (lf 3391773) (lf 4630814725) (lf 4630814725)) (node (lf 95119098552453) (lf 123158187999296) (lf 95119098552453) (lf 95119098552453)) (lf 1859779) (lf 123710025212065)) (node (node (lf 96216999387271) (lf 3473751) (lf 96216999387271) (lf 96216999387271)) (node (lf 11879686285) (lf 2031851) (lf 11879686285) (lf 11879686285)) (lf 14027432133) (lf 136905372803301)) (node (node (lf 47830836371475) (lf 9663963152) (lf 47830836371475) (lf 47830836371475)) (lf 11289668610479358230546) (lf 14698569875) (lf 13577312605488242360368)) (node (node (lf 8191210140627843104910) (lf 126454441230366) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 106115557187741) (lf 68725987057693) (lf 114852565098911132447113276))) (node (node (node (lf 11208302727) (lf 3195179) (lf 11208302727) (lf 11208302727)) (node (lf 10846892702916925472774) (lf 15435874371) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1630279) (lf 1876069)) (node (node (lf 7674638256168252850316) (lf 3228003) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4228243471) (lf 7449731143) (lf 1958123)) (node (node (lf 10738671752) (lf 85772107743256) (lf 10738671752) (lf 10738671752)) (lf 103366241173668) (lf 117112082825364) (lf 958547)) (node (node (lf 53328528777241) (lf 14228414548) (lf 53328528777241) (lf 53328528777241)) (lf 9298023808194401632412) (lf 139103322218701) (lf 1720442135784439870))) (node (node (node (lf 9731907719) (lf 3326269) (lf 9731907719) (lf 9731907719)) (node (lf 89464347790445215167578120) (lf 131955623329876) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 14027382921) (lf 61029808365639)) (node (node (lf 29139004497941) (lf 3342703) (lf 29139004497941) (lf 29139004497941)) (lf 62125695688745) (lf 62128917192781) (lf 132507057627309)) (node (node (lf 981886983818403986) (lf 131951596797976) (lf 981886983818403986) (lf 981886983818403986)) (lf 1531963) (lf 14899929298) (lf 1859763)) (node (node (lf 123705863954577) (lf 16912769148) (lf 123705863954577) (lf 123705863954577)) (lf 12819226783) (lf 6510338135) (lf 1157563659344150720)))) (node (node (node (node (lf 1597573) (lf 3293455) (lf 1597573) (lf 1597573)) (node (lf 1351843) (lf 123157382692916) (lf 1351843) (lf 1351843)) (lf 1153027620231151792) (lf 1008928926440472734)) (node (node (lf 95118293082253) (lf 3293515) (lf 95118293082253) (lf 95118293082253)) (node (lf 1925295) (lf 15772450916) (lf 1925295) (lf 1925295)) (lf 1925327) (lf 62129454243881)) (node (node (lf 99516339626117) (lf 3506557) (lf 99516339626117) (lf 99516339626117)) (lf 132503030833297) (lf 8855446076609906966672) (lf 132507191861423)) (node (node (lf 34636831121431) (lf 138548935098396) (lf 34636831121431) (lf 34636831121431)) (lf 68723570860061) (lf 1810525) (lf 8389615675))) (node (node (node (lf 13221568645) (lf 3440927) (lf 13221568645) (lf 13221568645)) (node (lf 125905424130181) (lf 15772155968) (lf 125905424130181) (lf 125905424130181)) (lf 55531042021381) (lf 141302345474209)) (node (node (lf 113810124955783) (lf 3391835) (lf 113810124955783) (lf 113810124955783)) (node (lf 15906218149) (lf 138554572243056) (lf 15906218149) (lf 15906218149)) (lf 15906480325) (lf 136904835899561)) (node (node (lf 18143619768341) (lf 105562780467216) (lf 18143619768341) (lf 18143619768341)) (lf 1532083) (lf 48933972254741) (lf 141303419347177)) (node (node (lf 18144022470681) (lf 16644292638) (lf 18144022470681) (lf 18144022470681)) (lf 139100906021021) (lf 68725718491165) (lf 141304224653533))) (node (node (node (lf 13356032135) (lf 3440943) (lf 13356032135) (lf 13356032135)) (node (lf 11342766215) (lf 16107044931) (lf 11342766215) (lf 11342766215)) (lf 12027736546106338197510) (lf 107598678076773038304280612)) (node (node (lf 1543675923) (lf 3457381) (lf 1543675923) (lf 1543675923)) (lf 11879702695) (lf 14966989007) (lf 68727060930661)) (node (node (lf 32437673631771) (lf 92369177608216) (lf 32437673631771) (lf 32437673631771)) (lf 103366241058964) (lf 52232775721043) (lf 974899)) (node (node (lf 35736342700049) (lf 15033720928) (lf 35736342700049) (lf 35736342700049)) (lf 35738356146207) (lf 121510330736797) (lf 141304224751857))) (node (node (node (lf 84122371432581) (lf 3350935) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104984289447) (lf 125358687682646) (lf 128104984289447) (lf 128104984289447)) (lf 15638077577) (lf 108203214755541699262988326)) (node (node (lf 46732801155093) (lf 3457393) (lf 46732801155093) (lf 46732801155093)) (lf 62126769446957) (lf 12396716465226540220432) (lf 139104127393965)) (node (node (lf 51131384569883) (lf 10469269532) (lf 51131384569883) (lf 51131384569883)) (lf 4228341811) (lf 53332287348821) (lf 8389566549)) (node (node (lf 123705863938201) (lf 13087604776) (lf 123705863938201) (lf 123705863938201)) (lf 35738356260913) (lf 6510338079) (lf 3162371)))) (node (node (node (node (lf 1335443) (lf 3211543) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 15772057652) (lf 1351717) (lf 1351717)) (lf 1597507) (lf 53332555800657)) (node (node (lf 918820095555379332) (lf 3391829) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1417261) (lf 15435915366) (lf 1417261) (lf 1417261)) (lf 1679437) (lf 15638257893)) (node (node (lf 6641530511650192507012) (lf 3408255) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132504104607889) (lf 5704933395) (lf 1974385)) (node (node (lf 86441664369572614550798358) (lf 98966650126366) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723839311917) (lf 68725718605909) (lf 16980598971))) (node (node (node (lf 13221666949) (lf 3211559) (lf 13221666949) (lf 13221666949)) (node (lf 125906229436549) (lf 14227767363) (lf 125906229436549) (lf 125906229436549)) (lf 15369609413) (lf 1153045214564941984)) (node (node (lf 927837191354310790) (lf 3277149) (lf 927837191354310790) (lf 927837191354310790)) (lf 8707709976289488437388) (lf 15906480269) (lf 16175145129)) (node (node (lf 1677893641) (lf 117657408552976) (lf 1677893641) (lf 1677893641)) (lf 4094074931) (lf 102762974708232082422267924) (lf 9445818464107210014928)) (node (node (lf 18144022437905) (lf 12080021539) (lf 18144022437905) (lf 18144022437905)) (lf 106115557073053) (lf 139103322218715) (lf 1153060609606910172))) (node (node (node (lf 22541666164743) (lf 3391797) (lf 22541666164743) (lf 22541666164743)) (node (lf 15503581351) (lf 16912449603) (lf 15503581351) (lf 15503581351)) (lf 15503909063) (lf 128108474179749)) (node (node (lf 14161191059) (lf 3408231) (lf 14161191059) (lf 14161191059)) (lf 11745419407) (lf 13893165199) (lf 68727060930605)) (node (node (lf 87421711769747) (lf 13087473688) (lf 87421711769747) (lf 87421711769747)) (lf 1458342) (lf 48934106488855) (lf 811091)) (node (node (lf 88521357631641) (lf 1925155) (lf 88521357631641) (lf 88521357631641)) (lf 4228243487) (lf 9298167940976811344028) (lf 141304224686273))) (node (node (node (lf 11342520453) (lf 3522881) (lf 11342520453) (lf 11342520453)) (node (lf 792726454291169416) (lf 131955757547606) (lf 792726454291169416) (lf 792726454291169416)) (lf 127556637982856) (lf 131407277777063)) (node (node (lf 86321931657363) (lf 3391859) (lf 86321931657363) (lf 86321931657363)) (lf 62126769446929) (lf 132506252353743) (lf 1957999)) (node (node (lf 85837127663781805736230924) (lf 105563585773596) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12819341499) (lf 1794139) (lf 7852433461)) (node (node (lf 106113677861009) (lf 125355600674856) (lf 106113677861009) (lf 106113677861009)) (lf 4362575905) (lf 6376054863) (lf 3252619)))) (node (node (node (node (lf 4630585349) (lf 3522841) (lf 4630585349) (lf 4630585349)) (node (lf 55528894341157) (lf 12885450816) (lf 55528894341157) (lf 55528894341157)) (lf 811075) (lf 12986944728738600517664)) (node (node (lf 25840603766799) (lf 3539285) (lf 25840603766799) (lf 25840603766799)) (node (lf 7315267629) (lf 138553901154406) (lf 7315267629) (lf 7315267629)) (lf 6241755205) (lf 132506789404841)) (node (node (lf 7822230220957885309060) (lf 3539327) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1466419) (lf 14698586323) (lf 62129722499121)) (node (node (lf 122608365592731) (lf 116558836432926) (lf 122608365592731) (lf 122608365592731)) (lf 68723570810909) (lf 68725987057749) (lf 14020088513050675347548))) (node (node (node (lf 1006706695) (lf 3408169) (lf 1006706695) (lf 1006706695)) (node (lf 8412526040113556504708) (lf 15033172035) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 125908377247941) (lf 6913040483)) (node (node (lf 114910844690577) (lf 3473761) (lf 114910844690577) (lf 114910844690577)) (lf 7449485359) (lf 6376005711) (lf 909419)) (node (node (lf 87971199090824) (lf 15771762704) (lf 87971199090824) (lf 87971199090824)) (lf 4094074901) (lf 117112149942421) (lf 9445818464106941382832)) (node (node (lf 53328528793617) (lf 1597475) (lf 53328528793617) (lf 53328528793617)) (lf 139100905971885) (lf 139103053766813) (lf 1153060608667254972))) (node (node (node (lf 9739988966106397196292) (lf 3522869) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26940786663461) (lf 125358553464916) (lf 26940786663461) (lf 26940786663461)) (lf 127008023044231) (lf 1044961022799544484)) (node (node (lf 46730922074131) (lf 3539303) (lf 46730922074131) (lf 46730922074131)) (lf 16040452239) (lf 8781650092566125265038) (lf 132507057823949)) (node (node (lf 120407060603027) (lf 125354526933016) (lf 120407060603027) (lf 120407060603027)) (lf 4362510361) (lf 103367511405016791359471638) (lf 2056419)) (node (node (lf 88521357598865) (lf 16107462768) (lf 88521357598865) (lf 88521357598865)) (lf 12953575599) (lf 1826911) (lf 141303956119745))) (node (node (node (lf 11342651529) (lf 3342661) (lf 11342651529) (lf 11342651529)) (node (lf 1044931881915957384) (lf 126458870415456) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 745551) (lf 1071984270166999238)) (node (node (lf 117108525670547) (lf 3449251) (lf 117108525670547) (lf 117108525670547)) (lf 132503030849705) (lf 14027432081) (lf 7584211023)) (node (node (lf 121506840682645) (lf 117658213859356) (lf 121506840682645) (lf 121506840682645)) (lf 12819325083) (lf 104576584825608357357961242) (lf 17181909224)) (node (node (lf 8264866511433774596240) (lf 131952670539816) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 141300197744829) (lf 123710025162959) (lf 3350935))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3383707) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 319523) (lf 13087703092) (lf 319523) (lf 319523)) (lf 141300197728433) (lf 1008928926708973774)) (node (node (lf 24740957888517) (lf 3195211) (lf 24740957888517) (lf 24740957888517)) (node (lf 1532077) (lf 138553498501216) (lf 1532077) (lf 1532077)) (lf 1925325) (lf 1908841)) (node (node (lf 99516071190661) (lf 3416479) (lf 99516071190661) (lf 99516071190661)) (lf 132503030833321) (lf 15101206673) (lf 110620845065368920025317422)) (node (node (lf 8117414157133615890572) (lf 15771861020) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723839311931) (lf 16846151899) (lf 2056315))) (node (node (node (lf 9463472261) (lf 3440925) (lf 9463472261) (lf 9463472261)) (node (lf 125905692598437) (lf 125357211287616) (lf 125905692598437) (lf 125905692598437)) (lf 1613893) (lf 141302345490641)) (node (node (lf 113809185431687) (lf 3490135) (lf 113809185431687) (lf 113809185431687)) (node (lf 15906250925) (lf 16912449643) (lf 15906250925) (lf 15906250925)) (lf 14832771277) (lf 16175145189)) (node (node (lf 47830836371463) (lf 10939924496) (lf 47830836371463) (lf 47830836371463)) (lf 1482931) (lf 1744981) (lf 13577312604388730732592)) (node (node (lf 999903581619609742) (lf 10604077086) (lf 999903581619609742) (lf 999903581619609742)) (lf 139101174472891) (lf 68725718556749) (lf 14020088509751603462204))) (node (node (node (lf 13355786375) (lf 3244331) (lf 13355786375) (lf 13355786375)) (node (lf 11745435815) (lf 1925187) (lf 11745435815) (lf 11745435815)) (lf 56630687948871) (lf 59930430971973)) (node (node (lf 7674638256168252850312) (lf 3375461) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7449600047) (lf 7449862223) (lf 1925347)) (node (node (lf 87971199090824) (lf 86871619387416) (lf 87971199090824) (lf 87971199090824)) (lf 103366241173652) (lf 990909030104334484) (lf 958515)) (node (node (lf 35736342732817) (lf 14362001443) (lf 35736342732817) (lf 35736342732817)) (lf 9298010295745849426076) (lf 123709890863261) (lf 1720442135247568958))) (node (node (node (lf 92919001325703) (lf 3211583) (lf 92919001325703) (lf 92919001325703)) (node (lf 92919941079177) (lf 16644735060) (lf 92919941079177) (lf 92919941079177)) (lf 15637995657) (lf 108203214782563847118798918)) (node (node (lf 46731190542357) (lf 3375473) (lf 46731190542357) (lf 46731190542357)) (lf 62126769446959) (lf 53331750395921) (lf 139104127590605)) (node (node (lf 981886983952621714) (lf 16644243480) (lf 981886983952621714) (lf 981886983952621714)) (lf 4228358203) (lf 14430126278) (lf 1728691)) (node (node (lf 123708011454623) (lf 98967321215016) (lf 123708011454623) (lf 123708011454623)) (lf 864796144299262110) (lf 53332690001951) (lf 1157563658807279808)))) (node (node (node (node (lf 1204359) (lf 3440913) (lf 1204359) (lf 1204359)) (node (lf 1368227) (lf 125356405981236) (lf 1368227) (lf 1368227)) (lf 1153027620231151776) (lf 1004422578034032798)) (node (node (lf 112710479126669) (lf 3342667) (lf 112710479126669) (lf 112710479126669)) (node (lf 1532067) (lf 131956697071716) (lf 1532067) (lf 1532067)) (lf 1794243) (lf 62129454227497)) (node (node (lf 117108525670533) (lf 3539325) (lf 117108525670533) (lf 117108525670533)) (lf 106114751733905) (lf 1728595) (lf 1080995317913796782)) (node (node (lf 17044242358287) (lf 10603487262) (lf 17044242358287) (lf 17044242358287)) (lf 35738221977645) (lf 53332555817045) (lf 1007707))) (node (node (node (lf 10000375941) (lf 3522847) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499013) (lf 131954281152576) (lf 99517413499013) (lf 99517413499013)) (lf 11953868503918561476612) (lf 141302345375905)) (node (node (lf 113811198828687) (lf 3440987) (lf 113811198828687) (lf 113811198828687)) (node (lf 12684992653) (lf 16913465468) (lf 12684992653) (lf 12684992653)) (lf 13758931085) (lf 15638241449)) (node (node (lf 1677910037) (lf 9664225296) (lf 1677910037) (lf 1677910037)) (lf 1466515) (lf 102762974726248130400632900) (lf 141303419347153)) (node (node (lf 18144022470673) (lf 138549069316126) (lf 18144022470673) (lf 18144022470673)) (lf 106115557138605) (lf 105180088500219139439820828) (lf 141304224653501))) (node (node (node (lf 891803995215036551) (lf 3309873) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 15503532199) (lf 16107724912) (lf 15503532199) (lf 15503532199)) (lf 14430101703) (lf 107598678058756990325784612)) (node (node (lf 82814444134824463330082835) (lf 3506533) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819243183) (lf 16040730831) (lf 62129722662989)) (node (node (lf 50029859676187) (lf 98966247473176) (lf 50029859676187) (lf 50029859676187)) (lf 12819259559) (lf 48934106587207) (lf 1007715)) (node (node (lf 53328528744465) (lf 15301640227) (lf 53328528744465) (lf 53328528744465)) (lf 4362592303) (lf 139103053717661) (lf 141304224751841))) (node (node (node (lf 9731907717) (lf 3375425) (lf 9731907717) (lf 9731907717)) (node (lf 128104447402121) (lf 126458199326806) (lf 128104447402121) (lf 128104447402121)) (lf 127557309087940) (lf 108203214782563847118569510)) (node (node (lf 46731190509573) (lf 3482023) (lf 46731190509573) (lf 46731190509573)) (lf 35737416572945) (lf 15101206735) (lf 8855504637150434525356)) (node (node (lf 85835946946058649289785356) (lf 10940022812) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 4228341787) (lf 48934106603545) (lf 8389566517)) (node (node (lf 106113677893777) (lf 116559507521576) (lf 106113677893777) (lf 106113677893777)) (lf 35738356260897) (lf 6376087639) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 3326231) (lf 1597587) (lf 1597587)) (node (lf 55528357437477) (lf 131953475846196) (lf 55528357437477) (lf 55528357437477)) (lf 565315) (lf 53332555735073)) (node (node (lf 918828892453707908) (lf 3424597) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3288703013) (lf 15772467302) (lf 3288703013) (lf 3288703013)) (lf 5436448837) (lf 128108608659625)) (node (node (lf 7822122132367603810436) (lf 3441023) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8855301943827497320616) (lf 6107619411) (lf 62129856946257)) (node (node (lf 86441664369572614550765582) (lf 105563719991326) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 68723839311901) (lf 51133398294557) (lf 16846119099))) (node (node (node (lf 13221798021) (lf 3227943) (lf 13221798021) (lf 13221798021)) (node (lf 6641602578041397330052) (lf 14228676692) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 15369674949) (lf 9445746397716005126304)) (node (node (lf 1187857) (lf 3318163) (lf 1187857) (lf 1187857)) (lf 1433647) (lf 8707854109071898083468) (lf 16712016041)) (node (node (lf 5972893705) (lf 123154966773776) (lf 5972893705) (lf 5972893705)) (lf 3557187621) (lf 102762974726246480931749908) (lf 9445818464107210014896)) (node (node (lf 35736342749209) (lf 12080930868) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472877) (lf 123709890977949) (lf 1153060609606910140))) (node (node (node (lf 13745036271621) (lf 3424565) (lf 13745036271621) (lf 13745036271621)) (node (lf 15503515783) (lf 16913031292) (lf 15503515783) (lf 15503515783)) (lf 14430036103) (lf 130307497435301)) (node (node (lf 945853788618653843) (lf 3424615) (lf 945853788618653843) (lf 945853788618653843)) (lf 16040452263) (lf 16040845519) (lf 68726792429645)) (node (node (lf 102815008792731) (lf 116558433779736) (lf 102815008792731) (lf 102815008792731)) (lf 1556646) (lf 103367511432038939215151174) (lf 811059)) (node (node (lf 88521357631633) (lf 1335403) (lf 88521357631633) (lf 88521357631633)) (lf 11732417495893935505438) (lf 9298167940976811278492) (lf 141304224555201))) (node (node (node (lf 92919001391241) (lf 3547567) (lf 92919001391241) (lf 92919001391241)) (node (lf 1044931881915957412) (lf 16644751446) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 127557309087880) (lf 128108608413863)) (node (node (lf 99516071190675) (lf 3473779) (lf 99516071190675) (lf 99516071190675)) (lf 91882494582086001678942224) (lf 123709085573265) (lf 7584211047)) (node (node (lf 88521223397525) (lf 10469531676) (lf 88521223397525) (lf 88521223397525)) (lf 12685107355) (lf 6241869907) (lf 974951)) (node (node (lf 123705863905425) (lf 126455112319016) (lf 123705863905425) (lf 123705863905425)) (lf 11806208975238779502624) (lf 6376054815) (lf 3260675)))) (node (node (node (node (lf 2483134469) (lf 3277083) (lf 2483134469) (lf 2483134469)) (node (lf 55528894275589) (lf 13087801408) (lf 55528894275589) (lf 55528894275589)) (lf 1614019) (lf 12986944728738600452128)) (node (node (lf 43432789811215) (lf 3359063) (lf 43432789811215) (lf 43432789811215)) (node (lf 3020201997) (lf 16107044971) (lf 3020201997) (lf 3020201997)) (lf 7315497029) (lf 16712016103)) (node (node (lf 47830433718291) (lf 83572547584016) (lf 47830433718291) (lf 47830433718291)) (lf 3959857203) (lf 14295916691) (lf 13577312605488510992464)) (node (node (lf 855771900802187406) (lf 117658348077086) (lf 855771900802187406) (lf 855771900802187406)) (lf 68723570745373) (lf 53332555767837) (lf 14020088513050675347516))) (node (node (node (lf 4764917767) (lf 3424553) (lf 4764917767) (lf 4764917767)) (node (lf 1368103) (lf 15033983072) (lf 1368103) (lf 1368103)) (lf 125907840311429) (lf 106993846205060452603936802)) (node (node (lf 6493974569610265067656) (lf 3490145) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4228243495) (lf 7449747535) (lf 876643)) (node (node (lf 87971199090824) (lf 131951059927056) (lf 87971199090824) (lf 87971199090824)) (lf 3557072917) (lf 121510330671253) (lf 9445818463007429755056)) (node (node (lf 53330676293663) (lf 1335363) (lf 53330676293663) (lf 53330676293663)) (lf 139100905971869) (lf 123709890928845) (lf 8255299647))) (node (node (node (lf 9740061023700435124228) (lf 3326265) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 2751782949) (lf 126458065109076) (lf 2751782949) (lf 2751782949)) (lf 8486466157489704943750) (lf 1062975421309026468)) (node (node (lf 29139004465171) (lf 3211625) (lf 29139004465171) (lf 29139004465171)) (lf 8781505959783715618958) (lf 1712209) (lf 132507057823917)) (node (node (lf 102815008776339) (lf 126454038577176) (lf 102815008776339) (lf 102815008776339)) (lf 3557105689) (lf 103367511432038939215052822) (lf 2056403)) (node (node (lf 106113677910169) (lf 2031651) (lf 106113677910169) (lf 106113677910169)) (lf 12953575583) (lf 53332690034775) (lf 141303419248833))) (node (node (node (lf 6198790635083801870468) (lf 3211591) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1044931881915941000) (lf 15033262176) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 12175328519692063703106) (lf 1071984270166999206)) (node (node (lf 117110136283283) (lf 3187075) (lf 117110136283283) (lf 117110136283283)) (lf 106114751783057) (lf 132506252353741) (lf 7584210991)) (node (node (lf 121506840682637) (lf 123155772080156) (lf 121506840682637) (lf 121506840682637)) (lf 16845889723) (lf 14967087323) (lf 2097401)) (node (node (lf 8265006124671624773784) (lf 16644374568) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 106115691323553) (lf 123710025162911) (lf 3416479))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ac622385e30aad 0xe443dd85cf1315 0x1b400c4ab38706 0xeec1a64ab580c2) (w 0xd4a117c10d045e 0x8a41a64ab7864e 0x1e243e24ab9821a 0x2af6288855a9577)) (q (w 0x2afe3a587510f89 0x62560c6a308e5 0x2322561c06900e6 0x2b1e4748ac5920e) (w 0x15662af874b0ab1 0xd1a2afc5e70ae2 0x244c44f4ac98762 0x2b3648389049597))) (q (q (w 0x18743ce8acf9176 0x2b4e36b85a115a3 0x1f0a56ac7650cfd 0x29c0614ad78dee) (w 0x582053c493012e 0x156a0b0c17701a2 0x150a0bbc74d0eb2 0x2b6e3da8ad98ebe)) (q (w 0x2b7607b81070031 0x240c56fc9131221 0x17dc3d087c515c3 0x15a2571c7890ef2) (w 0x1512572c5fd089e 0x23a2573c1130872 0x1c7c3ce8ae9959a 0x157e090855e95d7)))) (q (q (q (w 0x2bb640389110f91 0x2bbe3e887cf1449 0x2bbc54387dd1465 0x2bce0f0814495e3) (w 0xf861ed83e10525 0x199a57ac1df0289 0x241c4124af78c7a 0x150a57cc8bb104b)) (q (w 0x1adc3c24afb8216 0x279c50d87cf15fb 0x21ba57fca19141a 0x244c4494aed95da) (w 0x79c5184b01913e 0x21c2581ca85135a 0x24044434b05920e 0x7e40ef89a0960f))) (q (q (w 0x2c2e48988b89613 0x2c3e3108b0d9222 0x2c462ab8b010a69 0x23ce40388f30eb5) (w 0x28c4589c69f0f01 0x236447788a4962b 0x200448b87ca962f 0x241c44a4b1991ae)) (q (w 0x259a58ec8bb1637 0x196258fc95d0d56 0x2c2c44f4b218d5e 0x2c8e12786809617) (w 0x22fa592c4550d01 0x188443988bf9182 0xdc40a9487387ee 0x11542b341538af6))))) (q (q (q (q (w 0x15ee43883f686e3 0x225a593c7890f81 0x14dc4138b2991fa 0x1ffc2bd4b2b82ea) (w 0x2cb63a887c08af7 0x22543ff88bb0c45 0x2cc62198540965f 0x14c2599c7890f85)) (q (w 0x15a259ac5110ada 0x244c4814b3788ae 0x205640a81289673 0x1e0a59dc1d5033d) (w 0x42c4bd4b3d8d62 0xc0c1494b3f92e6 0x2d0e21985489683 0x6125a2c5050c75))) (q (q (w 0x1f345194b478126 0x1f1437b8789145e 0x244c4734b498f92 0x1c945a6c8d31697) (w 0x2d4635b8780969f 0x2d4e50c810b14cd 0x1eda5aac6db0f79 0x1d0c3e24b578ec2)) (q (w 0x2d6e45c862096b3 0x11fc42488b71119 0x9341aa4b5d8502 0x2d86195834696bf) (w 0x3fc00c4b6381fe 0x2d9e22b801896cb 0x1ee25b4c3c906a5 0x1d1429c4b6b8766)))) (q (q (q (w 0x1ff442545318a62 0x146c2a145398502 0x2db612683569097 0xcbc1a94b6f87be) (w 0x2dce1df87b896e3 0x2cfc08181051411 0x2dd62e78542967f 0x11da5bbc327068d)) (q (w 0x205a5bcc475094a 0xa8414948178ffa 0x2156483885496f7 0x2df64f08a530031) (w 0x17445bfc6e10f79 0x233447788989703 0x159a5c1c64f0a6a 0x16243054b8588ae))) (q (q (w 0x2e261978018970f 0xd5a5c5c3bf068d 0x1a245754b8d848e 0x2e3e3c486cd0dee) (w 0x25a25c8c8c11135 0x10845b34b938b3a 0x2e56188827e96cf 0x28925cbc7670acd)) (q (w 0x1ee25ccc1ed03d6 0x7544d04b9b8c52 0x83c13d4b9d83da 0x244c4694b9f841a) (w 0x2e8e3c787c49743 0x1f125d2c76706a9 0x1e4c2c54ba78ea6 0x2e7c35a89dc9753)))))) (q (q (q (q (q (w 0x2eb62e286309757 0x2442424c8490501 0x2ebe3e18b4b9696 0x2ec6351825104f9) (w 0x93c22c8b8906a9 0x15fc25584929713 0x2ece31c863b09a2 0x1bdc40388d30ccd)) (q (w 0x88c13f4bb58c7a 0xc442084bb78606 0x1b8c183873e9773 0x26444cd80189777) (w 0x266e2d281749323 0x2ef6107821106a9 0x9f25c5c3271715 0x104a5dfc6b50622))) (q (q (w 0x24225e0c1eb0772 0x44c5b24bc391fa 0x2f162d287a096cb 0x2d0a5e3c6770f01) (w 0x1e409f4b438b9a 0x1e2448487a09793 0x1e243d04bcb9002 0x2f3e0e4861e979b)) (q (w 0x1e7a5e8c0790289 0x1eac3b44bd395c2 0xb4c166840a97ab 0x40407a801897af) (w 0x2c16582890497b3 0x2b0a5edc101028d 0x2f760a2814101ea 0x150a5efc5890c0d)))) (q (q (q (w 0x19725f0c7690f56 0x1e5c3b44be3886e 0x2f962f285568f2f 0x23825f3c1bf128d) (w 0x2c1e383847f160e 0x245c5f4c8fd1145 0x1fca5f6c55717d7 0x1c4238bef91f6)) (q (w 0x197415686f097e3 0xab413f4bf38cb2 0x1da25fac6f1054e 0xef41494bf78f32) (w 0x2fbc4444bf98756 0x1e825f7c47f000e 0x1e825fdc7ff120a 0x2ffe3118bfd959e))) (q (q (w 0x1932600c8fb1111 0xc9c1a44c038e9e 0x301e3bc8be4980b 0xa4a604c6e70cb1) (w 0x193a1d6c3ad0782 0x2c343e24c0b8432 0xf442f68621181b 0x1fee3fe87fa981f)) (q (w 0xa4a3fec32b01ad 0xd241a383e30552 0x62608c327156e 0x304e1a3810d01f6) (w 0x305648d88bf0c31 0x229a60bcacb1205 0x3ec5b048a79182 0x306607d8b8a96c3))))) (q (q (q (q (w 0x2e2a60dc32d0525 0xfbc55d4c1d821a 0x240c48b861d0f42 0x228c40388011172) (w 0x14443bc8557113e 0xfbe2ce876d0f12 0x14ca403c7890f39 0x307e3ba859f01e2)) (q (w 0x1872610c3d9081d 0x14442994c23963a 0x2ff65fe861c984b 0x2072613cb0b0c39) (w 0xed41f0481d900a 0x30a60ec84130822 0x2422615c4eb0c41 0x1d442994c2d9652))) (q (q (w 0x242444d8c2f8f42 0x215c42d88011006 0x1fd43f980069007 0x1fd63b688028fe7) (w 0x200640088970a65 0x1de42998b0117c9 0xb3420648038a22 0x55c0d1485785a6)) (q (w 0x17942f6899e9137 0x1e5e290879697cb 0x83c12a8c1b06a5 0x30ce19383449863) (w 0xcb461ac37f0ed1 0x95410782931862 0x21064028840986f 0x27f2125c24b0525)))) (q (q (q (w 0x27a44fa87db0d9a 0x30ee1e487c29873 0xa02402c80510b9 0x8c4619485d97e2) (w 0x211e423828097e3 0x30f63ce8c2d0a65 0x192a61fc7510f39 0xf7c55b4c418e9e)) (q (w 0x2226444847e9887 0xd32622c3a30525 0xa4a623c64f042a 0x1e9a624c3bb0752) (w 0x1d443d04b05960a 0x23b647788ec9897 0x5642c54c4d917a 0x31460198346989f))) (q (q (w 0x1df2629c2a9068d 0x22542984c558fa2 0x1ba432d4c578ffe 0x7440e2897498b3) (w 0x1fbc3f6800698b7 0x1fbe1ef840a8fdb 0x31764c6859f0a65 0x304e1938c491825)) (q (w 0x187262fc511180d 0x17941f74c61838a 0x83c12a8c1287df 0x1ffc4828bcc9827) (w 0x78c20547ff90e2 0xd7c6098a0298c7 0x93c4f48a2d12ea 0x279c609897098cb))))))) (q (q (q (q (q (q (w 0x31941ae836113f6 0xd844f84c13849e 0x319e196838098cb 0x31a660c8c1d0031) (w 0x31ae2f28c27180d 0x1872636c3611459 0x110432e4c6f9172 0x31ce2f2861c98e3)) (q (w 0x31be0e285a518dd 0x188263ac08d0189 0x152263bc5591616 0x17944f84c798882) (w 0x147c197876898f7 0x3f40aa80d698fb 0x1e8e3c487a298ff 0x32063ba859f1005))) (q (q (w 0x320e4f8835b1445 0x3216510835b13dd 0x307a640c0f11901 0x2cbe288859f165e) (w 0x2f665ec81d50281 0x2ff2643c0d10341 0x32263b7839d0366 0x1592645c6cd0f39)) (q (w 0xe6c3cf4c8d8a36 0xb5405846d58daa 0x324603e8146991f 0x155a649c2f507ed) (w 0xebc6224c958ea2 0x325e15483c4988b 0x32663e08b4b0e41 0x253c504856f1415)))) (q (q (q (w 0x327628d85449937 0x1f1264fc913118d 0x1e82650c5f707a2 0xf245d74ca3985a) (w 0x1e2436683510e42 0x28a437b8777064e 0x28bc5018a33144e 0x1aac3588aef0fba)) (q (w 0x18443c0877f0d0e 0x2ebe5d78720994b 0x1dfa653c35f1949 0x1d543334ca98fba) (w 0x3112656c55d1957 0x32be208840f05fe 0x1edc3b082a10689 0x328c2994cb1854e))) (q (q (w 0x1e24659c5ab1947 0xd5a65bc76d196b 0x1bdc3e04cb987be 0x32f62d585329977) (w 0x30a65fc32706a9 0x16c04c89410a0e 0x20b409c819700a2 0x228c48988fd1032)) (q (w 0x141439d4099913e 0x25042838470913f 0x193c028805b084e 0x244c40c88c70272) (w 0x156c3a28abf1222 0x17dc090877b0132 0x227a660c68b0c7a 0x1bd437b8aab0fbe))))) (q (q (q (q (w 0x5340a78b5c913f 0x654120849f1987 0x20bc132864f0c9a 0x244c43b883b118e) (w 0x1dac3e58911123a 0x18c42e08aaf0f12 0x2a8c38984b909ae 0x18f44ef8a51154a)) (q (w 0x2442662ca9b0d16 0x1dac3e5864f193e 0x14fc3de8aaf0f12 0x1cec35c846f084e) (w 0x1a2c31e825b198a 0x1c8264fca9b1522 0x2444366891311ce 0x1f7c3e48aaf1556))) (q (q (w 0x2d2c3924cc58fae 0x1ef45578abb198f 0x137c282862b1556 0x227c6628413193e) (w 0x2a443458cc1026e 0xa8411882ab0bee 0xf741498295055a 0x278455283c907b2)) (q (w 0x8540908a9b0ef6 0x262c0d680d91866 0x286419383470222 0x141435c413786be) (w 0x1f0264fc47108ea 0x32fc50c4cc1998e 0x329e653835f198b 0x2af2664c8fd122d)))) (q (q (q (w 0x280a04cc56f0132 0xa1c1f34ccb9952 0x19043404ccd8506 0x1a7c3404ccf8d26) (w 0x232a668c3550eca 0x334e3cf8bc39786 0xd7c6538cd11989 0x33163558238994f)) (q (w 0xdd461983470066 0x17fc1698ccd07ce 0x83c12d8569156e 0x30ca668c781064e) (w 0x33561938c5198a2 0x332c6548cd11445 0xd4a668cca706be 0x83c1a38c4505a6))) (q (q (w 0x158a66bc327154a 0x124c66cc5210bf2 0x336e23884ef09f2 0x294c5528029006a) (w 0x159a66eca1919ae 0x171c5a34cdf8a46 0x59c249829303e6 0x14842ff83d9022e)) (q (w 0x2adc5728c450a7a 0x94c66d85670ad2 0x83c66f8b7d008a 0x33745a3ca53154a) (w 0x335e50c812b19ae 0x19d639d86750e7d 0x29da66dc74f0f39 0xd7c6688a3119ae)))))) (q (q (q (q (q (w 0x245c55d4cd1994e 0x337645188fd19af 0x294c09b825716c9 0xc9c1ef89ad068e) (w 0xd7c50c82d3188a 0x2aba09bcaa5041e 0x104c48b87d71576 0x26445181ab11fa)) (q (w 0x4dc533856f157a 0xd1c15582a101b2 0x4843bc85f71866 0xf6462289ad0526) (w 0x83c1e482d307be 0xd7c50c8327154a 0x2f2e5e58896826f 0x32d63b680e71969))) (q (q (w 0x2c0655e8b010a65 0x28c450c8137156d 0x4de6688ca706be 0x33861d98aa91889) (w 0xa4a671c69f0ef9 0x11c2672c3a5076a 0x239c3928ce789be 0xf243e189111226)) (q (w 0x3ec00c8045156e 0x14cc21385ab12ea 0x36450f820f0a6a 0x1a3437b876d0f12) (w 0x289c355847699d3 0x1c94028863d09be 0x235447482650cd2 0x33a444a8907107a)))) (q (q (q (w 0x33a611f86f70d1a 0x289c3208231186d 0x16ac06a8c3d0d9a 0x28a412b8c130032) (w 0x83c288876d19d2 0x85466a8a2d143e 0xc9c1a380d91866 0x1e243bc87d9145e)) (q (w 0x280c3bf8aef1466 0x4dc654861106be 0x289a609cca719a2 0x1c843668ce98d56) (w 0x244448988e719d7 0x1bdc1e487c31223 0x95c3438a29156e 0x287c1078b650f02))) (q (q (w 0x15bc6094ced8f12 0x28bc3bc8ced1442 0x1dfc57787d91466 0x280c1938611068e) (w 0x329c66881371952 0x1f3c3bf4c1386be 0x1e7c59c88d299db 0x234e31e86cd0cd2)) (q (w 0x2cf259cc6ab0f01 0x1dac4694cef8fb2 0x28a437b8ce911a7 0x28bc3c48779162a) (w 0x2bbc3ec86871466 0x304c1c1877f0f02 0x184466881371952 0xd1209bcca7047e))))) (q (q (q (q (w 0x304e14383290472 0xd1a653c1f30825 0x1341aa4cd196ca 0x33ce269871099e3) (w 0x232c336825f0c99 0x242448388fd11aa 0x33d6345863d120a 0x33de380870316b9)) (q (w 0x33e612c83dd156d 0x4842fb8cdd0ab9 0x15bc1e483df135a 0x15763bc8ab70a22) (w 0x29dc2ae8cd114cd 0x111412a8455188a 0x33c44f08aa50842 0x278412d8cf9064e))) (q (q (w 0x32fc654832719e2 0xa8404c455d826e 0x4842fb81ad0556 0x29dc4d682930ef2) (w 0x11541e483df07b2 0x2d9412c8ab714ce 0x30cc42b898b01b2 0x1f5c1d98c69068e)) (q (w 0x33c465f855d155e 0x2a94193842104b6 0x157609b8ca913c2 0xd7c2ae8ca91431) (w 0x31a6320867e8abb 0x23aa58ac55d1629 0x334646b872111fa 0x8fc513866f0d9a)))) (q (q (q (w 0x1a1c5148ca50d56 0x28cc51787770dee 0x1dfc3c08aef0fb2 0x15745188b151452) (w 0x18441af8137088a 0x15761698258826f 0x2c563b38ba506a6 0x28cc34388eb19d5)) (q (w 0x28bc37b861115de 0x33a2652ca290fb2 0x23f446b86670c7a 0x1ddc3438445194a) (w 0x28a43ec8a2f0dee 0x17dc48887c0994b 0x1e243438af3132e 0x287c0078ac31223))) (q (q (w 0x8fc3344cdd9376 0x289c197863d06aa 0x287c48886ab1586 0x2bbc51986871376) (w 0x28bc37b87770c22 0x592488c8d70fb2 0x68c197832d0b06 0x7841a98bd90c66)) (q (w 0xf242ee85f7132e 0x1c943e187c109be 0x244447e88eb122e 0x1a1c4dd8a1f19ba) (w 0x18445778a330f12 0x1f6451786f70eee 0x2446668866891d7 0x1140a24bd98d9a)))))))) (q (q (q (q (q (q (q (w 0x18a45d28b1519a3 0x23ac51185690ace 0x28a44dd825b194a 0x1572475c13712a2) (w 0x159c1aa835319e2 0x50c0f6811a8abb 0x3c0048045028a 0xd541a982d304b2)) (q (w 0x1e2437b88d2994b 0x23ae475877e91a7 0x2f6631e86f717b1 0x193466ecac70e41) (w 0x23ae475878099d3 0x199a675c7dd0f05 0xf746724cf98dee 0x308267dc4110826))) (q (q (w 0xc2c180829319ca 0x1d3c3334c2199f6 0x171427c863a99fb 0x34060a7857c99ff) (w 0x232a3d2cc2d0f49 0x1ac455048cb91fa 0x1b3412f8ce89a07 0x1bdc31e8bd90ed6)) (q (w 0x34160a7817299d3 0x3302664ccc911ad 0x23bc46c4cc18f12 0x15765de855c91b3) (w 0x341e2fc85b70c69 0x2f6a684c6b114c9 0x1ddc6744d0b80e6 0x343604e8cc299d3)))) (q (q (q (w 0x343e1ce85ab15c5 0x52c04d809d10b9 0x6bc0ca8197029a 0x23ae65488ea8137) (w 0x1a12688c6cd0f3d 0x2332689c6f5088a 0xa40a048cd91de 0x2c4c47548ef828a)) (q (w 0x3456349878091d7 0xd241a38375192d 0x50407b8ab4992f 0x104255ac1f7028a) (w 0xebc62283e1059a 0x104c18483e09a2f 0x2a416f4d19881e 0x311468b83e105fe))) (q (q (w 0xd1a16fcd19075e 0xc2c1494d178ec2 0x103c20983d907ba 0x347612a83509a37) (w 0xa4a68fc4370471 0x55c1c04d2187b2 0x349621384709a47 0x62693c5230ac9)) (q (w 0x15942b480d519e2 0x34ae22a82589a53 0x4dc4b34d2d99e2 0x123c5fb413791d6) (w 0x1eda5fbc423084a 0x1edc5544d2f8db6 0xa8414986c90d86 0x33866708c330826))))) (q (q (q (q (w 0x34c653286f714bd 0x2dea699c6f70cd1 0xd341948b7b859e 0x338269ac413068e) (w 0xf741ec879b0fae 0x3dc561814499c3 0x151269cc1411a6f 0xb432e4d3b8216)) (q (w 0x34fe3b283449a7b 0x10426a0c7650691 0x146c69d4d4385a2 0x351e25a80969a8b) (w 0x330a3fdc7fb000d 0x6bc0b981750106 0xe0c1e4840e9a93 0x35361808c449a97))) (q (q (w 0x50452981f91a6d 0x34de1f488eb03f2 0x1f5c1d98ce1081d 0x1141aa4ce1955e) (w 0x354612b83549a9f 0xf74149877f1549 0x104c20883a3075e 0x355655a89409aa7)) (q (w 0x1f7c5298aab05e6 0xb840fc8d530fba 0x10441ee8c449aa7 0x354c69b4d578826) (w 0x354e57189ac9a6f 0x31a6acc507018d 0x1de46504d5b8146 0x357e1ba83e69abb)))) (q (q (q (w 0xc9c1aa8ab705a6 0x358e69b81e11ac3 0x1e826b2c3d115c5 0x2d4c3b68d678b56) (w 0x21c44838905068e 0xccc3c483d107ee 0x28c41cb89ad064e 0x6ac69b8d63120b)) (q (w 0x358e0f6898b03c2 0x34e26b4c2350691 0xd426b1ca531ac6 0xb4c1aa4d6b85ae) (w 0xfda6b6c327156e 0x2322576c6f715da 0x35b4149457b8af6 0x35be1de83ab1193))) (q (q (w 0x35c66b18aaf154a 0x23226b9cccd156d 0x1b6c3db88c98f2a 0xc9c1a28d730472) (w 0x189426e84929ae7 0x1ee42e285b50c56 0x1241f3870f06fe 0xd546b68cf104ae)) (q (w 0x1f22315c327156e 0x18aa387c7211696 0x294c552825b1ae6 0x35c41a3810715ba) (w 0x34dc1938a5303c2 0x294c69c8d63155e 0x18ac1778d548c57 0x18ae69b8a3114a6)))))) (q (q (q (q (q (w 0xd2269cc63d0cd1 0xbc45764c5398a6 0x17dc1e88aec9aab 0x18ae3bf862a9ac7) (w 0x8fc6b8c3c906ad 0xd1a6bac7c91ae7 0xc9c0a081e11ac2 0x11431481449aef)) (q (w 0x41c56e8d291af3 0x1bdc346870e9a53 0x1f4c3dd8aab0d96 0x17dc482837f155e) (w 0x18b44d68d6107ce 0x95c0a28af31536 0xd546b683c9008a 0x71c56e8327156e))) (q (q (w 0xbbc6bb81031316 0x28c45298ab51282 0x34a41aa462d8ef2 0x18b453b8d77064e) (w 0x18b63158d3714a6 0x1c3e17882ef127d 0x3592482cb1304b1 0x2ad61cb85ab0eda)) (q (w 0x35846668cc50689 0x1e0456e804515e6 0x41c55b832706aa 0x2fda56ec25b1aee) (w 0x292c2118425186a 0xc9c69b8ab715ba 0x18ae316862b0f9e 0xfdc316c87710e9)))) (q (q (q (w 0xf441fb4875923a 0x2b761e483509497 0xf941ab82d5034d 0x2fde166835685ab) (w 0x17dc6508beb0ab5 0xc5a61ac7790f12 0x30446b04cc58542 0x34a619383471ada)) (q (w 0x151269bc2ad0f79 0x2ab268fc3491a3e 0x34e26bbc94305e6 0x11da44fc89f1632) (w 0x356258cc5050d36 0x2aac179894103f6 0xb8444f8a9b1632 0x25041798aaa913f))) (q (q (w 0x102c20681fb0fbe 0x12405f4d7b85c2 0x7944828d7d808a 0x1f6451782f3125a) (w 0xabc170825b0efe 0xdd45fc8c49078a 0xc9c1aa8ab71ac2 0x30a482ca2d1ada)) (q (w 0x8e402280490556 0x2c4c355850704b2 0x1f6451782f3125a 0xb8412d877f0f02) (w 0xd1466a8d6d06aa 0xc9c3158137120a 0x3543b449059462 0x15bc2888cb69aff))))) (q (q (q (q (w 0x35b46224d8181ce 0x335c6704d83954a 0x26445181ab11fa 0x17dc3bc856f157a) (w 0xd14155834701b2 0x1da204cc3270242 0x327c44f853d0f0e 0x95c3218a9104b6)) (q (w 0x2d940228cf10092 0xab4118809914ce 0x1de42fb8347068a 0xf24529832705c2) (w 0xf6414983df135a 0x2665528d7b07ba 0xd1c1a28033168d 0xf7419383551a5a))) (q (q (w 0x26453b825b1af6 0x360c4b3832706aa 0x98413189051952 0x259204cc62b026e) (w 0x18ac4b382f119de 0x45a09bc09906c2 0x259a131c00f0012 0xd84315889f8efe)) (q (w 0x33a458f48a38132 0x2c4c3c0895f0d0e 0x1f644b287cf12d2 0x23f446b490592ce) (w 0x18ac48288a291af 0x26609b809906c2 0x2644dd8ca913c1 0x40c3e783c4826f)))) (q (q (q (w 0x252c1a283490efe 0x4dc1f4836113c2 0xa14108820d051e 0x17042a140998132) (w 0xf745fb8410826f 0x18ae07c8ac2850b 0xa4a451c0450031 0x62482c3b7074e)) (q (w 0x1d9c1978567008e 0x51447788a29587 0xd4c1ab832f1147 0x1146958cde968f) (w 0xd4c1aa83dd1146 0x2d960a288ef1586 0x2fde3ba80f11979 0xf1e141828b078d))) (q (q (w 0x354a5eecbdd1315 0xd4c64fc3c907be 0x149c2d5811b065e 0x1dbc672898b0706) (w 0x2a941428905155e 0x7e447781411432 0x18ae3158a6699af 0x294c0a0814519ae)) (q (w 0x28641ad8a3103f2 0x14445804cd78132 0x5d4040809a9603 0x26e0d78827105a) (w 0x109c548869508dd 0x225c13285370432 0x330a41fc775107e 0x5ac04e80bb09d2))))))) (q (q (q (q (q (q (w 0x20b404d8195032e 0x11ba04dc1af101e 0x20fc29b8687084e 0xb2a04ec775112e) (w 0x63c0428cc30dfe 0x2ee0d7817302ea 0x2fba0b5c78f1a01 0x1a54548842d0852)) (q (w 0x2944551842708de 0x1904548418f93be 0x994343868f0cfa 0x14dc44a8907107a) (w 0x2ec19d816b031e 0x2134457809b024e 0x135c04e88fd104e 0x1144277823f0c72))) (q (q (w 0xcbc25c8355194a 0x124c3ba85110196 0x16d4533811b1316 0x16342e085c90b8a) (w 0x294c551825b0f7a 0xf2417089df14a2 0x26b42fb8d1b1556 0x2504153829507be)) (q (w 0x103c1ec82930612 0x335c2098aa5050a 0x1440a080d911de 0xd6c51881f9028a) (w 0x343a04dc0991432 0x2ee5ee809d8ede 0x26b404d8aaf14a6 0x335c20783c907be)))) (q (q (q (w 0x28641ad8a3103f2 0x5040a2862b0132 0xd6c51881f914a6 0x2ea04dc0991432) (w 0x18ac5298b470792 0x5145a383df135a 0x1f5c5578a530282 0xd6c51881f90136)) (q (w 0x29da04dc0991432 0x28c40fc809b16ca 0x96c5298a1906b6 0x2c141fb409b8132) (w 0x1dfc04d40bb8d9a 0x24b41798a2e8197 0x63e1ad88eb02d7 0xf443c488751941))) (q (q (w 0x1c3c1cb82cb8ef2 0x280c4ca89731436 0x32c3e787d9031e 0x7840f681f703f2) (w 0x63e04d80990356 0x28bc1798bd11259 0x18ae0788cb689d3 0x2aea407c877105d)) (q (w 0x13a4475482797a6 0x33a4507482d86b6 0x26458986ab1422 0x285c3c082f10d0e) (w 0x1f7404c8a031436 0x26c06587d90f9e 0x32c3ee87d9105a 0x3292065c09b031e))))) (q (q (q (q (w 0x2e9428d87810cee 0x63e2b485650ece 0x35466f867b186d 0xb4c451804504b2) (w 0x2d1c5618ccd06aa 0x18a40a0814511de 0x282c3bf818f0bfe 0x26412d8a07142a)) (q (w 0x13a233dc0cb0136 0x1dfc0c787d90c52 0x19ec1ad8c8311d6 0x32c04d809904b6) (w 0x259a04dc09b1952 0x63e50c80cb86be 0x63c4a783611995 0x2542274c0990136))) (q (q (w 0x13a41ad835f1952 0x2ef404c809b031e 0x26e22c8b188133 0x11c2274c7891941) (w 0x300443d467b888a 0x346a416c43108fe 0x197a417cd571a9a 0x1b0c3db483d8eba)) (q (w 0x103c1a38d350ec2 0x17dc55d483f8766 0xc41558238909b 0x22560248c8e90eb) (w 0x1e6243ac20d10e9 0x1b1438947998d92 0x117e210845e8e27 0x110a321c4250c85)))) (q (q (q (w 0x83c12c4443883e 0x1c46362871084b3 0x1bc2377c6c30ddd 0x1b0c37946f18d86) (w 0x8e610682388de7 0x8ea11bc20d046d 0x83411e423b841a 0x225e1068b7a847b)) (q (w 0x2b22362c6c519e5 0x81c12248a38206 0xc961048324848b 0x112a218c4170861) (w 0x1064226444b8832 0x8861028220889b 0x1c1a217c417085d 0x1afc31f47078d7a))) (q (q (w 0x22be0358bb08c7f 0x2b5a475c56d18bd 0x1dec55848fd8eee 0x2ac63b68cbc94a7) (w 0x32c2274c77909d1 0x1de44264ac3877a 0x2b2620f8bb2909b 0xfba401c56d1005)) (q (w 0x1b0c5fa43ef8ada 0xa3e1478c12960b 0x346258cc56d165d 0x1a245ec4b2f83c6) (w 0x234e34488d2968f 0x2e22569c76b15a5 0x16946444b658842 0x2e263b68c3c96f7)))))) (q (q (q (q (q (w 0x358a05dc76b0175 0x1ddc6aa4bb18ef6 0x2bb63bb8aec9767 0xb7a5e9c6bd19ed) (w 0x35b460842df83c6 0x29e00980a697b3 0x1a3fcc7f9000d 0x1fdc00347f18fe2)) (q (w 0x1fde40880ce800f 0xa02067c813019d 0x211414048119086 0xc9642883248503) (w 0x11fa1b9c86106e5 0x221c23f4813910a 0x2116445847e9087 0x11fa428c88d08fd))) (q (q (w 0x22ac2be447f911e 0x2216456857c90c3 0x18fa2bec8b10af9 0x23d43ad463f918a) (w 0x222e47c875a910f 0x20aa3adc8f70eb5 0x244c430482b9226 0x1fde48387f690c3)) (q (w 0x221a442c9071109 0x23042be4887920e 0x20a643b88288afb 0xdca067c877019d) (w 0x23fc408437390ee 0x204e47f88129023 0xa023f8c9010fe1 0x240442142819202)))) (q (q (q (w 0x202647d88089087 0x20da419c8fb1065 0x23ec43d483791f6 0x21ee47d888090ef) (w 0x18fa192c8fb0649 0x238c003463f91f6 0x21164718844800f 0x2082406c8b71019)) (q (w 0x22dc3fc4821916e 0x214645b88508ff3 0x219241cc86d1071 0x21b4405486590da) (w 0x217e436885e9017 0x62244c4890031 0x107c00c44238846 0x21b64de8018883f))) (q (q (w 0x62440ca490031 0x108400c4415882a 0x109621280188843 0x62241c4830031) (w 0x27b400c448f891e 0x223e5218018911b 0x62455ca370031 0x295c00c48ad943e)) (q (w 0x22de52780189163 0x62460ca3b0031 0x28fc00c48c592aa 0x23d6503801891c7) (w 0x6247bc9310031 0x5c249401992f2 0x23e64e08492802f 0x124a006c00d0925))))) (q (q (q (q (w 0x276447c40138026 0x190e10986428927 0x2202436c20310d9 0x26fc20a488193ae) (w 0x10961098424882b 0x223231fc20b0c7d 0x2744447488d9366 0x22ae4e288aa911f)) (q (w 0x22c2456c9bb1159 0x277445b48b193ca 0x23064e488c0916f 0x238a462c94b1189) (w 0x26dc47a48e3939a 0x23de49388f691eb 0xd5a00cc96f0031 0x15b464048f99862))) (q (q (w 0x23fe3bb8b4691f7 0x303a469c77711a5 0x1ddc5a44901837e 0x29e00480a6920f) (w 0x108a04dc0690135 0x150c2a4851f0872 0x10dc23c49138b82 0x8e2493c5050d4e)) (q (w 0x24c61a48c530056 0x34009801716f9 0x10ec23c4955954a 0x34424b7c6a70a0a) (w 0x35d469c49798ed6 0x1ee24e0c6f7137b 0x1d7c4e8c6ef0562 0x2b6c2a18549095a)))) (q (q (q (w 0xb3c18d49d78b82 0x8ac19583488637 0x27b6213854493bb 0x281e07c81091119) (w 0x287e28286b508ed 0x1aec14e849f16b9 0x284214ec64d0c9e 0xd2251bca170dee)) (q (w 0x28fe1938a3b8452 0x290e1c9839712e5 0x29265d2824d0845 0x18c24e8c9d10f69) (w 0x12b44e84a4f89ea 0x34340cb4a578a82 0x2d1e0cb809f032a 0x34825a4c8cd0c99))) (q (q (w 0x104c20782ff0612 0x2fd61ee841097bb 0x30065ee890505fe 0xd12607c57314cd) (w 0xa3e14783290066 0x103c56182cf0526 0x10ba608c83f0826 0x21d40c34c1390f2)) (q (w 0x336c3264c31869a 0x30f63b58ac5159a 0x317e28a851317dd 0x14bc06c8755188d) (w 0x2c6c56287710a62 0x30461d98c10988f 0xd1c01982ad0471 0x1ef43dc8761068a))))))))) (q (q (q (q (q (q (q (q (w 0xca414783469903 0xc2417f82929913 0x32861e4840a991f 0x11fa652c5e11745) (w 0x1c7a658c4e109ca 0x1d7c2b34cbd8d9e 0x1aec35e87209997 0xcac29180d699af)) (q (w 0x55607d815519b7 0x27845528c8f1281 0x33a6586861c99c3 0x33ce2c785e1194a) (w 0x26b267bc3df06a5 0x1a3c5484d019886 0x343e2c7852e9a1b 0x163c688c5e10c39))) (q (q (w 0x2b7c55f85329a33 0x187445d88b91636 0x34ae3ca87b89a43 0x8e2688c5931a21) (w 0x75c4ba4d2d8542 0x1bdc69c4d35925a 0x354e22984709a9b 0x25526aac5cb1661)) (q (w 0x199a6abc6050c06 0x2a6c31e86f70eee 0x22b26b1c44508aa 0x35d60068013002e) (w 0x22e045806f0191 0xf5a6adc0651ab5 0x18f467c4d7b8f22 0x360e27980c899f3)))) (q (q (q (w 0x2fe051808d017d 0x273a6c2c3d30f89 0x361e102820b0c9a 0x192a6c4cadf1031) (w 0x290452a8d8b8d9a 0x2a9a6c6c417083a 0x363e35d86c10f3e 0x29746c8c78912f1)) (q (w 0x218c1d04d9394d2 0x36563f0841290c7 0x365e366859d1879 0x1e826ccc6050ad1) (w 0x356c5be4d9b8f1a 0x1b34403408b8116 0x105c29748078ed6 0xaf43e44d5b8836))) (q (q (w 0x204c4484d9d8576 0x1fec43e44ed89da 0x224620b8023085e 0x211a6cfc6bf0c99) (w 0x366a192c36d064a 0xae469c436d870e 0x131c3334d9b857a 0xec44c644c78986)) (q (w 0xecc5bb4da18766 0x369631e864a9b47 0x1f026d3c3b31865 0x192a6d4c6c10d7a) (w 0x115433e4dab8942 0x367e35d8d9e9b5b 0xa6636c82990f3d 0x107a6d7cc410f3d))))) (q (q (q (q (w 0x17b430e4db1806e 0x36d628d83709b67 0x36c26dbc3c90f89 0x17742b44db1841a) (w 0x35d65168d749b73 0x175a6ddc7670ac9 0xa4a6dec5450956 0x5c2104dbf9912)) (q (w 0x239647287069b83 0xb8e17182e91091 0xba638582550cfd 0x5c00680131181) (w 0xf742064dc394e6 0x371e1ef840c9b8b 0x1f143e387770e0d 0x22e0eb808a8e0f))) (q (q (w 0x347a6e4c3831799 0x2b9c19580ff18a6 0xf2c3c887069a3f 0x1c1e4218b5d11c2) (w 0x1f1a470cbf91b7d 0x2b7c3e3c7c90e92 0x36fe3ca87ba8f93 0x15a26e5ccc90f8d)) (q (w 0x4445bb4dcd9aae 0x2f0c3254dcf8762 0x1b5c24b879d1ba3 0x115423b44978ed6) (w 0x13ec4aa46d78d36 0x2e044aa4dd389e2 0x1e641bc8c889703 0x37563ca87b686f3)))) (q (q (q (w 0x26ba674cce91575 0x335411c4dd78bda 0x1b8c3db4dd99866 0x2ff26edc29317f2) (w 0x377e2f68ddd8f12 0x2adc6b08ccd1bb1 0x37860098db09ac3 0x378e2f485e110a1)) (q (w 0x37962f485e11111 0x379e2cf80e71a41 0x22e2687c5131a1d 0x23cc44947c98f92) (w 0x37ae11f83549bd3 0x31126f6c6cd0e4d 0x2cbc16f8caf05b6 0x167430e42df83c6))) (q (q (w 0xc2c18082929bdf 0x84410683449be3 0x37d60be81169be7 0x626fbc8bb0c35) (w 0x37026fcc1110226 0x10826e0c44f08ae 0x313430f4dfb81fe 0x2b9a6ffc7271bfb)) (q (w 0x1e2c3ce4e018a36 0x381622a85689c07 0x181622786050ac5 0x381e5bc844308e9) (w 0x11da6fcc0ff1bf1 0x190a704c0650a12 0xb42374e0b8d8e 0x3fc2a24e0d88ee)))))) (q (q (q (q (q (w 0x38465de8b149c1f 0x1874709cb1d0a65 0x30cc1df81169c2b 0x383c2104e17980a) (w 0x380428d845708c2 0x34e412e87209c33 0x1f0270dc8ed0c9a 0x1ddc586c61d161a)) (q (w 0x110c2384e1d8dee 0x388621180451c3f 0xd1a711c3e51a39 0x1c42712c1111892) (w 0x38642b14e27899e 0x131c3104e198a36 0x38a6020844a898f 0x38ae25f84bb0ccd))) (q (q (w 0x9c06244c7898e 0x91c1a84e2d818e 0x10b407585309c5f 0x38ce1c9879e9c63) (w 0x17562ed84850ba9 0x15122edc1031715 0x16945684e35886e 0x1f6c3c14e37838a)) (q (w 0x1bdc4fe8e398d62 0x31c01380969c77 0x13bc31c4027818a 0x2baa71fc6011c7b) (w 0x2c2720c6f70f12 0x2c60d181a105b2 0x13e400b8e438bf6 0x122c7214e4589de)))) (q (q (q (w 0x18cc3e785d89c87 0x176600b86011c7e 0x2bb4723cb1313ed 0x27f417a81c70722) (w 0xf7c4f44e4999de 0x17741a983c91c92 0x390c2ec84810162 0x3dc722897113ce)) (q (w 0x24a406880d301ea 0x1a403c888d140e 0x27ec4778141028a 0x1bdc3c48c988bb3) (w 0xfcc3904c998eee 0x1aac4fa86cd12f2 0x246447687810d0e 0xf4447e8915159a))) (q (q (w 0x1e2458989f70dee 0x1f3c50087dd13d2 0x264c3bf8cef13fa 0x60404b45d98bb2) (w 0x31c152802f0966 0x134422f402f8182 0x1b343c48bae8967 0x390e034888c975f)) (q (w 0x39160a0814501ee 0x5040a280f51c85 0x115466f4e499a16 0x2744f8855d1c97) (w 0x281c19780d513de 0x5040a28069111a 0x276724897111de 0x39360398107028d))))) (q (q (q (q (w 0x17dc5804e459c8a 0x17662ec89fe9c9f 0x23f43e787891401 0xfdc4378adf0efe) (w 0x27f458989f707a2 0xbd4500839719de 0x394667789fd19da 0x1ed25cdc6251735)) (q (w 0x39444ff4e538fa6 0x264c4b8892913d2 0x7840f681f703f2 0xd4a2ecc5d90356) (w 0xc9c3ca8d6d07ce 0x3956022888c9ca3 0x2fd272bc6db0f69 0x346c1d389051be2))) (q (q (w 0x396648d87c69a37 0x103a72dcb910a6d 0xcbc72a4e5d87be 0x397e477835306ae) (w 0x512730c02b18e1 0x5045038e6380d2 0x151423587809ccb 0x2b3c30f4e678286)) (q (w 0xe7427587a11cd3 0x28044fe876f0f12 0x1f443ed89711252 0x39ae0d581eb03ea) (w 0x39b61aa80450285 0x399c3b3851f111a 0x39be2f689929ccf 0x31ec738c5dd1919)))) (q (q (q (w 0x1e9a739c5d913e6 0x1dcc1c986cd1ba2 0x39d603981429ba3 0x39de30e8b0b0ab5) (w 0x39e645288d919f1 0x2702733ce751ccd 0x22e44e0cba115be 0xf34173857a9ceb)) (q (w 0x8400f8cc30c9e 0x52c23f87fb010e 0x27044114087829e 0x5d40438172879b) (w 0x24a40ee8993079a 0x187c27584e509c2 0x1dec3b9863d1cea 0x1aac4fb89fd13ea))) (q (q (w 0x2e144f8869f0d62 0x27a41c887810d0e 0x27e44f589b11cd6 0x3640d585d913e6) (w 0x25c4503803b1cca 0x187a043ce67020a 0x27d43bd83cd9cea 0x1aac4fb84df13fa)) (q (w 0x33c412b84710d62 0x1e044f88687174a 0x21c3b3851b0a7a 0x6ac2ec89f30efe) (w 0x399c5038e650276 0x2e84223866e810f 0xf3c1e588e716ba 0xbd42758aed0e4a))))))) (q (q (q (q (q (q (w 0x27d229ec6f70eee 0x245c35588d71a72 0x1bdc3bb86870f8e 0x24a414a853c8af7) (w 0x264c19681dd0526 0x15ec1e483d106a6 0x26c44fd823f04a6 0x6ac4d989f913d6)) (q (w 0x5341b9453d8d0e 0x20d44c982810f22 0x2474494824503ba 0x15ec17a82e705da) (w 0xf2418e8aed0f8e 0x26c429e835706aa 0x1bdc01d81ab13f2 0x14f628d8b8486e7))) (q (q (w 0x27c41b9869f13ed 0x27a44fe83910a7a 0x1e043bf87d10f9a 0x164c500897113e6) (w 0x27cc04385a30b4a 0x25c45038e650bb2 0x21e7398e67020a 0xd021b9c4390a91)) (q (w 0x1e245bd457b81b2 0x94c1ab48238bda 0x1e245fd8914906b 0x27062d2839d1576) (w 0x2ff2043c08713fd 0x1dd45fb839d0ea2 0x167430e88bb1636 0x2dee72f8144940f)))) (q (q (q (w 0x39ba72fc0d90281 0x346a732cb7b03be 0x7d45e84d1b8faa 0x39ce03681469ccf) (w 0x39aa73dc1ab16f5 0x16743bf8b7b1cca 0x39ae3e8877e9ccb 0x27fc7328e7d9402)) (q (w 0x21c4f785d913e6 0x1dfc201809c9ccb 0x264c1e48e6b1402 0x348204ece6507be) (w 0x39964b880f10b3e 0x1dfa04ec09d13fd 0xbd45254e7f8f9a 0x202e4058cb09497))) (q (q (w 0x266c0b98089029e 0x1e40a281e912e2 0xcfc10e84eb1252 0x232c45f864d0c3e) (w 0x243c484890d1052 0x37443d38429085a 0x27d44fe863d0d9a 0x1a7c35586b113ee)) (q (w 0x16741c987810d0e 0x27bc3ba89f913d6 0x27cc0df89ff010e 0xcfe04e89e90bb2) (w 0x24a23d3cba50acd 0x25c42758e4903d2 0x14442b68c1f0c42 0x111411f87a713e2))))) (q (q (q (q (w 0x235c45f8cf91a72 0x245448b891b1636 0xf443bb86f70f8e 0x1a7c35589f713ea) (w 0x39fc3c089fd0d0e 0x21c4f7833f1402 0x17644f981bf13fe 0x27cc2f6809d13d2)) (q (w 0x13ac1e6433f8bb2 0x24a44fa89fd0b3e 0x1aac34386b112e2 0x1e043bb81d503ba) (w 0xf942ee8e7b16f6 0x27dc58a82590aca 0xf364d98bc7009a 0x66c4778e550289))) (q (q (w 0x337c2b3876706a6 0x22321e6c3cd0ad2 0x66c4778145008e 0xd541ab8565065e) (w 0xf361e687a7174a 0x1dd40d581d51cc9 0x23bc721814496f7 0x31ec19783c916f6)) (q (w 0x27c42b6835506ae 0xf246904b7b879a 0x25c41a9859f0396 0x36444680f501a6) (w 0x23bc0a28141008a 0x37464f8856d18f6 0x2c6c45d8c7b0c39 0x7544b8859f183e)))) (q (q (q (w 0x15b45bd8dd10356 0x264c1e689f10a22 0x2744f489ff067e 0x27bc3ba85d913e6) (w 0x13ac3934087810e 0xcfe0348422813b 0x40c1e6c1eb0281 0x27c4233856696f7)) (q (w 0x34a26e8c9ef0ada 0x40c5bd89b313f6 0x502721c08713ce 0x7740a04e4983d2) (w 0x39960ee81449cab 0x1bdc3e34e7b80c2 0x3a0e1e885ed1d03 0x15f2742c8b915be))) (q (q (w 0x210c3c78513029e 0x34e4020844b10fe 0x138427288d719f2 0x3a0c30f89171236) (w 0x3a142f687770dee 0x1a7c35889f713fa 0x27ac2a587810d0e 0x27d40e5859f13f2)) (q (w 0x27cc72189711672 0x27f2225c9ef0bb2 0x1a7c35889f71d0a 0x15b42f3861d0f02) (w 0x72c2cf844b13e2 0x17644f98e4312e2 0x3dc446444b93de 0x264c73d8e55020e)))))) (q (q (q (q (q (w 0x21c4f389290896 0x1dc459c89f48897 0x177459b4e5593de 0x1c9447888bf0c3e) (w 0x27dc17a84eb0dee 0x1a1c35889fd0d3e 0x72c4f7859f0f02 0x3a1608380f7111a)) (q (w 0x14cc58d88bb18e5 0x3a144f885110ada 0x72c4f7859f01b2 0x3a16358878098e7) (w 0x1aac6e887671261 0x27da6e8c7810286 0x1a1c392869f0dee 0xbd431188bd11da))) (q (q (w 0x27f46e8878109d6 0x27bc2cf8c731d0a 0x25c42ec89f30396 0x112c04389e71c86) (w 0x50a225c9ff1caa 0x13ac7204c7380d2 0x27dc0fa8c391252 0x1a1c34f8e450d56)) (q (w 0x1e044f487db13fa 0x27bc2cf876d0efe 0x112c4f489ff1cfa 0x17644f98e4312e2) (w 0x2dda225c08713ce 0x195411c45d98216 0x1d4473b4dd1806e 0x31cc4464e4197fa)))) (q (q (q (w 0x42c4d98ae71a3e 0x390e04389e70896 0x31cc446802b0285 0x390c3b3851f0692) (w 0x21c4f3844b0216 0x112e6a0865c810f 0x10c2639c4df08e5 0x8e2218c7ed10f2)) (q (w 0x2340644d4198a6 0x391626a80b49c87 0x1eea72acb1b183d 0x1e445ae4e878dd2) (w 0x1f1c3e284c50dfe 0x3a265658adf0aae 0x31a1dac3b50815 0x19fa745c0a909be))) (q (q (w 0x1882746c67d178e 0xd4a747c1bf0bce 0x2b2c2ad4e9187ca 0x39ce0808e729d27) (w 0x37ba74ac7791575 0x1ac43f34def8ae6 0x184474bc7810efe 0x3a663cd89ff07d2)) (q (w 0x3a526b5c2db1ad5 0x146c2b34e9b95be 0x25c407d888c9d3b 0x3a863bd8abc9d3f) (w 0x27ec1938d6f068d 0x279c4d98e991402 0x35be043894d06ba 0x3a8e08980ff1119))))) (q (q (q (q (w 0xd54752cb1304b1 0xd744f383271ada 0x3a9e043894d13fe 0x2d62667c257199d) (w 0x2adc1e48d210eee 0x27dc30e88b915be 0x3aa61938cf1199e 0x14541e783cb10b9)) (q (w 0x1dc414a85331a42 0x3aa44fa8dd91c62 0x26c430e88bb1636 0xec0e889f913d6) (w 0x385c1a180d90ae6 0x27fc74c8a010a4e 0x279c753800f0012 0x1456043894d06ba))) (q (q (w 0x1a2447e8cc90cd1 0x27dc31e87770dee 0x1e1c1aa823f04ae 0xab43e687bb13fa) (w 0xc9c4fa8dd91902 0x188242ecab70792 0x3a0c48d88bf18e6 0x194c36d865713fa)) (q (w 0xdfc1f187bb1326 0x35b41aa8293008a 0x26cc118832719e2 0x217466789f713f6) (w 0x7441a185150b1a 0x15cc55b832719e2 0xd744f385271c2e 0x25344ff8e991402)))) (q (q (q (w 0x3a9c0078009010e 0x1d4474945159ade 0x1de431089011172 0x1e0432987ba9c2f) (w 0x2174118829306fe 0x27ec6b68bf91866 0x2adc74c8a011366 0xd744f389ff1d4e)) (q (w 0x190a42ec087129a 0x1da41aa86510ce6 0x1dfc3d887ab1866 0x35bc42e853b0f02) (w 0x3a64500851513de 0xd744f3832713f6 0x1456043894d13fe 0x14ee36584df0e75))) (q (q (w 0xe961d28c8f1851 0x3a32321cc0d0c39 0x27da328c6930c82 0x1f6c4fe86f71a2a) (w 0x2c34568877f1872 0x14544f489ff0f12 0x1dfc68a8c388ce7 0x2b44339877713ee)) (q (w 0x19ce3c489ff0a2a 0x1bd43288e3b13ed 0x1d043b58b0d13ea 0x14544f487890ce6) (w 0x14544f48e7d13fe 0x1bf43e0467393fe 0x217658b86668f57 0x1ddc65d4b178ab2)))))))) (q (q (q (q (q (q (q (w 0x32ee3bf89fe981b 0x345631e876b1b15 0xcec11088331111 0x25e414c84c7004a) (w 0x235c45f864d0c96 0x245c48d8ac5159a 0x1ddc37b87c1122a 0x27dc3b5863d1932)) (q (w 0x1aac34f89f51872 0x16442d087810d0e 0x1f6c50089fd0f12 0x27ac3398cbb0fa2) (w 0x27fc28a89e913f2 0x1e7430a871e8533 0x245448c8acd11da 0x1dac3bb86f70f82))) (q (q (w 0x30e44fe89f70f12 0x1ac434f8a0113ea 0x1dfc73586870d56 0x27fc28a89e90f02) (w 0x2b7c6068e46898f 0x1e2430b879d1206 0x30345a5871e8ce7 0x1a7c4fb88338dee)) (q (w 0x1e2433987810d0e 0xa644fa8c390ed6 0x28043ed89fd098e 0x27fc28a89e90fa2) (w 0x2d2e28d85408ce7 0x19ca61cc7791601 0x2cba339c9ff1672 0x7144b88673074a)))) (q (q (q (w 0x6e44c981cf1252 0x21c4a684c70532 0x14544f489fb1366 0xc9c67885688533) (w 0x2ac43b68bca874b 0x2fe44b88a010b4a 0x223466a822f0706 0x15cc2b5850f01aa)) (q (w 0x3a8c12c89ef178e 0x3641f18293074a 0x34a46b68ab706aa 0xc9c63d85ed1326) (w 0x27a41ae89e713fe 0x21c4a689b313f6 0x102a1d2c2990bba 0x39ba263c1e3191e))) (q (q (w 0x36ec1a9451587be 0x177428a8c7b0ad7 0x150214cc3a50532 0x2e8465643a5886e) (w 0x32a44ff45159596 0x393a339c29913e6 0xf6444b49298242 0x17043de49719866)) (q (w 0x26ce282873e9327 0x3002597ccc90f85 0xeec5f84bc783f6 0xd7455b89e69797) (w 0x21c4a6867313d2 0x31ee0868d689803 0x3582656cb3913fd 0xc9c67885690bfe))))) (q (q (q (q (w 0x234c1f988fe9adf 0x27f411f825713ee 0x32ec3e78a010fb2 0x27cc33989e913fe) (w 0xd5465689f50532 0x27a41ae89e7064e 0x23fe043894d0ce6 0x240c56f88fd1c8d)) (q (w 0x28043c487d913fa 0x27cc4ff8cbb0f9e 0x27de60083c90532 0xe5c66a8e9f068d) (w 0xd744f383270706 0x27fc65d87cf1402 0x21c4a6867313d2 0x21e47f829913e6))) (q (q (w 0x1b3404389f70f3d 0x1e2465689f50ed6 0x1f643e789fd1402 0xa644f989ff1976) (w 0x18f4344864c810f 0x19ce28b8e768533 0xd5247fc5910bbe 0xdf444b49f5849e)) (q (w 0x150a4fbc413081e 0x2f6a4fec541006a 0xcac6d84bdb80e2 0x14c2600c34d068e) (w 0x1942656c0e70b3e 0x72c30e46518dea 0x32ee2b685e50b3e 0x356e3b685ab1ab5)))) (q (q (q (w 0x18c26c5c1bd1855 0x43c1b94dbb8a0a 0x38c621b8a4086e7 0x18ca71dc4510cf9) (w 0x1052723c5fd09de 0x23ca727c017001a 0xab411b4e6f8f12 0x3a360ef81409cfb)) (q (w 0x1ee2749c07d0285 0x27dc1a64e998772 0x24c37582b493ef 0x3a8e1db87b69d3f) (w 0x302e20e84171815 0x159a753c71b0f8d 0x32b2754c56509a2 0x12ac2a24cad8ae6))) (q (q (w 0x36f42a14eab8a86 0x3ab666486669b7b 0x107420c86f711fa 0x29043b58d8c9d5f) (w 0x3ace1e484109d63 0x106437b8ead1819 0x231a756c789083a 0x12b43774bb5976a)) (q (w 0x3abe3468eae9d6b 0x2b1e3258ac70e3d 0x15243b387b1068d 0x355275bc10b1a76) (w 0x73c6154eb98a36 0x3af60828b749d77 0x11e275fc3e10815 0x1d7c3dc4ec189e2)))))) (q (q (q (q (q (w 0x3b160d5861c9d87 0x11d2763c1b90c39 0xe744bb4ec988b2 0x13e43194ecb820a) (w 0x3b3e21b85489d9b 0x3dc66d4ed18216 0x3b4e28f854299b7 0x3752727c0131c9d)) (q (w 0x291c7274dd58db6 0x3b5615986f09c9f 0x197276bc51f1c69 0x1f5c5b54ed98c82) (w 0x17e42fe8e4e9db7 0x3b7e03e84769dbb 0x11c2770c75f0f69 0x7843074ee380e6))) (q (q (w 0x3b9e3448cf89dcb 0x1052774c2b10de1 0x1acc3c14eeb81f2 0x3ac452a4eed8fb2) (w 0x3bbe1508c589d63 0x1c92605c7731815 0x2e843364ef185e2 0x25dc08181409de7)) (q (w 0x3bde58787c69deb 0x24c2775c1091dd5 0x414425493180fa 0x1cfc26787369df3) (w 0x1a9c21b846e9df7 0x11da77ec44f09e2 0x13342384eff88a2 0x3c0e2b480691e03)))) (q (q (q (w 0x60a782c5e70c39 0x212a783c1eb0206 0x10dc5a54f098216 0x3c2e0cd860a9697) (w 0xcbc29183710ab9 0x3c3e29085649e1b 0x196276ece4f1dba 0xcbc1aa4f118ec6)) (q (w 0x197473e86589e27 0x11e278ac7631cfb 0x93c13d4f178a0a 0x3c6e07c8ed69e33) (w 0x2944355878114a1 0x3c7e3bc8a389e3b 0x1de46038e791489 0x106c20c87810d3e))) (q (q (w 0x1b1273cc56d1482 0x1e026b5cb231ad6 0x3c8e73c8f218d0e 0x27ac75b8c0b1409) (w 0x23545a88a55158a 0x290420c8cf91d5a 0x17943bc86870efe 0x3c747918a350f02)) (q (w 0x3ab634f8a4499f3 0x33e6528878119f2 0x33e45268e8514a1 0x2e14775854499f3) (w 0x3c8e67c8a390a36 0x182a792c57f0c15 0x115c238819b099a 0x14840348e63166e))))) (q (q (q (q (w 0x1a7c5a8855d04b2 0x3c9e3c082d3069e 0x396a794cbb51815 0x302c4bb88cf0b3e) (w 0x281420a80d90202 0x119c193832f0286 0x106c2b38b850aba 0x27ac3438771082e)) (q (w 0x2e9479383529817 0x2c4c5a88c0b0ece 0x3c7452086110f02 0x28d467c8a3914a2) (w 0x40c6944c0b9e46 0xe4c1cb8a0512ee 0x3ac4466890b12f2 0x1a1c5268a1d0f12))) (q (q (w 0x1dfc3c087d90fba 0x3c745208a47137e 0x302c51e8ced14aa 0x78477a8a049817) (w 0x25e44cc8393072e 0x233456f890b09d2 0x28743c48eb1118e 0x1f643ee8687149a)) (q (w 0x3c74520877f0f02 0x25da67ccced14aa 0x2bca72dc14103da 0x302c5284ef580fa) (w 0x3bae0268eea9817 0xd2278ec5c10a81 0xd40a14f238216 0x118c0a1402d805a)))) (q (q (q (w 0x11402387a688c7 0x3cae242860a9e4f 0x3cb666f84610f01 0x38841a984811e15) (w 0x1d9c28d8521174a 0x2cdc73186ab08d2 0x10543c08b8508ae 0x302c4df802d1e5a)) (q (w 0x2812710ca5108d3 0x2914085877b1e52 0x1a7c52089eb0286 0x10dc5a8868708d6) (w 0x3a1451a8a4d0f02 0x10647108a390ada 0x388651e8a511816 0x11863c084610acd))) (q (q (w 0xf2452287771d5d 0xd4c20a825713d6 0x1d9c2918ba51492 0x1f64526878908c2) (w 0x33b452a89bf0efe 0x302c528802d1c42 0x118467c8a3888c3 0x302a230ca511c42)) (q (w 0x3b2c5024cf9886e 0x163478f8f091096 0x1dac3a489790f3a 0x19b47564e218d9a) (w 0x1a1c20e8419047e 0x3abe2b28a389d5b 0x3ab41aa831d1cdd 0x23345d0890b1c42))))))) (q (q (q (q (q (q (w 0x1e043438eb1118e 0x1e6c20e841b14a2 0x33e667c8a410ed6 0x27ac710c6b30f01) (w 0x33e4526835b14a2 0x8e47108a509cdf 0x42c7918c53006e 0x28747378a05064e)) (q (w 0x191467c8a4d1816 0x293471c8a509cdf 0x302c7188e6f19f2 0x13442dc8e4e99f3) (w 0x15942b385431d56 0x38c667c8a550a36 0x1054126835b13d5 0x2814605802d065e))) (q (q (w 0x29547358a1d064e 0x179475749eb99f2 0xbd427588730bba 0xf246668e7b125e) (w 0xe440e589eb06ae 0x3af4502841512ee 0x11843b38327065e 0x33b451e8c0b005a)) (q (w 0x39fc5268e6b143a 0x3ab2439ccf914aa 0x301c3bc88a511b2 0x1e04230841b0832) (w 0x159c7758e30925f 0x28f44978a390a36 0x294467c8a5519da 0xfdc7538e8e925f)))) (q (q (q (w 0x229c31688b91236 0x28e460388a91596 0xf944cc85ed0a7a 0x105414983910396) (w 0xcbc4398977140a 0x3af41e48327065a 0x24bc5d2835706aa 0xb451e8a1d149a)) (q (w 0x29446768e6b1cfe 0x106c52389bf0832 0x33e452a84611816 0x356c06c8e5a882b) (w 0x36344678b910a6a 0x293476e876d086a 0x33b46778ae514aa 0x302c20b841b08d2))) (q (q (w 0x118620a8a3508c2 0x10645208bb51d61 0x33bc5268b390ef6 0x11a62308a3919da) (w 0x28d473c8e851499 0x28f42308a39082a 0x2c4c522441588d2 0x29447908b39082a)) (q (w 0x118603e8144882b 0x24c40a1446983f2 0x24be155823690e7 0x576292815d01ad) (w 0x3012498c15f0701 0x1bc23849778456 0x383425684429333 0x5c45549bf88de))))) (q (q (q (q (w 0x27ae5318013001a 0x28d607b81071155 0x1c42520c6a50f01 0xca41a24a4585a2) (w 0x111c4754a478456 0x295617c8b40949b 0x11e4269804708bd 0x14fc2214b4188de)) (q (w 0x6cc611453f806a 0x2b425dac59f183e 0x302e3b6859d0f12 0x25d267cc037046d) (w 0x19045914d5b877e 0x38c63c48b0c9b1b 0x7445f34e4f8b3a 0xa4c1d68dbe97cf))) (q (q (w 0x38c07987fa9cb7 0x4c00b88c49cdf 0x1ff273cc963001a 0x4a3fec51f01fe) (w 0x9d2747c4ef09f2 0x2f12753c0330052 0x197a5e2c789073a 0x1a5c6c646eb8dd6)) (q (w 0x16941cb8bfc9b1b 0x3ab63558dd89d57 0x2522757c1071ad1 0xdfc6bf4eb186c2) (w 0x93c149886d1c16 0x27541018223049a 0x39ac7284d7f864e 0xf7c3db898f0312)))) (q (q (q (w 0x25241b089b90fa2 0xab44d8886d01ee 0xd1c1aa8d7f11c2 0x35b45fc834519aa) (w 0x21b6193820313aa 0x1bdc2758b4f1a71 0x39ec4ed89250e1e 0x3ac467689cb1cfe)) (q (w 0x274c3458777040e 0x26e44e789b104ae 0xa3c4368e6b07ce 0x33541a283551afe) (w 0x27546b68bf9068e 0x2adc59c83270406 0x2d441b089b0851f 0x80c62289b910db))) (q (q (w 0x35fa470cd6d13aa 0x5ec06149258456 0x95c6fc417b818e 0x1e744e989c30b4a) (w 0x22fc4858c0d1bde 0x231c46788cd15be 0x1a3c0dc85ed1b0e 0x1f744ed89cb0d9a)) (q (w 0xd5449289b10fb6 0xf7c4c7834719aa 0x8c44e7876b0f12 0x21b44dc83d90526) (w 0x27546b68203156e 0x278c19388e1068a 0x276a101c77f051e 0x1b34326486d8d62)))))) (q (q (q (q (q (w 0x24645b487c2919f 0x81c37b866911b2 0x2644d848e18416 0x30ec55b49258d42) (w 0x1bdc33488d91232 0x276c49289d30eee 0x1e043bf86870fb2 0x278c3c4820b040e)) (q (w 0x1ddc4704925851e 0x1e24193868710da 0x1e044e9828f13c6 0x25b42d2879c90db) (w 0x1f9c46688a31216 0x1dac366877f1b0e 0x1a6434989db139e 0x272c43687810d0e))) (q (q (w 0x80c4a48789124a 0x80e193828f13c6 0x1b346c38bc30f39 0x44c51d428f939e) (w 0x21b60838a3e8d33 0x277a139c2730285 0xf745c642038406 0x249612a8c6891c3)) (q (w 0x5124c7cb2d0ab5 0x1d9c1a449d59e4e 0x28fe1188c589477 0x38d2596c1df081d) (w 0x3441c04b4f8a36 0x31a646b86689877 0xa3a6bfcdcb0cd1 0x3032147c9cf0ed6)))) (q (q (q (w 0x17946064dcb8bba 0x81c6994df98f12 0x17943e04e518416 0x16746124eb18f12) (w 0x7e40858c90984b 0x347e28f8d1e9d97 0x3b764e786cd1b0d 0x291a75fc1df1d7d)) (q (w 0xe744b64eeb8746 0x82406c81050682 0x80c4da876f040a 0x361c36689da9e17) (w 0x1a1c35886ab139e 0x80c4da876f0f02 0x1dbc76e4d87958a 0x277a76ec203136a))) (q (q (w 0x6e47824d879b0e 0x80c1ad89b49e0b 0x3ca608281409e3f 0x277a728ce5113a5) (w 0x1e044ef4f2d9d0a 0x3cbc34f8e509e5f 0x361c46a8f2d13b6 0xd7c4da4d8793be)) (q (w 0x1a1c7974e518406 0xcb41a84d879b0e 0x3cbe187827c9e5b 0x1adc798c35b1361) (w 0x33aa79ac7831e67 0xacc3774f378d6e 0x179430c4f39896a 0x278c73589de9e77))))) (q (q (q (w 0x3cd44dc4f3d9b0e 0x277c10189b51e7a 0x3cf65a889b09e6b 0x3cd43e889b91e3e) (w 0x361e6c389e313be 0x18ea78fc5c90f71 0x12642d84f35899a 0x348e1968d229e7f)) (q (w 0x3cc26c3c7791b0d 0x388610189b51c42 0x38867108e391371 0x27b2728ce511e79) (w 0x2b141a0864f01b2 0x19a446e88d5100a 0x1dcc37b87770722 0x1f444e789d31372))) (q (w 0x81c3bf86ad0d42 0x26d410582050412 0x1a1c71089db0406 0x271c28d8ebd12da) (w 0x81672889491b0e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372529668),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(19,515044718053547161499015979150),(22,13221699717),(23,66800826099900788803485832),(67,1376296),(69,74961075454362628134158481),(76,1843241),(77,1085494518890045575),(78,111225344855152483302244369),(83,38884340957047103400135936313234882695),(88,67102983767833649421090950),(93,2535581005434108737882547498123296),(95,435807185773826451725500874887),(101,136349642825769),(103,130869245464505973024653331),(155,1139534415078768788),(169,1270082716897075218),(170,968373436358566035),(174,986386185466314899),(176,837758051981418645),(181,8855301925678172479529),(187,12617996333166656643094),(189,62870636581021727692275848),(199,136351522684969),(257,1482787),(258,9335174025711648579619),(272,10773132750418941878276),(279,99517413433477),(283,810742502202318980),(284,1026915284316102788),(285,1026919682362613892),(286,1026919682631049348),(290,1324083581899038726),(293,70730683680981960566825122),(300,1035923583082487942),(305,954848893111279751),(313,1049431632984088724),(320,14499618255385133416482),(322,140750441799840),(327,68913383953553574272401443),(332,107598678099293235598630948),(334,32519705015408352836630375904680141983094006906914),(357,37782141889192951520952351),(362,122057536045215),(367,77379886400857008009109649),(369,122105418783587037975224354),(372,1085495069049110703),(397,8855301951524280041616),(402,262462330828850641226625728530),(415,7785255666367503343748),(438,14020088509750529499195),(440,15503909074),(441,120960574529669),(444,9298289542015040790696),(466,125908847075538),(470,9335106447525364908189),(474,7121298993149721706653),(483,1135011022027219100),(486,106113409425556),(496,8633945526239057166495),(503,4612122915425703477313),(522,1253443),(527,887298196832829572),(528,896305396087570564),(529,950348591616016516),(530,124804368744580),(535,1459212463857246212),(536,247610979993596671374374518788),(545,1026937276964839556),(549,8560320682280187363476),(550,1468229558850871302),(559,1035945575865442438),(560,11342708889),(561,109414628663444),(564,123708011520153),(575,15053020595190753755202),(577,923326993851793540),(580,932334193106534532),(583,986377388634980484),(585,119860593524899),(587,309521885896220999690805190733),(601,1035950524204638342),(611,579414276066963901515499298961),(628,1720443782971269151),(630,277330608654923736974124138512),(650,8376927353406708660923870835425302),(664,12544200349672429617172),(668,15089914065743839068194),(669,9445818464103182475345),(670,14430150791),(671,1026942224767164565),(684,12617996333166656798742),(686,1035946125889519784),(687,12618009843414641926169),(693,14899929278),(701,93092785762510957579747364),(702,129661795582611912733114394),(746,1135030266232471708),(748,117110606307481),(749,139100368904345),(770,118211594543263),(789,37782178872765186920849437),(790,3547457),(799,1787985133870800962),(801,302093036476403157884106948640),(808,136904701681775),(825,2393564522011669845528404686012438),(826,77380144848956314797605031),(829,114362363740231),(844,959366238378991749),(866,131957435981998),(874,114852565098911132782338093),(875,1085494518219407496),(885,8449626711987856973988),(887,1080994217999302828),(888,1135039063399170220),(889,1135037413527748780),(899,4259594797033907313970616283948568337359142946),(903,1080943079768596521),(904,131957436039342),(905,131407076245678),(941,128150638416193211930918962),(971,1017933926738911410),(972,138555311210682),(977,1711436585126035516),(978,103065538357668497993728060),(979,14430027942),(981,14093861976347406745679),(995,210014103650366),(996,194071185047614),(1014,14351864145614343290884),(1015,869298093987987615),(1016,14499438098204019703812),(1017,14647012050793696116740),(1018,93394131665628081068408852),(1019,126033542186047456325828627),(1020,14942159955973048942596),(1021,15089733908562725355524),(1022,117110136324243),(1023,1445724207648047164),(1024,127243722573444371188432916),(1025,35062427851553545898213396),(1026,3547445),(1027,1711436585461653596),(1028,3252489),(1029,81304430810679363213336642),(1030,3318031),(1031,3547423),(1032,14352044302795457003554),(1033,14352044320389790793794),(1034,14462382474972792766470),(1035,3350807),(1038,3547417),(1040,3318043),(1041,4612122915973311488029),(1042,3416349),(1043,309521886412797393246775394364),(1044,3547421),(1045,3383583),(1046,262473514794756239832709087236),(1047,77380144839928223009882272),(1049,36876406948852789460844624),(1050,12752117895),(1051,3252519),(1052,3350823),(1054,1130533264211607716),(1055,77380587377131808972079252),(1056,3547433),(1057,14499618272979467206722),(1058,14794766178158820032578),(1059,14610298719827390726178),(1060,14905446625006743552034),(1061,120960709206164),(1062,1720443782971244575),(1064,14942340130748496445506),(1066,3416373),(1067,1153027620096827559),(1070,103669742959008987713650758),(1071,3350841),(1072,124826092304153396034289690),(1073,117268165960611931365933084),(1074,3350845),(1078,99517144965253),(1081,1026920232789418132),(1082,125355601207437),(1083,3252549),(1085,3252551),(1088,80273342496875),(1090,126035018123768025208995866),(1091,126035018231867610875183154),(1092,14610298737421724516418),(1093,129359564235807841105625138),(1094,756685010740740136),(1095,1026900988382969956),(1096,25390246427773483916345350),(1098,113260906021007),(1099,1053947328648847525),(1101,8191210155471317229725),(1103,17181114392),(1105,869294245831483545),(1107,3514711),(1109,954843394345042004),(1110,864771401797632064),(1111,127005405552775),(1112,1134987379439861884),(1115,1080944183911415920),(1119,3514721),(1120,963850593599782998),(1122,684627416702812184),(1124,9335183033458511675554),(1125,3449189),(1126,3481957),(1127,881451091183207301929778298916),(1129,4612194981816908087334),(1131,3449191),(1132,3481959),(1136,12953444521),(1137,1008886589873487968),(1138,15053047628335000698926),(1141,1540284404713824326),(1142,3481969),(1143,10738671749),(1145,124826092412252981700476978),(1146,810728206269186100),(1147,657604719426961424),(1148,128658364154028),(1149,3579060210201176481821),(1150,1720442135448969278),(1151,309520676712101926535528972310),(1152,36876591366745133018521631),(1154,9335106449725394895010),(1155,945863872685284066414375206974),(1160,2393604140929220610521119093817382),(1161,9335065928322052685958),(1170,1071984270167023791),(1171,1085493419378909320),(1172,2393611563128552188202895053889556),(1175,810740302977540228),(1176,75564874335441879278280851),(1194,136354073264332),(1207,1085493419378278533),(1208,8633945526240131063985),(1211,125906229469332),(1212,14020088513050473963580),(1223,945889557525534629854786019350),(1224,711649014467035166),(1225,9445872506202488479932),(1228,936857587298738309),(1229,703187724824897537175839735820),(1241,9445818463007429894320),(1246,945894393228813093870049730654),(1247,8744801651410431770822),(1248,309520677413105226231113490461),(1256,77380587633869427754893516),(1258,118208238657671),(1259,77380587588826834210037908),(1262,1031423831812767891),(1269,981901280825409620),(1274,15503605929),(1275,633896029395852145253445492884),(1278,120960574963845),(1283,309514329740854972839673200669),(1295,1085491218543353992),(1306,7822234722908043788372),(1307,1080990366486618164),(1309,116010624778388),(1311,9335097462319832539309),(1312,16712081637),(1313,810733703222796349),(1314,131957436039345),(1315,1031427681311695017),(1316,950352440980553860),(1317,96718234826097955610812433),(1318,12618036870511105581135),(1319,9445818456959444811983),(1321,103366958043227526810714191),(1322,8633945523490613698722),(1323,5192923331761425261497770068058322),(1368,102763306749625409193877524),(1369,626473226892776360596723966005),(1370,4612077878328575647773),(1371,1556661),(1372,846776247090651269),(1373,1720443785051881534),(1374,103367511432038939215175702),(1375,210013029818430),(1376,8523332619641111781512),(1377,1153060604975915181),(1378,3416421),(1379,2353039321721917269672125079879748),(1380,77379886544987041975279776),(1381,3383639),(1382,3416445),(1383,3121505),(1384,2535603292888878138225496202870816),(1385,309521885785522518650746675232),(1386,1071984270166614182),(1387,14093861976347406819390),(1388,138003474981012),(1389,9445872506202152935572),(1390,11946737727),(1391,3383679),(1392,3137917),(1393,37783211921961260960677919),(1394,15101255887),(1395,117112082702469),(1396,3121521),(1397,2535603292889062664220725840937040),(1398,279805582186631672750512930848),(1399,1157564209166024768),(1400,1157562001754161216),(1401,123705729687688),(1402,106113543643272),(1403,108203214782563847118823494),(1404,2892061),(1405,990909030104211609),(1406,17181909161),(1407,810716109090488360),(1408,2393611563733162676467502080507924),(1409,1116981224716894238),(1410,76171182140357687318487176),(1411,2271904730338006202848682145497134),(1412,869283249036984350),(1413,2892119),(1414,302093036956032015699217678368),(1415,14130642861308324216864),(1416,19608465930100859682899665421626540052),(1417,2040039),(1418,1035943924047560838),(1419,19608344260406572436277187413438677014),(1420,29319661241973535297241117),(1421,3416405),(1422,2892117),(1423,128103306002456),(1424,1062975421309026473),(1425,1044962122311188649),(1426,1044962122311327910),(1427,1720443785052012638),(1428,3449173),(1429,19275672131039408277628379748389519372),(1430,9445602264933595340953),(1431,1616859344355049534),(1432,120960574963917),(1433,1720443785052012606),(1434,102762273749972779681742868),(1435,14899929223),(1436,2040037),(1437,7010478906672380321934),(1438,17181909233),(1439,689132662241525788),(1440,8818588628804915822788),(1441,117111746961556),(1442,1153054010859290784),(1443,26125523834744210752942738446213621525698821931025),(1444,128452648465125391567962148),(1445,125908847091925),(1446,3023207),(1447,125908511531156),(1448,2039977),(1449,1116976830227316788),(1450,9445872508951536042172),(1451,1153060608666992819),(1452,1720439936694075454),(1453,15200554017583478210592),(1454,2150158270771006118241827568320546),(1455,11946762375),(1456,103366241001619),(1457,117110606307475),(1458,1040440926672273540),(1459,968383332164452484),(1460,1458239),(1461,9445872513898734166197),(1462,12752068743),(1463,106114214781063),(1464,1556627),(1465,9445872513898734067869),(1466,1139527817807241364),(1467,12617949332),(1468,127557107761288),(1469,106115020071065),(1470,136349240836228),(1471,9445872508950931939516),(1472,633901773822875873974379053213),(1473,19275915559573569796066474858350149652),(1474,14430126215),(1475,1008928925903208603),(1476,309521886043754414385807376404),(1477,139100368904340),(1478,12752117929),(1479,37783212016545651845988432),(1480,3514709),(1481,9297843613625530097688),(1482,8892375584755768656008),(1483,14430027955),(1484,725165861937872960),(1485,9335178524913900683425),(1486,725165861937872926),(1487,127554691555464),(1488,3383655),(1489,1720439935150547006),(1490,1728678),(1491,1720439935150309427),(1492,9335052421375286984858),(1493,92919672406128),(1494,9445872500154973159629),(1495,309520677302483314084187455536),(1496,279805581928377254618262143007),(1497,279805582186631672750512873504),(1498,240188780625134525140777033757),(1499,8560158544446727987336),(1500,9445818439365110866080),(1501,77380587593332631719485609),(1502,163),(1503,1085473624411127944),(1504,9445872482559699689625),(1505,3121509),(1506,14020088509750864945181),(1507,77380587561803585030471825),(1508,87971199090833),(1509,125906229502109),(1510,1711436585662906428),(1511,106389051217826614903808017),(1512,10738671761),(1513,274853821881965740856030101538),(1514,9482765988852080984242),(1515,869298093920936096),(1516,1053941829479948436),(1517,761196308493181061),(1518,77379886400860856299815057),(1519,1008928926440472731),(1520,77682818980671849376399508),(1521,1044961022799683748),(1522,117658348167263),(1523,711652310518341665),(1524,3449175),(1525,3137879),(1526,115759001083088888255889478),(1527,2150158270771006118228631549427716),(1528,125906699329709),(1529,623994323983129723818510745796),(1530,1153027619291521184),(1531,102763306749625409194074141),(1532,9335106447525834768546),(1533,15385147574505182036028),(1534,2535603292888472296343975930331168),(1535,2535603292888472287334577115463712),(1536,887312492832915590),(1537,107598936367221066481573924),(1538,12148048020),(1539,12618009843965539008582),(1540,9335097462319832735940),(1541,37782916796577929780437024),(1542,1720442135448969310),(1543,1117009262330716185),(1544,5192923326925279062997258722361504),(1545,1747442840008957956),(1546,14130642861308592717904),(1547,3121495),(1548,139100368904339),(1549,1053940730773733538),(1550,139100368904325),(1551,102762273731957281459183645),(1552,77380144839928221734797469),(1553,12581116359116990382112),(1554,841837009926003066741935742996),(1555,12654903335411828588576),(1556,77379886400854259230040221),(1557,106389641527148872540094481),(1558,3121493),(1559,7708157486397560741648699153154068),(1560,564567155771003225575670390932),(1561,12617949348),(1562,37782178881772386510954518),(1563,8634116682268900950183),(1564,287230502265566441726428758036),(1565,75564874335441879278198931),(1566,126035128867289459990429732),(1567,14020088509751603462227),(1568,107598936367221066481573956),(1569,12953493663),(1570,8633945525140149616802),(1571,8458230324885248585012813404741700),(1572,8633927506343123763357),(1573,14020088509750529646652),(1574,3023201),(1575,75566055071195379098968221),(1576,103366241173637),(1577,99517749108884),(1578,139104932921537),(1579,15384998937023700566036),(1580,9335097462319832473764),(1581,864776896871931929),(1582,56497301374353818056886856690868830228),(1583,2150145892881844370974053398265860),(1584,106389051217826615440678937),(1585,7121298999746992791697),(1586,963862685005914137),(1587,1126004373065261210),(1588,127243796441494256620421158),(1589,29319845722928921512034336),(1590,129205501501465),(1591,124523971543226079189901337),(1592,8560320698775009263749),(1593,1044943978355556433),(1594,62870636653085369849487502),(1595,240188780625143531241661005846),(1596,1031445275242299525),(1597,1031423832416821381),(1598,137454121820307),(1599,7859258829189223260307),(1600,77380587534779238151790760),(1601,963875884648546357),(1602,954868685393788981),(1603,8191075032088595030158),(1604,1026924081684324520),(1605,114852565098911132782731356),(1606,14899929301),(1607,8633945523490613641361),(1608,92919471218836),(1609,96718234826099057001496593),(1610,103367696007569365969592390),(1611,76169411045732989051043988),(1612,37783101313563761341874224),(1613,7896161325634938413108),(1614,118211795779732),(1615,614076597203564272095964356668),(1616,869298093987987519),(1617,2535603292888287801877792377241620),(1618,1720439935351873598),(1619,9445746381770938777757),(1620,16711950529),(1621,108203214782563847118676038),(1622,12544222866020157857817),(1623,633896029395861152452834492561),(1624,123314603042287727034376258),(1625,2535603292888140214412753074626580),(1626,37782178872765186920652825),(1627,37782178872765186920652820),(1628,12953370783),(1629,12986944724889839869981),(1630,111225344864159682825683021),(1631,1482918),(1632,309520677302483314083717840944),(1633,17613853160286055090968586459025743899),(1634,8855301943827497287845),(1635,14130714927699528908848),(1636,3137895),(1637,16846086342),(1638,105565935476894),(1639,1121523316177813639),(1640,91819959591047),(1641,13171538285660035973180),(1642,12617949317),(1643,1657386792460812336),(1644,123709756727494),(1645,968373436022988947),(1646,13171484235866900856880),(1647,14430027923),(1648,1116998822943662096),(1649,17181909223),(1650,8633945525139679756445),(1651,108864805601361),(1652,309520676712115439533501693984),(1653,136904768757953),(1654,16980582625),(1655,16712081633),(1656,13356122247),(1657,35666890756857810613944352),(1658,943345977527269471525785878569),(1659,12953469087),(1660,887308094182588581),(1661,77379886400854259230048413),(1662,108203399286036679835312198),(1663,1153060607928934560),(1664,136352395337758),(1665,136904970150000),(1666,703177750965524787600768081940),(1667,9445746396066401747101),(1668,1121524414547886164),(1669,87971467567237),(1670,1117018059497611305),(1671,102762974748767778006278212),(1672,12986944727089064181789),(1673,1040455769877504071),(1674,107599010140684363347304516),(1675,138001327235220),(1676,12986944727089064615968),(1677,9335137997463043195040),(1678,127006345150639),(1679,959366237707845779),(1680,2352999702804366491168060356165652),(1681,9224227824150619873437),(1682,114362497957957),(1683,14899929235),(1684,1053947878068994196),(1685,1153060607593251003),(1686,1026918033095172228),(1687,9445872513900143747260),(1688,1080990368634101844),(1689,108203214796074646000910374),(1690,7084274891259944075280),(1691,9445872497403912102053),(1692,108203214782563847118823462),(1693,959382182505652377),(1694,8560320698771720708229),(1695,124807187701924),(1696,68915450241121649538793604),(1697,9445809432165856174240),(1698,968391031027835033),(1699,1067447680156934276),(1700,25942836127355921462632720756362311845709443399697),(1701,1153027618216861757),(1702,108203214796074646000934950),(1703,11946500231),(1704,15503605895),(1705,936862535100989575),(1706,139102516822221),(1707,1117015317564457119),(1708,8301827554674377605256),(1709,9334917296341484306460),(1710,1720442133703827487),(1711,864796144500588702),(1712,1026926280304820382),(1713,108208011408953199949578341),(1714,37783211921961261162004511),(1715,114852565098911130903347229),(1716,1031423832416747653),(1717,72544367765507105959067817),(1718,1482927),(1719,68917073721246517405483143),(1720,1359935),(1721,516135),(1722,981897982156210240),(1723,9298239956233342033961),(1724,9482639886409622823047),(1725,11732683208822041722910),(1726,6494006103054195196039),(1727,292187098568775839154082136102),(1728,4612077878328240087065),(1729,7637744768020833730696),(1730,14093861976346131390495),(1731,712739),(1732,3137817),(1733,106389641527148872540086289),(1734,127008962560169),(1735,1711506404651393084),(1736,1711436585461653564),(1737,114857251049340192068108348),(1738,623996742056093833370596147360),(1739,1032479775865302696979031826468),(1740,118211393142943),(1741,108203214755541699464142895),(1742,1720439935150202927),(1743,13134604256868827963428),(1744,869298644079050780),(1745,139101174407316),(1746,107598678076773038438522948),(1747,139101174407332),(1748,210014640627806),(1749,881448370657337264750505599044),(1750,1071984270166999255),(1751,7708197100478817945883887129886780),(1752,108312969494662),(1753,12986944727638819995679),(1754,15503909077),(1755,1720480069204230238),(1756,14430027871),(1757,1153054010859307228),(1758,76170591758968490734878868),(1759,1139540462862303419),(1760,70730204196258027511496836),(1761,981902380337037398),(1762,1153027620096835759),(1763,1153027620096835743),(1764,1711471770639171676),(1765,1720497661390233703),(1766,1117010918779699359),(1767,117110941851805),(1768,1049447026616762533),(1769,136355616866513),(1770,9445872508951535780027),(1771,1134993975838253151),(1772,1026924081281597608),(1773,5192923331761462141452026243301538),(1774,309520072249205632218914324512),(1775,309520072249196622818757050399),(1776,70730204155725630730969234),(1777,14942340134597927993410),(1778,14610298741271156064322),(1779,2352999702804218903692025400631321),(1780,103065427659189656555765810),(1781,1458215),(1782,111225787599528250737033264),(1783,106390084249006641368006681),(1784,8892384591956164354210),(1785,12617949347),(1786,66800973678358627643179140),(1787,125731864331660682236395552),(1788,14093875484396838723671),(1789,64382642513860942950875268),(1790,13614134027244725207072),(1791,2292179711696774801765023678332960),(1792,118211795656837),(1793,14020088509751603462235),(1794,15503966423),(1795,8560316187477793636484),(1796,1085495066833854599),(1797,15436906723),(1798,127557309087877),(1799,959382182505652371),(1800,126457998540934),(1801,106691983639995675218427924),(1802,2352999702804366491168061698342932),(1803,1967626490881175807928938180894742),(1804,8597182655677722960034),(1805,38825129559574344707721234465485113576522139844649),(1806,302091525540503080380815573024),(1807,68916594074382001775902852),(1808,16712081443),(1809,127005539819679),(1810,70730019575680607756501149),(1811,131957436063918),(1812,1468220762757849127),(1813,108203214755541699263078479),(1814,7674638256168252850309),(1815,104465551450281),(1816,309520677191744297348612423712),(1817,114852565098911132446892085),(1818,125908377288852),(1819,2535603292888878138225495933952025),(1820,16712081601),(1821,1071984270166999247),(1822,1153045214564835488),(1823,1153045213557817503),(1824,170160791926406762045179126039182974386198),(1825,62870636653085369849487496),(1826,896311993962717318),(1827,1013430876867518624),(1828,86321931649169),(1829,15503909011),(1830,99516540985477),(1831,309520677191744297348343963680),(1832,16710393881),(1833,9335178533710866424028),(1834,126034095759538893072277533),(1835,9445872513900143747292),(1836,235302871089214),(1837,626468995135826796303411855517),(1838,1153027620096704671),(1839,10738671637),(1840,8560320698775009042565),(1841,10738671751),(1842,87421443252360),(1843,12953264273),(1844,14056855885013754445856),(1845,16980582593),(1846,97866803740807),(1847,123615801299355078483943430),(1848,14430150751),(1849,720662262310903941),(1850,106692057521556359532552286),(1851,2393564522011669832017055712542742),(1852,981897982155882520),(1853,87421443252359),(1854,70126147164355531113824388),(1855,16980582641),(1856,1720437186975481918),(1857,14093821435703349223455),(1858,2040049),(1859,9335178527112722612397),(1860,309054070058155121941509402808606411399591054916550690),(1861,53199193144132843315724369),(1862,106113543643284),(1863,1053966022494265479),(1864,11946811551),(1865,11342651540),(1866,1720443783441211454),(1867,138555177042112),(1868,9445872513898734166173),(1869,1860055371889696830),(1870,14430150854),(1871,69218567184781239748165789),(1872,103366958029716727928627222),(1873,9445872513899807908013),(1874,1121491976002527366),(1875,792726454291046533),(1876,14430126287),(1877,2535603292888472296341775363342365),(1878,9187527990786775154856),(1879,1031423832416788613),(1880,14093875487146087555159),(1881,1153027619291398207),(1882,1080994217999245484),(1883,9482765981703577444505),(1884,139102651064525),(1885,106389641527148872540037137),(1886,1139527817807241369),(1887,579414275993122874328551252121),(1888,1085495067438252168),(1889,1153060607593439420),(1890,12987232960764153921624),(1891,106389051217826615440695321),(1892,1044962120297414791),(1893,8301994206004948312217),(1894,1013431976714674336),(1895,125908847075476),(1896,1031445275242569881),(1897,120960574455955),(1898,1135039063399170189),(1899,125908376780947),(1900,1044962122512498852),(1901,9335178524913699397813),(1902,13135108669923302113315),(1903,1044949476048183449),(1904,1153060608667254995),(1905,936857587298803845),(1906,68010305583082145873928345),(1907,13208400243661388685382),(1908,1135039063399170237),(1909,1031430430090764457),(1910,136905372737705),(1911,9335097462319832506541),(1912,111225344864159681416273961),(1913,124825944775242850415198246),(1914,123706400825497),(1915,33249039131139350811099168),(1916,990910129816969369),(1917,9445818463007429746864),(1918,1085493418707820751),(1919,1044962121103302792),(1920,1004416529646256264),(1921,7933032305682778628231),(1922,106389051208817217095589913),(1923,66498041368793302781083801),(1924,990910129817165977),(1925,11364153700248353480739),(1926,14429782163),(1927,14899962071),(1928,1062977070777917636),(1929,1360019),(1930,70126147096801536703266948),(1931,1085495068646211720),(1932,1044962118485704840),(1933,125908376821907),(1934,1139534415078768836),(1935,9445872513899069669533),(1936,2039913),(1937,959366238378950809),(1938,1008928926910234782),(1939,14429528199),(1940,117108727062681),(1941,1008928925903593630),(1942,12752216230),(1943,8560158537849188262024),(1945,1121524404682399779),(1946,9445746398265760932000),(1947,136904298733737),(1948,131957302001805),(1949,12986944727638820446288),(1951,105181121517887267174752284)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696085,get4 s2696085 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696085 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26c4735835b1371 0x81610189b5040a 0x1a4c4e987771a65 0x21645d088cd1dba) (w 0x276c105820710a6 0x159a103c6871c42 0x81c785854508c6 0x271c28d820513c6)) (q (w 0x1e0472889491b0e 0x1674355828e840b 0x1f744f189cb0f12 0x1a1c71089db0fa2) (w 0x26e2102c2051386 0x80c4da82051e66 0x1c4a101c7810efe 0x81639b873f099e))) (q (q (w 0x512103c51b026d 0x3324606420983f2 0x80e10189de8417 0x18fa147c41512a5) (w 0x12d476a4415883a 0x118e255853e883b 0x3c1a25ac10b1469 0x5468f44cf8762)) (q (w 0x18fe3b78bc48a7f 0x2f1a24bc499092d 0x1dec28a46938fae 0x23763b58dae8a2b) (w 0x379a4a4c779131d 0x179470b4953838a 0x263e6548d6e92db 0x2e08c800b0239)))) (q (q (q (w 0x466304848b0c19 0x3ac208ec7771dcd 0x1dbc4e046098ef2 0x254e2b989528c1b) (w 0x26c623a80351c0d 0x26d64ff807b1281 0x26e64ff806b16f9 0x270625584af0309)) (q (w 0x337c2b38bbd1491 0x271e1118da69387 0x37d24e5c7771afd 0x11fa4e7c009001e) (w 0x193a4e9c58f0b36 0x276e31e82190ee6 0x2dca4efc0171bc1 0x173c08883bf1a2e))) (q (q (w 0x1ef479c818693c7 0x10c6101843093db 0x28d6371830d0e7d 0x1ef25b9ce0b0ed1) (w 0x141c31d4bc5895a 0x18de2828636978f 0x1d643d08c2d1561 0x2a6a68bc76d0ea6)) (q (w 0xb447134d1f8ef6 0x1b8c1de87bc9a67 0x35fe08f855a9adf 0x361e033824d04f5) (w 0x159c2b284d1170d 0x3c004811a970f 0x47c2238bee8237 0x2fbe1018ea10aae))))) (q (q (q (q (w 0x5926d7c1131bf5 0x5960d381a903aa 0x10c423f85950a5d 0x5020d4c2030ff6) (w 0x35047914de181ee 0xc9c34c4d418216 0x379e0fc81468d33 0x151a6fac5e514ed)) (q (w 0x120c247841f0bae 0x24842d289429bf7 0x388612482749c2f 0x51a601cc0312f1) (w 0x9f2728c40504e2 0x39460858e5100fa 0x19c52a8e210525 0xcac6de8dfb0922))) (q (q (w 0xe8c1d882110ece 0xd341a483af0766 0x50a34cc6990216 0x36f6085869904ce) (w 0x36f42ec82731ca1 0x25aa139c10b0d32 0x24822ecc9230392 0x17662ec81b3037a)) (q (w 0x1c9234ccf350c69 0x1eaa15cc2b90586 0x30323d5c7510e96 0x1342b44b0f961e) (w 0x37ee02385689b7b 0x2d72663ccc70f8d 0x193c326849f0da2 0x115466c449f8406)))) (q (q (q (w 0x266621c89989c43 0x387e00480651c3d 0x39463c785ef0f81 0x25220f2c1e50341) (w 0x156a750c1210bee 0x11322f8c1210be2 0x118404348839106 0x151a76ac0991d63)) (q (w 0x126430e4edd8ec6 0x80c6614ee78c42 0x35261018d489987 0xa725e9c20317a5) (w 0x80c3f6429d8406 0x1e10180068fdb 0x317a3f8c2030fe1 0x80c3fd4c5f8406))) (q (q (w 0x1fce10187f28ff7 0x21223fcc2030ff1 0x80c5a348498406 0x14e61018538968f) (w 0x2042423c203108d 0x80c14048118406 0x1c1e10187068503 0xc925aec20316b9)) (q (w 0x80c17143258406 0x2246101889085c7 0x39ba744c2031d11 0x137c39f42038406) (w 0x1d363a68ba69cdf 0x1b6c37180370479 0x1ad439c827f08f2 0x14e44e9861e974f)))))) (q (q (q (q (q (w 0x1af4176871b0dfa 0x3d45be4f07857a 0x93401982011e17 0x2e9c13e827f0a12) (w 0x5147838aab0d6a 0x18441f4807d0286 0x107a783c2e10dea 0x150c2a089fd01f2)) (q (w 0x374c12685b90a3a 0x2eac35a8ba704fa 0x9f25d3caab00fa 0x3cc60338bab849a) (w 0x125413e869713a1 0x2d7403b824f0b1a 0x1fa44a08a9b0c3e 0xbd4741871b0dfa))) (q (q (w 0x299c5d3871505da 0xfa44b38aaf1e0e 0x1bd40df86110312 0x1e1c6528abb0d7a) (w 0xb8414787c50f22 0x17b41e887c7057a 0x2e9e666823c8e37 0x21c41fb8b510e35)) (q (w 0x6fc42d8855117e 0x2d44043471b87a2 0x21a799c35b10b7 0x1a8c54d4f358d6e) (w 0x1ad45554f3d95da 0x9d279ecf3d1e83 0x250454d8077049e 0xb847a082f51d06)))) (q (q (q (w 0x1c6c1a082151e7a 0x259c199835b010e 0x1f143a18f3306ba 0xf440df85ed0e9a) (w 0x3d40808b7c9e7b 0x50c0a282011e83 0x18440c4807d1e87 0x2dc10a89671b0e)) (q (w 0x2b5656a8354816f 0xc4c13f4f45849e 0x2dc555894100ee 0x3cf47a28a9b0dee) (w 0xd0410a8f3312ce 0xd741ad80870e36 0x1bd43a6833307d2 0x17b43e287430f8e))) (q (q (w 0x211445a40b787a2 0x259a38dcf3f0627 0x21164b3814300fa 0x2de1ae80b701b2) (w 0x2dc45ac35b010d 0x3cf63fc8848816f 0x2da79fc7cd15f9 0x156a05bc8b516a2)) (q (w 0x1a843c04f45824e 0x1a1412788b49e8f 0x29dc22a83710ec6 0x93c34b867e9e93) (w 0x3d2454d4f4b8c82 0x2dc3bc877716a2 0xf442f687c70dea 0x41474940b7916a))))) (q (q (q (q (w 0x2f344c5859d14ce 0x3d264b3876f0c7e 0x36c453380f91d25 0x132c53b84790ada) (w 0x3d0a7a6c07d089e 0x18447a6847709e6 0x3442c54f4d80fa 0x14942c681430232)) (q (w 0x277c30f8cdf0f26 0x11d45bc84df1b62 0x19c2292c61108ee 0xd941a08f070eae) (w 0xd4c53383e70eea 0xcc5be832f01f2 0x1494222814301b2 0x91c54d87771e9a))) (q (q (w 0x9f410a823f049e 0x3d24557807d04fe 0x2a94147833307d2 0xd9617089671e62) (w 0x5ec25782ab012d 0x50c23c80c30066 0x259c30880b51e86 0x5ee76f8966816b)) (q (w 0x1d643a2857b0285 0x11142278a77180e 0x85412380b502f6 0x3cc403e827f04fa) (w 0xd9431084df12ce 0x20142f6818907d2 0x235c5f48915159a 0xb8448d88bf122e)))) (q (q (q (w 0xd7479988b507ee 0xf4405b891d0c5a 0x1c7414c40b5837e 0x1a8c35a8a9b1556) (w 0x2a443b98915158a 0x8fc6a6417b8d5e 0x2a6c13a8aab0eee 0x1a1c351807d0d6a)) (q (w 0x2a440bd821506cb 0xb8448b88d70d5e 0x2b6c753823c82f7 0x14ac3de8a670552) (w 0x9a4326864f0d96 0x1dcc1b2863d042a 0x1ad45488a9b0fd2 0x163455786af0d46))) (q (q (w 0x5ec310861f1e92 0x3ccc4b380b50d0e 0xfdc170835d116a 0x2b1456688d7117e) (w 0x245448b891b0c5a 0xccc1f480b7123a 0x6fc2f6861107a2 0x1d841238354816b)) (q (w 0xa4a05bc7bb1cb6 0x1d843ca8355048e 0xab4150873882f7 0x1bdc34489ca84d3) (w 0x20dc12243658c7a 0x1ab43c044af908e 0x17942b68d208a4b 0x177c2c78e148ce3))))))) (q (q (q (q (q (q (w 0x35362f287c695b7 0x396e5be80670289 0x5c006801311c5 0x1fec23f4ea79502) (w 0x33401f84bb1dbf 0x2af430c80230852 0x22fc299852f0aae 0x245c48d8b1b17d2)) (q (w 0x17943b88511122a 0x339465340238ef2 0x3c1e36d873e994f 0x174a255c4ab1789) (w 0x2f163db87bd0f26 0x3d0e13e802b04ed 0x21a7a4c7610f69 0x1a8c33f4f4d831e))) (q (q (w 0x83c1254f4f8eca 0x3d463b383528497 0x16ba7a9c56f1579 0x19822d7c8131166) (w 0x1fc440a42338466 0xd4c1238c1a8fe3 0x4242a4481586ae 0xa423848b38872)) (q (w 0x156a60dc4390a92 0x3d563bc85f70242 0x3d5e4fd80991501 0x3d66444887b0899) (w 0x2eba56bc78915ad 0x17cc5e94baf8dee 0x1e0a7adc7c31576 0x3e40a04f5d8d4a)))) (q (q (q (w 0x3d86222811c9ebf 0x379a7b1cab71429 0x179464c4de78212 0x1f745508ea70d9a) (w 0x124424684870fb6 0x3b2e7658272890f 0x592441c7fb1105 0x21a0b2c00f0092)) (q (w 0x3e40a14f658132 0x3da61938d409ecf 0x27f27b5c51b1e39 0x3dbe2e08f6d8a36) (w 0x60a7b8cba50ac9 0xb1c5ae419d833a 0x2ebe3448bae9ee7 0x2ac42d58d171bd1))) (q (q (w 0x1e423b4ab1872e 0x37a61ca8b5c9a2f 0x1e2e3c585950f39 0x3dd6022826b04b1) (w 0x3dde12c804d1d39 0x2d727bcc04d0acd 0x15b430e4f7b8df6 0x9743344f7d8b3a)) (q (w 0x27ec56288d70532 0x182435b8915122e 0x1dac3c08687090e 0x1bdc36687770c7a) (w 0x386a243c7db1542 0x24244858ba11196 0x261a70dc63d1206 0x16742d28a631df2))))) (q (q (q (q (w 0x27ec70d879d0b1a 0x1a1c2438a730d6e 0x1ddc3c487810ed6 0x1f6c55086f70d9a) (w 0x1ddc56b4487952e 0x2a866818780930f 0x2c5256bc6ab1519 0x3dc42b28569009a)) (q (w 0x1e042438ad69a07 0x1f4455487dd1502 0x3ab2243cb130efe 0xd7c50a8ab707fa) (w 0x2d444fd848712c6 0x121e3c082890efe 0x25e439083ed11f9 0x236456688e71232))) (q (q (w 0x1bdc36688d51742 0x2b7c4de43ed8f12 0x1adc4fd49bd9742 0x121c63649fb8f02) (w 0x2f4449e4a8193f6 0x187249ec1ab03a6 0x2b5e2f2877b1cea 0x26a41ab816504b1)) (q (w 0xe0c5d98bb10792 0x24f456b858d0f76 0x181c2f28a8112c6 0x1b24539877f0fce) (w 0x12442468291051a 0x1c5412d86870d86 0x28b430889fb05e2 0x1a7c54b8aa1090e)))) (q (q (q (w 0x5963c086ab151a 0x3d8a146c7771379 0xe0c5d983c906b6 0x22e430e858d0f76) (w 0x2a3436186c9051a 0x184438a877f0fce 0x1bdc1b08963127a 0x2a84355869f152e)) (q (w 0x28b43c0868713f6 0x1774681428d890e 0x96c4ec8165051a 0x5963c0869f13f6) (w 0x2ea146c25b1169 0xe0c1e488b30b1a 0x28546ec8ab71ed2 0xbc412d8289051a))) (q (q (w 0x1aac54689fb1542 0x24f42b68a630f02 0x28b40b2857112c6 0x1ec457d40bb890e) (w 0x37446a0834d0ece 0xa360858eb70872 0xa34148c8b51429 0x258c05d8aa90efe)) (q (w 0xa242b6857114c6 0x121c51689fb04b6 0x2ee0b287810d56 0x2ecc58a85dd1b79) (w 0xe0c1e4876906aa 0xa246ec8ab7064e 0x28b436389d90d92 0x2a844fd825b090e)))))) (q (q (q (q (q (w 0x258c49e8291152e 0x1aac05d8a731502 0x27ec12d87810d3e 0x2d7205dc487145a) (w 0x30320b2c6d10d9e 0x3d5a144c77717da 0x2ee4fd825b0176 0x1dbc31e8219119d)) (q (w 0xa46028827c851b 0x121e2f487010f81 0x123628f832f18fd 0x86e10d842d0c9d) (w 0x124625d87ab0aad 0x187431085911961 0x47c09187fa8bd3 0x1e341c5879e8d87))) (q (q (w 0x1b263c48c0c8d8f 0x2122380c5a518c1 0x10423c6c3cf0796 0x2ec55247ab87be) (w 0x233e0878c788177 0x19a249ec1f91da9 0x1bdc60689638e9e 0xafc16386689353)) (q (w 0x27660848142937b 0x3ca24fdc42719cd 0xefc78f4a1583d6 0x36ac2974a2d8fa6) (w 0x13145934a638852 0x117a539c5f50aae 0x11cc06384d50146 0x2a3636c879e9503)))) (q (q (q (w 0x356a54bc4290a5d 0x1f5c6404aa18766 0x1e1c3e04aa58766 0x268256bc7bb1553) (w 0x36a257dc1d903e6 0x97469c4b1595be 0x2ece03488b084bb 0x2fb608183b11861)) (q (w 0x30c636d86a70e7d 0x318651985db12e9 0x31b6223824116b9 0x20b440b80030251) (w 0x163c24e828f13a6 0x205e0f58bec8253 0x2fb64d48d731d01 0x274a630cc6112a1))) (q (q (w 0x2ec4644c798ff6 0x31fe12b86809193 0x339e3c38db706a5 0xf641ee820f0525) (w 0x350605d835306aa 0x356e25d84c50e3d 0x11fa6c2c7911b09 0x1f1c3e284c50f1e)) (q (w 0x36ae374865e9b53 0x1982630cc611405 0x24ba6dbc6db0d4e 0x134c39a492f8062) (w 0x39d60f081409ba3 0xa4a756c6e9046d 0x2ec05342938176 0x2b2605d8ac8814f))))) (q (q (q (q (w 0x23e21f0c0bb07c1 0x2ec61b48f98176 0x2f6605d8bd8986f 0xeb2614c0bb1851) (w 0x2ec62443ad8176 0x2fce05d8bf29893 0x3392622c0bb1889 0x2ec67d4ce58176)) (q (w 0x20be05d882e99f7 0x241244bc0bb112d 0x2ec5fc49058176 0x34a605d8d2897f3) (w 0x32657c0bb195d 0x2ec608400d8176 0x2f7605d8bdc9823 0x4a647c0bb191d))) (q (q (w 0x2ec00b40138176 0x376e05d8dda802f 0xb7a712c0bb1c49 0x2ec6f842df8176) (w 0x346e05d8d1a9be3 0x3702610c0bb1841 0x2ec2634dc18176 0x27de05d89f6898f)) (q (w 0x25c2349c0bb0d25 0x2ec52a49718176 0x3a3e05d8e8e94ab 0x277a75bc0bb1d7d) (w 0x2ec40a49df8176 0x329e05d8ca6902b 0x92a05bc0bb016d 0x2ec0bd424b8176)))) (q (q (q (w 0xa3c06687f08177 0x256c0f3894682f7 0x7e44bf4b099612 0x1f7c4174ebf83d6) (w 0x218e40888629dab 0x248278fcdf31821 0x34d669a81e303b2 0x33a7abc3110f55)) (q (w 0x1ad478b40cf8296 0x79c4b54f6380fa 0x102a57dcafb12fe 0x3dfe1f08f6994aa) (w 0x9fa7c0c3a714a9 0x295275bceb7044e 0x3e0e209840f07b2 0xe9c4828a5517e9))) (q (q (w 0x18f43264bf59f06 0x8ac357844a9f0b 0x3b6634b8ed88897 0x28327c3c1ed1921) (w 0x287a7c4c95b01da 0x8341a44f8b80fa 0x18f43274f8d8422 0x3e46124827a9f1f)) (q (w 0x238a7c9c6b51365 0xa4a7cac0f50202 0x25d27cbc2fd060e 0x30ca7ccc1f903da) (w 0x88c6a04f9b8456 0xf941f182929f3b 0x7cc1dc8f829f3f 0x3e067c087aa9f43)))))))) (q (q (q (q (q (q (q (w 0xed27b4c1571ed1 0x3cc0bd43b58606 0x1884275892c82f7 0x5027d1c1ab03d2) (w 0x4c00c4fa581ea 0x11ca7d3c00d002e 0x4344624fa98952 0x1cf27d5c94501f6)) (q (w 0x14327d6c5050d6a 0x3ebe23a84710d6a 0x1032067c321019d 0xf641494321920a) (w 0x3ece19389f49f63 0x1a8c4fa87651645 0x1b0c25d847e9f6b 0x3ac3108d191dce))) (q (q (w 0x3ae20c85e5025a 0x12ee5198b8b12e9 0x3dfa68cc3271a81 0x91c1494f7f82ae) (w 0x3ede1f08cb90702 0xc4435a8b411f59 0x8346d389e49f73 0x3ef61f283569f77)) (q (w 0x3f065fc8fbf848e 0x3f0e5fc8f9f1719 0x1f5c0f38f811f05 0xe061c082929f8b) (w 0x4e412382fd0521 0x3e863eb8fa08523 0x3bac3578a5504fd 0xc0c1f04eeb8456)))) (q (q (q (w 0x3ec2596cb2d0826 0x314c7e14fb187ba 0x1bfc3e14fc396ee 0x3f267cf83569f8f) (w 0x298a7e5c7fb1b51 0x3f365628b1b0c7a 0x36366c686c51e95 0xa4a7a5c7df1841)) (q (w 0x2ee244dcf9f1136 0x3da25dcc3df0fbe 0x7e45fa4f6999ca 0x3d0c11e82769f9f) (w 0x3f4e5b28fb49fa3 0x3cc47eac3e3112d 0x10327ebcb6d1b0e 0x22227ecc3110faa))) (q (q (w 0x2a527edc245106e 0x1af411f824f0cd2 0x367c5454fdd8d7e 0x33927efc2150456) (w 0x3f867c18cfb05f2 0xe743d24fe383d6 0x26da3d2cbf70b56 0x2ada5fbc20d180a)) (q (w 0x31241a682231f3e 0x1b1433f4fe585aa 0x3fa65a88a189fcf 0x259a7f5cb511359) (w 0x1a027f6c98b01ce 0x109c2394fef99e2 0x198420e80389fe3 0x3fd662687249fe7))))) (q (q (q (q (w 0x6727f2c1db1fc9 0x171c6b68ab71892 0x3f9430085fb12aa 0x6765fb8feb03b6) (w 0x1b127f2ce931fd9 0x27d47a7835705b6 0x155a7a7c24f1f6a 0x229c45f8abd01d6)) (q (w 0x34a2075c7790a22 0x3fae1938c531a82 0x32427fbc0d917ee 0x1f4457e4ff983d6) (w 0x3fde7fb8fe89ff7 0x75433883d11359 0x2a14648859d0356 0x3ff65c58aaf1f0e))) (q (q (w 0x37a261ac1211869 0x2ff456983cf0796 0x2a6c2238adb0ce2 0x17941f781d10b3a) (w 0x30d40ce8a851f66 0x2abc3c48ffd12ce 0x14444bb8b8b1522 0x2df20ceca511fee)) (q (w 0x3ec0868de996be 0x384a0cec327033a 0x384e2888cbb0b3e 0x2aba558c7891561) (w 0x2a6c31e8ab11f86 0x2a444f083271f66 0x1d3c14e4ab192ee 0x35746c287c70992)))) (q (q (q (w 0x2b1448d83f7032e 0x85415b862d101e 0x22a445088a70706 0xd1c1a48bf90b2e) (w 0x4845578b011ea6 0x26b42fb83d1156a 0x3a4c4b381c31562 0xc9c28889771522)) (q (w 0x262c3bc89e114a2 0x25de07b8de8853b 0x32ca558c327020e 0x2caa659c789072e) (w 0x2cae2d48429010a 0x3e7c4648b8d0701 0x30cc08b822301a2 0xc9c2938fc118a2))) (q (q (w 0x32cc5578ab113c2 0x3b7a068c5111316 0x740a584c9007a 0x6540cb85350f8e) (w 0x203c58d891b0272 0x22a445088a7103a 0x2c047a985a90b2e 0x26b42fb83d10242)) (q (w 0x2ac44b381c301a2 0x1de40ce898b053a 0x2d445288ff70a22 0xd1c5fc8c96807b) (w 0x52e7d88b8c81a3 0x30ca0cec3af188a 0x2784518819d1f3a 0xf601e8b51064e)))))) (q (q (q (q (q (w 0x283a0cec59d1601 0x246c4d4429d9672 0xe0645288a711b2 0x3a4a01ec03d1fd1) (w 0x259c193886d12ee 0x512264c56f16a2 0x280c55a897303da 0x3bd435b899519d6)) (q (w 0x326c506807d15fe 0xf42b684c91432 0xf612d854b0a4e 0x1abc13b82cf06ad) (w 0x3e6c5fc82470456 0x13264f08aaf1522 0x13224bbc6a10ef9 0x2ac63b6877116a2))) (q (q (w 0x2bfe5498e6b144d 0x283a64bc22718b1 0x1dc45588a190a4a 0x2ba44bc403d807a) (w 0x85406c8b829563 0x2552574c345068e 0x14044aa45b78b6e 0xc3c4a0450189ee)) (q (w 0x179c0df8e769937 0xbf4124827c9967 0x1e4c3008b8099d7 0x357630089549703) (w 0x28b43e98b810c6d 0x76e0ed8aaf077e 0x250231bc70d0e75 0x31c4a0473b839e)))) (q (q (q (w 0x2fe03180be945b 0x33f25c0c7d31cad 0x1aa432d4cfd8dee 0x1ba41494de98db6) (w 0x3f0e62c82929f3b 0x183a7f4cab51315 0x110c2688ff7890a 0x3d8c7c585050c62)) (q (w 0x11142b04ffd8fa6 0x3ff42e284429fff 0x34fc7e14ffd9ec6 0x9fc1668bf9148e) (w 0x1f43578fc384f6 0x26e47c850018456 0xcac01a841f0526 0x34fc1a2865d18b2))) (q (q (w 0x278412d8a47069a 0x102a523c6af0456 0x1f643c14d3f83de 0x31066208c8a9f23) (w 0x400e0818c490699 0x12a431d8ee50c61 0x27443da8481090a 0x8ac5cf8fc29dcb)) (q (w 0x262408e89829f87 0x31ac452859f11b2 0x2ec2802c511180e 0xa5c390500785ea) (w 0x12042218ac0852f 0x1a0c1688a451c4e 0x1ac12888af08b2 0x2fe18280be915f))))) (q (q (q (q (w 0x178c270844718ed 0x179c0dc8e76948b 0x389e3a7849e9583 0xa4c4aa870d1f59) (w 0x1e543c986e11f2e 0x2eec4f087b90f7a 0x40263e986b50a0a 0x25020edc5c903b5)) (q (w 0x7cc7f0500b89d6 0x4847e089aca01b 0x1414564500f93c2 0x40467b18f8b03f2) (w 0x2abc1df85c92011 0x16de2e385b6a027 0x405636e84350cc1 0x193a80bc57f0ba5))) (q (q (w 0x2b1444385350672 0x259a19cc7751636 0x26b477a901986ba 0x144419c891509d2) (w 0x18f43c48779007a 0x109c7b190188673 0x3fa219cc03d0672 0x3bd423089ad03da)) (q (w 0xcb47cb8f429fd3 0x93c7da89f516ca 0x2a444f083391536 0x15bc7f489668673) (w 0x1f8c35a833913eb 0xd9219cc3e9155e 0x132c22f4b659bd6 0x2c5a6f5c47508f2)))) (q (q (q (w 0x406e3bc85f5088e 0xf219ccb510671 0x3fa480c501d86ba 0x198280fcaaf007a) (w 0x4086357822d0876 0x13bc811c4f912a9 0x409e3b18bf2a04b 0xce240acf9f1029)) (q (w 0x262a19cd01f0a4a 0x3647c3c0f11f0e 0xce41f487e4a03f 0x1f963a48bfc8673) (w 0x17945e68c171579 0x2002814c59d182f 0x2f3401f890902f6 0x1dd428883ef016a))) (q (q (w 0x2006814859d0726 0xa6219ccb510671 0x33c42105029842a 0x1dd40788e12a057) (w 0x26c42228802a05b 0x2a142348a309363 0x2d72234c33916a2 0x1f046c283d50dfa)) (q (w 0x2b3448d86d5109a 0x228445385a70b2a 0x1dd42fb8f531602 0x2d72426c78901da) (w 0x2252817c5a70b2a 0x68c0cf830f0c02 0x40c66728f690816 0x40c265ac39d1969))))))) (q (q (q (q (q (q (w 0x7cc1ef8cb9171a 0x40ce090884ca063 0x262c81990311359 0x1f7c5558779196a) (w 0x29444f08a3112ce 0xce45a8803d0a22 0xf7c1da8814a063 0x40cc4bf89a115f6)) (q (w 0x1f6c5418779196a 0x28f44e68a2512b6 0x14442349031150a 0x2aba1dac339007a) (w 0xed619c83b515e2 0x1e8455d83831941 0x224c5c88adf121a 0x144464880d90a66))) (q (q (w 0x281c4c544698f12 0xc4423481ab03d6 0x18443ba87e10bca 0xf44b38aaf0b3a) (w 0x11a619c8a31076a 0xf241c181ab0815 0x2aec18887a11bde 0x18443f087890bca)) (q (w 0x22ec4498adf1462 0x14cc5c8890d1636 0x1444557859d01da 0xce401e84690eea) (w 0x220a1dac779076a 0x1c5c5c444698dfa 0x167428887890c12 0x2c6c56f88bb0c32)))) (q (q (q (w 0xed240ac5331126 0x144440a43b596a2 0x188a40ac5e50b3a 0x2fb257dc1cf09d6) (w 0x229445388d91236 0x167c0e28c229943 0x10047964c23983e 0x11844b34f2d94aa)) (q (w 0x259c818c1f90ade 0x15bc2b68a851462 0xce65a88339076a 0xed65428fe9155d) (w 0x14147c58ac91ec5 0x259c1da8a309fd3 0x1dd43bc8800876b 0x2abc51883b50726))) (q (q (w 0xed6518901d007a 0x2a12400cfe31315 0x1eaa80ec9672022 0x208c40047ab83be) (w 0x259c4f087ab135a 0x18aa3d5c311203a 0x40347c1898b0706 0x18ae0fc8aaf13c2)) (q (w 0x20062998b1d0c31 0x259c288862b1509 0x3c47fc898a8c57 0x1dd440a8b1d81b2) (w 0x72458c4f8392ce 0x2aac7c1862a9633 0x2abc19c803d0f56 0x1bd429d462b876a))))) (q (q (q (q (w 0x1794304879d0c32 0x22ec5c8890d0f12 0x14cc4498adf1636 0x2a142ce851101da) (w 0x262c0f98f568a77 0x1dd436587890f4a 0x3acc3e547ab8a22 0x17dc7a988a71236)) (q (w 0x7cc3d589ad0242 0x1de43c487a51316 0x1b2c18887750a22 0xc447d689b30dea) (w 0x13ec39f47ab8d6a 0x2abc3d5853a9d67 0xed419c83110eea 0x3f8229dc03d0c56))) (q (q (w 0x144465a898b13c2 0x2abc19c81e7007a 0x21321dac62b076a 0x2aac0908a510ef2) (w 0x18ac1da89ad155e 0x2a121dac53b007a 0x14ec55583b5102a 0xf43ba862b01da)) (q (w 0x27d454243b5955e 0xed45188aaf0ada 0x15b48188a848a77 0xed42b789670a76) (w 0xed419c8afc876b 0xed62c68c388673 0x3d4a29dc2150681 0x3b7a315cc2b1616)))) (q (q (q (w 0x15823d5c449088e 0x1d94342484d824e 0x2c2e72a898a93eb 0x262c4a08391200d) (w 0x32d60f681f71536 0x26b42308f4f0356 0x3956555803d1dea 0xce43eb87d31462)) (q (w 0x3d47eb8b7c9dbf 0x3d5e0ea8c9117b6 0x1f1c26082c90e0d 0x229c407891b032e) (w 0x32cc55e84991152 0x33cc2f2851112da 0xb263bc83d1037e 0x2df45b68ba71b0d))) (q (q (w 0x3d5c0a1810101ea 0x262c322807d0666 0x1ad401e8a85205a 0x130676f83e90fd2) (w 0x9b446a8f571615 0x18f437b840b0cd2 0x2e3454d823f120a 0x77c1ef8f4f1972)) (q (w 0x2a143bc89e10a22 0xafc7ed426d9556 0x26a480d8e510892 0x1bdc7e6811d1d02) (w 0x1dd412d85110c7a 0x229446c88a1007a 0x1de455e88a71236 0x14cc2168c78857f)))))) (q (q (q (q (q (w 0x245410a8b1b1706 0xf242008e8104ea 0x294c0928b6d049a 0x328415f8b7d1e8a) (w 0x2a6c06c80f50c7a 0x7ac7a78bdb1922 0x9b44d68bb51316 0x294401e87750a22)) (q (w 0x2a142f2877900fa 0x28c43ea8aab1dbe 0x1c92136c3390982 0x109c58844c189d6) (w 0x11e42fb8707888a 0x3bd431789ad08ee 0x1dd4288901f08c2 0x18be357877900fa))) (q (q (w 0x16f42978dd31fe1 0x1d7464b45bd8b1a 0x16f2585c7bb016e 0x31ac22288bb1636) (w 0xe0c585858d0c3a 0x3d5c4d681bf016a 0x1f44f087750a22 0x262c36d85e50d5e)) (q (w 0x16f63f48a85205a 0x2c46548862f1462 0x2e9e5b684011e61 0x7ac6488bdb1e15) (w 0x2e8456f8bec98f3 0x262c60f889317db 0x3d3c54d8ba718f2 0x2a142f287790a22)))) (q (q (q (w 0x18bc58887d51556 0xf41368a910d5e 0x2a12136c9670672 0x2c4651887d70bca) (w 0xf4136833906ba 0x32ce1ae8a30992f 0x9b419c8a850fae 0xd741364edf807a)) (q (w 0x73c09c4f0b807a 0x9f27c1c051136a 0x93c3518fad9e5a 0x278452882bf1536) (w 0x3e0c51887d51556 0x1de47a988a9103a 0x3b7c64b83391e16 0x96c136803d01da))) (q (q (w 0x3da405d8c66857f 0x102c5c6830314aa 0x26b47b4c3df03b2 0x28c41dc82bf0242) (w 0x262c4f083391e16 0x325c1368edf1846 0x1fba15fc511007a 0x6e44a089ad061e)) (q (w 0x20b2785c1ab039e 0x4e4310801d09c2 0x2c6c45c85351e16 0x22a44508acb103a) (w 0x2aac7a9859b0b1e 0x1f541dc87791872 0x29443ba835d1462 0x1444611898b01da))))) (q (q (q (q (w 0x28c41dc8f689f07 0x3e0c09089ad06ba 0x3b7c611898b057e 0xf4288826d192e) (w 0x26b2136c9e10672 0xd0215fcef50bee 0x325e3ba8b830eae 0xafe54282bf12cd)) (q (w 0x3b7e2da85c512a9 0x18d471f85b512a9 0x179415f4f6999fe 0x2a1480f803c9f9b) (w 0x3d8c72a4fd792ce 0x2c6c29a8e55884e 0x14443bc8abd1142 0x2a127edc03d0eea))) (q (q (w 0x3f5c7ed4fe199fe 0x3f6e5428fcd12ce 0x17241dc831113d9 0x364078898b1782) (w 0x1e4c77249ed83f2 0x40747f0869912aa 0x1de44f68b010b1a 0x152c7ed8a3103f2)) (q (w 0x9b419c803d0eea 0x2a147e6864512ce 0x155c10f8fca93db 0x20145658adf192e) (w 0x144429a889d1126 0x1de4528803d0eea 0x25041c88b2b1caa 0xf4409381251316)))) (q (q (q (w 0x26b40d581ed03ee 0x1dd42888ef508c2 0x17ec4aa4b2b807a 0x2cac4b34c979c7e) (w 0x3f5c4f68a851f9a 0x2cae7e78a3093db 0x278419c8a8513da 0xb224f6c96704da)) (q (w 0x2d2164c0b5071e 0x262c0ea89ad067a 0x38fe06c8c91205a 0x3d472d4e55807a) (w 0x40b44c58bdb1922 0xa0c1f34bdb807a 0x1d843ca80bb06a6 0xe0c690858d0f72))) (q (q (w 0x7544d680b507a2 0x262c72a8bdb0356 0xce401e8775205a 0x2f6e1f4826d13c2) (w 0x1eac37c885d14a5 0x14442cd858f13a6 0x1bd469c8a9a90bb 0x1cf411f824f0ef2)) (q (w 0x2aac1888bbf0d6a 0x186c03e84df09d6 0x224c58d8ba11176 0x7d460f859f1282) (w 0x3f8c5fa898b0356 0x2cb24e9c9e10a22 0x28c2596c1df1f02 0x3f344f68bdb13a6))))))))) (q (q (q (q (q (q (q (q (w 0x259c1368339007a 0x259c0f08f6893a7 0x1d746f449ed950a 0xf447404b819702) (w 0x2e0411380ba977f 0x2bb205dc6db1ca6 0x25041c88aed85ea 0x7b40fb8a9b1316)) (q (w 0x2aac2308f4f0356 0x1cd42698f8a9703 0x16d42e2895509ea 0x2e0435486db0176) (w 0x3bd44d689e107a2 0x325a05dca8512ce 0x259c0f089ed1fc2 0xafc05d44f5950a))) (q (q (w 0x274c548826d007a 0xce45428b2b0672 0x2ee4b3826d13c2 0x14e215fc6af1ead) (w 0x24041498cb1056e 0x1e1c3ca8aab0dd2 0x29443dc8b550f7a 0x38fc338490193c2)) (q (w 0xe3c1c289010b1a 0x2d41e88cf30706 0x262c15f89ad037e 0xf43ba8779205a) (w 0x274c548826d0672 0x3a2215fc9670176 0x19c6652861909ca 0x13ac55583111e0d)))) (q (q (q (w 0x22ec30d84df0d5e 0x26b44a08b1b0bce 0x77c0fa8c1f0b3e 0x3f8c5fa898b0356) (w 0x28c44f6c9e10a22 0x274c54880bb057e 0x9b419c803d12ce 0xafe816898a8177)) (q (w 0x274e01e835d0175 0x1ef455584051f25 0x1d5c32686cb0da2 0x5b4424821d0682) (w 0x65c0c983d307aa 0x1fec3fc847f013e 0x2b1409c805300ae 0x20744078805019e))) (q (q (w 0x16a42cb88a91142 0x14443bc8c391ea6 0xf40768a510eea 0x1a4c4a08fa11316) (w 0x4841368bf50356 0x3f144d685f70176 0xce44e98a3113c2 0x14c02b8430813f)) (q (w 0x33c58d81390a6a 0x16a445488a1103a 0x14443bc8c391ea6 0x14e09080ed0eea) (w 0x2ec528803d013e 0x1a4c4a08fa11316 0x17dc1368bf50356 0x28c44f08fc5135a))))) (q (q (q (q (w 0x17dc1da833913a6 0x1dd47e289ad0242 0x2ec07689e10672 0x2a144e98a31007a) (w 0x1c34385845e813f 0x1cf436d8905137e 0xc4435a873f081a 0x186c26f84eb1556)) (q (w 0x307c2cf8b1b1176 0x78c0ec89411316 0x152c2938b6f07be 0x27845fa81ab0a22) (w 0x3ec420640cf8bca 0x10c618886e302db 0x1ef22d4c7790c55 0x16a42c68aab0862))) (q (q (w 0x7bc4a087791602 0x27845fa81ab0772 0x167c61c462b8bca 0x26b4090862b1316) (w 0x3b43ba85e5019e 0x274c518809f019f 0xce401e826d0176 0x2ee03d827e813f)) (q (w 0x30aa136cb51013d 0x13ac17a8ff503a6 0x18ae6768a7c8673 0x1882011c0231b51) (w 0x308a4dfc71f189a 0x307a595c5e50a22 0x2c4c4c14b819722 0x3136671895e97b7)))) (q (q (q (w 0x256a5f6c77917d9 0xfc2344c918132 0x325e3b08ce688d3 0x1eac3c7814f10c1) (w 0x6ac30d4ce7824a 0x39443d54da98822 0x3e944564de9980e 0x25d47d18e631a16)) (q (w 0x2fb444988b9183e 0x28bc2888b131452 0x17943e889510f9a 0x1f44501877f15de) (w 0x35b412c4e538efe 0x3b141938e6306aa 0x31842cf8bed1172 0x394c1998b131452))) (q (q (w 0x1f444a887cd145e 0x1dfc57785e504da 0x2aa43dc4c618f36 0x30e4453858d1236) (w 0x338a554c779157a 0xd7c0434e538fa2 0x396e630826d1cab 0x236c72887ab0239)) (q (w 0x1de407580dd1236 0x9641aa4ec58bca 0x376464089cf0506 0x37cc1938da31822) (w 0x2fba4e7c7d10766 0xee455481231942 0x14cc2cf858f12e6 0x231c531821b1d8a)))))) (q (q (q (q (q (w 0x1dc431e8bed1126 0x281451b8a0f142e 0x1aac4e78a1113ce 0x394c72d877d0d62) (w 0x9b428885270bca 0x1de43e88c610256 0x338c35589ce9553 0x3d943e8877d141a)) (q (w 0x9b42938aa91caa 0x28a24e7cc610256 0x246c60687c10ca2 0x1de42f28abd114e) (w 0x167c5508c808ca3 0x86c76285330b1a 0x2fb444988c714c6 0x18f43b885e50dee))) (q (q (w 0x1a7c3558a29144e 0x14447b2877d144a 0x287413689e918c2 0x396c5018e7f145e) (w 0x194451347c1939e 0x22b2328c7430ee2 0x28a44ba82571832 0x289c3b8836512a6)) (q (w 0x8fc6198cd50462 0x2aa61e48f9f17f2 0x12ee06c80e70975 0x1e44667849f144d) (w 0x28a437e86ff0e9e 0xf2448387c70f8a 0x22b410a8cf1156e 0x2a8460c8c1d1866)))) (q (q (q (w 0x2c042cf858f12ea 0xc9c73f8a2f143a 0x273c72d8a030976 0x246c4508ac518c2) (w 0x17943bc8abd114e 0x19443e08aef0f36 0x2bbc4e78e7f145e 0x2aa44cb44bb8f82)) (q (w 0x4846b68ab706aa 0x2bbc2f283270976 0x280c73f8a2f0f82 0x273c4dd8c611cb6) (w 0x12ec7358a2a8977 0x12ec3438c548977 0x12ec34387848ca3 0x1a345a889e88f0b))) (q (q (w 0x1f345178b131452 0x12ee32884bb0f0a 0x1d32328c7930f71 0x8da3c2c31d15ba) (w 0x1c2439e42a98552 0x25546e98df10f83 0x3a8c4f087930f2a 0x196432d843519f2)) (q (w 0x241e34a86410db6 0x196401887ad030d 0x77c72e40318cba 0x2c6c54b8e889377) (w 0x1ef445d88b90b1a 0xa541538cf30c42 0xf247d881bd09d6 0x2f742078aab1282))))) (q (q (q (q (w 0x14440f58bc11a36 0x1de42f2877113c2 0x262a4e7c9bb135a 0x2a5e4d689e9976a) (w 0x179428889bb139e 0x2aa67d888f89543 0x27845508bef876e 0x12ec4b3828f1536)) (q (w 0xd5412b8b7c9543 0x368c193810701ee 0x2a6c4b38aa11432 0x167c4c54c118976) (w 0x333e04c8a8498c3 0x12ec04f89ff1822 0x33e67778fb09823 0x262c0f58bc1081e))) (q (q (w 0x27844dd89ad176a 0x27844b3851117de 0x2a4434a85e50c82 0x2fbe25d8a9b1822) (w 0x20fe0f58103107d 0x376632c84351789 0x20fc6ec86e91a31 0x1a545f78a190766)) (q (w 0x19044f089670a4e 0x12ec54d8c111522 0x33e42094bef8c22 0x350c4924c11881e) (w 0x30441db89051f62 0x2fbc6674c118c82 0x2fbe25d809f13fe 0x95c1978d0b16f9)))) (q (q (q (w 0x2d7267cc35706a6 0x1f1c21484e10dfe 0x14bc30c8d85194a 0x229c58d88b91236) (w 0x389a685c8a11596 0x1f1c3e286ff0dfa 0x72470a46ff9b0a 0x262c67080f10b3e)) (q (w 0x102c47c8cf9050e 0x262a68cc77507be 0x34644d68bb519f2 0x11f40114d438a22) (w 0x3cc101888308f6 0x329437f40238ef2 0x224c44c8adf119a 0x301c07180228407))) (q (q (w 0x144468585331e8a 0xad2011c7750ef2 0x2f2404681010476 0x331c36582f31282) (w 0x3d6437e84e11ab6 0x245c5f48f45180e 0x3a2446388e70dfe 0x80c011859b0b1e)) (q (w 0xf242008fb1052a 0x26b45da898b1a86 0x2a6c4f085111a32 0x1dd41998779150a) (w 0x27c4ff82190c8a 0x7ac0ef8a968047 0xff41db88f888f7 0x10ec08080308dfb))))))) (q (q (q (q (q (q (w 0x2b7c45d86708063 0x144429788931636 0x3d40b341018ef2 0x1eec0c381850f26) (w 0xaac21381010b1a 0xa543748c590cb2 0x33e41e48fb107b2 0x190434a8bb51316)) (q (w 0x8c68c8a91135a 0x14443ba847b0dfa 0x2a6c4f08967051e 0x2a143ea8aab1622) (w 0x8e25d8bef0fae 0x156c39280cd08d1 0x23b4299842d180e 0x22f458d8c471596))) (q (q (w 0x144430c88bb1172 0x262a0b3c7710ef2 0x11a62c6859f102e 0x33840b3c4eb02cd) (w 0xbcc0b3452f85c2 0x854101853282cf 0x26b46d18da701b2 0x144420583c90fde)) (q (w 0x11a41d987710ef2 0x7d404f8a850c8a 0x11a429781671282 0x27c4ff86451912) (w 0x3ec20b3c3b3150a 0x80e51f8ab713c2 0x59c54886410d2a 0x259c14780231432)))) (q (q (q (w 0x1f545558b111536 0x8e25d8bef0fae 0x124438c8e511eb1 0x19720b3c61909ca) (w 0x241a234c6591d5a 0x259c5508a9113da 0x124625d83331536 0x27843478bf513fd)) (q (w 0x12ec4b385e508f6 0x3044548452f8a22 0x1244555847b0a5e 0x259c01186870a22) (w 0x179425d8a9b13c2 0x2b7c45d81668923 0x224c58d803f1596 0x3c460f88fb1602))) (q (q (w 0x17943bc87750a22 0x1f41278fac82cf 0x2784343868f13fe 0x14be3ea8aab1536) (w 0x224a0b3c59f02cd 0x14d42cd858f1d12 0x50414a80d90202 0x11a41e48fb1084e)) (q (w 0xee40188f4f19f2 0x2a4432081671316 0x1f5423d8aab0a5e 0xa3c28885e50922) (w 0x27844b380230d0e 0x12ec3ba83331536 0x40747b240318ef2 0x59e54287d70203))))) (q (q (q (q (w 0x2fd4234cf651509 0xc454287d703f2 0xc625d89e112ce 0x179c58d84eb1bed) (w 0x14be0fc8a848923 0x26c2338c9e1105d 0x1bf66d180d90276 0x167c2938a910ee2)) (q (w 0x1c664f0883f1316 0x205e32086db1bb1 0x184440b87190ce1 0x149c1d989e1107e) (w 0x19c40808a848ce3 0x1904101410192ce 0x34347d989fe8407 0x40455586870406))) (q (q (w 0x1a45be41018d0e 0x10ec11a865c8ce3 0x34341018a9a8e33 0x80e34387d51556) (w 0x41c07b88af16f9 0x80c4ff90011b46 0x1a1c29381010faa 0x286454d89e10046)) (q (w 0x8e25d89670062 0xc67d8832f06a1 0x37c421a8efb13bd 0x40632d86590f26) (w 0x80e5cf8a5504f9 0x34bc6ea875d0201 0x3646d141018db6 0x10ec1168ed8902f)))) (q (q (q (w 0x20fe45d8618905f 0x8e25d8aa30045 0x26b2441caa3139d 0x10b421489bb19ce) (w 0x167c5c188931872 0x262c0788c1f11f6 0x8640b385e51106 0x27fc4b3828f0a22)) (q (w 0x18f43b88aa3013e 0x163437e8a84915f 0x286478f8c8103f2 0x27c4b38527115e) (w 0x40454887711546 0x22bc54846fd93c2 0x11c2457c6fd0d4e 0x200c3c984451ba6))) (q (q (w 0x36409d84631bb6 0x16345428da31b8a 0x3c7c6408df103f2 0x1dc44578a191912) (w 0x259c37e86a71522 0x1bf6551809f13c2 0x333c288888313d1 0x2a8c04f89ff051e)) (q (w 0x259c4dd89ad0bee 0xb8426089409007 0x2fb42098bdd11ce 0x1bdc4f0851108f6) (w 0x1edc3b083549107 0x3ec41ee86e904b2 0x2a140fc8e63081e 0x198c4018a911106)))))) (q (q (q (q (q (w 0x2aac551809f13c2 0x26ec4d685f70dfa 0x118c23a480392ce 0x368c35c8c8119e2) (w 0xc62441c069064e 0x103c1ab81f510ae 0x220c1188fb1081a 0x369c08380f716fa)) (q (w 0x200c50c89e11b46 0x2a8c331809f0dfa 0x404548431992ce 0x2784346868b1556) (w 0x10c473746fd8d0e 0x307c58d88bb0c36 0x2cb44d685e70a22 0x167c20981ab13c2))) (q (q (w 0x186e1888bc11316 0x278450c8bb71f61 0x4074188840d0c36 0x14ba30dc96700fa) (w 0x400450c8bf513da 0x186c55586891522 0xc6434386fd13fe 0x12ec4f089670046)) (q (w 0x111463987248633 0x2f5c60382e11eea 0xf7c1ab8ca10816 0x239c37b877b0cc6) (w 0x3614636452f97da 0x236448d8d391ca2 0x2af458b88a5114e 0x221230dc63d0ef6)))) (q (q (q (w 0x245430e878f0316 0x37a4526885d08fe 0x49c0928ca10ff6 0x1b4429789ad0c36) (w 0x86c531864d084e 0x2a4431e821913b6 0x1bdc3bd86630d72 0x1dd4551809f13fe)) (q (w 0x231c45c889308f6 0x49e2888aab17da 0x5ec29981290a69 0x2934603855b0892) (w 0x1dd4551877b1942 0x4a62888bed1126 0x62e3bd8ca11579 0xd5c170823f04c9))) (q (q (w 0x390c7d8461b8816 0x2f444a046fd8802 0x49c32281291b16 0x144423d8bed1172) (w 0x1f5c5428967051e 0x26a2093c7d51556 0x1eea094cba115be 0x28c4648653005e)) (q (w 0x26b44a082310a5e 0x6cc0e484df1522 0x1a43b884270356 0x14cc59a861d0c32) (w 0x224c45c8b7d0b3e 0x36408380f71316 0x368c6d385db17da 0x259c28881271432))))) (q (q (q (q (w 0x2a143ea8aab13c2 0x326c75b41278fae 0x2ed470a89ad0392 0x2c7463c898b0b3e) (w 0x400450c8775174e 0x1a244ff8a9100fa 0x2a1409386870d1a 0x1f543eb8b111556)) (q (w 0x14444b389e10632 0xa12093c0230976 0x2ed4234428583be 0x144414289ad0bee) (w 0x2414551809f12ce 0x28641dc898b13c2 0xc6625d81270766 0xb6c26f88bb1b51))) (q (q (w 0x307c39b873f1636 0x59c36d85e50b3e 0x1a2c5558a911be2 0x1a1c4f085110d1a) (w 0x11ee123820282cf 0x259c0b389ff00fa 0xe9c01183190d0e 0xee44c589e1120a)) (q (w 0x12ec09383b31432 0x186403c8e8a8047 0x2c6c0e488bb1282 0x167c60f89ad1c2a) (w 0x101c2048a85176a 0x1dd401187d71622 0x262c50c890501e2 0x12ec288896713c2)))) (q (q (q (w 0x8e09383b30772 0x49e0ba80851a91 0x24920b3c47b1209 0x3f9c340431985a2) (w 0x8c09580ca880f 0x10c47a7447b8976 0x4842fb83b50f7a 0x27840678bf51606)) (q (w 0x8c07687750976 0x12ec54d847b13fe 0x14be1ef89ac88f7 0x30e46e381211359) (w 0x8e43b8858d1586 0x18666d38a911902 0x314430c82311a81 0x2a141938da70bca))) (q (q (w 0x186601188171eca 0x96c25d847b1432 0x200e7d883508ca7 0x2784193824f138e) (w 0x286432989ff0976 0x11ee25d8a9b08f6 0x12ec23d83b3031d 0x26e2329c0230256)) (q (w 0x29541018f430062 0x194c4ff86a30496 0x278423d83b7074e 0x63a018c4bb1536) (w 0x12ec011818f8256 0x110c0a489c08497 0x11c43c287f70d2a 0x116412b87fb08ee)))))))) (q (q (q (q (q (q (w 0x16402a84df1962 0x4e43108b7d00a2 0x22e448d8c1903de 0x229c4c58941103a) (w 0x16a445488a11596 0x6e42ad859f0b1e 0x310c4d681211582 0x205c6d18da70066)) (q (w 0x294455185110496 0x1f545558b111536 0x8c29387d7150a 0x15601887790976) (w 0x12ec3ea8f4f13fd 0x262c5958a1880b3 0x16402a83b90766 0x2a6c01887d7150a))) (q (q (w 0x402018c4bb0046 0x96c30c40558d4e 0x3ec202cc24b0976 0xc442068101938e) (w 0x291c54886891556 0x1a242188aaa88f7 0x25041da80530f7a 0x1a4c09085f71316)) (q (w 0x2a1458181ab1f42 0x1dd407680cf17ea 0x27c4f08a510046 0x2862029c4bb1546) (w 0x27c4f0805308f6 0x12ec551805913fe 0x1663448aaa80a7 0x186a067c68d0315)))) (q (q (q (w 0x26b42cf8d3507be 0x4c4090861d1856 0x20ec45c80cf0266 0x92c6d38bed042a) (w 0x2aac58880230d1a 0x12ec3eb8a850faa 0xa4c1968fb6819f 0x1ea43748b8d1efe)) (q (w 0x26b458581d907be 0x38544c581210b1a 0x3b46118f0b1f06 0x2a445238a190eea) (w 0x27fc04f86870d12 0x2c445558a85019e 0x144402987d50fae 0x12ec4f08aa30046))) (q (q (w 0x141461840318062 0x8c1d9818e80a7 0x27fa011c4bb0062 0x24141db80230296) (w 0x8e25d803113c2 0x37c2018c2471fa1 0x10d460440cf9baa 0x4ce27887c08263)) (q (w 0x8e25d80231461 0x8a0a5c35b1431 0x1b8c149418b86c2 0x1e5417487bd031f) (w 0x19c2125c7b90eba 0x1c2471d43b580e6 0xb36166873688f7 0x8a25dcd230525))))) (q (q (q (q (w 0x1a2c7c2458f86b6 0xb3616b82cc8b53 0x52e0118e7f0295 0x21a30cc1c312fd) (w 0x163c4ff414b8296 0x337414c458f9432 0x194e7cf88f88c37 0x12ea338c7951f39)) (q (w 0x12ee3dd86e91f3e 0x1ed2349c6cb0e45 0x8a3d4c6e70ba2 0x1d0c58647c1916a) (w 0x205e0f481448fef 0x22e403c8cbb12e6 0x1a1c19c8bed1256 0x2c4c3c08a371422))) (q (q (w 0x28342f28361129e 0x285c4f3877f0f9e 0x52e0a580230f82 0x1ef23e0c4a913a1) (w 0x19c61d687b90ce2 0x1ed21e1c3750785 0xcb41a947c18f82 0x3dea42ecf9f0526)) (q (w 0x23c25b48838df2 0x1b9c21a85d109fa 0x25042e48bc6896f 0x6ac0d881bb1316) (w 0x52c2c745c9950a 0x17461938eae8b1f 0x276a452c6a72029 0x1de472848af8d16)))) (q (q (q (w 0x14e3e9805291f3 0x317a23dc69b08f5 0xfe44b8441b8836 0x23ee2b88f0487f3) (w 0x2eba2f8c5170be1 0x1a241f649078eee 0x1fc614787f087db 0x1b5210dc7710435)) (q (w 0x1a2414646d58ede 0x121e3bb8486851b 0x38ca4b8c1f31e95 0x1dac64549b18ede) (w 0x5ee076817a9383 0x25b24e7c5ed1b15 0x105c416496d837e 0x276e2b68e12905b))) (q (q (w 0x5923d2c76f0f49 0x10643d541658d76 0x10c63ea84308833 0x4a21c0c7770701) (w 0x1af444141298eee 0x220e7c68d288f57 0x2b6a4efc77b162d 0x1ddc4d449e98a2e)) (q (w 0x3467c680d09353 0x186a4f6c5711581 0x1a3470d461b8d12 0x29360d78b46948f) (w 0x6a224fcd9f093d 0x1d9c2a141a98836 0xefc08885cf068e 0x2fe0eb80be8837)))))) (q (q (q (q (q (w 0x27b20ebc56d13d1 0xeb425d49e98242 0x6a63b681a88977 0x1dc42ed89db17b5) (w 0x11c24f6ca8912be 0x3eac213806519e2 0x2e2c29a891f09be 0x224c47383391de2)) (q (w 0x276c5f686f7128a 0x39fc3b8868b12ca 0x1794193851112ba 0x19ec8024a638046) (w 0x1e430b842709be 0x248429985351de2 0x2fb419c889311ce 0x1dc44ed89890dee))) (q (q (w 0x32ea30bc5e50a22 0x2a3c4c08bed1172 0x39fc3c086870c2e 0x17944f68a630bb6) (w 0x185e0c58b390046 0x8fc7788b4d1a71 0x11c41aa84df0cf7 0x109c4718cf100d2)) (q (w 0x33541a38ae901ee 0x18f43b88687064e 0x27b63c086ab14f6 0x3a444d081b11761) (w 0x27b4531c38317f2 0xbc437b85db12fe 0x33b44e68a8312b6 0x185c315818b1cfe)))) (q (q (q (w 0x8c28883271626 0x62e04387790296 0x1ee43de8795031d 0x8a1d6c3ad031f) (w 0x2d440c5461786ba 0x27b677988528317 0x2e747318f950281 0x2a862fb8bbe952f)) (q (w 0x15b44f9835b1419 0x1dfa560c18b1eca 0x15b45608ac395de 0x15543364ac18316) (w 0x15bc2b68c908aab 0x62c2b7894d0316 0xc9c4e68a62929b 0x1c92531c5db12fe))) (q (q (w 0x2b14473864f13f6 0x8fc69c88d51742 0x238c678806906aa 0x33541a3821501ee) (w 0x1de41938a631866 0x18f473f8a830dee 0x1a343b88b1314fa 0x2a0c1788b1314fa)) (q (w 0x29ea4fdc56d1cfe 0x15b44fd8a639672 0x27ee2b689f31586 0x62c560894d1eca) (w 0xf3c72c418b96a2 0x17944758281114e 0x19fc22288df0dea 0x198c1278b230d22))))) (q (q (q (q (w 0x1c54343825b1546 0x237e2fd8d5c8d23 0x28644b3856f0c2d 0x3d5c15f46178316) (w 0x274c3438a19150a 0x163c0c58aa30046 0x163c30b8ef50c2e 0x1a4433c8ad4857f)) (q (w 0x19e6343824f1f6a 0x14d4603842d0831 0x245448b8b1b17d2 0x19e454d8bd30f8e) (w 0x294438a82c9024a 0x75c1e88aa313a6 0x166c05a8385071e 0x17dc28881bf1c2a))) (q (q (w 0x3d3c54d41258eea 0x4940ebcaab0d12 0x8c4e98a19150a 0x62c15f89ad1546) (w 0x1c1c7b141258b1e 0x75c164c5111f16 0x185c50c8775024a 0x1de4551858f13a6)) (q (w 0x62c15f89ad0bee 0x16f448041258046 0xe0c1c2838f0b1a 0x6fc05a8cf31a42) (w 0x1dd41f48aa3150a 0x185c1e885f70ef2 0x26b40928a910b1e 0x62c50c8023057e)))) (q (q (q (w 0x1de43ba82c8870b 0x26b42c786170bee 0xe140c58a19057e 0x17247a78cb4871f) (w 0x2aac30884610c5e 0x2a441c2838f0046 0x185c2c78a19024a 0x4960c582bf135a)) (q (w 0x62c15fc36112cd 0xf2455b43858046 0x1d0c45c8adf0f8a 0x176c4c589db1976) (w 0x62c2f28779024a 0x1cc41d6438f8046 0x93467580b704fa 0x30cc4dc8b7d0446))) (q (w 0x16341df8ab916c2 0x1dc44ed8e151316 0x2784288879b0992 0x274c34381250bca) (w 0x62c551802313fe 0x16f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1805979735667294212),(5,954862087519273109),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(17,1139459090075525184),(19,515044718053547161499015979150),(22,13221699717),(23,66800826099900788803485832),(24,70126110063690805383889065),(30,6235476935654773530676),(41,1139543212245655728),(42,77380587593330981445533858),(44,1117024656030490725),(67,1376296),(69,74961075454362628134158481),(76,1843241),(77,1085494518890045575),(78,111225344855152483302244369),(79,74959636293042663672438869),(83,4422080338314117699579800034803847),(88,67102983767833649421090950),(90,436884902009806879),(91,5132046346142506315022785830977556),(93,1044931881915941009),(95,6383334645262242160775),(101,136349642825769),(103,633901773564567400001813487778),(104,58035486812987758201766036),(117,8701416192574814622396865967235093),(128,9334921801040624165026),(140,123160269340830),(141,954862087519248519),(142,1612350795918647366),(146,9334863197614310596628),(147,3166850113202627106908418604445470220431294481),(148,15237519568823500128294),(152,1139538264443338957),(153,9445818460808339382448),(155,1139534415078768788),(165,76473745379914300466585685),(169,1270082716897075218),(170,968373436358566035),(174,986386185466314899),(176,837758051981418645),(178,279807395833728110513388732462),(179,626467784697234562638473871496),(181,8855301925678172479529),(182,9445602263833278513314),(187,12617996333166656643094),(189,3136185199805092503558),(197,1139547600761561108),(199,77380587593326033307549858),(206,20771581045703950444950140085680128020),(212,3791296842547965806306443742599900221635870724),(235,1117024660325474405),(237,626472622171562579068424790140),(242,8302034719708084838542),(257,8560158547195238596744),(258,77380144848956866029813934),(259,1139534415213011092),(260,123708011389064),(261,1616859344019447902),(269,107598235323386772274356229),(272,10773132750418941878276),(279,99517413433477),(281,8707908163811694452869),(283,810742502202318980),(284,1026915284316102788),(285,1026919682362613892),(286,1026919682631049348),(290,1324083581899038726),(293,633901773564580931693564100770),(300,1035923583082487942),(302,7261394825205866787613916289900581),(305,954848893111279751),(308,8892402627796626940069),(310,6235476935654840655957),(313,8265100717857529208985),(320,1769972931565568044),(322,1153027619224281241),(324,302091525540489566283062984774),(326,107599010140683813456879657),(327,548888),(328,46527868487643610572625837251860021268),(329,102266259734690),(331,111225344864161882049978405),(332,107598678099293235598630948),(334,136901278072884),(340,851279296895164548),(348,13577312602188096593959),(351,136349642924073),(356,328069589677272197874363915792410133307412),(357,37782141889192951520952351),(358,9445818463007429484711),(362,122057536045215),(367,9445602259984048185489),(369,14905446628855839596585),(372,1085495069049110703),(393,12876304794493026664514),(396,1044962122512343215),(397,8855301951524280041616),(400,77380587377136757714043042),(402,32038858743756181790359570),(412,279807698175895012607900786705),(415,7785255666367503343748),(434,4169428086951623770150),(438,14020088509750529499195),(440,15503909074),(441,120960574529669),(444,9298289542015040790696),(448,12654975398504162902054),(450,76470166297188304672858132),(455,76470203231209398628687892),(466,125908847075538),(470,77380587593326032367927453),(474,136349710696585),(481,7084410015749225414812),(483,1135011022027219100),(486,106113409425556),(496,869299742987010207),(502,13245325257006199382081),(503,4612122915425703477313),(508,106115691356337),(515,8855482117502895767718),(522,218259904036963),(524,262474421489161483201370275844),(525,139102516584605),(526,138554573168781),(527,887298196832829572),(528,896305396087570564),(529,950348591616016516),(530,124804368744580),(535,1459212463857246212),(536,76473450488728050480783522),(545,1026937276964839556),(549,1031432078955454612),(550,1468229558850871302),(559,1035945575865442438),(560,11342708889),(561,125359158239381),(564,16644374624),(573,132506655146191),(575,15053020595190753755202),(577,923326993851793540),(579,1720442134777831503),(580,932334193106534532),(582,117108659953811),(583,986377388634980484),(584,6916581478613943833437058046877713),(585,119860593524899),(587,37783433336941040001228877),(591,3969690555134157295794631275832246199942234148),(597,1153060606586691772),(599,32038674249289998237229062),(601,1035950524204638342),(602,815235655193903188),(603,1139536613564719249),(605,626473226191728006767756697757),(608,111225344864159682556985361),(611,58337681405932862709162129),(612,1116992224732610660),(615,8117436686676624883865),(628,1720443782971269151),(630,277330608654923736974124138512),(634,9445872512795128102936),(640,1117016417277452433),(650,1022571721747150195846537592854),(658,16711983273),(663,136352395419678),(664,12544200349672429617172),(668,1842030525603495980),(669,93093376058321316285399060),(670,14430150791),(671,117110136438931),(682,7261394823392441142179232452231191),(684,12617996333166656798742),(686,1035946125889519784),(687,12618009843414641926169),(693,14899929278),(701,93092785762510957579747364),(702,129661795582611912733114394),(711,9334863241594842832981),(724,107598678076772488547999780),(727,2150173130585465956269840052797468),(731,1117016417478754461),(744,125906229338245),(746,1135030266232471708),(748,711654512695975969),(749,139100368904345),(756,67797767502730360792979215978949263392),(760,103367511418528140332621849),(770,118211594543263),(772,1720443784515035223),(774,37783285731459402226376733),(780,8264843959344669401113),(781,287236245327382478658266857508),(789,1139547610358268000),(790,3547457),(795,77380144848943670346776751),(799,1711436584387518493),(801,302093036476403157884106948640),(808,1153060607593504956),(809,127005137059999),(824,77380587539282836839481501),(825,2393564522011669845528404686012438),(826,77380144848956314797605031),(829,27750028016151047919899036212422778921),(841,13577871053491706396720),(844,1153045214430617760),(865,15089828501747556081668),(866,131957435981998),(867,14020088509751603191861),(868,1720443784716410974),(874,14020088513050473570349),(875,1085494518219407496),(885,8449626711987856973988),(887,1080994217999302828),(888,1135039063399170220),(889,1135037413527748780),(894,5213094309532540199461927445995656),(895,285878855963059805452933240509144617846500736966623263),(896,106390084249006641569308697),(903,1080943079768596521),(904,131957436039342),(905,131407076245678),(908,1044961022799421573),(909,20605184100368234344513846969725632540),(925,1116971878934913049),(934,210013029646387),(941,128150638416193211930918962),(962,210017861746739),(965,14020088509751603454037),(966,1819512527936544812),(971,1017933926738911410),(972,138555311210682),(977,1711436585126035516),(978,309521886043736398337828888605),(979,14430027942),(980,9445872513899338244253),(981,279808000370424893023302664236),(992,77380587633869427754893521),(995,210014103650366),(996,194071185047614),(1010,2535595865248236584062326535585824),(1014,1751936540138848260),(1015,869298093987987615),(1016,1106912743459221716996),(1017,1787965337157812228),(1018,93394131665628081068408852),(1019,292189214410294069842731008032),(1020,1823994134176776196),(1021,1842008532686258180),(1022,117110136324243),(1023,1445724207648047164),(1024,2352999702804366491168061698736148),(1025,869292596161462434),(1026,3547445),(1027,1711436585461653596),(1028,3252489),(1029,81304430810679363213336642),(1030,3318031),(1031,3547423),(1032,1751958533056086060),(1033,14352044320389790793794),(1034,309520072839514951177411928084),(1035,86321931624584),(1038,3547417),(1040,3318043),(1041,4612122915973311488029),(1042,3416349),(1043,309521886412797393246775394364),(1044,3547421),(1045,3383583),(1046,32040223973969267557703684),(1047,127008962322565),(1049,36876406948852789460844624),(1050,12752117895),(1051,3252519),(1052,3350823),(1054,1130533264211607716),(1055,15348127970173423124560),(1056,3547433),(1057,14499618272979467206722),(1058,136350784454680),(1059,1783483730447679532),(1060,1819512527466643500),(1061,120960709206164),(1062,846786653651258483701306351623),(1064,14942340130748496445506),(1066,3416373),(1067,1153027620096827559),(1069,2039848),(1070,95669055668383),(1071,3350841),(1072,124826092304153396034289690),(1073,262462633392378466706752110620),(1074,3350845),(1078,99517144965253),(1081,1026920232789418132),(1082,125355601207437),(1083,3252549),(1085,3252551),(1088,80273342496875),(1089,12886384788),(1090,126035018123768025208995866),(1091,126035018231867610875183154),(1092,14610298737421724516418),(1093,129359564235807841105625138),(1094,756685010740740136),(1095,1026900988382969956),(1096,3099395315889445421062),(1098,113260906021007),(1099,105015844151461),(1101,67101803230257777208451229),(1103,17181114392),(1105,869294245831483545),(1106,132506520756388),(1107,3514711),(1109,954843394345042004),(1110,864771401797632064),(1111,13134545706772720951337),(1112,1134987379439861884),(1113,120960574496901),(1114,11274821685),(1115,1080944183911415920),(1119,3514721),(1120,963850593599782998),(1122,684627416702812184),(1124,1139548706582134946),(1125,3449189),(1126,3481957),(1127,1031445275242373253),(1129,4612194981816908087334),(1131,3449191),(1132,3481959),(1134,940942028867007175288410374204),(1135,1117016417612955807),(1136,12953444521),(1137,1008886589873487968),(1138,15053047628335000698926),(1141,1540284404713824326),(1142,3481969),(1143,10738671749),(1145,124826092412252981700476978),(1146,810728206269186100),(1147,657604719426961424),(1148,210014103625815),(1149,12986944727638752878617),(1150,1720442135448969278),(1151,309520676712101926535528972310),(1154,1139516821281816738),(1155,4612194981816908103728),(1160,2393604140929220610521119093817382),(1161,9335065928322052685958),(1170,1071984270167023791),(1171,1085493419378909320),(1172,2393611563128552188202895053889556),(1175,98967322140813),(1176,75564874335441879278280851),(1182,15101075609),(1188,115465033841591145481297942),(1193,35062427860559644097486873),(1194,136354073264332),(1201,108203399286036679835312166),(1206,29319698144468882776383510),(1207,1085493419378278533),(1208,1085491218207752349),(1211,140754200354985),(1212,14020088513050473963580),(1219,1720443784716410942),(1223,75264044999736403487424647),(1224,711649014467035166),(1225,9445872506202488479932),(1228,959381083127947397),(1229,703187724824897537175839735820),(1236,115465624150917801633890342),(1240,14020088513050138124341),(1241,9445818463007429894320),(1242,136348636086288),(1244,1116972981131706408),(1245,1153027620096696473),(1246,108203214755541699262930991),(1247,2292184664666116030829683314130976),(1248,14020088513050473963612),(1249,118210788925572),(1251,1139516820744937641),(1253,33249297426094277888819238),(1255,12987016787981636984849),(1256,77380587633869427754893516),(1257,614069340512605500804619214913),(1258,118208238657671),(1259,77380587588826834210037908),(1260,117108257128581),(1262,1031423831812767891),(1263,2231322579063310946033274303594518),(1265,1153060607123431581),(1268,35666890761360860283920409),(1269,981901280825409620),(1270,93393873465262491872837670),(1274,1071983718196207782),(1275,77378373745324965554774164),(1277,5132066191569961113098326991626325),(1278,120960574963845),(1283,309514329740854972839673200669),(1290,117110941655193),(1295,1085491218543353992),(1302,74961075454363176883257360),(1306,77380587593332631719485585),(1307,1080990366486618164),(1309,116010624778388),(1311,9335097462319832539309),(1312,16712081637),(1313,810733703222796349),(1314,279805582297415733729370046486),(1315,7727890247903576009709022910128169),(1316,950352440980553860),(1317,96718234826097955610812433),(1318,389300641935232441916208542080267184160785),(1319,9445818456959444811983),(1321,103366958043227526810714191),(1322,869296994543542434),(1323,5192923331761425261497770068058322),(1329,136904230862944),(1337,945889557783825072385136672847),(1344,38552277361872608387087029389998825608),(1350,114852565098911131977089069),(1355,1008892638462214174),(1360,14093821435702678134815),(1362,76472970819353782246613160),(1364,127006546428066),(1368,13614260143428863828028),(1369,626473226892776360596723966005),(1370,4612077878328575647773),(1371,1556661),(1373,1720443785051881534),(1374,103367511432038939215175702),(1375,210013029818430),(1378,3416421),(1379,2353039321721917269672125079879748),(1380,9445746390018014355616),(1381,3383639),(1382,3416445),(1383,3121505),(1384,2535603292888878138225496202870816),(1385,309521885785522518650746675232),(1387,945862663279975253389173702750),(1388,138003474981012),(1390,11946737727),(1391,3383679),(1392,3137917),(1393,37783211921961260960677919),(1394,15101255887),(1395,117112082702469),(1397,2535603292889062664220725840937040),(1398,279805582186631672750512799761),(1399,1157564209166024768),(1400,1157562001754161216),(1401,123705729687688),(1402,106113543643272),(1403,108203214782563847118823494),(1404,2892061),(1405,106389641527147773028409361),(1406,17181909161),(1407,1121521659863138368),(1408,2393611563733162676467502080507924),(1409,1116981224716894238),(1410,76171182140357687318487176),(1411,2271904730338006202848682145497134),(1412,869283245211238424),(1414,302093036956032015699217678368),(1415,302091525540503080380547072032),(1417,2040039),(1418,227057070858334),(1420,29319661241973535297216529),(1421,3416405),(1423,128103306002456),(1424,1062975421309026473),(1425,1044962122311188649),(1426,1044962122311327910),(1427,1720443785052012638),(1428,3449173),(1431,1616859344355049534),(1432,120960574963917),(1433,1720443785052012606),(1435,14899929223),(1436,2040037),(1437,7010478906672380321934),(1438,17181909233),(1439,689132662241525788),(1440,8818588628804915822788),(1441,117111746961556),(1442,1153054010859290784),(1444,128452648465125391567962148),(1445,125908847091925),(1446,3023207),(1447,125908511531156),(1448,2039977),(1449,1116976830227316788),(1450,9445872508951536042172),(1451,1153060608666992819),(1452,1720439936694075454),(1453,15200554017583478210592),(1454,262470492037476332793191841836),(1455,11946762375),(1456,103366241001619),(1457,117110606307475),(1458,6567549853630120837182),(1459,968383332164452484),(1460,1458239),(1461,9445872513898734166197),(1462,12752068743),(1463,106114214781063),(1464,1556627),(1465,1126026365982359730),(1466,1139527817807241364),(1467,12617949332),(1468,127557107761288),(1469,106115020071065),(1470,136349240836228),(1471,9445872508950931939516),(1472,129660873218382780596396061),(1474,14430126215),(1475,1008924528125132955),(1476,309521886043754414385807376404),(1477,139100368904340),(1478,12752117929),(1479,37783212016545651845988432),(1480,3514709),(1481,9297843613625530097688),(1482,8892375584755768656008),(1483,14430027955),(1484,725165861937872960),(1485,9335178524913900683425),(1488,3383655),(1489,1720439935150547006),(1490,1728678),(1492,9335052421375286984858),(1493,1044931881915711623),(1494,9445872500154973159629),(1496,279805581928377254618262143007),(1497,9297848144166145523836),(1498,240188780625134525140777033757),(1500,8892344059558377029791),(1501,77380587593332631719485609),(1502,163),(1503,14093821435703147896863),(1505,3121509),(1506,633901773380077451713015414940),(1507,1153045214430232721),(1508,87971199090833),(1509,125906229502109),(1510,1711436585662906428),(1511,106389051217826614903808017),(1513,33551491928950896100589612),(1514,9482765988852080984242),(1516,99516675252372),(1518,9445602263832338890897),(1519,1008928926440472731),(1520,77682818980671849376399508),(1521,1044961022799683748),(1522,117658348167263),(1523,711652310518341665),(1524,3449175),(1525,3137879),(1526,15237519568823500128343),(1528,125906699329709),(1529,76171182117838041390874820),(1530,9445872482559229968544),(1531,10939957300),(1532,1139514621721690274),(1533,15385147574505182036028),(1534,2535603292888472296343975930331168),(1535,2535603292888472287334577115463712),(1536,887312492832915590),(1537,63145550647122476797166260155119534116),(1538,12148048020),(1541,37782916796577929780437024),(1542,1720442135448969310),(1543,1117009262330716185),(1545,1747442840008957956),(1546,14130642861308592717904),(1547,20771581045703950371163163790842232854),(1548,139100368904339),(1549,990909029970133125),(1550,139100368904325),(1551,102762273731957281459183645),(1552,9445818439363231744157),(1554,841837009926003066741935742996),(1555,12654903335411828588576),(1556,9445602257235269116061),(1558,3121493),(1559,7708157486397560741648699153154068),(1561,12617949348),(1562,37782178881772386510954521),(1563,1040455772830793895),(1564,287230502265566441726428758036),(1565,75564874335441879278198931),(1566,126035128867289459990429732),(1567,14020088509751603462227),(1568,63145550647122476797166260155119796292),(1569,12953493663),(1570,869298644079460514),(1572,851279847053607069),(1573,14020088509750529646652),(1574,1153058404005888024),(1575,75566055071195379098968221),(1576,103366241173637),(1577,99517749108884),(1578,139104932921537),(1579,15384998937023700566036),(1581,864776896871931929),(1582,56497301374353818056886856690868830228),(1584,1116978476005171285),(1585,7121298999746992791697),(1586,963862685005914137),(1587,1126004373065261210),(1588,127243796441494256620421158),(1589,29319845722928921512034336),(1591,124523971543226079189901337),(1592,8560320698775009263749),(1594,62870636653085369849487502),(1595,240188780625143531241661005846),(1597,1031423832416821381),(1598,137454121820307),(1599,1044962122311188615),(1600,77380587534779238151790760),(1601,963875884648546357),(1602,954868685393788981),(1603,8191075032088595030158),(1604,1026924081684324520),(1606,14899929301),(1607,869296994543485073),(1609,96718234826099057001496593),(1610,103367696007569365969592390),(1611,210023566196830),(1612,37783101313563761341874224),(1614,118211795779732),(1615,614076597203564272095964356668),(1617,2535603292888287801877792377241620),(1619,77379554359460933263442077),(1620,16711950529),(1621,108203214782563847118676038),(1622,12544222866020157857817),(1623,77378373754332164943773841),(1624,123314603042287727034376258),(1625,136352327180313),(1627,37782178872765186920652820),(1628,12953370783),(1629,12986944724889839869981),(1630,111225344864159682825683021),(1631,1482918),(1632,309520677302483314083717840944),(1633,2150128559605231334346751075393563),(1634,8855301943827497287845),(1635,34156213156235533949059120),(1636,3137895),(1637,16846086342),(1638,105565935476894),(1640,91819959591047),(1641,13171538285660035973180),(1643,1657386792460812336),(1644,123709756727494),(1645,968373436022988947),(1647,14430027923),(1649,17181909223),(1650,869298643609600157),(1652,309520676712115439533501693984),(1654,16980582625),(1655,16712081633),(1658,943345977527269471525785878569),(1659,12953469087),(1661,9445602257235269124253),(1662,108203399286038329102753862),(1663,1153060607928934560),(1664,136352395337758),(1665,1035949974515679394),(1666,703177750965524787600768081940),(1667,9445746396066401747101),(1668,1121524414547886164),(1670,1117018059497611305),(1671,102762974748767778006278212),(1672,12986944727089064181789),(1673,1040455769877504071),(1674,107599010140684363347304516),(1675,1044949476048052369),(1677,1139543209829220512),(1678,127006345150639),(1679,136354877857879),(1680,2352999702804366491168060356165652),(1682,114362497957957),(1683,14899929235),(1685,1153060607593251003),(1686,1026918033095172228),(1687,9445872513900143747260),(1688,1080990368634101844),(1689,131957436063921),(1691,9445872497403912102053),(1692,108203214782563847118823462),(1693,959382182505652377),(1694,8560320698771720708229),(1695,7121298999746992775313),(1696,12953469100),(1698,968391031027835033),(1699,1067447680156934276),(1700,3166850113202627131669033295454382120826470417),(1701,1153027618216861757),(1702,1720435537305329726),(1703,11946500231),(1704,15503605895),(1705,936862535100989575),(1706,139102516822221),(1707,1117015317564457119),(1708,8301827554674377605256),(1711,864796144500588702),(1712,1026926280304820382),(1713,108208011408953199949578341),(1714,37783211921961261162004511),(1715,114852565098911130903347229),(1716,1031423832416747653),(1717,72544367765507105959067817),(1718,1482927),(1719,9445872508950931742893),(1720,1359935),(1721,516135),(1722,981897982156210240),(1723,9298239956233342033961),(1724,9482639886409622823047),(1725,11732683208822041722910),(1726,6494006103054195196039),(1727,846786653651262990050518048787),(1728,4612077878328240087065),(1729,7637744768020833730696),(1730,1720439935150284831),(1731,1044928033289609351),(1732,3137817),(1733,106389641527148872540086289),(1734,1080990919531282601),(1735,1711506404651393084),(1736,1711436585461653564),(1737,114857251049340192068108348),(1738,623996742056093833370596147360),(1739,1032479775865302696979031826468),(1740,118211393142943),(1741,108203214755541699464142895),(1742,1720439935150202927),(1743,13134604256868827963428),(1744,869298644079050780),(1745,139101174407316),(1746,107598678076773038438522948),(1747,139101174407332),(1749,9335083949869669654692),(1750,1071984270166999255),(1751,7859209291242790887558),(1752,108312969494662),(1753,12986944727638819995679),(1754,15503909077),(1755,1139543212245418148),(1756,14430027871),(1757,1153054010859307228),(1758,122060220457095),(1759,1139540462862303419),(1760,8043748802220791185540),(1761,981902380337037398),(1762,1153027620096835759),(1763,1153027620096835743),(1764,1711471770639171676),(1765,1720497661390233703),(1766,1117010918779699359),(1767,117110941851805),(1768,77380144848956864553672903),(1769,136355616866513),(1770,9445872508951535780027),(1771,1134993975838253151),(1773,633901773896662832675353378978),(1774,309520072249205632218914324512),(1775,309520072249196622818757050399),(1776,99516540985491),(1777,14942340134597927993410),(1778,14610298741271156064322),(1779,8301994206003068993669),(1781,8560325195776425787526),(1782,111225787599528250737033264),(1783,106390084249006641368006681),(1784,1085473625552068770),(1785,12617949347),(1786,136353803935839),(1788,14093875484396838723671),(1789,122060220211335),(1790,13614134027244725207072),(1791,2292179711696774801765023678332960),(1792,118211795656837),(1793,14020088509751603462235),(1794,15503966423),(1795,8560316187477793636484),(1796,1085495066833854599),(1797,15436906723),(1798,127557309087877),(1799,959382182505652371),(1800,126457998540934),(1802,2352999702804366491168061698342932),(1803,9297861653862831333392),(1804,8597182655677722960034),(1806,302091525540503080380815573024),(1807,68916594074382001775976583),(1808,127008694296791),(1809,127005539819679),(1810,7859128224801036189853),(1812,1468220762757849127),(1813,108203214755541699263078479),(1814,7674638256168252850309),(1815,104465551450281),(1816,309520677191744297348612423712),(1818,125908377288852),(1819,2535603292888878138225495933952025),(1820,16712081601),(1822,1153045214564835488),(1823,41209495975394380911790501704845664277),(1824,170160791926406762045179126039182974386198),(1826,896311993962717318),(1827,1013430876867518624),(1828,86321931649169),(1829,15503909011),(1830,99516540985477),(1831,309520677191744297348343963680),(1834,11274723353),(1835,9445872513900143747292),(1839,10738671637),(1840,8560320698775009042565),(1841,10738671751),(1842,87421443252360),(1843,12953264273),(1844,14056855885013754445856),(1845,16980582593),(1846,97866803740807),(1848,14430150751),(1849,720662262310903941),(1850,123705729687700),(1851,2393564522011669832017055712542742),(1852,981897982155882520),(1853,87421443252359),(1854,70126147164355531113824388),(1855,16980582641),(1856,1720437186975481918),(1857,14093821435703349223455),(1858,2040049),(1859,9335178527112722612397),(1862,106113543643284),(1863,123709689569415),(1865,11342651540),(1866,1720443783441211454),(1867,138555177042112),(1868,9445872513898734166173),(1869,1860055371889696830),(1870,14430150854),(1871,69218567184781239748165789),(1872,115465033841587846878847001),(1874,1121491976002527366),(1875,1008926177124515936),(1876,14430126287),(1877,2535603292888472296341775363342365),(1880,10738671656),(1881,9445818463007429730480),(1882,1080994217999245484),(1884,139102651064525),(1885,106389641527148872540037137),(1886,1139527817807241369),(1887,869283249036984348),(1888,1085495067438252168),(1889,1153060607593439420),(1891,106389051217826615440695321),(1892,1044962120297414791),(1893,959372835650085017),(1894,1013431976714674336),(1895,125908847075476),(1896,1031445275242569881),(1897,120960574455955),(1898,8892344059559182352544),(1899,125908376780947),(1901,9335178524913699397813),(1902,1022438075987951764),(1903,1139547060267884750),(1904,1153060608667254995),(1905,936857587298803845),(1907,12986944728738331992096),(1908,1135039063399170237),(1909,8449478080004202184840),(1910,136905372737705),(1912,111225344864159681416273961),(1914,123706400825497),(1915,33249039131139350811099168),(1916,990910129816969369),(1917,9445818463007429746864),(1918,1085493418707820751),(1919,1044962121103302792),(1920,1004416529646256264),(1921,7933032305682778628231),(1924,990910129817165977),(1926,14429782163),(1927,14899962071),(1928,1062977070777917636),(1929,1360019),(1930,70126147096801536703266948),(1931,1085495068646211720),(1932,1044962118485704840),(1933,125908376821907),(1934,1139534415078768836),(1936,2039913),(1937,959366238378950809),(1938,1008928926910234782),(1939,14429528199),(1940,117108727062681),(1941,1008928925903593630),(1942,9482495745932913852578),(1943,8560158537849188262024),(1944,1044931881915850887),(1945,16710639669),(1946,16712015912),(1947,136904298733737),(1948,131957302001805),(1949,12986944727638820446288),(1950,262463237744553761983627837444),(1951,139104932995241),(1952,1116979029519540358),(1953,1044931881915957381),(1955,16711999657),(1956,1153060608667254963),(1958,136351522816152),(1960,1728702),(1962,12617969311018800898073),(1965,519972228317374268109969721055068817817631),(1966,140754200436965),(1967,117108727029907),(1968,1612398075589746789),(1969,1085491218409136281),(1970,1843368),(1971,117108257218696),(1973,1139534415213011140),(1974,120960709206149),(1975,1139534415213011077),(1976,14899929254),(1977,2251609936497372893390938420232236),(1979,8486470664935945076903),(1980,118211594215559),(1982,106390084249006641502658592),(1987,614086267798590568267424112661),(1988,8264952076524132671509),(1990,12148039828),(1991,107598678058758090038738980),(1992,136905372795105),(1995,1085469776657326242),(1996,1013398437112578076),(1997,125906699329705),(1999,105014904504479),(2003,981897982155915292),(2004,8744801638765108428936),(2005,6678405983748827086872),(2007,554659404806723919120503537800),(2008,106115691282594),(2009,15503630505),(2012,5192893615155299808382027172421801),(2013,106115020120188),(2014,11745411231),(2015,11745435807),(2016,9334903781143751180447),(2017,9335097462316812542088),(2018,9335065917327406284959),(2019,14093861976347406483503),(2020,94569141387423),(2025,127004935733380),(2026,105015240073375),(2028,9335137974922853712041),(2030,13208629956930205212776),(2031,107601076428255733926944872),(2034,9150346254668802990101),(2036,9445818456955887550617),(2037,12148031636),(2038,1116978479696093205),(2039,8560329705971915210887),(2041,5111761501465224958596606862622853),(2042,13023910283276955811888),(2043,1004420378473898142),(2045,139104932602025),(2046,42041723991981112420803117402031333508),(2047,103370499912668569754288150),(2048,9335083925128846000281),(2049,6678505071188846551193),(2052,76473708761177075257671849),(2053,1116971880009179217),(2054,9445746381769663594653),(2055,626472620252903030417124433943),(2056,9445818456957498237081),(2057,74962293160159970139021436),(2059,8265145769249046364316),(2060,136349642924085),(2064,129757741392005),(2065,1117016417277452494),(2066,136354543124689),(2067,76171182117838040384241860),(2068,107600485893726007131431013),(2069,896314193254432900),(2071,2535563671855448907461402672087084)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696085 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x274c05b81d70991 0x259c1c281d113fe 0x2a8c3cd8a85071e 0x2de0c581250046) (w 0x2da0ebc79b03b5 0x30ec08b41db9eca 0x2e345bb8c511bb6 0x278480781179192)) (q (w 0x2fe21c2c967064e 0x22a4804881d0522 0x1444580855b0b1a 0x1ad4092818b13c2) (w 0xe147cf89ac8523 0x404c5dd82910242 0x149c3cd81db0d6a 0x1f4c3bc812513c2))) (q (q (w 0x259c3b880b70a0a 0x75c4c542918316 0x259c0db81c3135a 0x45c4f08fc0870b) (w 0x76c35a8bbb1f3e 0xa442fb89ad03ae 0x8c4f08527070a 0x1f4c092818b064e)) (q (w 0x11da08bc0b70a0a 0xb247b241d780d2 0x4ac27a89ad0bee 0x62c3bc8771022e) (w 0x45e05b87d30c22 0x34bc149875d147d 0x1cd41688bf91baa 0x2a4402986db0d4e)))) (q (q (q (w 0x62c4f08505022e 0x14e05b87d3024a 0x45e3448fb31535 0x8c55181db13a6) (w 0x62c0298aab024a 0x76e1b089fe80a7 0x4943cd84c91ec9 0x14e0c58053016e)) (q (w 0x2de27c84ef0019 0x62c029856d08d1 0x51c2318470824b 0x259c23081248523) (w 0xb260c580530ade 0xb467b1802d1ff9 0x2b7c42a87850a75 0x21c4351824f1e32))) (q (q (w 0x2ec41fb8a9b10de 0xb44555838585ea 0x2504518839107a2 0x7b40fb81f91316) (w 0x26b42fb82c90356 0x2a14293854b09ea 0x259c092807d0ada 0x28643ba80530ade)) (q (w 0xe12168c6450316 0x7dc4c589410722 0xf4423081ab03da 0x1f477a89ad0bee) (w 0x1f5c5558a311432 0x15bc4b382d10fa6 0x494029856d150a 0xb460c58a190eea))))) (q (q (q (q (w 0x117a1c2c82f1fa5 0x287c28286db1ba2 0x2bb455587d30d5e 0x3a4c08d83851536) (w 0x28c42fb83d10722 0x7e44d6898b1282 0x6ac0f081ed03ee 0x28641688a910592)) (q (w 0x2a144f085270a96 0x259c092807d0ada 0xb260c580530ade 0x3ecc54d8ffd00b1) (w 0x3bd401e8a9110da 0x152c16483332002 0x259c4f08aa30a4e 0x14c2b68a850ade))) (q (q (w 0x251201ec1250316 0x256a029c1cb03a2 0x220a02cc56f0ada 0x16401183e901b2) (w 0x16601e80590296 0xf406c88830295 0x2b7c55041259cd6 0x22bc4bf88c7152e)) (q (w 0x2bbc5418a0d01e2 0x27ec4f98a7b0c56 0x39fc092856d0a5a 0xf459c8b130efe) (w 0xafc4ff405980b2 0x163a092c56d0046 0xb8c1fb414b8ada 0x1fc43fc83d11b0a)))) (q (q (q (w 0x39dc3168adf007e 0xe0c46188b918d6 0x38465d81cb0b3e 0xc9c4c5834701de) (w 0xf406c85110bb6 0x8c2f28a511546 0x4940a5812b0ada 0x1644ff8a850ef2)) (q (w 0x3865a880599eca 0x3f0c21d806b083d 0x259a077c44b13ba 0x8c54280ed1c7e) (w 0x38401e8a1900b2 0x3645c58fec8047 0x9f2092c0e1007a 0xeac5fc8f97048e))) (q (q (w 0x364092807d16ee 0x27c34389e1007a 0x8c0708aa300b2 0x52e376800c824b) (w 0x2aac07781171521 0xf406c8023024a 0x16404f868713c2 0x259a011c0e11546)) (q (w 0x16401180ed1f0e 0x38450c803d01b2 0xf406c8b8a8047 0xf406c8fe50046) (w 0x2112011c0e100b2 0x16407080230ade 0xd4a011c03d01b2 0x1164210403d8eca)))))) (q (q (q (q (q (w 0x2fe4695829280b3 0x5c0068424813f 0x1d743dc40e18026 0x21c1b0894e81df) (w 0x14744aa4117916a 0x62e27b8632824b 0x2dd2164cff50c41 0x280a168c0fd0a3e)) (q (w 0x45c1af82e39cd6 0x1f446264385810e 0x45c331838512a2 0xe3e385873c870b) (w 0x31c4225c0330a91 0x10141c744698882 0x2d1434d824b120a 0x92e3eb85c10a0a))) (q (q (w 0x26b467f88df0c69 0x28c454287d71606 0x10162838940871f 0x17041c7863b036a) (w 0x6ac5188a850fae 0xe161c28f4c836b 0x194a1c7c4c51ee5 0x1a545f144c5977a)) (q (w 0x133406344c98c82 0x255227ac0ab034e 0xa4a27bc5b90b96 0x1bd44a44507859e) (w 0x22e43418acb15be 0x179463b8621088a 0x14ee7a38a308a5b 0x14ec1ae8f471431)))) (q (q (q (w 0x35544aa453b870a 0x40922c7c75f0f26 0x1d44fe84790a3a 0x1f444bb459b8872) (w 0x17261278cb88b7b 0x10c618884310e7d 0x13ac4a089b51e5d 0x14b426f84311556)) (q (w 0x16f44f0824f04b6 0x7f403d82028863 0x2fd421883b9074e 0x172454289e1049e) (w 0x13ac4da44318b7a 0x3cb4555852d04fa 0x93c12d84310faa 0x1a8c2de8a8513c2))) (q (q (w 0x17244d681210372 0x10c62de8a850ae2 0x3bc3b08d6b0cfd 0x2e32077c24f0f72) (w 0x3bc296c90507f6 0x1f5c5fa85c10496 0x10c435185bd13c2 0x14ec01185bd14ce)) (q (w 0x8b463840ef870a 0x1084591424b8c82 0x295c7a44431884a 0x212229dc7610ece) (w 0x259a2dec3890732 0x3be1c280ef1e8e 0x1d7c28f8e990229 0x1f5c2e083a50a92))))) (q (q (q (q (w 0x3f45be4385886e 0x28640680a08b93 0x107a30bc4811fed 0x10f42498013002e) (w 0x1474627443d8882 0x1c82315c5cf0f26 0x168c5ae462f82ca 0x19e668985568ca7)) (q (w 0x116c34284db009d 0x2afc33c87c688b7 0x3e408488e289b7 0xc6e666831a8cf3) (w 0x2392348c0a30181 0x3e42a146ed8a72 0x24141fd88348e0f 0x1a9c7888e348f0b))) (q (q (w 0x15023f8c6db086e 0x2552406c5b90a3a 0xccc7a6458b8b16 0x20d60ef8d1a905f) (w 0x13d40cf8bdf034d 0x88c1a244f58152 0x108c08a8546908b 0x124c00b800d0026)) (q (w 0x1502436c6e7087a 0x37c431b48e58ebe 0x63a31bc3a7120a 0x1ad4018418f920a) (w 0x18c2018c2830622 0x1144277867d09ae 0x49427786309203 0x147c4dc4125874a)))) (q (q (q (w 0x27fc6aa84790b36 0x27443e08d0d095a 0x12b63438aab0b82 0xecc42286ef1325) (w 0x166e2e089d10ec2 0x17043ae89010b1d 0x1bbc25687b48ddf 0x170454886891536)) (q (w 0x3c72256c6871556 0x170421e886d1dc2 0x211624984228ddf 0x233c3af87a90026) (w 0x10f43778f1d05a2 0x2b1481446ef8b82 0x21b66b7809e8f53 0x188a480c1f51a35))) (q (q (w 0x1a6c099494d8b46 0x31415780268267 0x214647c8850804f 0x253e7408d7b1819) (w 0x1ee24bbc25706a1 0x37cc4db48e591ca 0x276e11f812893a7 0x25324eec10b17b1)) (q (w 0xc4c2d8494d89ca 0x1be42238af68627 0x27ce08285488b63 0x32c24fdc7630cbd) (w 0x287e310861d0b26 0x1f1a51fc6f711f1 0x1abc23c4a5787aa 0x4c255cc43700fa))))))) (q (q (q (q (q (q (w 0x10dc2394ac18ec6 0x1abc7e14ac38d5e 0xecc0808fd895ab 0x2ba63578be295b7) (w 0x11d2577c22b1b4d 0x1f478d843700b2 0x147c38340598496 0x12a425286588497)) (q (w 0x13241068058894b 0x4c5608d548e0f 0x203423a84cb08be 0x2b0621b807d1572) (w 0x2c0628f80ff0a85 0x802585c00d0845 0x11c2374b119f92 0xfec7174b1788f2))) (q (q (w 0x239458ec767120a 0x2c8e5fa803513fa 0xc60c78adb0061 0x2cae27884fb0019) (w 0x2cb609184490ab1 0x145259ac5191afd 0x1c8228ac1230892 0xf646334b4785da)) (q (w 0x2e2e1878c629707 0x2e365fc8d37013d 0x2e763e687d51461 0x127a5cfc3611461) (w 0x27744d64ba78f22 0x24825d7c9e107a2 0x1bfa490c1cb03a6 0x1cc4ec46ff9746)))) (q (q (q (w 0xd4c19788811747 0x2eee0898d68976f 0x2f065a8836113f1 0x16945308ef91309) (w 0x22025e8c58d0b3a 0x23bc0a280f51e4e 0xe744c28f990282 0x261636086bb1362)) (q (w 0x335c17886b713f1 0x35c25ebc687153e 0x2a543bb88fd1fba 0x1a8634386c10d42) (w 0x3dc41e485dd0f8d 0x19dc2b44bd986ae 0x1f1c47e85dd152a 0x284a3e3c6bd0d82))) (q (q (w 0x1f1c1e48ab7116a 0x2e8456f86a117b2 0x28ac54f8bd711ce 0x1af47358e7f0f02) (w 0x29fc10c8d968d43 0x2a2c5308a9f11aa 0x2edc358866b0c52 0x2a5447789f91672)) (q (w 0x111433b88810d6e 0x15942b38f790d0e 0x1d9c197877f0f02 0x1af455b83531426) (w 0x2a523e3c23f0d7e 0x1a1c4e588819626 0x8fc3c086bd0d7e 0x1a8455387c70792))))) (q (q (q (q (w 0x1ddc597866a9397 0x1e043438677152a 0x272c2ee8569088a 0x8fc35f86bd0d82) (w 0x1a8455387c70792 0x26145e88a7e8cd7 0x24545668d8f0f3a 0xc9c509876f17b2)) (q (w 0x1a84553866b06aa 0x2a8c35e86c10d76 0x19de35a8f648cd7 0x2a8c350cb511ec9) (w 0x8c46a08a2a8d77 0x367c4fc8a8b06c2 0x24545628f211fbe 0x85455b83c90f86))) (q (q (w 0xc9c35e86c11866 0x2c5448147c79546 0xecc4d38d8f0bda 0x28aa4c2c3831886) (w 0x2a8c3e389851782 0x1f1c3bb88808f8f 0x19a444047c79546 0x1f0c48b88d71e42)) (q (w 0x2adc1aa83c9047e 0xc9c35f86bd0d82 0x25843e387411546 0x2d4472a46bf94fe) (w 0x1afc5098aa30d83 0x29c433589610d76 0x1aee1ce8bfc8cd7 0x120427d871304d1)))) (q (q (q (w 0x17ac30f46bf8506 0x62e300818a8bd7 0x1f1e366868f0e41 0x1f02440c71916f9) (w 0x16d43c98505074a 0x29da3e0ca670a3a 0x2616011877f1e1e 0x18c44c2877f0f81)) (q (w 0x3d0c7b246318b6a 0x7340db8922930b 0x1b8c1db87bc9247 0x18c62fc8630876f) (w 0x2c743dc49a78fae 0x28240118a0a9397 0x29dc0118a6693f3 0x2ef429687b89517))) (q (q (w 0x1f5c3c985b51eca 0x2c565fa8f64952b 0x2a544d387d71392 0x1dfc3e0863a934f) (w 0x1f5c4d38023152a 0x1f5c58a45b58b6a 0x269e67689e08f83 0xc62e087d70061)) (q (w 0xecc4c9865711c9 0x195e2e087d71b4e 0xe1427784d11835 0x12042e087d7024a) (w 0x16d43eb86570dde 0x8fc634412599da 0x325c37b8355122e 0x45428f8d5513a2)))))) (q (q (q (q (q (w 0x14ec55589d71646 0x1f5c7b28031095a 0x33b4548863d0b82 0x7cc0778d1f1536) (w 0xfa458185f7024a 0x33b44d387c10c22 0x1e5452a840c8063 0x3b6c55283b30202)) (q (w 0x1f5c2e081250062 0x33b45334031934e 0x4da018c0310203 0x49628d8f6f022a) (w 0x7cc25586990925 0x3dac09285c10772 0x1f5c00a89c9138a 0x15942fe86ee870b))) (q (q (w 0x1592256ca770a36 0x2bbc256453b8bfa 0x3d9401885b50fae 0xc453b44ad99da) (w 0x12ac2cd465799da 0x1e6c7dd83b315b6 0x12ac00b459b8fae 0x349c1a985fd07f6)) (q (w 0x40345fa8125065e 0x195c7b5859b070a 0xc42da87d7095a 0x2b146d240319eca) (w 0xc9c4e38d40824b 0xc60188100870b 0xd4c06b83d902c5 0x1ef2080c32f0a46)))) (q (q (q (w 0x159c31284210296 0x2fd42da8ae50aca 0x2b94006414b8fae 0x1d7c52489cb0b8a) (w 0xd4c6a083fb0296 0x3f140808bf516be 0x4062da87d7201a 0x1d9c2968b9b0ac9)) (q (w 0x1f5c5fa81010ec2 0x1f5c80683850016 0x33b44f080310a4e 0x8c6768a768203) (w 0x108a018c1010062 0x14ec59b8d271c1a 0x4062fe84ef089e 0x3d920a5c5fd1c79))) (q (q (w 0x27aa018c93d0062 0x3d921c2cdc30046 0x161430544ab8d5e 0x1982256c5690ace) (w 0x322296c4370d5e 0x1932186c509061a 0x245c56288d704ba 0x1b2437b8c99122a)) (q (w 0x976366876b0c7a 0x15242a285810bad 0x161603c892a8b03 0x166e3ca83a71261) (w 0x35a0afc15f0789 0x32f21e2c523065e 0x2cfc1a345b589ca 0x18961998383072e))))) (q (q (q (q (w 0x27bc3b586cd148d 0x1aac5a88a5d1b26 0x1de45898a5f1a62 0x18946778a650f02) (w 0x33b45348ca91442 0x35e46de4657864e 0x29644418355096a 0xc9c654877f0cae)) (q (w 0x290418b80a68caf 0x33341008481099a 0x100c0cd860b1ac2 0x3c9c1268cd10a42) (w 0x40c25a8dbd1ef2 0xd546b68ab70efe 0x271452c8feb064e 0x27147f540a78cae))) (q (q (w 0xd943558a5c862f 0x95c52f8d090bca 0x2adc1aa83c9047e 0xc9c3c08317096a) (w 0x29e053865714b6 0x321218bc3910169 0x1f6c64244b59cd6 0x195e59c8a5c8a43)) (q (w 0x308234ccb511909 0xe4c05a46ef8fb6 0x1bbe0f586ee8f7b 0x1dfa3e0c32d1be1) (w 0x2d440538a090a42 0x17dc6818a588a43 0x195a3ebc9c50bba 0x29944f7868d04ba)))) (q (q (q (w 0x1f5c2908a5f0eee 0x29a2290cb1316a2 0x28245a88521096a 0x11445544b5814e) (w 0x2bd419788ef06ae 0x267467b81df07be 0x29c5048699096a 0x7cc672840e814f)) (q (w 0x79e0f38bb8896b 0xffc05e81051621 0x3cc47318143044e 0x37ac0268b6d1b0e) (w 0x10dc02c8ab908ea 0x256202cc07d0d5e 0x84c340452198ca 0x272422a8213841e))) (q (q (w 0x1a663528e7c8caf 0x1f5e2a4858d0f45 0x84610682111e45 0x1f5e21386490fad) (w 0x2d722e3c5c71d99 0x13540d044c38986 0x972058c5690162 0xecc4e941a18d16)) (q (w 0x38a433344d5936e 0x21f421748e58cd2 0x16462c88e0290fb 0x1352498c74f1691) (w 0x2ac4390493d8666 0x1b3434486f70f12 0x16fc2d984929327 0x108c21085668927)))))))) (q (q (q (q (q (q (q (w 0xb5c38849a7977a 0x231216bc6810cfa 0x1aac5f9471186be 0x2e244988898938b) (w 0xbcc39348998a66 0x51c03c88f709d6 0x3c473c8fa703d6 0x23a444c80d901da)) (q (w 0x8641ad8d971aea 0x167444786cd0d1e 0x1dd42b688b1138a 0x1c5445583850a22) (w 0x269c6e1841f084a 0x120c24480991d4e 0x1c42447cbbd091e 0x123c3cd85d7020a))) (q (q (w 0x15042a280990906 0x223c5de841f0846 0xd6c7358d748e23 0x2ef424784890906) (w 0x1c465be87111162 0x11bc23a807b0a19 0x23141ae88ac911f 0x11d4447807d1e6e)) (q (w 0x1c4444689550d6e 0x123c210841f0e2a 0x1c465de84830912 0x1da2446cb5116f9) (w 0x25544e2832706f2 0x108c20f84250e2a 0x2ef42418489091e 0x1e6c446871111ea)))) (q (q (q (w 0xc9c5ea877e86f3 0x22c41c289550a82 0x108c20f842506f2 0x120c244848f134e) (w 0xde638888f5177a 0x12a411b802b08e5 0xe165f98659055a 0x2302388c1090a89)) (q (w 0xd1a446c0f7020e 0x194348488f8216 0x1d4c3ac8ca29133 0x1d663b687f50682) (w 0xe7c2cc85ad16b9 0x16843114599871a 0xa8415682048b5b 0xdc22547f58506))) (q (q (w 0x112e21b8f14806f 0x3392462c1ef1b05 0x112c71a493185fe 0x269e3018f0e8897) (w 0xa4a4e2c75312f1 0x15a24e3cd41065a 0x16ec00649cb9e02 0x147c70749d18b9a)) (q (w 0x204419187ec93a7 0x3c3a191c42f10f2 0x27141a047ed8bf2 0x234446688051216) (w 0x2346366876f0532 0x150a388c4390e21 0x170c31949c58b76 0xcc069842093af))))) (q (q (q (q (w 0x5140338f6493d7 0x29263728eb293df 0x2a56240848b0bad 0x32552c5e51bb9) (w 0x2862558cdc1089e 0x241a577c6870f02 0x261a588c9931a96 0xf243cf8b1595c2)) (q (w 0xb8420984110706 0x1e243b586cd1622 0x147c1978be08f3f 0x50c039806911ea) (w 0x1dfc32286631c16 0x2c4c5084b119436 0x2d444f34b119622 0x47422287a6963b))) (q (q (w 0xd9448b823f11ae 0x39fc50b8a11177e 0x17b450d852713f2 0xa7614e8b1307a2) (w 0x280a591ce6b1435 0x303214ecb23053a 0x21ec4218de50f1e 0x2e5c1ac484390fe)) (q (w 0x19a4333823f088a 0xd4c1e4836490ff 0x1e9c2ee8767047e 0x3bc2597c5690ace) (w 0x774473892b09d6 0x119c08e81451742 0x28dc5078b2f088a 0x1e045898b391422)))) (q (q (q (w 0x285c577825b022e 0x286c29389f91cfe 0xb8c58e829d132a 0x33b4506429d9436) (w 0x159a14eca1b053a 0x3ae464686031562 0x138442842e38a36 0x1b4439289190f1a)) (q (w 0x244447388d90d9e 0x1ddc09483651a72 0x180e31e86f70bca 0x77402780a507cd) (w 0xd540a288f506f6 0x2c442c280f906ae 0x235c08e84451332 0x13ac4958e81122e))) (q (q (w 0x8fc6b88cc709be 0x283c5028a130c06 0x1a342f287810d56 0x28345898a110dee) (w 0xa745048a1b19da 0x279c5918a0305e2 0x2965918a03022e 0x245c59788d71ec1)) (q (w 0x26dc17189951d06 0x2945058b39141e 0x2c8c5018e7f142e 0x33b45898a0d1422) (w 0x2d4414e8a091436 0xa760048114814b 0xb8e4d4823f17b1 0x1114337823f1ee1)))))) (q (q (q (q (q (w 0xb8e17185dd0ad2 0xdee2f28e711415 0x30e212ec77704b9 0x180e2f2876d0ada) (w 0x3852337c6891b49 0x1e362ce876d0a22 0x1a1c50b825d13cd 0x1e0471c8b511422)) (q (w 0x2ce450780a51626 0x291c4f3425d9432 0x284451b86b70eee 0x1b343b58b130f02) (w 0x29459c8a0f142e 0x16741bd8a0890a3 0x38e450b88511382 0x1e2412e8b39141e))) (q (q (w 0x28646548a0d014a 0xdee3e0840c84bb 0x23922b5c3df0ad5 0x2e8456f87c19086) (w 0x33ec4988bdc9087 0xc0448280ce90a3 0xcc619880d6819f 0x34c2b285870ed1)) (q (w 0x23961ef8b8a8b0f 0x25ca40bc079102d 0x13ac5e7491193e6 0x33e3ea80ce9263) (w 0xbfc0f180a9004d 0x158c2228666804f 0x11c217fc50f0eaa 0x1cc19f456380d2)))) (q (q (q (w 0x199e2408f2a867f 0x2b0a3aac45d0acd 0x151a4cac06b08a6 0x151e21b851f01fa) (w 0x27ce2ce851113d1 0xdc447a832f0ab9 0x146c29e807d00e6 0x49609288e891eb)) (q (w 0x1c7a4fcc1eb028d 0x14f42104a1b969a 0x26dc7b381430212 0x23d628d856711ea) (w 0x3b1a4dbc7e70efd 0x3c14e4a378bda 0x2bbe28d853a853b 0x26a67408d731351))) (q (q (w 0x1aea588cce50815 0x1aee3c485a50ede 0x23765628acd11b9 0x49634481250e41) (w 0x1c865df8cc90239 0xa8e1ba82a30a0d 0x3aaa27ec4fd1131 0x1dac2c845078396)) (q (w 0x226600e842e8b23 0x7c60f885c3178d 0xd1258ec45918fd 0x2c8e118865b0562) (w 0x95449282db06b1 0x2adc1ba8b7686b3 0xdfc55b492581aa 0xc9c32089250ed2))))) (q (q (q (q (w 0x954591829286ff 0xdfc00a83270c82 0xac41a5437f997e 0x12223b4c2310cb6) (w 0x40ac34082d704ae 0xdfc19386410e32 0x22c41f788e2924b 0x354445588c1115a)) (q (w 0xdfc19386410e32 0x22b63208b1c9157 0x22b436d841f0cb1 0x19045de8719124a) (w 0x2202455c8ab06fe 0x22ac222868104ae 0x30da440c37f0c82 0x95c61984230462))) (q (q (w 0x40ac1748681188a 0xc9c38c837f124a 0xba644089e10c82 0x83c12b87190841) (w 0xdfc320867f0cfa 0xd458e841e841f 0x190411887690cba 0x3fba3b4c37f064e)) (q (w 0x2206193864104ae 0x1ca43be8f6505d1 0x122420f82d70cb2 0x190444084310842) (w 0x190438c820f06fe 0x31c420f420f977a 0x108411a82d78cba 0x190433f867d04ae)))) (q (q (q (w 0xba61078bbd06fe 0x8d4218c379116d 0xd6436242d785ae 0x190416b82570d02) (w 0x83c5de837f064e 0x1cac237435985d2 0x1c6421b84210cb2 0x2ef41748359163a)) (q (w 0x83e1bf8641041e 0x1bc2174c45d18fd 0x196c00683ab0e12 0xd46d8843f0696) (w 0xdc201ac641083e 0xd432e82350846 0x9543b482930f2e 0xc9c340867d0426))) (q (q (w 0x190410782e906fe 0xd634a820f08aa 0x5660ac85fb03c9 0x1baa0f2c5cb0f75) (w 0x31145f8420f8462 0x43421842139f62 0x8c46d5425581f6 0x5ae387816a8697)) (q (w 0xa721acc43d0cb1 0x14742a285410b76 0x3e4084848886ff 0x10fe19688968757) (w 0x107c218869b08e9 0x1214303445d8842 0x1a9c32d45fb8902 0xb1c59346078db6))))))) (q (q (q (q (q (q (w 0x16fc4aa465b9d2a 0x55c0d2467d8b66 0x19fe2ff8c8c834b 0x4042340c20d13d5) (w 0x24f456d46c58fbe 0x1c1e35787068dd7 0x1b1a384c20d1719 0xf6c2cd46c78ede)) (q (w 0x84e1ee821287b7 0x1522cdc76d0f15 0x1f540c740558faa 0x16c63bd85b0831f) (w 0x3faa376c6bd0dd9 0x1f5431b470f9f1a 0x1ca600887848c6f 0x1e32383c7071581))) (q (q (w 0x126438d472b8ada 0xbfe3a582fe8e37 0xc8a075c56d01d5 0x6bc0934323882e) (w 0x6be6cf86fe824f 0x10c20aec32f02b9 0x169457146ff801a 0x4b45f4855a8e97)) (q (w 0x1bdc6068b0d122e 0x4b62b885e50ef2 0x1da632086951649 0x3b4a047c08f09f9) (w 0x3b7432e44fd81fa 0x51a220c22d0882 0x2ea3c2c0790216 0x219423f40bb861e)))) (q (q (q (w 0x1e3656f86c88f17 0x18d631a84a70c71 0x28023cbccf7135d 0x3c5a432c09916a2) (w 0x4843cb48819592 0x22b62e183729157 0x22de28e85b30749 0x4f2460c865155d)) (q (w 0x3dc458492581b2 0xf1c42b493d820e 0x3640818c5c878f 0x2b060398bb293d7) (w 0x307a564c7430c85 0x26bc4a1859f0922 0x7ac0ef81f5131a 0x2a1c2b685110356))) (q (q (w 0x3aec4a144919182 0x2b2c4c688b903de 0x22ac73b8abd0b3e 0x6ac1af80a5064e) (w 0x2804557856d0a22 0x2ab42f287791466 0x1bf256dc8c1150e 0x2ddc12a8ab700ca)) (q (w 0x137c4c68da110a2 0x279473b86210b3e 0x2af456588b90a22 0x1bf64608a870ada) (w 0x250c37e81b90f2d 0x2af456588b91d76 0x15b405283271156 0x2ab42f28779155e))))) (q (q (q (q (w 0x2b6c1af88c1150e 0x22c237eca331402 0x13d612984f500da 0x21741578d7d1d49) (w 0xf7c1ab84c709ea 0xcbc55788c10a96 0xabe4f2832d191e 0x39cc45880610289)) (q (w 0xabc4d78bb5131a 0x17942b68511065e 0xf32030c8c1150e 0x35f4157c8b101ea) (w 0x2ed44c68e73011a 0x35041aa89af0612 0x15b4288806119ee 0x1864608a870bca))) (q (q (w 0x2632157c8ef055d 0x13ac73182af1632 0x2a1c55680611286 0x2d644f540619182) (w 0x1c3c58d8adf0792 0x187445d88b9156e 0x167c67b89af0366 0x29419388a3131a)) (q (w 0x1de4557856d0a22 0xabe4608a870bca 0x25a4157849100c1 0x38e45198aad0dfa) (w 0x2aba030ca33155e 0x1dfc55742af9d0a 0xabc03083e90fce 0x15b413640619182)))) (q (q (q (w 0x23045438061154e 0x1847908aae80c3 0x9b622a8d1680c3 0x190426484370709) (w 0x10d47d48658855f 0x3a4c29f8ac0870b 0x40aa1e6c10b0286 0x1246193810701ee)) (q (w 0x3dc45884571385 0xf34534806114f2 0x58a263ce93020e 0x99c1aa44f58b12) (w 0x1844ea8a788dfb 0x5023cbc3cd14d2 0x2a723cbc797127a 0x23b439286f71626))) (q (q (w 0x13ac2cf8931117a 0x250c6bb8aad131a 0x7d43ed81eb1bae 0x21945438a6903be) (w 0x29046b048ab955e 0x2adc2b4819b0fce 0x1a1c45588830922 0x2abc43287810efe)) (q (w 0x29a40308a7913ca 0x1e5c2638a01079a 0x131e5f2861c879b 0x16b2148c6a70521) (w 0x178c2ef847f1962 0x4140a345ad8bd2 0x17a63f38ce2828f 0x1e6c38a863d1422)))))) (q (q (q (q (q (w 0x97412d8f65014a 0x1e6c38a85e88f2f 0x97412d8f65014a 0x1d243d58d388bd3) (w 0xdb410b825f0852 0x2e846d285911382 0x239c5628acd1b2e 0x1b343b5868f11d2)) (q (w 0x1bdc3e347ab8b3a 0x28340528a050f56 0x17a450882f11eca 0x1eae12d825d1406) (w 0x232c2228d251b49 0x16943d1890919ea 0x161440b89731486 0x1c9c04e84df1256))) (q (q (w 0x294366876b0d1e 0x1dec1788f65141a 0x1eac50488f51416 0x96c12e8a03022e) (w 0x37fa2c2c5e91422 0xfd427285ad0aa6 0xdb43d18b5d0a72 0x16342d2891086db)) (q (w 0x34e433686fb06da 0x16c410b825f084e 0x22fc14c8da50b22 0x23c45628acd1742) (w 0x1dec2c288e911ce 0x1eac50488f51416 0x1dac3478a051426 0x3d9450680a50d9a)))) (q (q (q (w 0x974501811705e2 0x17a4508879704b6 0x204c60940a59432 0x85e3bc8a72822f) (w 0x97637d82410cd1 0xf440df85ed0c85 0x283c0528a1684bf 0x279c3c08b390d62)) (q (w 0x398478a40a596a2 0x12c45f9436d8ec6 0x29450c43f58cb2 0xabe34a82ae814b) (w 0x37c2159c2b31a8d 0xc441d980cf1912 0x16165aa8c808a73 0x2922c8c6370f6d))) (q (q (w 0x14147dc45ad988a 0x18de1d980a48bd3 0x29a2336c6f70591 0x1f4c5d646fb8b3e) (w 0x2c6c38b883e8f2f 0x1c5e2ce85331712 0x323c18483e10349 0xc263aa8430834b)) (q (w 0x10c23d5ccfd1819 0x146c09b8f6f01f2 0x1ede1938f22826f 0xe7460f875117fd) (w 0x188c45d8b1b0eda 0x38e44d547c78b3a 0x205e2b688229027 0x20fe3bf8403156d))))) (q (q (q (q (w 0x50c532846b0a89 0x1d9c06c80f10f02 0xf241ea8353024e 0x11ae54f812b051e) (w 0x18343bb8b131531 0x22fc30f84e308d6 0x18fc487890d1052 0x17b441f80a5073a)) (q (w 0x24fc40989890b4a 0x7d40ef81eb1506 0x39ac55681ab03f2 0xf74752446b9c72) (w 0x10c4197835306aa 0x398c71c846111de 0x15c4310446b88d6 0x11c47bb84df14ea))) (q (q (w 0x3e3c6f7842714ca 0x245448d8ac5117e 0x6e42f682150f8a 0x26ac6198045009a) (w 0x33dc1e483fd04b2 0xc9c55b8d6d06aa 0x1a1c6548a830efe 0x2a3c3b587890d6e)) (q (w 0x1ddc7358aad0d56 0x38e43c0869f1532 0x1a7e2358e3912ca 0x204e53c806114d1) (w 0x22ae1d985390825 0x259234fc69f0149 0x167429948b19caa 0x23c621388ae9183)))) (q (q (q (w 0x2d4434f846b1161 0x209e3c488268d3f 0x1caa34fce390d3d 0xfc79e48b18bca) (w 0x190c1cd838b058e 0x393c73b80e301e6 0x1de46358789154a 0x14443ba85e51162)) (q (w 0x1d4432148f58b3a 0x10c2321c5e51cee 0x158e72584550ac6 0x39346f089d50861) (w 0x24ae229846e9223 0x3a4a49ecc011939 0xcbc218497381ee 0x2e8c2ae8b851357))) (q (q (w 0x10c22aec51b1b6a 0x275423088ef1e1a 0x68c26c819e88c3 0x1340228470833f) (w 0x136634f8aaa8347 0x2adc1ab83c7138d 0xdec1a943c79f62 0x270e25886f286f7)) (q (w 0x279634d84551c19 0x18ea4f3c30b1491 0xd5a4f5c6390afe 0x107c2374a01808a) (w 0x1fb45588013002e 0x1fb455841018202 0x1a6c32b4a0399be 0x79e0f38f648caf))))))))) (q (q (q (q (q (q (q (q (w 0x281660f8c2d0c7d 0x292363c6c716b9 0xecc2c24a099b9e 0x108a1d9c7d50dd6) (w 0xde2a18b01006e 0x25ea2c2c3cd12d1 0xf5a375c59d0b4a 0x1822140c28110ce)) (q (w 0x29c4ab486795be 0x1dbc0768c249417 0x21945434a0d8ae2 0x28460118a6a941f) (w 0x15623e4c7c90c39 0x13f41bc4559984e 0x35840524a1386e6 0xde412b8ba4942f))) (q (q (w 0xd8451343098612 0x290e0828e489433 0x219a524c1c90d75 0x283407688930e2e) (w 0x179428887750ada 0x1db440a47178f12 0x2b145668c02902b 0x3992433c6cd0ed6)) (q (w 0x2fec4504a7380f2 0x220628288809533 0x2a7e3b6876b14b9 0x5ea553c36112b1) (w 0x15b4460403f807e 0x8c030876d0a22 0xac615886f282f7 0x1dac5628acd1881)))) (q (q (q (w 0x1b543634ab18d9a 0x1b565e188068d8f 0x292508ca1114b5 0x14744e2493d927a) (w 0x23743eb8866938b 0x2923ebcacd0d9a 0x1e2412f4347868e 0x2de05b8e0c84bf)) (q (w 0x2c2a46ec3971b01 0x2b0627c84ef1d1e 0x2a92422c00d1089 0x1942864adb8ae2) (w 0x2b8e2378475094e 0x2c2e511839712f9 0x31c06082a5012d 0x5c00986fe812f))) (q (q (w 0x192c466875a8dff 0x25e42cc88068c97 0x4c42245998f12 0x177c2c98672908b) (w 0x16e42e586fe8bbf 0x25e62d2897c8ce7 0x364258cc4f90dfd 0x2c963648b2395c2)) (q (w 0x2b0259fc5c309f9 0x22dc1d284790a3e 0x13944214b49886e 0x1a244e08aeb1206) (w 0x18f43bb86f70d9a 0x286c3e048438f12 0x121c42185a10c26 0x1a2431e87770d92))))) (q (q (q (q (w 0x2052309c6cd0f12 0x16742b98511025a 0x1bdc309412d8f12 0x1f0621c8dea8c27) (w 0x8ca421c5cf06e5 0xec40524233854e 0x2bae60a86c88763 0x34525a6c0d91029)) (q (w 0x2b844034b558d12 0x2c32309c76b0c26 0x4145a14b598ea2 0x2e3662880a496bf) (w 0x36625cbc75f0a89 0x95c4fa4b9b889e 0x3c0a4bbc45912ee 0x388405b49f5889e))) (q (q (w 0x1b4414b864c816f 0x44608880a4852f 0x384227fc4ff0f2d 0x15947b88569009a) (w 0x40e08180a48f2f 0x97a55bcab70149 0xcac052425f8eee 0x1b24570863e8657)) (q (w 0xede3ea83b6975b 0x1db444e890f185d 0x22744148174913b 0xeec0524bb38b56) (w 0x88e11180a48777 0x2921a2c3450149 0x8bc05243498692 0xe8e1d180a4845f)))) (q (q (q (w 0x2921d7c3af0149 0xd34052410b8216 0x4561998114869b 0x292086c10d0149) (w 0x3dc05240fb81f6 0x3fe07f80a481ef 0x292083c1070149 0x8a405241138226)) (q (w 0xc9e19380a48453 0x292194c3290149 0x8ac05243a98752 0x8c611880a48457) (w 0x8da11ac2350149 0xccc11d42378666 0x8f6199823c8477 0x2921a1c3430149))) (q (q (w 0xef405243bf877e 0x2ed661980a4877b 0x2925dbcc1d0149 0x30140524bb99892) (w 0x2f0669d80a4977f 0x2925e1cd450149 0x2fe40524bc798a6 0x220e44180a4979f)) (q (w 0x2925e8cd6d0149 0x34040524bd5995e 0x5560aa80a497af 0x2925eccda30149) (w 0x2ddc0524bdb9b4e 0x14fe29f80a496ef 0x2925eecc430149 0x38940524ae795ce)))))) (q (q (q (q (q (w 0xb7e16f80a497bf 0x2925f0ce4d0149 0x263c0524bef9c32 0x2fc676880a4931f) (w 0x2925e5cbcb0149 0x27dc0524bf59802 0x2dae5b580a493ef 0x2921fcc3f90149)) (q (w 0x31ec0524bf999b6 0x21ce43980a497f7 0x292267c4cf0149 0xccc78a47fd8ffa) (w 0x300e70080a49803 0x292602cf090149 0x9cc0524c079ade 0x30266f080a484e7))) (q (q (w 0x2924f1c9e30149 0xccc08d4c119b5e 0x2e199800a8237 0x292609cecb0149) (w 0x232405245d18ba2 0x176e2ed80a49193 0x3e22387c70f0149 0x228c0524c158666)) (q (w 0x307677580a49147 0x292610cfab0149 0x2d8405240d181a2 0x308e7cd80a496c3) (w 0x292612ced50149 0x106c0524c27a006 0x306660c80a48837 0x29238cc7190149)))) (q (q (q (w 0xccc077488f911e 0x27e04f80a481df 0x2921e1c3330785 0x1c240524ad595aa) (w 0x21b643680a48e13 0x2925d7cbaf0149 0xccc34c46258c4a 0x84610880a48d33)) (q (w 0xaa2580cb010149 0x274c05242a98666 0x2d8e5b180a493a7 0x292497c333125d) (w 0x277405242138426 0xb5e16b80a493bb 0xdfa107c20f0149 0x954052437f8666))) (q (q (w 0xa76199829c84ab 0x2925ddcbbb0149 0xd4052434b8696 0x1e163c280a4806b) (w 0x292615ccbf0149 0xccc15743cd879a 0xdb6199836c855f 0x29251dca3b0149)) (q (w 0x1edc05244918922 0x244648880a48f6f 0x29241fc83f0149 0x22ac05245858b0a) (w 0x223644680a49157 0x29201bc0370149 0xecc05245398a72 0xcce199844a8767))))) (q (q (q (q (w 0x292225c9730149 0x2c4c52f40a596f6 0x1a4446497394ce 0x11da446c141028a) (w 0x14143ef8b450522 0x46c0a0429183f2 0x1b163628f64968b 0x2dee2dd85cd0dfd)) (q (w 0xd54668826f04b1 0x8c537426f828a 0x26645be4c2d92e6 0x13bc58c499980ca) (w 0x2d742148ab089df 0x1b34566859b205e 0x2ac60f9898a8b37 0x18ea0b1c58302c5))) (q (q (w 0x52c2db8d072046 0xb5c3b18e348b07 0x11bc23c80471822 0x10744fd42d793a6) (w 0x44c01c8545083b 0xe64e98b7d046a 0x28b2013c0270b59 0x258a11ac4df09d6)) (q (w 0x179409445b78e92 0x115477185628e93 0x1694734863e8ac7 0x17261b985c892c7) (w 0x1d8c08482a90cbd 0x1082154c5410a92 0x2b04237829d0052 0x10dc5a48ecf0a3e)))) (q (q (q (w 0x2cc232fc8b7074a 0x27ee00a8a030a36 0x2df2516ccb312cd 0x2e147b6843119de) (w 0x3d6a4fdc9fb0a36 0x545014b198f12 0x280e4fd85bf002b 0x1bfa26cc4d9145d)) (q (w 0x16fc2d9851b0a76 0x19dc237453b93f6 0x124c0068421083e 0x14ec2828aef0026) (w 0x27ec2d985bf1406 0x18601180608927 0x10f229dc5ff0ad5 0x146c7b58ea90fda))) (q (q (w 0x1db41ce8d66887b 0x19de0d98db28b67 0x2aba4fdcf410279 0x1a9c32c4a038faa) (w 0x198236ec4350dba 0x11e2577c6af0456 0x29da598c6a71656 0x2c544d84b499672)) (q (w 0xd541ab83270792 0x1e241f68d39047e 0xfb636687770dee 0x29da4d8cb23130d) (w 0x1ffc1fb4b158d42 0x2c8e0d989628fff 0x29d2617cb5114ed 0x16743094c319c72))))))) (q (q (q (q (q (q (w 0x13ac1798cc69867 0x285a61bc68d0dee 0x30bc0c48c831672 0x29dc7358c3994ee) (w 0x13ac6184c3b94f2 0x7d44be893512c6 0x29dc45a8a2303d6 0x2f9461d81ab185e)) (q (w 0x310658a8a6b0312 0x20fc3c086a5142d 0x29dc6208189185e 0x310e1098ab68d4b) (w 0x29d40d08c3914da 0x30bc4f889c90d4a 0x29ac0c48be51876 0x2c4c5378777162a))) (q (q (w 0x1ffa0c4cc4114ee 0x2adc52c83c90eda 0x6ac4e488b513ba 0x27c40ee893505de) (w 0x77c5118b0b185e 0x29ac0ea897d0b4a 0x1a960c4899f162a 0x29b427586f70cf5)) (q (w 0x2ce453a83550d0e 0x29ac73f83270f02 0x288c61789f1162a 0x267c0ee893503be) (w 0x1a9453c87770312 0x22d453b8b1314de 0x6244cf81df1446 0x30bc45a4189985e)))) (q (q (q (w 0x1a960c4888c8cf7 0x2d24536467b8cf6 0x27c45898a6f051a 0x232c6188a77185e) (w 0x2c54535863f1212 0x29dc33d8a230d4a 0x1ffe7358a788d4b 0x29dc33d8a230d4a)) (q (w 0x223659c8a6c8d4b 0x1bbc53a49dd9866 0x29dc33d8a231392 0x2772377c6a512fa) (w 0x2c4c5378a3914e2 0x2c5453586ef14ee 0x1bbc7948a588ddf 0x1ffc0c486a512fa))) (q (q (w 0x62653b867b1446 0x1d2233dc1051c69 0x22d451846a5847e 0x114c5d184208ddf) (w 0x3c6c5de833f08e2 0x68c1aa47ff886e 0x11c434a87ff08be 0x146c3b3843708f2)) (q (w 0x1ffe78d8bbd067e 0xd4c4d683c90e95 0x1dbc1ce86ef15ea 0x1aac5578a851316) (w 0x1d9c21b81091802 0x2ef43ff8ac1067e 0x146c0c48f1b0a3a 0x277625385d68e97))))) (q (q (q (q (w 0x2b044ee874b1d9d 0x2ef478d851d0ffe 0x27c625486f08e97 0x2d4459082271ba6) (w 0x14743b1843715d2 0x27e45184ae98ffe 0x1d2c0828b39116a 0x2ba478d8bbd067e)) (q (w 0x27e6265800c8e97 0x2112329c5930ca5 0x2c8423a84a90996 0x14743b184370d5e) (w 0x1ffc78d8bbd067e 0x300409889f895d3 0x792098c76308ea 0x211433984a90552))) (q (q (w 0x1eea0f2c51d0ebe 0x37f439242a98552 0xbcc4fcc6f70bca 0x2a6c4a0898b0392) (w 0x6244ff8a851556 0x2c562c685cf1617 0xaa628d875f0552 0x35343afc23f15b9)) (q (w 0x2b7c3b386f70e92 0x2504179872711ce 0x27fc5428aab1536 0x13cc15486cb0312) (w 0x1aac353869503ca 0x10dc3a581310d0e 0x2b0426f833f0a36 0x3c6c28e8bbd0ffe)))) (q (q (q (w 0x74c4fc413195d2 0x2c544ee88a31462 0x2a140c4858d09be 0x2aac4a082f31536) (w 0x11d4343869513fe 0x211427884f30996 0x4c45f884a71672 0xcfc3ff8ac115d2)) (q (w 0x2ef43b3851d0a36 0x1bfa098cf1b086e 0x22dc2df8e8f1aa6 0x10c403483a5086e) (w 0x79609887111e36 0x12e238804b005d 0x2772154c6951d91 0x15a423886730afe))) (q (q (w 0x1c9e034845713ea 0x14340a280bd04f9 0x11d454a84a7009a 0x1a435787071572) (w 0x3c6c21881e50e4e 0x4c433d83a50e22 0x2f9459140bd886e 0x2a144c58aaf135a)) (q (w 0x399c73d87eb0efe 0x132c339850d1672 0x10c40f287271782 0x10dc33d87111e36) (w 0x4c41d284a709be 0x22d47338a308997 0x2c2a383c4a70a1a 0x1a1c355870709e6)))))) (q (q (q (q (q (w 0x2f0426f84cb08ea 0x1c9c03482a90b1a 0x1c4478d843103ca 0x10dc098867b074a) (w 0x1a457a42a9817a 0x6cc4b18aae8997 0x2a144d685e71316 0x25040fa804a8e0f)) (q (w 0x28c4265870709d6 0x2a145558673116a 0x11e423886ab08a6 0x1c9c0c480bd0552) (w 0x3c6c218806903ca 0x1c4433d84371782 0x12e09883a51c6a 0x11e423780690841))) (q (q (w 0x11d403e8698817b 0x2ef42108b7d084a 0x1c4421b8bc11e36 0xaa602586a70262) (w 0x258a34cca410095 0x25040e489ad0bce 0x1bba383c98b150a 0x2abc0c4870715ea)) (q (w 0x16e422b869900b2 0xaa4034801308ea 0x129c26f867b1782 0x13c42848505074a) (w 0x4c438886a7017a 0x12c5de84371e36 0x38436d83588097 0x179452440598bae)))) (q (q (q (w 0x2cf4557898b1282 0x14b205ec5090e5e 0x259a05ec0bd0dfa 0x12c05e857116a2) (w 0x3863c08a76817b 0x38405e8b511509 0x34c2b485050d4e 0x38d4014811500fe)) (q (w 0x16428e857f0b72 0x129c282850909e2 0x12c21b847508de 0x203402c40bd8d4e) (w 0x3bf435384371d72 0x4c63ef85e881c3 0x7ec71a802900fd 0x12cc098863906da))) (q (q (w 0x1414353804b086e 0x38d2098c7df124e 0x10dc03a802906da 0x8de138823683f7) (w 0xd7459c8d411461 0x1d9445286a70d7e 0x3842bf85d70dba 0x323452089670926)) (q (w 0x38605e804b08aa 0x117c54a81311965 0x259c07080bd0263 0x71455242a98096) (w 0x114433e8a850ae2 0x2abc3b7839d0552 0x12c4b380bd0b1a 0xaa60708a771316))))) (q (q (q (q (w 0x37ac13482370e71 0x3bc6e9803309a6 0x20343f886db09ee 0x2f435384370552) (w 0x8de0708a770096 0x8dc2648db70261 0x2f4025843712ce 0x1f3439a413181c2)) (q (w 0x134c6778a950db6 0x2c4c6f5845f08ca 0x10dc05e80e10262 0x249c2eb40bd8d4e) (w 0xccc3b1806b0dba 0xa741bf8e350fe2 0x12c21b80bd0012 0x11a408a40bd8d4e))) (q (q (w 0x15042a487630a3e 0x1a9c0258437017a 0x1ac7608012817b 0x147460084230dba) (w 0x150446784fd0ec6 0x2f43538437177a 0x108c278899481c3 0x2ef428f88451802)) (q (w 0x24aa098c6a7086e 0x2df211bc01309e2 0x11bc32c872f167a 0x38d407e8421084a) (w 0x16ec11b8bbd0262 0x1a9c05e80e10b9a 0x7ec5984131886e 0x2f407085bb0262)))) (q (q (q (w 0x122205ec6a7086e 0x1d8c42282370e32 0x4445a18e35138a 0x2f44e986a7177a) (w 0x141402c40e1886e 0x1224211846f0a82 0x1a9c5de84210906 0x38421b80bd13a6)) (q (w 0x8dc27d8b1680b3 0x1c643b18ae68263 0x10dc098805883f7 0x16635380bd03f6) (w 0x1a9c0fd87652055 0x10dc05e89d3177a 0x4c46a784748263 0x7ec02c848f0eca))) (q (q (w 0x1a9c05e89d3177a 0x371c4d64131886e 0x4e41b081211462 0x15c431188c3103a) (w 0x11d202dc96700b6 0x16a11bc4571bf6 0x25044ff8a77038a 0x8dc4c58967150a)) (q (w 0xd0c399872f167a 0x4c45f186590456 0x15fc58b84df0a12 0x38d42a080d90b1a) (w 0x16445b851d091e 0x2f44e980e103f6 0x1a9c0258437177a 0x147c28e884480b3)))))))) (q (q (q (q (q (q (q (w 0x1b7c118866080b7 0x3862d28aa4817b 0x96c5be89b91755 0x1f8a0fdc5470263) (w 0x7c40c586ff096e 0x25044d688b70b86 0x7340db8a851316 0x16451881d10386)) (q (w 0x7c60d5804b12ce 0x2cfc5be84ab162d 0x22dc2778437115a 0x200a11bc059150a) (w 0x4545be820f0346 0x13bc0258437177a 0x117a0d1c059116e 0x242348c1b0d2a))) (q (q (w 0x1d8c28f88df0346 0x1524319818b0ece 0x124c0d584370a82 0x16454288b709de) (w 0x25040d689ad03e2 0x259c11b898b0382 0x24bc20e418b8096 0xbc060830f1c6a)) (q (w 0x240378e2d0072 0xfa40da81ab086e 0x16445b84ef03e2 0x2a140c5867d0156) (w 0x6b44d681c11282 0x12c4b382371316 0x10c46438ed6805f 0x2ac017809700ca)))) (q (q (q (w 0x62c2df867d11be 0x6b40e089ad1282 0x22dc27782371316 0x12c4b38059150a) (w 0x3f476b402f8356 0x13444cc84708073 0x13cc055808b034a 0x284c047805a80df)) (q (w 0xe40378b7b0a82 0x1645558437177a 0x73c4a081f10356 0x7144c581b9135a) (w 0xbe0258967005e 0x1ec037c82f1411 0xcf41a3408b8096 0x27a43a28e410706))) (q (q (w 0x15c43b286411a3e 0x1ba047c1210bce 0x4e40478bf30d5e 0x48447d88c3103a) (w 0x10dc5a78a770ae2 0x1634017804b12ce 0x2a1402c85cf155e 0x32c4dc406f8b86)) (q (w 0x25e088808f821e 0x144025803900de 0x151c04b40ab8902 0x2ac2a4804b0156) (w 0x23a055c9ad086e 0x12c088808f81fa 0x15c42f28ef68183 0x2a1437a83c909d6))))) (q (q (q (q (w 0x2aac4eb84dd034e 0x2a6c346866c8317 0x15c41ef89770347 0x180426b8a8509d6) (w 0x26e4179818b0bba 0x3c00480ad08a6 0xbcc0d1418b9556 0x1d401589ff0992)) (q (w 0x16455584eb005e 0x68c2468b7c8347 0x180454285710347 0x250402589670bba) (w 0x68a0d2cb4f14ee 0x29dc2b889410bca 0x2a140258967169e 0x1640c581a513ae))) (q (q (w 0x2504017804b12ce 0x2d3c53b80ab0116 0x173c813408b8182 0x22c23685491c6a) (w 0x16421b84810182 0x22c5bd8ece8117 0x2dec2a3809700b2 0x22e02580590116)) (q (w 0xd1a04bc04b1459 0x16421b8aef1dd2 0x250427589f88157 0x27fc54d899905e2) (w 0x1a1c34a846d08ce 0x1d8c5428bf30156 0x16342e185cf0ece 0xe42a48e351686)))) (q (q (q (w 0x25c0888b4f14ee 0x16455584371462 0x17340374039805e 0x1ac03a8b7d0a8e) (w 0x26b4028804b105e 0xe404581d91412 0x12c01c8a09011e 0x1be10983568073)) (q (w 0x1dbc1ce8c9f0079 0x16fc2e08aaf17e6 0xb5c659865f0b1a 0x13bc7b28a770d5e) (w 0x10dc5de88b70926 0x262c025896700b2 0x1434237408b8072 0x20bc646807b08be))) (q (q (w 0x2b8a047c00f13a6 0xa40478b7d008e 0x2df41098a00811f 0x20bc1b080ff1462) (w 0x15fc04786af13fe 0x150401485d7152a 0x2ef43b186411c6a 0x12c4b38059086e)) (q (w 0x1fa047c08b0072 0xa4109807f9402 0x274c2c08a311332 0x119c4ff882f06c2) (w 0x23c5f9846d0d5e 0x259c02c8437177a 0x22e04580390096 0x26647d88bbb00fd)))))) (q (q (q (q (q (w 0x274c1a58a31064e 0x119c4ff882f06c2 0x10dc5de846d0d5e 0x28c203fc04b12ce) (w 0xd84065804500de 0x259c5de89b916fa 0x9c40b6406f8096 0x32cc41787b30f5a)) (q (w 0x1bc28f89d30a82 0x2f8c32c802b055a 0x259c21b8bbd00fe 0x1ba415a407f8096) (w 0x3504482826704d6 0x1ec04a88e106aa 0x1bc4e98cb3105e 0x1d943b18e350052))) (q (q (w 0x10dc5de808b00fe 0xe601c804b12ce 0x1fe4708227138d 0x20bc25886af0cc2) (w 0x147c4e985411966 0x12c4b38437177a 0x20bc51d8e348117 0x1bc03a802b0052)) (q (w 0xa602580390116 0xfd201ccbbd1885 0x1be54d86410d2a 0x10dc0268ba50a81) (w 0x22c60885488117 0x76a045c437177a 0x259c01c8a310d5e 0x12a4582408f8096)))) (q (q (q (w 0x16421b8aef15aa 0x25c5cf89fe812f 0x259c21b808f08e6 0x22c01c80290096) (w 0x28c402582be8117 0x12c4582408f8072 0x27fc3578aef15aa 0x16421b808b011e)) (q (w 0x1bdc718408b8052 0x25e2b8808f8bca 0x11e4055c6af105d 0x10dc54288b709de) (w 0x22c014804b00b2 0xbcc46289408183 0x1144157418b85c2 0x1ddc04b41a380b2))) (q (q (w 0x26b42f68cc0812f 0x11c40c58dcd09be 0x29dc5a7844f0302 0x1a343bb86f7012e) (w 0x10dc4ff81a31536 0xbc02589671556 0x2abc060808b0052 0x173402c8b7b0b1a)) (q (w 0x29dc22784748303 0x2fcc3208a9b012e 0x12c4b38aab086e 0x2abc0608029005e) (w 0x173402c8b7b0b1a 0x1abc0c08a2c8317 0x606045804b0316 0x25c3648e7114ed))))) (q (q (q (q (w 0x18fc4818adf00de 0x10dc2c681811316 0x12c4b380591556 0x2abc060808b005e) (w 0x1e242f28ad080df 0x259c2b88aaf0ede 0x43c220882e812f 0x16944c585470862)) (q (w 0xe143658459012e 0x190434a8bf30cb2 0x164014802f086e 0x2d2c53b808b155e) (w 0x25e02580c100de 0x2b2c5d08cab0aad 0x43e2f186f9088e 0x606025882f0115))) (q (q (w 0x1204254845f1585 0x62e3578059160a 0x2dbc0c5803d1641 0x259c21b8cb307be) (w 0x2d2c04580290096 0x6060c0809700de 0x16843698c3f13d1 0x362c404805e8347)) (q (w 0x207445c88890272 0x39dc4548acb0b42 0x1428c80db166a 0x48447f85e70006) (w 0x2b3c0d140058ae2 0x36e2f385711dce 0x2aac557878d1171 0x179c04b8a9b00b2)))) (q (q (q (w 0x29dc0608181135a 0x7ea0d1c06f1696 0x1c044a0898b061e 0x2abc00d81a31b16) (w 0x179c2b880591556 0x29dc0608181135a 0x1abc659806f1696 0x12c4b3808b105e)) (q (w 0x40842a384308347 0xec2d2818b1316 0xa420c87f30ab2 0xd7c002882f0bce) (w 0x22c3b780db1112 0x2a6c5228aa314a2 0x6044d6812111fe 0x15c402c8aab155e))) (q (q (w 0x347c02589670182 0x1bc5a58a77012e 0x4c2002c1a3005e 0x32cc2758941061e) (w 0x1be2b8801b18ee 0x2b2c2ad8751161d 0x2b0c26f86211172 0xa4017806f088a)) (q (w 0x16455580c10ae2 0x22c0778d1f1536 0x173c2a3804b12ce 0x19c2037c6af000a) (w 0x26b47df8b6f0fd2 0x1645de806f0242 0x304308804b12ce 0x142e7854716fa))))))) (q (q (q (w 0x12c045882f0036 0xe444728a3080df 0xe9c0b340978706 0x91c113829281b7) (w 0x4c652a820304fe 0x59e30e8af902e5 0x7c3a987430681 0x20a456f816f181a)) (q (w 0x5be46188b9100a 0x9f4061824d1c89 0xc3c5c58ac30187 0x3aec310894109be) (w 0x16343dd82b302de 0xa2c074801b02ce 0x1e545c1814907b2 0x20bc35780db0262))) (q (q (w 0x3bc54d806f1316 0x2aac01780c10ae2 0x2ef4014800500b2 0x12c4b3808b1966) (w 0x2b0c15980c282cf 0x137c3dd8097061e 0x3aec310858d1282 0x15c4045802f0c3a)) (w 0x2aac060804b12ce 0xa2c06d898b00b2 0xa435781310f2a 0x4bc005177a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,138555109974229),(3,1805979735667294212),(5,954848893111279669),(6,119860593524869),(9,119860593524871),(10,123709488201875),(11,119860593524883),(12,702641815212294172),(17,16979255381),(19,4219246335433220278669468278857780),(20,136354811519113),(22,13221699717),(23,136354811519009),(24,16980385985),(26,15504023604),(27,66498779134963013769019444),(28,15369510964),(30,1859774),(31,3136266277243238670357),(37,15369674905),(41,702645111263600673),(42,9335137994714264338594),(44,16175112405),(45,117112150016204),(48,8322211925),(55,74961850384245806408065029),(63,1031430428882673826),(67,1376296),(69,136354811519028),(71,2535593388461685023030488253259808),(75,479158783337749908978366062900713358024765),(76,1843241),(77,1085494518890045575),(78,111225344855152483302244369),(79,77380587498725151291490356),(80,14942214005765513011206),(82,106113409425460),(83,136903425990740),(85,1117020816061694005),(88,67103315809226976193020038),(90,436884902009806879),(91,8560329705424642687109),(93,1044941227764777105),(94,8892375604548789968948),(95,6383334645262242160775),(96,136354811519072),(101,136349642825769),(103,9335137994714264248482),(104,58035486799474759088373812),(109,76473118249174139806171272),(112,309520072249178607870491754525),(117,1062184593820167800035664404501),(119,1139537709519003701),(123,84122639949876),(125,86321663205428),(127,117107988783156),(128,70125999540869944216666244),(129,86321931657268),(131,84122639835188),(133,117108257234996),(134,86321663090740),(135,8376927354313403025639790586028111),(136,117108525670452),(137,117107988668468),(138,5756068780064155664437),(139,262470492258846274375257702404),(140,123160269340830),(141,954848892909838389),(142,1612350795918647366),(146,287236245327382478658267021360),(147,386578382959305066761281567924922548912145),(148,15237519568823500128294),(150,37783101291041913840508953),(152,70126147015731245114212488),(153,1153054011261837488),(155,76473413541208803838730374),(163,959354692097482888),(165,1153045214095073440),(169,1270082716897075218),(170,968361341596360756),(172,8302021208909404053646),(174,120407060545683),(175,623979815212817127169307402387),(176,837758051981418645),(177,995397782834741403),(178,279807395833728110513388732462),(179,74961850384211171321806853),(181,1080969473349263401),(182,9445602263833278513314),(187,12617996333166656643094),(189,1531277205459083284),(196,14362550358),(199,9335137989766461898914),(206,20771581045703950444950140085680128020),(207,932349587209052314),(208,37783285803521946684211241),(212,3791296842547965806306443742599900221635870724),(215,4259926914618310413552711431088751933951082527),(235,1044949476048052359),(242,1080989819751538841),(243,132506252222623),(258,77380144848956866029813934),(259,1139534415213011092),(260,123708011389064),(261,1616859344019447902),(264,117108928356404),(265,1031430430359044148),(267,115465033909141841289822287),(269,107598235323386772274356229),(272,10773132750418941878276),(273,95119098552372),(276,92919806599220),(277,125905424130100),(279,95118292983860),(280,125905692565556),(281,8560320682279919001733),(282,614071458125209349542170599505),(284,1026915284316102788),(285,1026913085091250229),(286,1026915284114505781),(290,1324083581899038726),(293,120960574496915),(298,1080950232232017972),(300,1035923583082487942),(302,886400735609443500039457857577),(303,37782732329136093173129247),(305,954848893111279751),(310,8560329699926614417553),(311,8597218664131159392409),(313,8265100717856723771444),(320,32038895686787773401235486),(322,1153027619224281241),(324,302091525540489566283062984774),(326,107599010140683813456879657),(327,548888),(328,8892344062308766654600),(329,102266259734690),(331,7464808182514804135206361469042733),(332,107598678099293235598630948),(337,105016045478050),(344,1135037413527748797),(348,13577312602188096593959),(351,136349642924073),(356,2292184663456931943283924251574304),(357,37782141889192951520952351),(358,9445818463007429484711),(360,139102516387987),(362,122057536045215),(367,9445602249538486280244),(369,945894396807517477914993819751),(372,1044962122311327879),(383,108207052178212438181470291),(388,8855477605101806321777),(390,8892109854234201129096),(393,2515281262251981731506388558430236),(395,436884901539864605),(396,1044962122512343215),(397,8855301951524279926928),(400,77380587377136757714043042),(401,2150143414885813461893590642900996),(402,32038858743756181790359570),(403,1466420),(404,12550823988),(405,12013690932),(408,945858736420978835),(412,279807698175895012607900786705),(415,950348592085876873),(418,103366039732276),(419,103366039601204),(420,97867541938228),(422,103365100077108),(434,4169428086951623770150),(440,15503909074),(441,120960574529669),(444,80273342496881),(445,9445818439365111021730),(448,12654975398504162902054),(455,2251609936497299083896645445173292),(465,106115557187636),(468,103916399468596),(469,7859245309593845407878),(470,77380587593326032367927453),(471,106115557072948),(472,106115556941876),(473,1139543211641413684),(474,136349710696585),(475,1139543211641413805),(477,103915459944500),(478,139100905906228),(479,139100905775156),(481,7084410015748688412725),(482,118207835963539),(483,9445867978959803924636),(486,138548733771828),(493,9334921798841399500947),(496,869299742987010207),(502,4612194982366798454849),(503,4612122915425703477313),(508,106115691323444),(514,136354543050768),(515,8855482117502895767718),(522,218259904036963),(524,262474421489161483201370275844),(525,139102516387892),(527,887298196832829572),(535,1459212463857246212),(536,131951194325124),(542,1139536614907371733),(543,105015374389413),(545,1026937276964839556),(549,92919001407540),(550,1468229558850871302),(557,8523413689380193239175),(558,8523125425466923597956),(559,1035945575865442438),(560,131955825049753),(561,125359158239381),(565,136902150922352),(573,132506655146191),(575,15053020595190753755202),(577,923326993851793540),(579,1720442134777831503),(580,932334193106534532),(582,117108659953811),(583,986377388634980484),(584,896305396557455412),(585,15101255893),(587,37783433336941040001228877),(591,3969690555134157295794631275832246199942234148),(594,1044961022799651021),(598,1008924527857025182),(599,32038674249289998237229062),(602,77379554359468629844836509),(605,626473226191728006767756697757),(608,111225344864159682556985361),(609,2150170653798176453410861072367660),(610,15503556767),(611,106393368044172988675457056),(613,106113543643271),(615,8117436673482284015668),(618,139101174259764),(620,16107044928),(621,63477573954810790385946199550646214718),(628,1720443782971269151),(630,277330608654923736974124138512),(634,1004404982089482395),(635,1139547059999383758),(639,1139543211977195725),(640,1117016417277452433),(643,309521886338924840862033125405),(650,1022571721747150195846537224199),(656,963862689435271233),(658,16711983273),(663,136352395419678),(664,12544200349672429617172),(668,9335137974921981083700),(669,123709488111775),(670,14430150791),(671,117109263851572),(682,7261394823392441142179232452231191),(684,240188780772721991279255486486),(686,1080982122364469401),(687,12618009843414641926169),(689,8855477605105967595673),(693,122060220670111),(701,93092785762510957579747364),(702,129661795582611912733114394),(705,9445849982156366151837),(706,138546787024920),(707,8338914727846705537171),(709,619044981234851520566003335322),(711,1139548711078764750),(712,5192923331761462150471321870934178),(716,7707625168553521674932028627599389),(717,4649875533854591027643909413584288548213080108),(724,107598678076772488547999780),(726,869298643609600052),(727,2150173130585465956269840052797468),(728,108203030288100962368938063),(729,14020088513048594522141),(730,111225344864159682825822285),(731,13208422760010325221414),(734,14905446626656480772125),(739,1013431975707672733),(740,9150575969586484781190),(744,125904350126132),(746,1135030266232471708),(748,711654512695975969),(749,139098758258740),(751,292183169080179185646930468886),(757,106389051208812818512216095),(760,103367511418528140332621849),(765,123160269340877),(769,37782510945686461540909076),(770,118211594543263),(771,1139543212245663908),(772,1720443784515035223),(774,37783285731459402226376733),(777,2535581006945672002919285763260482),(779,122609909473438),(780,8264843959344669401113),(781,287236245327382478658266857508),(786,53802844239533690669473844),(789,9335052420825128099997),(790,3547457),(791,500914421684384458613345004665379018375214),(792,1153060607929049303),(794,1153045214564819104),(795,139101174472756),(799,1711436584387518493),(801,292183169117072673796362862614),(805,20273120547287931907608586984765292594),(808,1153060607593504956),(809,2150175606465101724096830399414301),(811,132506654629974),(813,14093875487145013731375),(819,123160269267102),(821,876630),(823,107598678099293235598630980),(825,1139542661952872654),(826,77380144848956314797605031),(827,12986944727638819987485),(828,8265100695865148883040),(830,1117016417478811854),(831,123709488275615),(832,896314743211597958),(840,62870046294216368882516103),(841,13577871053491706396720),(847,16711688304),(848,2040033),(850,124827752596695020689170519),(861,37782510954694208404062237),(864,16710541337),(865,15089828501747556081668),(866,132506252222617),(867,4237311749177297981555786200275051154778791982),(868,1720443784716410974),(874,1607853794032132188),(875,1085494518219407496),(885,954848891298914397),(886,33854018585804027250196524),(888,1135039063399170220),(889,1135037413527748780),(893,9298113844446847803421),(895,131956026753228),(900,9445872497402972512308),(903,1212468),(904,117112082473093),(905,131407076245678),(907,37783101264014818383667225),(909,2515281262251981731508037960089628),(912,34155954888307702462160927),(916,1139516821281710215),(917,37782510954693660795731988),(925,1116971878934913049),(932,124825760307802113252712486),(934,210013029646387),(938,127008023134343),(940,309512818362206001125912772628),(941,128150638416193211930918962),(943,11945893927),(948,127008962699430),(962,959354691828981812),(965,11695713173775615361090),(971,126458737123496),(972,138555311210682),(975,77378373619193386508279909),(977,1711436585126035516),(978,309521886043736398337828888605),(979,14430027942),(980,126036604642849102045700197),(981,945894393228826604668931784774),(987,117108995465268),(990,563003284097769503),(992,70126184003809825900249221),(995,309514329519480530407497400349),(996,33249039131141550371225632),(1003,1032506373524700886170258415676),(1010,2535595865248236584062326535585824),(1014,15101288663),(1015,869298093987987615),(1017,1787965337157812228),(1018,9445818460808271995045),(1019,292189214410294069842731008032),(1020,1823994134176776196),(1021,1842008532686258180),(1022,117108324327476),(1024,2352999702804366491168061698736148),(1025,869292596161462434),(1026,3547445),(1027,1711436585461653596),(1028,3252489),(1029,81304430810679363213336642),(1030,139102919499972),(1031,3547423),(1032,1751958533056086060),(1033,138552828133500),(1034,37783101264015368273960980),(1035,37782510923167361745018909),(1038,3547417),(1040,3318043),(1041,4612122915973311488029),(1042,3416349),(1043,37783285817035493875367996),(1044,3547421),(1045,3383583),(1046,32040223973969267557703684),(1047,136350717378613),(1049,36876406948852789460844624),(1050,9335137974920974426265),(1051,3252519),(1052,3350823),(1054,1130533264211607716),(1055,136902150987828),(1056,3547433),(1057,139102516387973),(1059,1783483730447679532),(1060,1819512527466643500),(1061,120960709206164),(1062,846786653651258483701306351623),(1064,9445602249538553487505),(1066,3416373),(1067,1153027620096827559),(1069,2039848),(1070,95669055668383),(1071,3350841),(1072,124826092304153396034289690),(1073,262462633392378466706752110620),(1074,138555177050236),(1075,126035128889807458127020068),(1078,77380587593326032367927348),(1081,1026918581844213812),(1082,125355601207437),(1083,3252549),(1085,3252551),(1086,1837514832556367876),(1087,886430054901430796391692427362),(1088,77380144830938617149128840),(1089,12886114356),(1090,126035018123768025208995866),(1091,126035018231867610875183154),(1092,14610298737421724516418),(1093,129359564235807841105625138),(1094,136903559774294),(1095,959370086669557812),(1096,3099395315889445421062),(1098,113260906021007),(1099,105015844151461),(1100,1459212463857246217),(1101,67101803230257777208451229),(1102,130568600618777928190623764),(1103,17181114392),(1106,132506520756388),(1107,3514711),(1109,77380587593311188155629620),(1111,13134545706772720951337),(1112,4612122915425703165972),(1113,120960574496901),(1119,3514721),(1120,841837009926003066741801500692),(1124,1139548705978073140),(1125,3449189),(1126,3481957),(1128,309519165776233357734404456468),(1129,4612194981816908087334),(1131,3449191),(1132,3481959),(1134,4612077878328575631385),(1137,1008886589873487968),(1141,1540284404713824326),(1142,3481969),(1143,10738671749),(1144,13134969046239419998249),(1145,124826092412252981700476978),(1146,2535563673064485448083316647829536),(1147,657604719426961424),(1148,210014103625815),(1150,1720442135448969278),(1151,309520676712101926535528972310),(1152,9335137974920974377105),(1154,1139516821281816738),(1155,4612194981816908103728),(1160,1080982118807576628),(1161,9335065928322052685958),(1168,702640713217089569),(1169,711647910324084761),(1170,87971198992405),(1172,2393611563128552188202895053889556),(1176,106389641527148872808505361),(1182,7933059321779763331124),(1188,115465033841591145481297942),(1190,106389641527145573267013661),(1191,945882303786117976143639724062),(1193,35062427860559644097486873),(1194,136354073264332),(1201,37782510954689810357551133),(1206,29319698144468882776383510),(1207,1085493419378278533),(1208,1085491218207752349),(1209,14227914836),(1212,7895909093815544946774),(1218,1044958820420599941),(1219,1720443784716410942),(1223,75264044999736402614738996),(1224,711649014467035166),(1225,4612194981816908087344),(1229,703187724824897537175839735820),(1235,14698602655),(1236,14094924823110083207262),(1237,131953408917636),(1240,4612194981816908103740),(1241,9445818463007429894320),(1242,136348636086288),(1243,1135044011402985664),(1244,1116972981131706408),(1245,1153027620096696473),(1246,108203214755541699262930991),(1247,2292184664666116030829683314130976),(1248,14020088513050473963612),(1249,1135037413527888044),(1250,120410818715796),(1251,106114550431906),(1253,968387732627292296),(1255,12987016787981636984849),(1256,995412629462950021),(1258,118208238657671),(1260,117108257128581),(1261,15237762768151247642718),(1263,2231322579063310946033274303594518),(1265,1153060607123234868),(1266,1085494518219407493),(1267,9445818460806594437293),(1269,1153045214363517088),(1270,93393873465262491872837670),(1271,123705796796551),(1272,1135039063399211180),(1273,37783285731455555479003161),(1274,968387732492722311),(1275,77378373745313420347080756),(1277,9150305722822248431750),(1278,120960574963845),(1280,12751806599),(1281,1157561459850879100),(1282,37782510927670963318726685),(1283,309514329740854972839673200669),(1284,117110941655092),(1285,136903425425432),(1286,102763306790158905553362969),(1287,138555176222816),(1288,1139533865390080096),(1290,117110941655193),(1291,1026926279432323124),(1292,1026926274867961881),(1293,13245271212161739063376),(1295,67797767473017683897890856354648948765),(1306,77380587593332631719485585),(1307,12986944727638819987481),(1311,1720437186975457367),(1313,117108525703313),(1314,279805582297415733729370046486),(1315,7727890247903576009709022910128169),(1316,37782510954694208404037649),(1317,96718234826097955610812433),(1318,389300641935232441916208542080267184160785),(1319,9445818456959444811983),(1321,103366958043227526810714191),(1323,1720435537103675423),(1329,136904230862944),(1337,10671562897),(1344,38552277361872608387087029389998825608),(1349,139104865665236),(1350,114852565098911131977089069),(1355,1008892638462214174),(1356,12655029451596168396860),(1359,125358553669749),(1360,14093821435702678134815),(1362,309520072249196622820569219104),(1363,963853888912891945),(1364,127006546428066),(1368,1117016415599337500),(1369,626473226892776360596723966005),(1370,4612077878328575647773),(1371,1556532),(1373,1720443785051881534),(1374,103367511432038939215175702),(1375,210013029818430),(1378,3416421),(1379,2353039321721917269672125079879748),(1380,292189213930665212027620278304),(1381,3383639),(1382,3416445),(1383,3121505),(1384,2535603292888878138225496202870816),(1385,309521885785522518650746675232),(1386,1139536611148628020),(1387,945862663279975253389173702750),(1388,138003474981012),(1389,309520072249196622269001236505),(1390,11946737727),(1391,3383679),(1392,3137917),(1394,15101255887),(1395,117112082309172),(1397,309519165776215362030210318416),(1398,279805582186631672750512799761),(1400,1157562001754161216),(1401,123705729687688),(1402,106113543643272),(1403,108203214782563847118823494),(1405,106389641527147773028409361),(1406,17181909161),(1407,1121521659863138368),(1408,120960574447668),(1409,1116981224716894238),(1411,2271904730338006202848682145497134),(1412,869283245211238424),(1414,302093036956032015699217678368),(1415,302091525540503080380547072032),(1416,58337681351883070110957725),(1417,2040039),(1419,127557309071495),(1420,63473172392115171305366972980250640415),(1421,3416405),(1422,127558852821127),(1423,128103306002456),(1426,4612194981816908365884),(1427,1720443785052012638),(1428,3449173),(1429,132505782591621),(1430,103366958029716727928135687),(1431,968382779119951973),(1433,1720443785052012606),(1434,103367511432038939214684179),(1435,14899929223),(1436,2040037),(1437,7010478906672380321934),(1440,8818588628804915822788),(1442,7822140148965404893237),(1443,111225344864161882050142253),(1445,125908847091925),(1446,45037098975623454258815061),(1448,2039977),(1449,1116976830227316788),(1450,13134644792563942072388),(1451,1153060608666992819),(1452,292187098310480886426564714528),(1453,15200554017583478210592),(1454,262470492037476332793191841836),(1455,117111746961561),(1456,103364630306868),(1457,117110606028852),(1458,6567549853630120837182),(1459,968383332164452484),(1460,1458239),(1461,9445872513898734166068),(1462,12752068743),(1464,1556627),(1465,1126026365982359730),(1466,1139527817807241364),(1467,12617678900),(1468,127557107761288),(1470,136349240836228),(1471,9445872508950931939516),(1472,129660873218382780596396061),(1473,1126006022332702874),(1474,14430126215),(1475,1008924528125132955),(1476,309521886043754414385807376404),(1477,7121298999746523029649),(1478,103366039478324),(1479,37783212016545651845988432),(1480,3514709),(1481,9297843613625530097688),(1482,8892375584755768656008),(1483,138003005079700),(1484,725165861937872960),(1485,14430101663),(1486,141304224686144),(1487,136352327082009),(1488,3383655),(1489,14295441541),(1490,1728678),(1491,3969700083539074129605931792972945056082542628),(1492,9335052421375286984858),(1494,37783101291041914310008861),(1495,9150544411397569634356),(1496,279805581928377254618262143007),(1497,309511609325593316669022961676),(1498,12617809972),(1499,139098758094900),(1500,851275997957562420),(1502,163),(1503,11007066164),(1505,968391031027605556),(1506,633901773380077451713015414940),(1507,97868145918004),(1508,87971199090833),(1509,125905692500020),(1510,1711436585662906428),(1511,1139514621251829812),(1512,1433652),(1513,33551491928950896100589612),(1514,77378373754321719448969268),(1515,136352394280990),(1516,139101174136884),(1517,139101174267956),(1518,12953313332),(1519,7859114711802325475380),(1520,87971198967860),(1522,117658348167263),(1523,711652310518341665),(1524,3449175),(1525,3137879),(1526,15237519568823500128343),(1527,8597182655677722804276),(1530,887312490618208308),(1531,10939957300),(1532,968358592548855860),(1533,1031422181739896884),(1534,2535603292888472296343975930331168),(1535,2535603292888472287334577115463712),(1537,118211795263540),(1538,990910129816936500),(1539,9445872508950931677236),(1540,87971199082548),(1541,37782916796577929780437024),(1542,1720442135448969310),(1543,1117009262330716185),(1545,959372834844647476),(1546,8264825944947502260245),(1547,20771581045703950371163163790842232854),(1548,139098758209588),(1549,990909029970133125),(1550,8449478073406662443060),(1551,102762273731957281459183645),(1552,5608481308422950846488),(1553,125906699231284),(1554,8892344059557907267636),(1555,6420205617060791918644),(1556,9445602257235269116061),(1557,1359924),(1558,1139537163924963430),(1561,2535581006945672002919285360599106),(1562,37782178881772386510954521),(1563,34155954870293303415611409),(1566,126035128867289459990429732),(1569,125907034718260),(1573,14020088509750529646652),(1578,139104932921537),(1579,15384998937023700566036),(1581,864776896871931929),(1584,1116978476005171285),(1591,124523971543226079189901337),(1594,62870636653085369849487502),(1598,137454121820307),(1606,14899929301),(1607,869296994543485073),(1609,96718234826099057001496593),(1610,103367696007569365969592390),(1611,210023566196830),(1612,37783101313563761341874224),(1615,614076597203564272095964356668),(1619,77379554359460933263442077),(1620,16711950529),(1622,12544222866020157857817),(1624,123314603042287727034376258),(1625,136352327180313),(1627,37782178872765186920652820),(1633,2150128559605231334346751075393563),(1634,8855301943827497287845),(1637,16846086342),(1638,105565935476894),(1640,91819959591047),(1641,13171538285660035973180),(1644,123709756727494),(1647,14430027923),(1650,869298643609600157),(1652,309520676712115439533501693984),(1654,16980582625),(1655,16712081633),(1659,12953469087),(1661,9445602257235269124253),(1666,703177750965524787600768081940),(1670,1117018059497611305),(1671,102762974748767778006278212),(1672,12986944727089064181789),(1677,1139543209829220512),(1678,127006345150639),(1679,136354877857879),(1680,2352999702804366491168060356165652),(1683,14899929235),(1686,1026918033095172228),(1688,1080990368634101844),(1689,131957436063921),(1692,108203214782563847118823462),(1694,8560320698771720708229),(1695,7121298999746992775313),(1696,12953469100),(1700,3166850113202627131669033295454382120826470417),(1702,1720435537305329726),(1704,15503605895),(1705,936862535100989575),(1706,139102516822221),(1707,1117015317564457119),(1708,8301827554674377605256),(1711,864796144500588702),(1713,108208011408953199949578341),(1714,37783211921961261162004511),(1721,516135),(1723,9298239956233342033961),(1726,6494006103054195196039),(1728,4612077878328240087065),(1730,1720439935150284831),(1732,3137817),(1734,1080990919531282601),(1736,1711436585461653564),(1738,623996742056093833370596147360),(1739,1032479775865302696979031826468),(1741,108203214755541699464142895),(1742,1720439935150202927),(1750,1071984270166999255),(1752,108312969494662),(1754,15503909077),(1755,1139543212245418148),(1756,14430027871),(1757,1153054010859307228),(1758,122060220457095),(1759,1139540462862303419),(1762,1153027620096835759),(1763,1153027620096835743),(1764,1711471770639171676),(1765,1720497661390233703),(1766,1117010918779699359),(1769,136355616866513),(1771,1134993975838253151),(1775,309520072249196622818757050399),(1777,14942340134597927993410),(1778,14610298741271156064322),(1779,8301994206003068993669),(1782,111225787599528250737033264),(1783,106390084249006641368006681),(1784,1085473625552068770),(1786,136353803935839),(1788,14093875484396838723671),(1791,2292179711696774801765023678332960),(1794,15503966423),(1795,8560316187477793636484),(1796,1085495066833854599),(1797,15436906723),(1802,2352999702804366491168061698342932),(1803,9297861653862831333392),(1806,302091525540503080380815573024),(1807,68916594074382001775976583),(1809,127005539819679),(1813,108203214755541699263078479),(1819,2535603292888878138225495933952025),(1820,16712081601),(1824,170160791926406762045179126039182974386198),(1827,1013430876867518624),(1829,15503909011),(1831,309520677191744297348343963680),(1835,9445872513900143747292),(1839,10738671637),(1841,10738671751),(1842,87421443252360),(1843,12953264273),(1844,14056855885013754445856),(1845,16980582593),(1846,97866803740807),(1850,123705729687700),(1851,2393564522011669832017055712542742),(1853,87421443252359),(1855,16980582641),(1856,1720437186975481918),(1858,2040049),(1859,9335178527112722612397),(1862,106113543643284),(1865,11342651540),(1866,1720443783441211454),(1867,138555177042112),(1869,1860055371889696830),(1870,14430150854),(1871,69218567184781239748165789),(1872,115465033841587846878847001),(1876,14430126287),(1880,10738671656),(1882,1080994217999245484),(1884,139102651064525),(1885,106389641527148872540037137),(1886,1139527817807241369),(1887,869283249036984348),(1889,1153060607593439420),(1903,1139547060267884750),(1907,12986944728738331992096),(1910,136905372737705),(1915,33249039131139350811099168),(1916,990910129816969369),(1917,9445818463007429746864),(1919,1044962121103302792),(1929,1360019),(1931,1085495068646211720),(1938,1008928926910234782),(1939,14429528199),(1945,16710639669),(1946,16712015912),(1948,131957302001805),(1949,12986944727638820446288),(1951,139104932995241),(1952,1116979029519540358),(1956,1153060608667254963),(1960,1728702),(1962,12617969311018800898073),(1966,140754200436965),(1967,117108727029907),(1970,1843368),(1971,117108257218696),(1976,14899929254),(1982,106390084249006641502658592),(1992,136905372795105),(1996,1013398437112578076),(1999,105014904504479),(2007,554659404806723919120503537800),(2008,106115691282594),(2014,11745411231),(2019,14093861976347406483503),(2026,105015240073375),(2036,9445818456955887550617),(2038,1116978479696093205),(2041,5111761501465224958596606862622853),(2045,139104932602025),(2047,103370499912668569754288150),(2053,1116971880009179217),(2059,8265145769249046364316),(2060,136349642924085),(2069,896314193254432900),(2071,2535563671855448907461402672087084)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696085 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf645b683db0861 0x2842de40c3865a 0x291409c82c500ae 0x26b40908193032a) (w 0x230c40e880f0186 0x2e0c0a48167012e 0x32cc06d81310f2a 0x1bc4c5882f0d5e)) (q (w 0xa40178aa3177a 0x15c407480010036 0x2a6c02c8aab0182 0x259c002808b01de) (w 0x1be06085e50096 0x2d2c27b844f1395 0xa421b806f14ee 0x2ac23a406f800a))) (q (q (w 0x10dc5a584f7089e 0x1404580290096 0x179437b8948812f 0x22a050cacb15be) (w 0x2ae02589671966 0x20bc357807f0175 0x2ef42f28ebb1282 0x12c4b385710116)) (q (w 0x2aac060809714ee 0x1fe05588b900b2 0x69c37f80af0975 0xf24373862b03b2) (w 0x353456b89ad0f0e 0x179437b8ea1181a 0x2aac2b885cf0772 0x5c2057cadf1596)))) (q (q (q (w 0x222439185a30946 0x3674529882911da 0x1d440a988c3117a 0x303450f894f1962) (w 0x207c2f286f711f2 0x1fe400387f310d6 0x48c08f81210d86 0xfa42b88aa314a2)) (q (w 0x2bc4c580e50142 0x15c4037802f177a 0x2a6c02c8aab0182 0x1404580ef1a3e) (w 0x25c53b804b12ce 0x32cc03f8adf1596 0x1e02589670116 0x27fc2668b8b0a19))) (q (q (w 0x2414343868d08e6 0xf5c22282b7137a 0x1d443c883c90aae 0x3a846068d4d0e9e) (w 0x18442fd81190dee 0x17745558a770ae2 0xfa456f8ba11596 0x2cd43f988690156)) (q (w 0x10dc5de8acb165a 0x15c4037802914a2 0x347c54d80590182 0x259c002808b01de) (w 0x177404b8a770096 0xc3c540406f800e 0x32cc41781e30d5e 0x22c0778029086e))))) (q (q (q (q (w 0x137c75d8941000a 0x15c403788b90c42 0x2aac53b804b12ce 0x4642ee802f00b2) (w 0x3043088097000e 0xa62f68d84800f 0x182017c041095d 0x23740304041956a)) (q (w 0x1fe056804e80df 0x1bdc3a88dcb05fd 0x25e1c3859a8117 0x28648a82e705da) (w 0x2552055c5c516fd 0x18dc1a340ad8bf2 0x42c44140af8656 0x1b3c3fd887c8177))) (q (q (w 0x306327864d003a 0x612061c20b0239 0x2b8427440db9e72 0x16dc47e41199b22) (w 0x48e37b8ba115be 0x19ca098ce6b12cd 0xd920a9c51b1d52 0x68442d4167847e)) (q (w 0x256c4b287770bda 0x2c4c3ee87db12be 0x4c44b4889f12ce 0x5be4ae83df128e) (w 0x2c4c02c8d8d105d 0x61665489668303 0x36520c5c52512cd 0x247c64781ef1672)))) (q (q (q (w 0x25940c58087186e 0x17b430689451296 0x257c3bb896912b6 0x18344a28ce500b2) (w 0x1ddc0c2895b0bda 0x5bc109818112be 0x252c1ec83dd0792 0x4c44b483df128e)) (q (w 0x60659c896682df 0x251456685ab100d 0x1e7c4c381f3122a 0x2c4c3ee895f0d3e) (w 0x6164b3895d12ae 0x261c4af8b1312cd 0x1e244e0890315be 0x62c34f89668317))) (q (q (w 0x25740c2895b0b3a 0x25a40b789570302 0x21a098c3c90262 0x1bec4c6416f9846) (w 0x31844b941818dd6 0x188a0c2c6631626 0x2cea0c5c4eb0392 0x64e0ea819f112a)) (q (w 0x67e49980231269 0x21a0d1c189154d 0x174a0d2c1a31e7e 0x288a0dac4810916) (w 0x38520d2c1a51c72 0x62429041c196b2 0x2bf40edce6b1446 0x7ee1e48ab683e3)))))) (q (q (q (q (q (w 0x2adc7cf8be516c9 0xc9c5da8a6d0446 0x29bc53a89c91846 0x1f3c53581fb1626) (w 0x6960f881a503b6 0x27240d28bd1179d 0x7c61ae8a22834b 0x6940f88ffb03b5)) (q (w 0x107a0d2c18912b2 0x304c29f8ae70a7a 0x62428d8bc30422 0xe8c0b18bf883b7) (w 0x8445fa841f0762 0x42c7468bc3180a 0x50c0238e9c83e3 0x41c0a141fb8216))) (q (q (w 0x82e59584708407 0x80a107c27f010d 0x3fa47b2420380e6 0x7e460484310fbe) (w 0x84460488e28423 0x148c5c342138406 0x238c5fc821303be 0x8460c482030422)) (q (w 0x2b344038c4314f5 0x15a42ee86c9122a 0x3afc2d5801108ae 0x441848a7c8023) (w 0x46004800f0e2a 0x84e256876308f5 0x27d423b86a70885 0x2425684cd00d2)))) (q (q (q (w 0x8de2b486671506 0x27d423b86550885 0x1a42b48009099a 0x77c008823684d3) (w 0x134615401194b6 0x405c5b540118022 0x1362b48ccb0cce 0x1360268403156d)) (q (w 0x2b5422189f51f5d 0x8de03484570012 0x441e684570099 0x8440ef83e91732) (w 0xd1a008c1db0312 0xb74059404d8eca 0x13e027845b0d0a 0x2752059c22b010d))) (q (q (w 0x4610881890022 0x76e3ef83010825 0x44115c1f913dd 0x1d9c1a340118422) (w 0x3dc19583488423 0x117432b843084d7 0x9fe7d88ab684e3 0x2ba14ec7d51155)) (q (w 0xa7448840af81ee 0x2d9c703429d89aa 0x2ef45ca8c1d0452 0xaa6225807d0d6a) (w 0xec40f589f7099d 0x18443f081810206 0x199c2b442af8b1a 0x41c2188b67046e))))) (q (q (q (q (w 0x1f457a8e9303ea 0x2bc5de8273053a 0x201c5678930815f 0xabc4c589410bda) (w 0x7d44d68a91079a 0x307405784d9014a 0x2d44488807d15ea 0x2ef4308827307d2)) (q (w 0x62415481890022 0x296008861104e6 0x2be4ea8c0916f9 0x2a420f8c1fb03e1) (w 0x159a0fdc9e11886 0xd1211bc9e116ce 0xd3407b82370ece 0x9a425642378312))) (q (q (w 0x2cdc5b38af50cce 0x4430880f716fa 0x80c0c481f113c2 0x4610182370286) (w 0x7c674684f50ac9 0x2fe40f881df02c1 0x1a40f58b7d0a46 0x8e41438011015e)) (q (w 0x19140c48203046e 0x9fa008c0a503f6 0x278400880a5875e 0x1f6c41f89108023) (w 0x460c480110efe 0x159a00ec01d04c9 0x5860a180470422 0x152c01385fb034d)))) (q (q (q (w 0x16b405483b10022 0x2df2013c1df13c2 0x9cc29f8e6317c2 0x69e0ef861114ce) (w 0x69c3b6856d1549 0x16941c180110392 0x18dc55783b11316 0x9c28487e0834f)) (q (w 0xf840d3894117aa 0x18444f08637075e 0x5ec5a9402783be 0x245458d8bc901b2) (w 0x102c3c483c90f8a 0x77c3ea8315155e 0x278416f80110bca 0x1f843c28a8a834f))) (q (q (w 0x18444f082df034e 0x443bc854b03be 0x14940434027804e 0x7c62b68a66834f) (w 0x2dda0fdc0071521 0x29ea052cbf7014a 0x309455542038096 0x8460fc8bbd1952)) (q (w 0x3dc108822b06f1 0x398a108c0a5020e 0x15b440a422b907e 0x3dc1158378846f) (w 0x2a12115c0a5020e 0x8ac5a98061046e 0x84400880a501b2 0x250401389ac8457))))))) (q (q (q (q (q (q (w 0xf3445881c90366 0x2a14545898b16a6 0x40c06c80110a96 0x8ac23580a50216) (w 0x19c04340118422 0x19e1938d50804f 0x2962b68e5f1029 0x26242b6877b011d)) (q (w 0x7ac75f89830302 0x23e3cd85270356 0x1f744bf80a51311 0x2c4c3bf87db011e) (w 0x1f6c04780a48423 0x23e2358b130efe 0x17dc53d81a1010d 0x1dec54b8b3916a2))) (q (q (w 0x8440478a7d1506 0x2c4c3bf87dd0fb6 0x1dfc3ee8a62811f 0x32dc3648553023a) (w 0x2e840788511073a 0x1e242d9890315be 0x29f2052c08f0022 0x11ac58980a51952)) (q (w 0x2942b68a04814b 0x23e2888011011e 0x1182052c7890b65 0x23c0c4846b0e2a) (w 0x8ae2f689628423 0x240c27581291275 0x260211bc0a512c6 0x29f2134c9830186)))) (q (q (q (w 0x29411b89030252 0x8fc2b3844504d2 0x100c34383571ea2 0x1e5c3bf87810bba) (w 0x2c4c008878916a2 0x7ac0fa8b3908d6 0x62410881ab03f2 0x2c4c3cb408f811e)) (q (w 0x18423081888423 0x21fa11bc715011e 0x2a4c1e4874f0d12 0x2b7c59c8e81181a) (w 0x250c49888b91742 0x7d44c681811bae 0x1bdc11b81eb03be 0x2c4c54e85270eee))) (q (q (w 0x1840c48e6b141e 0x38e45564237811e 0x23e0478e6b046e 0x1dfc3ed8b510ab9) (w 0x8de0478e6b14d2 0xf2447389db06ad 0x35dc2758c370e4a 0x2ab437b8e671286)) (q (w 0x2a4c3448b51010e 0x2a743ed8aad0096 0x62440985e51626 0x39ac3bf8a0f046e) (w 0x23e04780a6846f 0x19e2053cc8d0311 0x32a40a081451402 0x8440c485f71612))))) (q (q (q (q (w 0x261c36483c90bba 0x2d4404782370256 0x3d94101808e8423 0x2d440438ac5051a) (w 0x4411b8211122a 0x1c542ae808e8407 0x28544c0421196a2 0x2b3431f808f0096)) (q (w 0x18242f289150342 0x21c10182110312 0x443bb86f716a2 0x17940534203846e) (w 0x285404740a78bba 0x7d42bd81408423 0x24c4326893b0eae 0x242445d88051196))) (q (q (w 0x18fc2d28867121e 0x8641088983073a 0x1adc54480870d9a 0x1a1c53e80a70096) (w 0x1dbc58987811952 0x80c11b808f0022 0x16943d1408f88d6 0x2d9c74e4203873a)) (q (w 0x1eea108cf67177a 0x21a11bc7b50812 0x16e4009426984f6 0x392c13842738b96) (w 0xc2c15a42718a96 0x63474d889284f7 0x17b4395817b0c06 0x27547a0427f8b3a)))) (q (q (q (w 0xd8a14ec08f03d6 0x14dc42f882d0432 0x1d3455f847f0682 0x5cc1ea8081029e) (w 0x2b7c5948d491336 0x139c27188051052 0x258c48789031212 0xa744c5863f073a)) (q (w 0x29dc7338941037a 0x4ac147859d04fe 0x17b40478aa307d2 0x9fe008877501b2) (w 0xa7627b858f0f71 0x256a154cb1314dd 0xabe5f389a1036e 0xace47181cb0031))) (q (q (w 0xb160e581bf12d5 0x14e029861912b5 0x3dc00c81b11321 0x6ac0a04019820e) (w 0x64668835485af 0x660d5832705ae 0x144416bc397196d 0xb7e0d58e6285bb)) (q (w 0x12242478cef12a9 0x41c07b84830862 0x6416f8e75177a 0x6408181408033) (w 0x71c4bf40198356 0x2f446138921126e 0x41c09e806d0056 0x1b600c8bbd0356)))))) (q (q (q (q (q (w 0xaca16fc1031105 0x1c3c07b82b39cf6 0xb7c4bf81c7126e 0x1b400c83e91342) (w 0xb14159892085bf 0x1b400c810301ee 0x1c3a036c2df0e1e 0x6c40df897f0206)) (q (w 0x1a4200cc01900da 0x74449b406d808a 0x74c4ad42b3923e 0x225c6be42df839a) (w 0x2ee404688e3176a 0x3e7c1f1810d01f6 0x2adc387835517a2 0x2ed2176c327139a))) (q (q (w 0x23405f8d7d1a5a 0x4346108bb91796 0x1c3c1aa8bd11f3e 0xbb40e88bbd156e) (w 0xabc0b481ab064e 0xabe00c82df0566 0x1841f68cef127d 0x21c4c7868b126a)) (q (w 0x24cc47b8939049a 0x43408880fb1796 0x24ec5de83551f3e 0x25045898ab70e1e) (w 0xabc19381cd1246 0x30841268f64839b 0x734159c70f06aa 0xabc0b48019064e)))) (q (q (q (w 0x6419382b2839b 0x3562159c2af02d2 0x114024824d198a 0x4340d583e90862) (w 0x1165dc8bb501f6 0x96450b887500d9 0x142c3ec8eed1eba 0x2f445dc8bb5008a)) (q (w 0x2c4c3878bbd06aa 0xabc0d583e9064e 0x2d845be4045839a 0xf947cf8bb9045e) (w 0xd12024cab713c2 0x2f2c05f8c751a5a 0x2adc1f28f9f1772 0x2405181590a02))) (q (q (w 0x1144d689e10092 0xabc0e682b3036e 0x259a022c1ab064e 0x14c350898b0386) (w 0x194200cc019008a 0x2aa022c60b1e4a 0x20f43dd40498fa6 0x1b635a808680a7)) (q (w 0x152051c3ef00c1 0x1a242d84055977a 0x2fe50680608157 0x220a0acc8b100c1) (w 0x135429c41b78022 0x7366c080608387 0x682157cf7d00c1 0x7bc42841a18eee))))) (q (q (q (q (w 0xb7e39580608567 0x182176c7790cb5 0xc9c40142ff93e6 0x976346825c8603) (w 0x2302195c71700c1 0x83401b43338eda 0x8365de89c6806f 0x19da1a1c81700c1)) (q (w 0x2c4c5d7434b8b4a 0xd8e1c9862486b3 0x2c1a06ac0d50b0d 0x105c08b436d8d7a) (w 0x43e3bd810e822f 0x2ea0ddc1bb1495 0x179407540bb8022 0xde647a806081d7))) (q (q (w 0x16421bfc7790c85 0x1ddc3d543858faa 0xe4e34483ec870f 0x2434288856d1701) (w 0xe8e03087890b66 0x21a1d2c6b3010d 0xc1404343038606 0xc1e1838086860b)) (q (w 0x21a112c225010d 0xbe404342238446 0xc3e187808685f3 0x21a188c311010d) (w 0x1aa404343a78d5a 0xf5e34b8086879b 0x21a1edc6af010d 0x1a8c04343e38d3a)))) (q (q (q (w 0xbf617e808687db 0x21a17dc2fb010d 0x1ec043407780ee 0x1f603e808680f7) (w 0x21a038c071010d 0x1ac043406380c6 0x8a6114808680d7 0x21a123c247010d)) (q (w 0x94404342498492 0x93e127808684a3 0x21a113c227010d 0x1d4043422d845a) (w 0x99e133808680eb 0x21a126c24d010d 0x9d4043427784ee 0x9f613e808684eb))) (q (q (w 0x962043c279010d 0x96c11c425984b6 0x8ee12d823a8473 0x2c6212dc25b0d71) (w 0xc4413e42798eee 0xfd603e847487df 0x12e513804b1441 0x2c42204c13b041d)) (q (w 0xe943c044139f62 0x1076193888e882f 0x2df21d2c3a51f21 0x10c45be86b10f02) (w 0x10861af8416883f 0x102c211c24719c9 0x10961ef8bbd06ae 0x10de0158f13083d)))))))) (q (q (q (q (q (q (q (w 0x9a2220c07d04f9 0x8947d8444380fa 0x27c2225c26906a2 0x93420f44518e66) (w 0x262c7f68d0488b7 0x119673f8a3288bb 0x2c4c4af808f1451 0xc1c17e829288cf)) (q (w 0x246c46d838688d3 0x115c12687a6870f 0x1f40a18f4108af 0x11b627085ea88d7) (w 0x11d6116843b1fe5 0x11da240c0090f81 0x2b2241c07d00da 0x2e142e440ad8bfa))) (q (q (w 0x122628d85cf16ea 0x312247c24d06ad 0x379a021c0c90086 0xcbc20f40c580e2) (w 0x91c04684128947 0x104e18782750192 0xd541e4876509b5 0x2b7c565824f06ae)) (q (w 0x514013841e894f 0x275407a841e8953 0x7ac07ac14111de 0x12be07e841e8957) (w 0x512259c0270421 0x3e420f44b780ee 0x2e1425785488977 0x27441b944af8a36)))) (q (q (q (w 0x56e0ad83308993 0x107a198cb3704b1 0x133e3b3851f1cda 0x134622c82510d05) (w 0x802269c24d04f9 0x1de0a1814100ee 0x5d226ac07113b1 0xcd446844d78042)) (q (w 0x1b045424337866e 0x12f41b4902e89b7 0x2b1c32582eb05ca 0x36442958529024a) (w 0x1b3431e8a47100e 0x29ec3b687890342 0x2ce457886871e6a 0x1bdc3bb877f0f02))) (q (q (w 0x2a14589869f14fa 0x4965128a7f147a 0x25fc30d82e50b31 0x29ac08882150bea) (w 0xe0c6468347068a 0x68452385dd1b22 0x1bdc3bb8a7f147a 0x216c3668747063a)) (q (w 0x17740d042e594c6 0xbae3c08bef1e6a 0x30c48a854f110d 0x1dac3c487770d92) (w 0x236408e43698c7a 0xda42a685530eb6 0x1dac31e82eb14d6 0x1e243bb89cd14f6))))) (q (q (q (q (w 0x2a1a172c2e51672 0x49452d82e51cd6 0x2a14512869f144a 0x29f45898a84824b) (w 0x23ca092c4db024a 0x1ddc5d08adf0116 0x2e8456f82e28117 0x3c9c10842e38dee)) (q (w 0x2425942118012 0xa4c196844a85cb 0x9a418182f9047a 0xbae1f6824f04fa) (w 0x4944ad808f1509 0x93c5d24369944a 0xcb4234444b86e2 0xda2259c35504fa))) (q (q (w 0xd3226dca851e66 0xd9226ec1070452 0x96411f8dbd0bba 0x2adc5e88c2b0792) (w 0x2ec50844e99626 0x216c3f38a7b09d2 0x29f41f4877f1672 0x2a141b487151626)) (q (w 0x3a1454144db89b6 0x3a7226dca8509b6 0xd8479a44e9a056 0x1e0a1b4c3690f02) (w 0xda44ad44ef8fce 0x27b21b4ca8509b6 0xb4c12c44db888a 0xb4e1978f1306a6)))) (q (q (q (w 0x23a2279c85b1509 0x10fc13e44f58fae 0x2ea21fc35706aa 0xe4c5438a1106b6) (w 0x23c5128b1314fa 0x1ac43558a7b1506 0xe4e42d854b0f02 0x2a1227dc0b3177d)) (q (w 0xbe414943938726 0x93c1f1827c89fb 0x13be79a84ee8a03 0xb744bf450b8f36) (w 0x256c1b084f285bb 0x10fc13444f38726 0x1436126806b087f 0x14661a882a304ed))) (q (q (w 0x14861e787031665 0x2bdc59389bd0985 0x1ddc31e8bd30f86 0x87432644c38f12) (w 0x1b64669876f0db2 0xc02292c76f0736 0x14a61d785ad048e 0x14ae036807508f1)) (q (w 0x1ac036824d07dd 0x4c00b841e8a5b 0x17f4527400d801a 0x5e0188a208027) (w 0x12a229cc3030525 0x12a60fc8f5f018a 0x27ac31d84b10019 0xc1415a414b8296)))))) (q (q (q (q (q (w 0x107a182c227011a 0x83a038c02700e2 0x2ed2153c2a7055a 0x3dc44144b18446) (w 0xef61de84b08a7b 0xad21c9c39314d5 0xc44b440938126 0x13f618184fc8963)) (q (w 0x3ac229fc2f50981 0x1ba4182454183da 0x11d61ed8474860b 0x2c6c5668c4b0665) (w 0xc3c69f43338b3a 0x151c211827c8a8f 0x83a211c30f00f6 0x12d22a4c30f00f6))) (q (q (w 0x10460f9841105f2 0x1f40fc88810521 0xe4c4ad429180da 0xfd421d82708727) (w 0x94422a83ed00fa 0x249440042718ed2 0xfd62f3851109d6 0x96225ac3290689)) (q (w 0x444ae454d8506 0x1424136454f944e 0x1ec40b0893c84db 0x2d9a0b0cc050216) (w 0x1f45d185671ece 0x8b410745538a36 0x107a2abc07507b6 0x2dc420f455d8212)))) (q (q (q (w 0x25d40d989968af7 0xaac7d842c5858a 0xc3c20985470192 0x15fe1ef848e8827) (w 0x20d22c0c1d90849 0x89c1074587977a 0x166612389048b23 0x2d720c9c1570325)) (q (w 0xa022cdcbd314ae 0x11ac4b342c7858e 0xae401745a190b6 0x16861ae85a08573) (w 0x322d1c7610f75 0x1cdc3ae870d094a 0x3ae46ab44a58e7e 0x262c18b89ad191a))) (q (q (w 0x1a240fd45b194ce 0x167c2d841fb9536 0x168642d85a11316 0x2d2c0068e0b01a9) (w 0x146c08a8ea91d72 0x2e14246841e81ab 0x16343de89ad06e6 0x299c28d85a51316)) (q (w 0x4562d08aaf0b3a 0x13ba2d8c3a70ef9 0x4542d0861107d2 0x217208ac115082e) (w 0xd6c08a4417977a 0xc161e08304822b 0xf0646a89151351 0x3e589800f05a5))))) (q (q (q (q (w 0x5122d0cced141d 0x1dfc07c862900e2 0x2a422d9cc8d1096 0x10f42ee84450e42) (w 0x19fc2b28e9d135a 0x406221ecaab0a36 0x34f404345b79e66 0x101c20f8319045a)) (q (w 0x93c1eb864105d2 0x2a140f680f4810f 0x7b679985b7022a 0x3218ccccd0785) (w 0x1f4c27f86310026 0x1b847a483528027 0x17fc05680490632 0x4e1f480130fa6))) (q (q (w 0x4dc3aa843d1535 0x7dc25b40498a36 0x1c418d8274826f 0xd041ab8f13042a) (w 0x2b7c42a824f0e9a 0x2bb443788711536 0x26409b89410376 0xfa40248a670eea)) (q (w 0x6c42ee8aab0722 0x1262ff89ad07a2 0x364078820714cd 0x102434381228363) (w 0x324c019831b10de 0xf240a18af31536 0x8fc12788ef1282 0x40ac09b835300e2)))) (q (q (q (w 0x349c3b380991ee2 0x2aac1c883e90aca 0x18ca019cbbd0ad2 0xcc0d581c7080a) (w 0x163400981b10092 0x2a142db81ed1316 0x2a120d8c1151e66 0x16ac53381150926)) (q (w 0x7b44c581b1155e 0x124c53341159e66 0x10844a841b18b56 0x28ca0ddc1151c72) (w 0x7b65108a250b3a 0x81e72b86db0949 0x45473586c112a1 0x6845a5895c84eb))) (q (q (w 0xd7c4af896912ca 0x17740dd82751626 0x6ee42d858d191a 0xc6654e859d14bd) (w 0x59a18dcb9312ad 0xc3c211827d0792 0xe1a1e1cbbd00f6 0xc6a1ebc129005e)) (q (w 0x1b044ad44058d82 0x6ee13a81bb080a 0x35213acf350f05 0x146c42589fd1b6a) (w 0x101617c8dc481ab 0x21e043824f1e25 0x395c1e68793040d 0x2ef45ce818f0622))))))) (q (q (q (q (q (q (w 0xa4c4828e86840f 0xd5c3b0832d048e 0x10265de83df19ee 0xe1c01482970571) (w 0x1ddc37b863d0252 0x352094cadf0bda 0xae60dd84890b1a 0xb8402988ed0d25)) (q (w 0x155c21d822d117a 0x25042bd84eb139e 0x26b41dc8423091e 0x21c54d86f70812) (w 0x14e5de83db1556 0x3ec477b83052015 0x6e437b80530792 0x21c4d68a9b0bda))) (q (q (w 0x454518858d0812 0x167c4c58967181e 0x2a1455582b914ce 0x1eea029cbbd0376) (w 0x36e3ca815701b6 0x109406d82d50a71 0x17742f689ad03b2 0x104a0abcbbd0772)) (q (w 0x13ac4a089b503de 0x36c27e430589be 0x2ef41dc81d9084a 0x4a6344812881b7) (w 0x102678980751371 0x104e5de824f05d6 0x1e4436882bb07ad 0xb2477b88b9117e)))) (q (q (q (w 0x1bdc3108b0f137e 0x2a6c18282bb8d12 0x2a445558aa30826 0x26b40dc82c9977a) (w 0x1634029815701b6 0x262c1dc8967181e 0x2a1415c8a670b3e 0x32c08a81bb1462)) (q (w 0xc440b640538376 0x32c5de83b70772 0x262c2c68053173a 0x2a1415c8a670b3e) (w 0x14e08a81bb1462 0x11e126804707dd 0x10cc754815d12a9 0x2e14257841f0b92))) (q (q (w 0x16944c5858d06e6 0x2abc2ce8a670a36 0x14e0dd8053150a 0x155c330830308a1) (w 0x349c20f822d0876 0x36e1ed8b370c66 0xff420082671d3d 0x26e42bd8f131f62)) (q (w 0x10d458b847900ea 0x2abc0d8898a82af 0x14c08a8a310062 0xc42c680da82bb) (w 0x36e08a8a3103e6 0x1bdc3448a1b1ac5 0x255454d84df19b2 0x391c2e384130c66))))) (q (q (q (q (w 0x163406d8a910d9a 0x7cc0188aaf1556 0x55a06dc1151462 0x7cc2c183db09f2) (w 0x36c05681151462 0x2b1414c4157977a 0x2c94606833b122a 0x2a4436684131536)) (q (w 0x57406d85dd02ae 0xc4557876f0f12 0x2aac02981151462 0x2ef44b840db8196) (w 0x18ec2d58ab082af 0x1634249850514ce 0x36c3ef8031155e 0x36e02981151462))) (q (q (w 0x2ef467d83031f61 0x5b63ee827482bb 0x36a0d8c6110b41 0x262a029c0530d42) (w 0x107a06dc59f0956 0x150c4fe80f90422 0x163453381bb8a36 0x28c454280db00a6)) (q (w 0x255206dc053022a 0x9d675485650b12 0x12ea15cc14100a5 0x512062c2e5018a) (w 0x16ac4c58f41004e 0x7e415c80c514ce 0x14c06d8031155e 0x36c04c81151462)))) (q (q (q (w 0x2882062c85b004f 0x16344ba859f0376 0x9c0478115144a 0xb8c47340db80a6) (w 0x1ddc37b81bb8e4a 0x23c517868d0573 0x5ac275812b08ce 0x23c51781e9125a)) (q (w 0x3be40f68e7f01ea 0x163451280c501b6 0x4540298027011e 0x25d47cc80f4818b) (w 0x33b451088650b56 0x264047858d0b66 0x4540298027018a 0x14e5a58a90804f))) (q (q (w 0x83a062c0870825 0x15ac4d640db80ea 0x1bdc0e085dd0bda 0x71455580270eee) (w 0x259c5428c0f01ca 0x35407aca670eea 0x3560628a9b1316 0x9c2a5861300a5)) (q (w 0x2a6c5338a511546 0x15e440540539556 0xa7c00f81730112 0x1d6441484e509d6) (w 0x22743e38bb3140e 0x2abc1ce80530ae6 0x2a8c01380c501aa 0x2a140e28aab14a2)))))) (q (q (q (q (q (w 0x7e4b3898b01ca 0x262c54d815301e9 0x2a42029c0c5003e 0x2a6c044c0070c26) (w 0x294455180270a96 0x14c2ea8aaf018a 0x7e5558a85003e 0x160418182f9082d)) (q (w 0x2b7c6068a9a80a7 0x385445c80870ea2 0x9c2f68a370592 0x6e407687751556) (w 0x299c6078053135a 0x2a144b383b90912 0x17b470e40d5803e 0x152c04440f58f12))) (q (q (w 0x2aac5288aa3004e 0x303c07a40899536 0x2aac0138a9b0112 0x31402989ad0372) (w 0x259c00f80d5155e 0x3bec27b401f950a 0xc4410383cd0db6 0x1032044c3e9173a)) (q (w 0xf7c062c3570b32 0x2ef406240d5977a 0x91c7d88320818b 0x142403d83ef146a) (w 0x7f45de831100da 0x2e7468d80d501eb 0x4565de831107d2 0xa4c112806d01b5)))) (q (q (q (w 0xcbc1968247083e 0x15fc1ef8cf706ae 0x26b206dcbbd0622 0x45455780db1046) (w 0x36e00f898b150a 0x374c5b384330a55 0x269c74e832f12aa 0x2ef428d8cf70c0a)) (q (w 0x126c09384ec82a7 0x5cc0ba8487029e 0x18344148adf07aa 0x17b4487890312c6) (w 0xe7431f87890eee 0x303c0a989ad024f 0x2a6c08a8aaf01b6 0x1c545288aa3004e))) (q (q (w 0x39454281c5003e 0x35206dc9671316 0x7c18883e9173a 0x7f4031843681ab) (w 0x93c2808d1b04ee 0x3545de83e30622 0x3542031c01f01b6 0x85421b8341063a)) (q (w 0x2014127850104ee 0x1dbc1ce863f121e 0x36c1f18063155e 0x2a144b3898b01ca) (w 0xd52031c01f0622 0x89420f80d5849a 0x5e45ab82b5078a 0xedc371817d02fe))))) (q (q (q (q (w 0x2e7468d840d1f62 0x7c18883e90772 0x211a06dcbbd00c6 0xad208ac38b0736) (w 0x83420f8091044a 0xd5c1a98247065e 0x374c39c4091891e 0x2c342cd86f50aea)) (q (w 0x2b4c54d8777090e 0x29445518a910826 0x377c1cd838b0622 0x1e243b78ad10d96) (w 0x54e03685ed004e 0x299c69083c90121 0x2b7c188815300b2 0x2b443658a371172))) (q (q (w 0x377c1c185ed0f12 0x14c4d681b90ede 0x9c6ef833d004e 0x14c4d681b90ede) (w 0x146c33385648123 0x122c227820a82a7 0x5e626480750872 0x107c13a80fd0789)) (q (w 0x14b428d815302f2 0x2abc0298091181e 0x259c00f806301b6 0x32c4b38cb3150a) (w 0x2b943f6800c803f 0x198411986f0801b 0x10ec11683db0aae 0x171c59b8d27083e)))) (q (q (q (w 0x1b2c133809280a7 0x1d423a40639f62 0x10a410e84c28123 0x2a6c33782990d12) (w 0x2a8c54884130d9a 0x107a049c76f14a2 0x24c1ed80910a1a 0x11740a4814d078a)) (q (w 0x2e8456f88cb02e6 0x243c48189091052 0x2c1ce80a5035a 0xc455780271316) (w 0x124c53380ed1556 0x7c29d89ad12ce 0x18f419b808a8017 0x201c54d89030d12))) (q (q (w 0x1dbc0138a910826 0xff4031408b8f12 0x15ec3ce8f130802 0x245403a8acd1372) (w 0x303421a8479162e 0x2a6c2ee80ad0c4e 0x22c1ed808700a6 0x1e2400581f30b06)) (q (w 0xc4557876f004e 0x299c0768aab1462 0x2ef44b3801f0926 0x14e5de82928017) (w 0x30a2031cbbd07c1 0x2ef45dc4087977a 0x2465de85ac8117 0x2412049cbbd19c9))))))))) (q (q (q (q (q (q (q (q (w 0x2ef45e740ad977a 0x3f65de891281b7 0x37c20a9cbbd17bd 0x2ef468d4179977a) (w 0x7a65de8ca682ff 0x3ec20f6cbbd1191 0x2ef47cf4207977a 0x8965de889a843b)) (q (w 0x27a116cbbd0759 0x2ef40c7409f977a 0x8ce5de8900831f 0x21b2133cbbd1551) (w 0x2ef41594275977a 0xa7e5de833e8527 0xeaa067cbbd019d 0x2ef415142b3977a))) (q (q (w 0xad65de902a8547 0x1242164cbbd0601 0x2ef40804301977a 0xc165de83c68203) (w 0xdea190cbbd0709 0x2ef45b3432d977a 0xcf65de84108677 0x13a219fcbbd0845)) (q (w 0x2ef4259437b977a 0xbae5de82ea870b 0x14a21d5cbbd08d1 0x2ef428c43ad977a) (w 0xf1e5de8552878b 0x2612005c0cb0015 0x3c5a1ebc3e3049e 0x107c03a820f1b62)))) (q (q (q (w 0x279c18243e180da 0x7cc29683e1002a 0x141403689b30296 0x52e3ef80310622) (w 0x32c00f8a310016 0x7e0f985828017 0x2a05bc455016d 0x1c2005c96706ba)) (q (w 0x6cc115430581f2 0x3d9c388841e8457 0x1f4533851b05ca 0xf4340865c85cb) (w 0xd4c21385670286 0x1d447a8848f0a6e 0x2a6c7408c0d0792 0x17b417283db04e2))) (q (q (w 0x2c6c03e8af5135a 0x9c645c8adf1176 0x2a4409484131535 0x22fc56288ed04e2) (w 0x187c45d88b9117a 0xb943ba8aa3004e 0x1f457a89ad0bda 0x399c4a041298016)) (q (w 0x3c4094827189d6 0x2bd44d681b305ca 0x2a14555898b00fa 0x6ea094c00b1462) (w 0x2c733894105e6 0x9c43bb86f70d1a 0x4a45558a9b0016 0x107a094ca851462))))) (q (q (q (q (w 0x6ce0ef84cb11de 0x12b401684cd0ac5 0x392c22a83091c0a 0x392c5188aab0366) (w 0x14fa094c00b0252 0x1ddc37b82e311ce 0xa9c11386608377 0x2a441238435082e)) (q (w 0x6ec3438689087e 0x269c0ee89551282 0x1f418b89ad1736 0xf6c2c841dd8016) (w 0x2aac0ee8460844f 0x262c54281291536 0x776094835b0016 0x2de418b8dcd1359))) (q (q (w 0x1154005807d07da 0x2a1409481dd06b6 0x7e423041299316 0xca0eec00b1462) (w 0x12476f86330356 0x78431a40338016 0x30341e885dd135a 0x1e244818adf11fa)) (q (w 0xcc55787e3014a 0xfa4078800b1556 0x7742498a671536 0x3600684f915ca) (w 0x4a400680990895 0x53413c400d9316 0x2d14058403387a2 0xcc4d685ff03c2)))) (q (q (q (w 0x5d40a48083010a 0x240c4148adf02e6 0x29440138bcd121e 0x25040e3800b0722) (w 0x262c53380f10ede 0x4e76f80128067 0x83413f8a030fe9 0xf1c123814314ce)) (q (w 0x1b4188827d041e 0x1f457a89ad001a 0x2df2024ca310016 0x20e1088ba305a6) (w 0x8141fd82cd06ad 0x1a9c06786db00aa 0xd0202ac17f0faa 0x3d4418e856709b6))) (q (q (w 0x21614183dd1a82 0x29659b81b51e49 0x2141068259076e 0x112042c587047e) (w 0xd5c7b8844f07f6 0x46c73640458f4e 0xcb442b834f04b2 0x18f402280850706)) (q (w 0x15454882190d16 0x343ea817f0b0e 0x262c0788a9b0eee 0x1240418a670eea) (w 0x1160058a31150a 0x33dc0d980d31d19 0x1145578127135a 0x7240418a6701e2)))))) (q (q (q (q (q (w 0x29440138e671282 0x3438a898b1546 0x1245188a9b0016 0xc1c39c4045950a) (w 0x91c20b87130dca 0x2e6c036807d070a 0x269c6e9895506b6 0x3405a89ad1736)) (q (w 0x1144c583910016 0xa7c36b4045950a 0x392c4d383711ba6 0x115410983708093) (w 0x2c00680450092 0x2c362800c808b 0x4c0064049808a 0xca009c04515ca))) (q (q (w 0x114249800b026e 0x28c41ad8013155e 0x2df2009ca9b0092 0x4c725809b13ca) (w 0x2c00680450a0a 0x4e031840e801b 0x2c00684ab1461 0x34235800a8067)) (q (w 0x4a005c03306b6 0x3604381d90606 0x4e2f681b90381 0xce1ad8e6b12a1) (w 0x1160f9815d0679 0x2a024c61312b9 0xd7c233405590b6 0x25a459c804880c7)))) (q (q (q (w 0x19ac14789511cd6 0x1364031835f0a96 0x35042a683548093 0x257436a828c80c7) (w 0x25444ad8b390962 0x1364024835f12be 0x1540058b13004e 0x1241ad80548093)) (q (w 0x24b40b584c08093 0x1e4448c859a80ab 0x47406188d90f1e 0x187c26f8471088a) (w 0x29cc4cb85ed08da 0x16d4213805500f2 0x231c47388af052e 0x33b451282e31172))) (q (q (w 0x1ddc3468a2b051e 0x18f43b984d90dee 0x2ce451384610356 0x23c42d812b08ce) (w 0x1a843098a248107 0x2ce451380831466 0x119c26c828f0a96 0xd6c0478a2b0256)) (q (w 0x9c005804910b6 0x2b1a005c00b1d0a 0xc4c38d84a1093a 0x1d444538a52804f) (w 0x179422380c3070e 0x102c05480ac8093 0x2a141ef81e3046a 0x87c32740838062))))) (q (q (q (q (w 0x4e4224889900be 0x20c4d6812113be 0x39440488770576 0x29440138889038a) (w 0x18f43b980611546 0x16d446388190092 0x250418786f711ce 0x17945f688b91d76)) (q (w 0x2abc0188a850ae2 0x14ba013c00b14ee 0xee45f485470be2 0x164c51f898b122e) (w 0x3aec4a089b5004e 0x2a443bc8bed1172 0x17942b88a8b000e 0x29dc5578031150a))) (q (q (w 0x2a6c0fd80cb0016 0x259c55780ef1516 0x9e518800b14ee 0x2e8428a82450cd1) (w 0x222441b86c71206 0x102c181822480bf 0xb54042c3df0126 0x26e2ee85f7135a)) (q (w 0x2a622385f50511 0x2b624e8499158d 0x1e2422385f50185 0x33e20482ea8163) (w 0x91c042862708dd 0x109c4d683df06ae 0x2c6c5f485351eaa 0xa2448a8917088a)))) (q (q (q (w 0x7cc022809b0d92 0x15bc2d58a851316 0x299c076832b0a22 0x2c53b800507b6) (w 0x1163c4876f0f36 0x326448b88d71b35 0x15c42f2860900be 0x1a2436686f70f12)) (q (w 0x26c2042c0b10c7a 0x16bc1ce88d31ae6 0x29dc0588aa314a2 0x1a2431e80ad0016) (w 0x34e3b786f70d9a 0x235448a89bd1f8d 0x15bc19b888700be 0x21406980ed0a22))) (q (q (w 0x1e243bc8aa314a2 0x2c53b80b112ce 0x1b34344863d015a 0x221a02fc76f0dee) (w 0x28fc5928915066a 0x18f402f85ef0aee 0x29dc3bc80451522 0x259c3c4876f0016)) (q (w 0x34742ab89aa808b 0x2c7420383dd05f2 0x33c12783ed0c82 0x28c40228a9b049e) (w 0x1b22013caab004e 0x14442fb8f5517d6 0x32c01340458ade 0x20a013c96706ba))))))) (q (q (q (q (q (q (w 0x25044da89ad061e 0x22e457d8a371e76 0x15c42f280cb17da 0x259c5188031150a) (w 0x2a6c54581fb004e 0x2c53b8aaf01de 0x229c64a405f9556 0x17a041c3870186)) (q (w 0x23ca02fc96706ba 0x2164448415066a 0x26e41978c9f06a1 0x29dc12782eb00ea) (w 0x1e6c002876f0016 0x32c20940ad8196 0x1e82067c79b000a 0x2b7c4868217010a))) (q (q (w 0x1b344498b911596 0x14442b78b890a66 0x29440678a6701da 0x29dc3bc89671546) (w 0x2aac3b780270016 0x21654d805f0f12 0x17c3cd80050825 0x33e5188a9b0196)) (q (w 0x3b4288856f1711 0x21436980cf14ce 0x9c4b3800b14ee 0x28c402f87891556) (w 0xa0414a84c4810b 0x3a54176836f135a 0x2b2c56f88610be2 0x17bc3c48aa31206)))) (q (q (q (w 0x33e0058a770a2e 0x17c474a82ed0501 0x34e2f78acb15be 0x2b4067856f14cd) (w 0x29dc3bc89670f42 0x28c43c4876f0016 0x48408f8150815b 0x172401d844d0ac2)) (q (w 0x21240c1887b1042 0x5240f985c3022a 0x21842b8812505da 0x240c0678acb15be) (w 0x2a8c0028a911382 0x2a6c51887890f36 0x29dc28b85ef08fa 0xe6c1c583830016))) (q (q (w 0x224a067c39d1316 0x3b42b7853301a6 0xe2c1cd80cf14ce 0x2a6c0428517015a) (w 0x29dc3bc89671546 0x17c3b780270016 0x9408b40859556 0x2e3c5aa8299092e)) (q (w 0x7ec54886cd0c7a 0x1e6c5518527000a 0x14ca012c6630f12 0x3b428880ad8ade) (w 0x1b242fa802514ce 0x242456f8b291196 0x1dbc0058a771206 0x1b24065809a804b))))) (q (q (q (q (w 0x14cc581889315be 0xcac288856f008a 0x144c58a6701da 0x201c3d08a91073a) (w 0x1dbc3cd8967004a 0x17c0428a310f12 0x2aac0058a77004e 0x299c07680ac804b)) (q (w 0x2b344038a91000a 0x145c51f89151636 0x29dc4b38085004a 0x1dbc3cd80270016) (w 0x259c1ae8aab00be 0x43c2708b5a800b 0x9e0f38a84804b 0x17e1888b9d0189))) (q (q (w 0x2160ec80930815 0x26e123807507dd 0x17e51883df00bd 0xe0c02f80e1155d) (w 0xf7c0058a77081a 0x2a443b98a310622 0x1aea02fc98b00b2 0x17c3ea8aaf0bca)) (q (w 0x28c4002898b038a 0x2c53b89670ae2 0x21404d841e80bf 0x1b41ef805f091a) (w 0x28c4002852d0622 0x29dc1d1898a80bf 0x102a04dc00b14ce 0x243404d81d91b92)))) (q (q (q (w 0x1842ce80bf1722 0xc4402f8a670eea 0x144b3800b14ee 0x9c0658a3107be) (w 0x8b2013ca31000a 0x2e741dc85cf080a 0x17c07a817e80bf 0x28c45578a8b173a)) (q (w 0xa41cd859a80bf 0x111c3b78a510682 0x179c7738419043e 0x3a40058a771546) (w 0x17c459a8ee70832 0x2b7c461855f02ee 0x206440e88551596 0x15c40908aa31036))) (q (q (w 0x26b42f389670372 0x17c53b8d1f1536 0x2c00280270c22 0x1aec4c5409b9522) (w 0x179c4b381b90ae2 0x184402f8a77135a 0x2b6002800b004e 0x8f40f782ab0619)) (q (w 0x14402b820f1282 0x106400d80e90272 0x156c3a880ad15a6 0x2a8c2af85f1166a) (w 0x259c0dc85710242 0xc4403689ad0bce 0x28c453b8d1f1536 0x2c013861100be)))))) (q (q (q (q (q (w 0x1402c809b1522 0x2f4c1cd8a8c80af 0x1dbc3c486090052 0x22e448d88ff1dce) (w 0x228456588a7159a 0x294402c8a9100ae 0x259c0dc85710242 0x347c54d89ad0bce)) (q (w 0x9c308805f14ee 0x672014c00b000a 0x1dbc0148a6701da 0x4840028d1f00be) (w 0x179c4b385710c22 0x2c53b8027135a 0x93c20485008053 0x28c400283110052))) (q (q (w 0x14443d240298196 0x4e46c487ca80af 0xa9c20680510792 0x2d0421986f30562) (w 0x17dc02b8a6700b2 0xc455781210f12 0x1b2c0058a771a3e 0x1b439e86f51366)) (q (w 0x39418887df0a0a 0x140ab898b035a 0x26b40148a851462 0x1460658967004e) (w 0x16413b82ad0479 0x15c533824f07ae 0x29dc0188aaf0f12 0xc444d986cb0016)))) (q (q (q (w 0x2a143ef80510d36 0x15e0028a310052 0x1c2c02b81e91315 0x14143ef83110e7a) (w 0x1451880510d36 0x1460658029150a 0x1c4c245879918f9 0xa0c143852d07c2)) (q (w 0x2d0470584330de6 0x15bc53380590062 0x1414188873d1366 0x28c40148a850fbe) (w 0x29dc028800500da 0x9da02bc9670016 0x121437982ad049e 0x4cc33e8dbb0c1e))) (q (q (w 0x1b418889b300ae 0x299c02c87df004e 0x29dc02880050ade 0x2a1401889670016) (w 0xd740658a310052 0x114c03f400592ce 0x2e8456f89a8804f 0x163c06a82b28053)) (q (w 0x1b2c11b81430ec2 0x13ac498871f0b1a 0x7ac0fa898b1282 0x14647388b900fa) (w 0x5142f286f70052 0xbac54d81fb00fa 0x2aac53b8a3100fa 0x2abc5458007000a))))) (q (q (q (q (w 0x1a941ab40578016 0x30dc39283c911ce 0x7d44a084eb05e6 0x2a443478a77028a) (w 0x1bdc54580a7000e 0x23c42a2405f9536 0xf0407c851f158a 0x17c03980690862)) (q (w 0x1c548868f1536 0x2c54580a71556 0x13a02fc005155e 0x354422c82570eca) (w 0x22cc0a180f916fa 0x1fe28b8884809f 0xf543df8b5d1986 0x20ac56f8d85149a))) (q (q (w 0x23b439288b90ef2 0x22ec45e86d10d9e 0x13dc30f8dff0972 0x13ac179804f0b1a) (w 0x7ac0fa898b1282 0x2bd40a289ad0356 0x2a443478aa314a2 0x58a04dc0a7000e)) (q (w 0x35c143854303be 0x3e4197851f1ebe 0x1a42188a1504ce 0x29dc02f809b00e6) (w 0x2c5578a8b1556 0x28c402b809b800a 0x12043fa823c814f 0x1f4036820f0a02)))) (q (q (q (w 0x2240028311173a 0x2260058a8b1462 0x143c28e8fff0415 0x354a056c7110872) (w 0x1ee414e846309e2 0x325c07c841f0e52 0x2b2c56f80ad0286 0x2b60bf80590ef2)) (q (w 0x42422f8b970641 0x114c14e40098012 0x50c07c841f0e52 0x20346e984710012) (w 0x22bc2d484270d96 0x1dcc53b80ad118e 0x2a2c02c8a910432 0x2a6c002817f0016))) (q (q (w 0xf6412c83568013 0x35c2a181630516 0x4ec5be832f0a3e 0x2a2c004807300d2) (w 0x5fc0f585870016 0x13c477f4009800a 0x2b634d804f09ee 0x35c1438163076d)) (q (w 0x2df4133832f0a3e 0x2b403980690276 0x5fc11981eb0012 0x1453b85e50b0e) (w 0x2e74044800b1516 0x29e5188aaf014e 0x21c00682f90125 0x80c2758e68801b)))))))) (q (q (q (q (q (q (w 0x7d44c589410b4a 0x51400281ab03d6 0x2a444d686cd0bce 0x29dc002800715ea) (w 0xf6c54840878016 0x80c4a086cd0a92 0x22ec10a890d0316 0x307c19987591722)) (q (w 0x15b4288876f01e2 0x299c2ce800b14ee 0x2b6002807d010e 0x1e6c30887e10019) (w 0x29c55580ad1316 0xa4c4a0400d9462 0x2aac30887e107ea 0x7ac53b8a670ada))) (q (q (w 0x2b44c5800d135a 0x1f40438a670b3a 0x1e6c518800b1556 0x3600280a70ede) (w 0x15b42ce8a991579 0x117c1598142817f 0x1c24182eb008e 0xd0c1158a6709be)) (q (w 0x1b4002807d1316 0x299a023c00b14ee 0x11c0f58147017e 0x26b42f387790f12) (w 0x143b7807d15ea 0x390205fc00b14ee 0x2fc00640c58fca 0x24a006c0a71462)))) (q (q (q (w 0x12049c9bb050a 0x1de460b40bf95ea 0x299c065c59d0ada 0x34e50a898a819f) (w 0x179452480d794ce 0x140058a770196 0x3e453340e18ede 0x10c4070856d0282)) (q (w 0x1e403980691282 0x2c53b81df017e 0x21c06740e5800a 0x33e0058a770ede) (w 0x3a62ce85a501ad 0x3be0de85e7018a 0x2a4468684f51bd9 0x15b4533800701f2))) (q (q (w 0x10c427582f301de 0x1e403980691282 0x2aac07289ad019e 0x28c4002800b14ee) (w 0x33e00680a70ede 0x2502072c00b1be9 0x1457a807901c2 0x32c41180d681c3)) (q (w 0x1dbc002800b14ee 0x2df2065c0e1135a 0x2bd426580731ebe 0x145c2be40d783be) (w 0x2b7c71584c31986 0x24341ea83d31742 0x18fc30684971206 0x14942f385a50456))))) (q (q (q (q (w 0x1a2c06987890c7a 0x1c5488aa314a2 0x15b453380d7135a 0x2c53b8779000a) (w 0x1bb414a826681c3 0xf4c56f8b27097e 0x18fc306890307aa 0x35c4d685e70456)) (q (w 0x2a6c0058a77000a 0x1c543bc80e101a6 0x14065856d14ce 0x34067800b14ee) (w 0x4f2006ca31014e 0x2b7c028407180e2 0x7ec1e486f71d02 0xbac1ab8aab1536))) (q (q (w 0x3e45be824d0a5a 0x1c5d18143028a 0x29dc5578a8b0bca 0x146002807d0016) (w 0x15b40f58b4d0279 0x21c0568a671316 0x1403e800b14ee 0x7ac4fd408780a2)) (q (w 0x26b42968047014f 0x1440438aab017e 0x11e518800500fa 0x1a4028c24b16f9) (w 0x1efc03f4069809e 0x1c941ea819116ba 0x2b7c47681af1b0a 0x22e445e86cf158a)))) (q (q (q (w 0x187c6ff84b91176 0xa54034858d09ee 0xbcc275805f04ce 0x17644d687730432) (w 0x35c5488d0d1282 0x1c5d18e67142a 0x2a8c5288aaf1516 0x29dc2f28779000a)) (q (w 0x307a02fcaab0016 0x299c4c585110ada 0x10c40398ba3014e 0xd5c12b8353065e) (w 0x3a5460683c91536 0x240c4848adf1652 0x1dbc3c480e90f42 0x28c40028aab00be))) (q (q (w 0x29dc2f28047001a 0x94c02840698016 0xedc0c7820706ae 0x325c365832080a3) (w 0x2b1456f80738b52 0x1ca03fc8bb1172 0x235446c8ac51232 0xfec371827a80e7)) (q (w 0x15542634087840e 0x18f4345807f00e6 0x11ec54d40738bca 0xf41ab823f00e6) (w 0x172c2788095010e 0x5fc028858d09ee 0x8ec2ec87730432 0x399c50a80d71522)))))) (q (q (w 0x2abc54580071746 0x2c53b8779000a 0x139c2be836c80a3 0x6442a880e109c6) (w 0x17644d68aa50c3e 0x399c50a80d71282 0x3a5448688bf14a2 0x2b7c1768779164e)) (w 0x1407487a11206 0x29dc2f2876f0f12 0x738016 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,16644243509),(3,16644874453),(4,42540427928838137558091002656367910934),(5,1761333),(6,9150021944912191594518),(7,16711311401),(8,12953264180),(9,19608465969717661207606920316669075476),(10,123709488201875),(11,1139534415010627648),(12,4362502177),(14,732891937874121980595394609157),(15,9445849982156366422173),(17,16979255381),(18,2292169807874229063816968638423072),(19,932336393002221703),(20,1860048775491149918),(22,13221699717),(23,32039153918680209994088487),(24,16980385985),(25,9335173981170689187864),(26,15504023604),(27,8117526749872475127860),(28,15369510964),(30,1859774),(31,3136266277243238670357),(32,391859901187743773),(33,7674638256168252833927),(34,37783101291036416147709977),(35,9150021944912191594536),(36,279805884750290118564496728143),(37,864775247806234688),(38,124807187431476),(39,614088083069158107209324953736),(40,614091104387182109893293580311),(41,12483674284),(42,61149356059823507139028638123241766953),(43,74962255811762073819848744),(44,16175112405),(45,117112150016204),(47,614090802155727206235999903767),(48,8322211925),(49,1035934029113770025),(51,15503253556),(52,9150665977801115926581),(53,9195020328),(54,16175145000),(55,391859901187727385),(56,720660062952112168),(57,41210388500460608094345617569686560791),(58,9195003944),(59,67706930159798051551739944),(61,9731907624),(62,10268778536),(65,2393604139115647400142690881036358),(66,7121298993149788807325),(68,9335169526500067549224),(69,103915527053364),(71,16711688345),(72,106115557081140),(73,1153027618150523033),(75,38091780373336809698458905916082491790810849591340),(76,1843241),(77,614090802155727206235999903766),(78,111225344855152483302244369),(79,9445872497402972569652),(80,4270762865479570434237802202949266403081297969),(81,436896998315573313),(82,67708000327690292127039623),(84,36876406926325994157129807),(85,13208377720165559361615),(87,9150553422451021217844),(88,4612194981816908308559),(89,125905154768936),(90,436884902009806879),(91,1044962122244219013),(93,14295441460),(94,8892375604548789968948),(96,3969690555134157295794631054417257624540094470),(97,4501514517374651056198),(98,20771540433842114880613154476613959702),(104,58035486799474759088373812),(106,11946483752),(107,1117009818529554585),(109,139100905914420),(114,136345952182325),(116,9150454339409049034845),(117,129661205300309603727384597),(123,84122639949876),(125,86321663205428),(126,1139534415078260870),(127,117107988783156),(128,8560302678328850612356),(129,86321931657268),(131,84122639835188),(133,117108257234996),(134,86321663090740),(136,117108525670452),(137,117107988668468),(139,32039855012066195602448388),(140,37783101282029215551029279),(145,15237519568823499866150),(150,37783101291041913840508953),(152,106115691118616),(153,1153054011261837488),(165,1085491219684401192),(169,959364588843016244),(170,968361341596360756),(172,436896998315261972),(173,945858736622305427),(175,623979815212817127169307402387),(176,9482765982804229693492),(178,279807395833728110513388732462),(179,6161721484008510701630),(181,1080969473349263401),(182,136904298733608),(183,125906698272808),(188,132504104681649),(189,1531277205459083284),(191,139104395731104),(192,1135023664799686749),(194,1040448072624906333),(196,14362550358),(201,57430876266167012653473936),(207,1139528367697166352),(208,4612194981816908365865),(209,117653516066857),(210,139104932773974),(211,16711983144),(212,3791296842547965806306443742599900221635870724),(215,4259926914618310413552711431088751933951082527),(216,16711950460),(219,10268868660),(221,64983932236877969104576529),(224,19608465969717661281411912662908141588),(225,1139543209829343284),(230,391859900852183065),(235,1044949476048052359),(237,8892344059559652221088),(242,1080989819751538841),(243,132506252222623),(244,9445746381770133455005),(246,139105066647604),(248,1117009262330716247),(253,1117019165720191081),(259,12953575596),(260,123708011389064),(269,107598235323386772274356229),(270,12819202207),(272,10773132750418941878276),(273,95118829191208),(275,1031421083302035496),(276,90718635196456),(279,95118292983860),(280,125905692565556),(284,1026915284114505769),(286,1026915284114505781),(290,1324083581899038726),(291,11745419304),(292,96218475716648),(294,11208286248),(295,15503515688),(296,127004801294376),(298,1080950232232017972),(300,1035923583015108649),(301,9150666052579048063017),(302,108203214796074095909134377),(303,37782732329136093173129247),(305,954848893111279751),(308,1044926384022028328),(309,90170222338100),(310,8892375605649576501393),(311,8597218664131159392409),(313,1139532216055480455),(314,9445872508950931685428),(315,1044931881714614312),(316,7748189984737403504464144032432159),(318,1044931881714384936),(324,302091525540489566283062984774),(327,548888),(328,9445818456957498105896),(329,140750441652369),(331,7464808182514804135206361469042733),(332,107598678099293235598630948),(334,9445872512798752882876),(337,12819341489),(340,136903559790678),(343,12986944728738264948768),(346,109413353537668),(348,7932608915634517573680),(349,18777495630926100830656556199483605024),(351,136349642924073),(354,864778000343506977),(355,33551602492314600683700254),(356,106114416164916),(357,37782141889192951520952351),(360,139102516387987),(362,122057536045215),(363,37782178872765187256197140),(366,4543646026292705247793868427501588),(367,3579091736499086163988),(372,1044962122311327879),(381,97318524297256),(382,132503030849576),(383,4353868498393769435161),(384,109411675840564),(385,106114751766568),(386,959350843269783592),(387,132503030833192),(388,8855477605101806321777),(391,106114751537192),(392,132504104607784),(395,436884901539864605),(396,9298194957618987671645),(397,9298113859840010592280),(401,2150143414885813461893590642900996),(402,32038858743756181790359570),(403,1466420),(404,12550823988),(405,4169401057656674099225),(408,8486502191232848289833),(409,1032479775975951629076266450964),(412,279807698175895012607900786705),(413,118210855846020),(415,8560158549393456373800),(418,103366039732276),(419,103366039601204),(420,97867541938228),(421,12987070831177165430813),(422,103365100077108),(428,8523355112891444879412),(433,6567730009708702474301),(434,4169428086951623770150),(436,15033172057),(440,15503909074),(441,120960574529669),(444,262472608026645089910237077536),(445,968391029819588740),(447,29319845722928920169545750),(448,12654975398504162902054),(455,2251609936497299083896645445173292),(457,123159664394264),(466,136905372737576),(467,136904835899432),(468,103916399468596),(469,132503634845736),(470,106115556081704),(471,106115557072948),(472,106115556941876),(473,1139543211641413684),(474,136349710696585),(477,103915459944500),(478,139099831173160),(479,139100905775156),(480,1873559574373261406),(481,4705996920358040179760833757954088),(482,8560140528398481260584),(486,132506789388328),(493,15638241320),(496,8892344050210984476712),(497,132506789404712),(502,15638257704),(503,8892375584755567099944),(508,106115691323444),(523,11678351519),(525,139102516387892),(526,117110606078004),(527,9798992004),(535,1459212463857246212),(539,91270539190406),(544,1044931881714524200),(545,1044926384022167592),(549,15503908904),(555,14429511720),(557,91819019894824),(560,131955825049753),(562,1121528811252318272),(563,136896043286552),(573,132506655146191),(575,15053020595190753755202),(576,8560325195777566638213),(582,117108659953811),(583,12751790120),(591,3969690555134157295794631275832246199942234148),(593,12013584516),(595,124830113802448955083776040),(596,1013427027099983912),(602,103366643712052),(609,4259929638040117430992961071562445587168575532),(615,959382729375514756),(616,1071984270166253608),(617,1044931879701110824),(618,117108257103912),(619,703177750153868048357413519365),(620,16107044928),(622,846760851511083048),(630,277330608654923736974124138512),(631,9298280541413258559528),(633,123151745474625),(635,1139547059999383758),(637,125904013918248),(643,309521886338924840862033125405),(645,9187559535776113860648),(646,15570362408),(656,14093875487145617530927),(662,132504104263720),(664,12544200349672429617172),(670,105563385126964),(671,111225344864159682557124625),(672,123705595469864),(679,1026875694917255192),(684,240188780772721991279255486486),(686,959350843269857414),(706,138546787024920),(709,619044981234851520566003335322),(711,1139548711078764750),(721,1139540462862303411),(728,140754200338472),(730,111225344864159682825822285),(744,125904350126132),(749,139098758258740),(751,292183169080179185646930468886),(771,1139543212245663908),(772,1720443784515035223),(774,37783285731459402226376733),(777,2535581006945672002919285763260482),(779,122609909473438),(781,287236245327382478658266857508),(790,3547457),(791,500914421684384458613345004665379018375214),(795,139101174472756),(809,2150175606465101724096830399414301),(819,123160269267102),(821,876630),(826,77380144848956314797605031),(827,12986944727638819987485),(847,16711688304),(848,2040033),(864,16710541337),(865,15089828501747556081668),(868,1720443784716410974),(889,1135037413527748780),(900,9445872497402972512308),(903,1212468),(912,34155954888307702462160927),(925,1116971878934913049),(932,124825760307802113252712486),(943,11945893927),(965,11695713173775615361090),(980,126036604642849102045700197),(987,117108995465268),(990,563003284097769503),(996,33249039131141550371225632),(1015,869298093987987615),(1019,292189214410294069842731008032),(1022,117108324327476),(1027,1711436585461653596),(1028,3252489),(1031,3547423),(1032,1751958533056086060),(1033,138552828133500),(1034,37783101264015368273960980),(1042,3416349),(1043,37783285817035493875367996),(1044,3547421),(1046,32040223973969267557703684),(1049,36876406948852789460844624),(1052,3350823),(1056,3547433),(1057,139102516387973),(1062,846786653651258483701306351623),(1069,2039848),(1073,262462633392378466706752110620),(1081,1026918581844213812),(1089,12886114356),(1090,126035018123768025208995866),(1091,126035018231867610875183154),(1093,129359564235807841105625138),(1094,136903559774294),(1096,3099395315889445421062),(1106,132506520756388),(1111,13134545706772720951337),(1113,120960574496901),(1119,3514721),(1125,3449189),(1126,3481957),(1129,4612194981816908087334),(1131,3449191),(1141,1540284404713824326),(1142,3481969),(1155,4612194981816908103728),(1172,2393611563128552188202895053889556),(1190,106389641527145573267013661),(1193,35062427860559644097486873),(1194,136354073264332),(1206,29319698144468882776383510),(1207,1085493419378278533),(1209,14227914836),(1212,7895909093815544946774),(1219,1720443784716410942),(1225,4612194981816908087344),(1240,4612194981816908103740),(1242,136348636086288),(1243,1135044011402985664),(1246,108203214755541699262930991),(1249,1135037413527888044),(1250,120410818715796),(1258,118208238657671),(1265,1153060607123234868),(1280,12751806599),(1284,117110941655092),(1285,136903425425432),(1287,138555176222816),(1288,1139533865390080096),(1292,1026926274867961881),(1295,67797767473017683897890856354648948765),(1311,1720437186975457367),(1313,117108525703313),(1315,7727890247903576009709022910128169),(1316,37782510954694208404037649),(1323,1720435537103675423),(1337,10671562897),(1349,139104865665236),(1359,125358553669749),(1360,14093821435702678134815),(1362,309520072249196622820569219104),(1369,626473226892776360596723966005),(1371,1556532),(1373,1720443785051881534),(1378,3416421),(1380,292189213930665212027620278304),(1381,3383639),(1382,3416445),(1384,2535603292888878138225496202870816),(1385,309521885785522518650746675232),(1388,138003474981012),(1389,309520072249196622269001236505),(1390,11946737727),(1391,3383679),(1397,309519165776215362030210318416),(1400,1157562001754161216),(1401,123705729687688),(1407,1121521659863138368),(1408,120960574447668),(1414,302093036956032015699217678368),(1417,2040039),(1421,3416405),(1423,128103306002456),(1426,4612194981816908365884),(1428,3449173),(1430,103366958029716727928135687),(1431,968382779119951973),(1435,14899929223),(1436,2040037),(1443,111225344864161882050142253),(1449,1116976830227316788),(1450,13134644792563942072388),(1455,117111746961561),(1457,117110606028852),(1458,6567549853630120837182),(1460,1458239),(1465,1126026365982359730),(1467,12617678900),(1470,136349240836228),(1478,103366039478324),(1486,141304224686144),(1487,136352327082009),(1488,3383655),(1489,14295441541),(1490,1728678),(1491,3969700083539074129605931792972945056082542628),(1492,9335052421375286984858),(1494,37783101291041914310008861),(1496,279805581928377254618262143007),(1497,309511609325593316669022961676),(1498,12617809972),(1499,139098758094900),(1506,633901773380077451713015414940),(1507,97868145918004),(1510,1711436585662906428),(1512,1433652),(1515,136352394280990),(1516,139101174136884),(1517,139101174267956),(1518,12953313332),(1524,3449175),(1526,15237519568823500128343),(1532,968358592548855860),(1533,1031422181739896884),(1534,2535603292888472296343975930331168),(1535,2535603292888472287334577115463712),(1537,118211795263540),(1539,9445872508950931677236),(1541,37782916796577929780437024),(1542,1720442135448969310),(1543,1117009262330716185),(1546,8264825944947502260245),(1548,139098758209588),(1549,990909029970133125),(1557,1359924),(1558,1139537163924963430),(1561,2535581006945672002919285360599106),(1562,37782178881772386510954521),(1566,126035128867289459990429732),(1578,139104932921537),(1579,15384998937023700566036),(1581,864776896871931929),(1591,124523971543226079189901337),(1612,37783101313563761341874224),(1620,16711950529),(1622,12544222866020157857817),(1633,2150128559605231334346751075393563),(1638,105565935476894),(1647,14430027923),(1652,309520676712115439533501693984),(1655,16712081633),(1659,12953469087),(1670,1117018059497611305),(1671,102762974748767778006278212),(1672,12986944727089064181789),(1680,2352999702804366491168060356165652),(1683,14899929235),(1688,1080990368634101844),(1689,131957436063921),(1692,108203214782563847118823462),(1696,12953469100),(1704,15503605895),(1706,139102516822221),(1711,864796144500588702),(1714,37783211921961261162004511),(1736,1711436585461653564),(1738,623996742056093833370596147360),(1739,1032479775865302696979031826468),(1750,1071984270166999255),(1755,1139543212245418148),(1756,14430027871),(1757,1153054010859307228),(1759,1139540462862303419),(1763,1153027620096835743),(1769,136355616866513),(1771,1134993975838253151),(1775,309520072249196622818757050399),(1777,14942340134597927993410),(1778,14610298741271156064322),(1783,106390084249006641368006681),(1788,14093875484396838723671),(1794,15503966423),(1796,1085495066833854599),(1803,9297861653862831333392),(1807,68916594074382001775976583),(1809,127005539819679),(1819,2535603292888878138225495933952025),(1831,309520677191744297348343963680),(1842,87421443252360),(1845,16980582593),(1850,123705729687700),(1851,2393564522011669832017055712542742),(1855,16980582641),(1856,1720437186975481918),(1858,2040049),(1866,1720443783441211454),(1867,138555177042112),(1882,1080994217999245484),(1885,106389641527148872540037137),(1886,1139527817807241369),(1889,1153060607593439420),(1929,1360019),(1931,1085495068646211720),(1945,16710639669),(1946,16712015912),(1967,117108727029907),(1976,14899929254),(2014,11745411231),(2026,105015240073375),(2038,1116978479696093205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696085 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ec475818d007d 0x1cc533856d06f2 0x2b2c56f8b291d2a 0x3a43d089031212) (w 0x1c54028876f0f12 0x2a8c52885e500d2 0x28c4002800b14ee 0x102a006c047001a)) (q (w 0xfe18a808d040e 0x102c18a819302f1 0x11e0f583df06ae 0x2a2c00280d71461) (w 0x24a034c00b155e 0x1451886110fc2 0x1a41ce898b0f36 0x17c04d4069801a))) (q (q (w 0x61a02bc0571462 0x187c533858d020a 0xa9448d88bf055e 0x81c27581bd1d2a) (w 0xa4c20789410792 0xe0c30887e11b2a 0x3940058a771556 0x7ac3cd8069135a)) (q (w 0x3402b839d1316 0x22402bc0051462 0xffc01e405f955e 0x144004813308f6) (w 0xe0c14e85e502fe 0x2e7453b805f001a 0x2abc0058a8b00ae 0xed40a240099462)))) (q (q (q (w 0xfc064403d9ebe 0x250403c8509062a 0x299c2b68379037a 0x294402389ad007a) (w 0xe0c0058a771546 0xe744c581eb00ae 0x14518800d0012 0x3607c855c8013)) (q (w 0x4140ea848d00e1 0x6646aa858a807b 0xd5c5d2858f0336 0x2abc126802709ee) (w 0x262c07c8a4916fa 0xf45d181450286 0x29440e9837914ce 0x29dc2f280091546))) (q (q (w 0xf6002807d0016 0x1f401e8e651281 0x4140a1403d800a 0xc5c1bc898b14ce) (w 0x1f401e89ad037e 0x2c53b8aa314a2 0x4fa01ec009000a 0x299c2468105076a)) (q (w 0xd6c01e403f83aa 0x1cb40eb403d8012 0x35545d48954808f 0x6643068aaf04e6) (w 0xd5c5d283c90336 0x3e45be824d004e 0x1f426a8143028a 0x15b453385e50ef2))))) (q (q (q (q (w 0x26b40058a77007a 0xd6c0028009062e 0x374c02340278012 0x2df43f48ab308a6) (w 0x3b0c4e28ad900b6 0x173c75e82d11086 0x1ef405a8aaf0706 0xfc5af8105135a)) (q (w 0x15b453380271316 0x140058a77007a 0x2600483e90c22 0x9e23b8d3304f9) (w 0x78473a83050289 0x2a6c2e0804e807b 0x26b408c8bb1155e 0x7dc4a082f50356))) (q (q (w 0x2a445188391028a 0x29dc0f284a9007a 0x262c03e8aab0016 0x140048a850a82) (w 0x241048a84807b 0x26b201fc00500fa 0x1f457980478082 0x2454285411316)) (q (w 0x28c40058a77000a 0xf601e8a67007e 0x8f201fc7df0521 0x9342218357199a) (w 0x1045338059001a 0x15044c5800b14ee 0xfc5188af3135a 0x1f478b802d0286)))) (q (q (q (w 0x1b40048a85000a 0x245428099007a 0x262e08a8a800b 0x3655780311461) (w 0x2232016c4f31449 0x29c451c8a750c26 0x29e42d28b1314de 0xc6002800b034a)) (q (w 0xf64b0808f1455 0xfe4b4808f1465 0x3032020c6c10009 0x2ac12e8a3f174e) (w 0x21645d08adf119a 0x18f4346877b10a6 0x194c26b8322809f 0x22bc12e85b5052e))) (q (q (w 0x20a456288d711da 0x245c48c8449088e 0x3034061891d122a 0x1dec1a08753063e) (w 0x13c31e86f70d1a 0x13e2f287730432 0x45c38e82410039 0x18844578299093e)) (q (w 0x22e4463894d1a22 0x1a345f680251076 0x86431e87730bca 0x187c2c685a2803b) (w 0x1d241e488b906a6 0x1a34130871d06ca 0x5c2012c6cb0bca 0x185427089971986)))))) (q (q (q (q (q (w 0x154392824114e6 0xa441d88e704ca 0x3042158021004a 0x209456288af0532) (w 0x1a3400180010782 0x18f43b986f70bca 0x741cc83830432 0x626c804f0712)) (q (w 0xe2f2868d0051 0x20441ea824106c9 0x10bc5398879132e 0x239c45785b500aa) (w 0xe640008003118e 0x1794346804f0712 0xa2000c4d90dee 0xe0442640038bca))) (q (q (w 0x112412189970a1e 0x109c4488a730a8a 0x239c45785b500aa 0x36406f8003118e) (w 0x39ac57f89510002 0x1a3459c85e50dee 0x136401e803f0ef6 0x282c42d828f08ce)) (q (w 0xd6c00280610082 0x24b2000c00510b6 0x39ac162895114e6 0x7140e581c9007e) (w 0x601880050002 0x16941ce876f15b5 0x762f28bac8007 0x1426c800308ce)))) (q (q (q (w 0x119c00e84d88007 0x13ba00ec1c50396 0xc010c3e906b6 0x43cd8031000a) (w 0x140188001003a 0xe735898c8003 0x2ce44c085e50341 0x216c0018b131306)) (q (w 0xe4c4835d12ea 0x25140478f3312e9 0x2c4be80050006 0x1b041c940018002) (w 0x6002800b0002 0x2562001c1b10009 0x23c4b2401d8312 0x3ccc0024025945e))) (q (q (w 0xc635080048053 0x216c00240018002 0x1460d28a78809f 0x23c0208033007d) (w 0x3af2019c005009e 0x1044a88105099e 0x40198a331086 0x22e475d819e8067)) (q (w 0x1f442f28bed0526 0x15c45898c2d0d1a 0x296c5108a0b007f 0x4027803314d2) (w 0x2c002805100c2 0xdcc267403389b2 0xca02ac1050a86 0x105a001c0030052))))) (q (q (q (q (w 0x76416a80850606 0x1ac20f402987be 0x68458f403380ea 0x27202bc4670f02) (w 0x5ac2c68c3d11d2 0x1543668219125a 0x15c047804b1486 0x14233868d0bca)) (q (w 0xc00e85270002 0x13c00580410726 0x92025c04f06b6 0x14020804b0042) (w 0x8601880030f36 0xa2012c32b14bd 0x73c0e080298bba 0x267c1ef833f126a))) (q (q (w 0x15cc3bb86f70026 0x1dbc0008f350b3a 0x3b45898a6f0006 0x14005802114b2) (w 0x2c5358a2306be 0x9658980248027 0xf0c103822714b9 0x24cc187807b067e)) (q (w 0x303448d88bf1d76 0xc62b887890bca 0xcac0128f351442 0xc0108001000a) (w 0x2682012c35f0026 0x2c4c53e80450052 0x33dc28684a28083 0x11fc2ad86c30036)))) (q (q (q (w 0xa2448b844717d2 0x169c2ca80410d92 0x1dec53f8369147a 0x26843c48f350a22) (w 0x6e5898a7d008a 0x224c56f80290d91 0x1144d0801b0a66 0xda45898a7d0ede)) (q (w 0xd7c288812b182a 0x4c0128a5b144a 0x840018001000a 0x2b3440381a88003) (w 0x245427284491636 0x38c0798aeb0512 0x20542f280a90c12 0x15b428887890dee))) (q (q (w 0x282c01e84670b3a 0xa3c005801d0042 0x41c980050006 0xfa428540018016) (w 0xc000800506b6 0x13bc002400189b2 0xc3cd800107d2 0x13c04c800106b6)) (q (w 0xe34f8a228003 0x2842005c57106d1 0x12009c023002e 0x16c2000c0011d0a) (w 0x2641c940058fb2 0xba43b28d50802f 0xc441f78277086e 0x9e200dc24f07c6))))))) (q (q (q (q (q (q (w 0xba420f401d8792 0x8e1978d408043 0x9f2012c5ed14ad 0xa61ab82691faa) (w 0x56c1a9824707cd 0xf619785231e26 0x1dfa020c0010175 0xe2025c00102c2)) (q (w 0x401a40398002 0x1e59c8006806b 0x9dc13482a31401 0x36fc029404f849a) (w 0x10ec19d856680ab 0x9ac3038db70ec6 0x213c17b40578002 0x16e3fb81c080b3))) (q (q (w 0x17e00083a90969 0x19941e783251115 0x393c06e80eb072a 0x56455280a319d2) (w 0x1db42b987890bca 0x1a6000851103a2 0xeea038c06100a1 0x41a240738002)) (q (w 0x1fe000834880f3 0x2ada042c001045d 0x41a340878002 0x23600083ae8113) (w 0x442047c0010699 0x407b40938002 0x26e00080fe812b 0x44a04ec001020d)))) (q (q (q (w 0x41d040a38002 0x2a60008220814f 0xca2055c001064d 0x41d440ad8002) (w 0x2ee0008230816b 0xefa05fc0010c6d 0x45a940c18002 0x32e0008bb48193)) (q (w 0x22a067c001176d 0x4048408b8002 0x34e0008bc68123 0x2f4206bc00101b5) (w 0x45eb40db8002 0x37e000815481bb 0x2f6a070c00117b1 0x45bb40e38002))) (q (q (w 0x3a6000832481cb 0x2e32075c00102a5 0x41fc40ed8002 0x3c60008bf881df) (w 0x21ca079c00117f5 0x43fe40f58002 0x3e60008c0281ef 0x278a07fc001180d)) (q (w 0x42e841058002 0x42600081ec820f 0x1c3a087c0010bb5 0x406841118002) (w 0x44e000886281a3 0x27a08ac0011831 0x4384409f8002 0x46e0008274822f))))) (q (q (q (q (w 0x106a08ec00106b1 0x4580411f8002 0x49e0008b62824b 0xb22094c0011105) (w 0x461541338002 0x4e60008300826f 0x161209dc0010f6d 0x40db413d8002)) (q (w 0xde0008036827f 0xeca0a0c0010385 0x450441458002 0x3ee00080fa828f) (w 0x40a0a4c00117b9 0x408541038002 0x54600083b08217 0x4320a9c00104a9))) (q (q (w 0x405e410d8002 0x2ce00080b2817b 0x2ba008c0010021 0x402640af8002) (w 0x19e0008066809b 0x620aac0010451 0x411140198002 0x56e000826a82af)) (q (w 0x13ea0aec00102dd 0x420e41618002 0x5ae00084dc82c7 0xef20b7c0010a79) (w 0x41d641718002 0x6000854e82ef 0x107a0bdc06b08ed 0x364044410d821a)))) (q (q (q (w 0x61e5078aae8307 0x165c289814f1109 0x299a0c5c78f0be6 0x2bca0c6ca211952) (w 0x1c4545418f80fa 0xaa453b41919026 0x6661e6804e8327 0xf3406b82470789)) (q (w 0x2cc0558aab155e 0x107a0cecb3902ba 0x56e059810702b6 0x2cc4b38aab0332) (w 0x25ba0ccc1a702ba 0x1414452810100ea 0x1c0d38a6680eb 0x2aac35380748203))) (q (q (w 0x2cc2b981a706d2 0xd4a03ac1010332 0x109c05e805306ea 0x2f344848b290a62) (w 0x1db40b080d90706 0x91c045898b0b56 0x2ac05983cd078a 0x1d40d38aab02ba)) (q (w 0xda203ac101033a 0x20441640bd8ae6 0x126c59484ed195a 0x12f42f08bb31212) (w 0x19ac51c897d179a 0x5642ce8bff17fa 0x3640ae83830c8a 0x1db40cc801902c2)))))) (q (q (q (q (q (w 0x6743c480750202 0x20416e8a6a8103 0x22c05e816101b2 0x40403a83c5048e) (w 0x2ac059819d0332 0x2aaa040c15d079a 0x29da040c081034e 0x107a0cfc56f034e)) (q (w 0x58405580f301f6 0x69616b898a81e7 0x14441e6804f01e6 0x5740598a771556) (w 0x67c0ce816101b2 0x6a60cc810100ea 0x54c28882d71311 0xe9c002804f14ea))) (q (q (w 0x1d4040819f0352 0x2cc0ce81990202 0x2060b080d902ba 0xc44048824704ed) (w 0x299451083cd0333 0x2040ae80b3000e 0x254462d8158833b 0x3cc0cc8a23144a)) (q (w 0x2cc1e6804f02b6 0x2040b080d902ba 0x20426c8075033a 0x140cc8a3080eb) (w 0x2040ae80b3079a 0x5dc517400580ea 0x160ae8081000a 0x2abc03ac0db01ad)))) (q (q (q (w 0x1c533408182ba 0x2b7c5b489868333 0x16ac0558bcd1206 0x2043b68a9b1316) (w 0x115c07981a70202 0x140ae8383006a 0x56c1ed804e8103 0x67e59c8198833b)) (q (w 0x67c04080070321 0x574059819c8323 0x54c1f2848e833b 0x1144c589ad0116) (w 0x1c540ae816100de 0x2a6c0c8819f000a 0x259c0408a77006a 0x262a002cb39033a))) (q (q (w 0x54453b8967039a 0x5741c18a310022 0x1be0808081000a 0x3cc4a881cd12e9) (w 0x5dc0278a2302b6 0x204080806f074e 0x2cc0ae8383000a 0x13e1b08a0a800b)) (q (w 0x1be00380050332 0x275470484170401 0x15c20f82b50176 0x41c087816f01b6) (w 0xafc1f486a70156 0x2640028aab155e 0x105c0524057800a 0x35c06580bb022e))))) (q (q (q (q (w 0x43c0b780db083e 0x1c543f48007020e 0x1455782bf07d2 0x1e002809900ae) (w 0x240c56f8db91575 0x262c1cb85ab179a 0x4a415a83c90206 0x2ac083808702de)) (q (w 0x1c037876d07d2 0xafc01a8a9b0eee 0x1d045644007800a 0x2ce400340359a42) (w 0xe0c10a80ca800f 0x3641c1808880af 0x1c0d180048103 0x16740408bfc8117))) (q (q (w 0x1e2405585e502b2 0x40c0d2408180c2 0x3fb40d240a581b2 0x1db42b680808167) (w 0x1c00b408180c2 0x22c0378081000a 0x1600283610032 0x1e4b380111461)) (q (w 0x2ce400280391461 0x5e34d826c800b 0xe609380ed083d 0x107a037c0ed0471) (w 0x1fa045c09b0146 0x4a205dc0a302aa 0x115c05d841f0136 0x1044b3836101e7)))) (q (q (q (w 0xe2080c0ab14ce 0xd5c123824d01ae 0x41e0558171043a 0x3ca080c10114ed) (w 0x40451840f38156 0x2b4037805e8203 0x27420f405f800a 0x115c03e8143012a)) (q (w 0xdf40ab805280df 0x107c04a80f1011e 0xcc409b409582d6 0x15a2056c0db1c0a) (w 0x872078c1290272 0x37c1a9841f010a 0x107a042c4570156 0x259a06fc115019e))) (q (q (w 0x40c09f406f80de 0x333208ac9670207 0x32c05782390336 0x2ac09e80d701da) (w 0x259c05680db010e 0x5c54d40af800a 0xbbc3bb8aab1282 0x2b7c1fb8abb05e2)) (q (w 0x2f3448789030c5a 0x2b42ee80af072e 0x21c1e48a310032 0x4544c5859f12ce) (w 0x14548877100de 0x2aac1f18dac802f 0xe0c3668a9b009a 0x302c12f86f501b2)))))))) (q (q (q (q (q (q (q (w 0x16743e4803517fa 0x2abc1e885ed0f12 0x6404280df135a 0x1422b8a910ee2) (w 0x1be0558b68809b 0x14846f180b900b1 0x21c448a849b07ee 0xe5c1998bb317fe)) (q (w 0x2abc3bb8c330f12 0x93c14a81711536 0x26b41a98137043a 0x167c03789530bda) (w 0xd84026898b1fda 0x1dc400b812b017a 0x29445488a850032 0x404055866b1462))) (q (q (w 0x23a00bca77000a 0x5dc01c404d82aa 0x13202cc0ab08ae 0x3502026c41f0146) (w 0x107a051c0ab02e2 0x115c0ab81550046 0x136093804c8047 0x2be055813106a5)) (q (w 0x2b4445d864718ad 0x3ec08640b98c3a 0xdec04d811081f7 0x2a1460780f90156) (w 0x5c008896714ee 0x130c00d8a9a8137 0x2e8456f838d1556 0x1b3405c898b0316)))) (q (q (q (w 0x22ec45c8ddf0db2 0x167460580d901f6 0x299c0478ad31bde 0x8c0dc85ed02ee) (w 0x294406e845700b2 0x1e2400889671546 0x2a145578a910ed6 0x1c143c5401b800a)) (q (w 0x29e08980a7004a 0xdac01a812f0329 0x2e62f681b907a6 0x191c324813504c9) (w 0x343c01a82bd0586 0x44c05383d5004a 0x203c58d8adf0172 0x230c45d88b91082))) (q (q (w 0x302c6f78ddf0db2 0x5a40a38a670b3a 0x1dac5518a5107d2 0x259c0dc85ed15a6) (w 0x143c48a910022 0x21c00e8a9a804b 0x760558a511aa2 0xe4533806f12a5)) (q (w 0xe7c1c68adf003a 0xd2c6ef88b90706 0x2b4c012898b0b4a 0x37405581b90bda) (w 0x1e243b5809b0036 0x29dc5428a91155e 0x1400b801112ce 0x7600b80a30037))))) (q (q (q (q (w 0x3840bf817d0289 0x941b28aaa804b 0x2a4406f8d511536 0x4dc11f80870792) (w 0xdea012c0050156 0x19d2051c0ab024e 0x98c5e280630a06 0x1f540bf81fd0146)) (q (w 0xa8407081490022 0x2ac0768239055a 0x1409b80e3017e 0x299c0c280348147) (w 0xd9454d8d510072 0x8fc01280a31556 0x36404381370792 0x2ac07081b90bda))) (q (q (w 0x2fc04d801d01ba 0x2a1453b89670036 0x1400b80111522 0xdea00dc85b002f) (w 0x8e200ec0ab01f2 0x2740cd80cb199a 0x3d405680d7004b 0x1184055808701b6)) (q (w 0x1f9c517836112ca 0x6c3c0877f0d62 0x96201ac005002e 0x4dc08880db04c6) (w 0x5c34f80348137 0x14fc404805c806b 0x239c6f282650436 0x48c1b2883b118e)))) (q (q (q (w 0xf2430d823f0d9e 0xec0438215026e 0x4f406080df00f2 0x744ab8c330ee2) (w 0x1a2c37b80ab001e 0x25744af82f10c7a 0xa3c335810312a2 0xd400d80171626)) (q (w 0xad4597403b800a 0x28846198a33019e 0x28a4055800f003a 0xd843358a27143a) (w 0x5c00d8b130076 0x387a01dc005006a 0x66c49c84df0cce 0x6ec15c82590272))) (q (q (w 0x36c08880ad026e 0x1a3451382f1010e 0x12c00d8b1308c2 0xd438a877f0fce) (w 0x59a025c005002e 0x2b409b83c90bba 0xd4025805d810e 0x7404d404b8036)) (q (w 0xec589804b001e 0x9ba025c0170036 0x1f9c07880d7004a 0x2ac04380db0222) (w 0x12c4af87810efe 0x1c5400b801b1626 0x962012c005006a 0x17747b88b3701b6)))))) (q (q (q (q (q (w 0x2f42cf80e700b6 0x1bdc007801d1442 0x316c51489750eee 0x2c4c01d802506c2) (w 0x9601a80170036 0x2bfa01dc011015d 0x6e42f680bd1c9e 0x3c00e89a314ba)) (q (w 0x9401d83e90292 0x1bdc3bb80170036 0x682025c005006a 0x16e534899d0bda) (w 0xd9446a8d971bad 0x4dc1e4823f1a72 0x1ddc0658087042a 0x19da03cc1490dee))) (q (q (w 0x236c4c689af117e 0x4cc11f8d3911a6 0xe0c0a8808d0302 0x7402d80bd00f2) (w 0x1bdc0258149001e 0x39ac01d87770d1a 0x5c00d8035004a 0x17b405e8ad08097)) (q (w 0x269452f83190372 0x1b340a4800f003a 0x2a7454487890ed6 0x9401d8e6b0096) (w 0xd400d80171626 0x17400d400f800a 0x3c53e8a7b006a 0x3e00280171626)))) (q (q (q (w 0x6244ac83610005 0xe007801b002e 0x291c0a38979100d 0x30cc36686f714b2) (w 0x1ddc1b08a230006 0x29c453589590ed6 0x1440c4819314da 0x5c00d800f1472)) (q (w 0x93c1aa4003800a 0x43c0838076801f 0x259c53380c9002f 0x6e001813d00c2) (w 0x91c17e806d0881 0xd5c07b845a803b 0x14c07580d106ee 0x13540b180d3003a))) (q (q (w 0x221a00ec0ab0216 0x22ec38186d901d2 0x302c6748e77019a 0x15b40ac82af1c9e) (w 0x7453385110b3a 0x1e242f287790c7a 0x2a443b589671546 0x760028a310032)) (q (w 0x74007c00f1535 0xc00d8aab0156 0x761238fbc8037 0x1eec035873104f9) (w 0x1b406b811b009a 0x1ac3d7804c804b 0xb6c13e87390e7a 0xd5c036802505fa))))) (q (q (q (q (w 0x5c4084854b1516 0x93406b804c806b 0x163401a403b848e 0x4844b6837f09be) (w 0x41c1ab89ad0792 0xec51881d10016 0xd6001854b1516 0x9602987950049)) (q (w 0xbf413e81250065 0x2aba012c06d004a 0xd600d8aab006a 0x1b413e806b006d) (w 0xbf412380ab00fe 0x2241c18aa50b1a 0x2ac001809301d6 0x22e42538a9a806f))) (q (q (w 0x299c2ce8def00d2 0x744283898b006e 0x2a445558a310ed6 0x2c01a87891546) (w 0xc2f287790036 0x259a00dc85b000a 0x6c5cf80358082 0xc0308a67006f)) (q (w 0x34c45982388097 0x4fa029c0ab0276 0x259c288856d014a 0x28c41b0800314ce) (w 0xde00d804b006e 0x2592025c00500a5 0x12a029c10b1cfe 0x1dfc0b1804b8f62)))) (q (q (q (w 0x4f40298e7f12ca 0x6c1b080370036 0x14c2328a2e80a7 0x3a5c01b4053806e) (w 0x202029c0530f36 0xc1b08a0b0032 0x6e02980370036 0xdc00d8e85145d)) (q (w 0xf24090837e8037 0x6ac2c6840d135a 0x5fc0a281411b8e 0x2aac55780bf0faa) (w 0x6c00889670016 0xe7c1c740378006 0x33a4586855906ce 0x16942ef80c515a6))) (q (q (w 0x1e242f28779038a 0x444b340538ed6 0xd9c1cf82c680b7 0x2a945868ce90242) (w 0x262c0e285a500a6 0x2a8c548876b028e 0x1e2402d800b14a2 0xfa42f28779006e)) (q (w 0xde00280030036 0x262c7f681c505bd 0x5e4185805e80a7 0x5440ec87ef0622) (w 0x299c17f89ad00a6 0x1de401b805b1556 0x6c00880030bca 0x5a00dc01b0d3e))))))) (q (q (q (q (q (q (w 0x5e4b3813d0216 0x2cb201bc0051521 0x3a04122891717d2 0xfc4317405386ca) (w 0x27c15b80530796 0x344430e88390b1a 0x12445c88e7143e 0x179434486f717da)) (q (w 0x31a024c1710032 0x27c16782d9136a 0x7fc4a0858d09be 0x87475d861d0c42) (w 0x2a6c25383511172 0x2944551898b0092 0x2abc082803b02e2 0x1de400b812b0016))) (q (q (w 0x6c38a87e90bca 0x28c400c80370156 0x96c24040178006 0x1438a854b0cc6) (w 0x1f143a181ae8093 0x21bc4388adf158a 0x47471183f7135a 0x8e401580491536)) (q (w 0x34c1c180d7042a 0x4f408581630276 0x17943bc828f12ce 0x343400c80370156) (w 0x5c1b0800505e2 0x299c001801b1462 0x209a00bc00300c2 0x91c044838315ba)))) (q (q (q (w 0x2ac4c580eb0126 0x1dac3668a310a0e 0x1de401a800b006e 0x1e2400d80030bca) (w 0xd8c413402b802e 0x259c54d80ab023a 0x68436685271462 0x17943bc80370ed6)) (q (w 0x6c001802b173e 0x64605402b802e 0xdc3668a3114ce 0x179400b802b03e2) (w 0x12a00bc01b0006 0xae0b1877f0216 0x2d9201ac00512ba 0x12605580870792))) (q (q (w 0x2c4c2f2802b12be 0xae09e885b006a 0xd634487790105 0x2862025c85b002d) (w 0x1262f28049000a 0x2c4c02483611451 0x6c001804b0056 0x1e6c4db402b802e)) (q (w 0x6c38a802b0093 0x35c02a402b802e 0x91c17d827c8097 0x11cc2c68eb50096) (w 0x24cc45c807b0c3a 0xce45f684df088a 0x6400582bb006a 0x179479a8a0b02e2))))) (q (q (q (q (w 0x34c45308a211026 0x297434487151626 0x6c00b807112e6 0x1401580030a96) (w 0x152c0388a21009e 0x12401580170006 0x5e00d8715002e 0xec0b8820706a1)) (q (w 0x216c00b8aaf0156 0x137c03284768057 0x22e475d86211282 0xd45f6825b088a) (w 0x343438a85e50cc6 0x7140338a9b000a 0x2abc05f80391316 0xdc00580ab028e))) (q (q (w 0x4400d800312ce 0x4f201cc02b002e 0xaac021403b9cd6 0xff410384030196) (w 0x49420f808701de 0x385c26f858d1836 0x71475d86210c3a 0x1dfc222898d1172)) (q (w 0x1a3c01a814717da 0x2c4c2f28a93153a 0x2c73580050076 0xc01580390076) (w 0x262a015c0170036 0x1dac36681471c6e 0x179402d800b006e 0x1e2400b801b0006)))) (q (q (q (w 0x5ec02640358056 0xe0c22284df1e6a 0x2c9434480c31066 0x423386cd0342) (w 0xe600287890bca 0x1a345f68c6f1301 0x142f28a89028e 0x38dc0a389828077)) (q (w 0xec3b586cd0342 0x2c4c01c800b10b6 0x17940158789006a 0x5c1f4801b0006) (w 0x38413180628057 0x315479a803f0156 0x204c4ab8a671626 0x6c001854b00c2))) (q (q (w 0xd601580170022 0x2b7c4b38df908cd 0x418d88071206 0x143cd801107d2) (w 0x302c149873a8003 0x1b3471b8a671316 0x1c542f287e1006e 0x2c54f87890f36)) (q (w 0x5c01580350002 0xde00280030036 0x1452e812d1511 0x25ec79a80308073) (w 0xe43668e37025a 0x2c4c2f28789153e 0xd4000800b006e 0xc00d80170056)))))) (q (q (q (q (q (w 0x3640724031800a 0xc44b9881502ee 0xac01a80010016 0xc6001801b002e) (w 0x205405581510305 0xc40d089731306 0x2c4c01c86cd1c6e 0x2a7c000800b006e)) (q (w 0x5c01580350f12 0x1400185e50036 0x427980028003 0x2c578877e8017) (w 0xb2005c001150a 0x2a1200bc0030002 0x5e00b869f0002 0x2b7c69c875f130d))) (q (q (w 0x2c00187791742 0x2c4c53e86890dee 0x2a14055801714f6 0xa62001c0050002) (w 0x240c4638d9100ae 0x2a145898a7d0006 0x2c3b580170d9a 0x6002800114f6)) (q (w 0x3aa001ccef1521 0x2a3a005c0ab003a 0xe00280010006 0x3c4c084824f16e5) (w 0x5c4076841f0a46 0x5e00280ab08ae 0xeac0aa80b5011d 0xf407d83e1083e)))) (q (q (q (w 0x1d8c010401b81f6 0x2dc22a837119be 0x115c00d40218d36 0x76c0f4401b8002) (w 0xc443ef81f302a2 0xb604580fc8057 0x7a018c14b0001 0x357c04a401f8fbe)) (q (w 0x4422b808701b6 0x5e03a8016806b 0x63c01a4037830e 0xd6000809912ce) (w 0x26400f80850035 0x125413c401b8002 0xf8401080151536 0x5cc170829b029a))) (q (q (w 0x20a456f83f702ea 0x2f3448789030c5a 0xf445338fed0b56 0x294451880f3072e) (w 0x115c4c581ad0256 0x184404c80370ed6 0x2644d680310002 0xf8200ac01b0002)) (q (w 0x7420b83071a4e 0xd400a85ff08ae 0x33bc00080990006 0x33bc53b40158002) (w 0x2aaa00ac001002a 0x404c801510b6 0xb41248024802b 0x6e3e980ff0236))))) (q (q (q (q (w 0xe5c04480931315 0x1ac014401f8706 0x57c07b4021849a 0x134045841f01a6) (w 0x35407d40258176 0x8740ab8073011e 0x185c6dd4029810e 0x1b439f89c30de6)) (q (w 0xc600280010a0a 0x14b4018808d0099 0xc4400081e70fbe 0x26004801a8063) (w 0x2ac00580210049 0xf8401984d28037 0xb2c2c682e1024a 0x7c00d89ad1aca))) (q (q (w 0x1b40048aaf0ed6 0xfa404c854b0006 0x400a80190156 0x2bcc0238a668013) (w 0x542a0807d1316 0x259c00480010132 0x30d401489ac8043 0x184288856f0166)) (q (w 0x24010812b14ce 0x2ac0008099002a 0x260008099074a 0x343cd80311461) (w 0x404c80150a96 0x16ac49440218012 0x299c4d6856f1fda 0x79c3b5898b000e)))) (q (q (q (w 0x28c440980110056 0xc30880210026 0x26400a87790a96 0x2641d280090002) (w 0x26442d8aab0002 0xfcc4d840038002 0x5a004c003120e 0x430881870132)) (q (w 0x440288a768023 0x242258a9a8023 0x404c806f1522 0xfc44c94013800a) (w 0x4a00ac0030012 0x4e000809910b6 0x64c00483eb0029 0x14008801314da))) (q (q (w 0x204441880a88013 0x337c07683088027 0x2ac001871508aa 0x2a446548a26802b) (w 0x216c5184017800a 0x10b414b80128043 0x18f434483d3137a 0x2d5414c87770dee)) (q (w 0x232c4768a9b130e 0x242c00a8ba115be 0x16ac40389031212 0x63404780fb1316) (w 0x37402c802302ee 0x19ac22b80211952 0x2400b86cd0ed6 0x26400880030002))))))))) (q (q (q (q (w 0x5b453b40118002 0x2404c80111446 0x7404840098002 0x461ef848f009a) (w 0x94422c802709a1 0x1ac001871507da 0x5945a3802e8027 0x65c0a7814d0582)) (q (w 0x111c40788ed032a 0x1c841b2891d1232 0x2a6c0fd86f71542 0x2a445288aa30006) (w 0x17dc08f898b0032 0x259c090800d07a2 0x299c08389ad0082 0x4308818700c2))) (q (q (w 0xb2006c0050012 0x61c00680010026 0x18453380010c22 0x3600080990012) (w 0x2a6c24783c91361 0x6c00583ed004a 0xfa400f8119135a 0x1e6c54880090006)) (q (w 0x2e00280ab001a 0xe0c48a87a90195 0x1dac3c48b25181a 0x2a44001800d0d9a) (w 0x5dc0264015800a 0x444d640138026 0x4c54d80150bee 0x2e004800b1462)))) (q (q (w 0x303464c80a1000d 0x2a8c2fb8045164a 0x2c4366878914a2 0x2a44344800d0012) (w 0x25a003c0050006 0x28c414a891505ce 0x8744c389b1120e 0x26b404383c907be)) (q (w 0x2a8c0588689000e 0x2a44001800d14a2 0x14004800b14ce 0x404c80ab001e) (w 0x809910b6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h60 h63 h64 h75 h91 h100 h108 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have good : Claims4 f s2696085 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3333,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z827,Z4032,Z827,Z827⟩,Z1641,Z2417⟩,⟨⟨Z258,Z3645,Z258,Z258⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4136,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u101 Z1889 101),(R Z2644 u123 123)⟩,⟨⟨Z496,Z3868,Z496,Z496⟩,Z1217,Z2052,(R u63 Z2823 63)⟩,⟨⟨Z715,Z3953,Z715,Z715⟩,Z1496,(R u101 Z2307 101),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3447,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z904,Z4068,Z904,Z904⟩,(R u101 (R u65 Z1698 65) 101),(R Z2460 u64 64)⟩,⟨⟨(R Z323 u5 5),Z3718,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u85 Z1103 85),Z4155,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u37 Z1913 37),Z2682⟩,⟨⟨Z519,Z3896,Z519,Z519⟩,(R u57 Z1245 57),(R u121 Z2102 121),(R Z2881 u64 64)⟩,⟨⟨(R Z772 u75 75),Z3972,(R Z772 u75 75),(R Z772 u75 75)⟩,Z1521,Z2343,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3515,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z943,Z4087,Z943,Z943⟩,Z1758,(R u121 Z2516 121)⟩,⟨⟨Z401,Z3763,Z401,Z401⟩,(R u21 Z1141 21),(R u37 Z1962 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R (R (R Z614 u75 75) u92 92) u108 108),(R Z3915 u60 60),(R (R (R Z614 u75 75) u92 92) u108 108),(R (R (R Z614 u75 75) u92 92) u108 108)⟩,Z1313,(R (R Z2164 u108 108) u122 122),(R u57 Z2914 57)⟩,⟨⟨Z788,Z3992,Z788,Z788⟩,Z1546,Z2367,(R (R u63 Z3232 63) u64 64)⟩⟩,⟨⟨⟨Z172,Z3596,Z172,Z172⟩,⟨(R u28 Z994 28),Z4118,(R u28 Z994 28),(R u28 Z994 28)⟩,(R u100 Z1847 100),(R Z2593 u122 122)⟩,⟨⟨Z466,Z3820,Z466,Z466⟩,Z1182,Z2019,Z2793⟩,⟨⟨(R Z665 u69 69),Z3934,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u28 Z1411 28),Z2196,(R u121 Z2941 121)⟩,⟨⟨Z810,(R Z4012 u60 60),Z810,Z810⟩,Z1587,(R u63 Z2385 63),(R Z3311 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3353,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4039,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1648,(R Z2431 u127 127)⟩,⟨⟨(R Z270 u5 5),Z3665,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u85 Z1064 85),Z4141,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u101 Z1894 101),Z2648⟩,⟨⟨Z500,Z3876,Z500,Z500⟩,Z1222,(R u100 Z2056 100),Z2838⟩,⟨⟨Z724,Z3957,Z724,Z724⟩,Z1506,(R u101 Z2317 101),(R u63 (R u57 Z3106 57) 63)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3458,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z923,Z4072,Z923,Z923⟩,Z1729,Z2471⟩,⟨⟨Z334,Z3724,Z334,Z334⟩,⟨(R u85 Z1107 85),Z4159,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u101 Z1934 101),Z2686⟩,⟨⟨(R Z533 u27 27),Z3900,(R Z533 u27 27),(R Z533 u27 27)⟩,(R u121 Z1268 121),Z2118,Z2887⟩,⟨⟨(R Z776 u75 75),Z3976,(R Z776 u75 75),(R Z776 u75 75)⟩,Z1532,Z2347,Z3186⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3524,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z968,Z4093,Z968,Z968⟩,Z1785,Z2560⟩,⟨⟨Z405,Z3776,Z405,Z405⟩,(R u21 Z1145 21),(R u37 Z1974 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z618,Z3920,Z618,Z618⟩,(R (R Z1338 u92 92) u122 122),(R (R Z2169 u108 108) u122 122),(R u57 Z2919 57)⟩,⟨⟨Z792,Z3998,Z792,Z792⟩,Z1553,Z2371,(R (R u63 Z3236 63) u64 64)⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3609,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1019,Z4122,Z1019,Z1019⟩,(R u100 Z1856 100),Z2616⟩,⟨⟨Z473,Z3827,Z473,Z473⟩,Z1193,Z2027,Z2797⟩,⟨⟨Z671,Z3938,Z671,Z671⟩,(R u21 Z1452 21),(R (R (R Z2221 u75 75) u108 108) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z814,Z4019,Z814,Z814⟩,Z1606,(R u63 Z2390 63),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3403,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4043,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R Z1657 u92 92),Z2435⟩,⟨⟨Z290,Z3689,Z290,Z290⟩,⟨(R u85 Z1073 85),(R Z4145 u60 60),(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u101 Z1901 101),(R (R Z2672 u36 36) u60 60)⟩,⟨⟨Z504,Z3880,Z504,Z504⟩,Z1226,(R u57 Z2067 57),(R Z2856 u127 127)⟩,⟨⟨Z736,Z3962,Z736,Z736⟩,Z1512,Z2332,(R u63 (R u57 Z3118 57) 63)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3488,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z927,(R Z4076 u60 60),Z927,Z927⟩,(R Z1735 u36 36),(R Z2482 u108 108)⟩,⟨⟨(R Z349 u69 69),Z3739,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1111 85),(R u101 Z1939 101),(R u100 Z2690 100)⟩,⟨⟨(R u28 Z571 28),Z3905,(R u28 Z571 28),(R u28 Z571 28)⟩,(R u121 Z1280 121),Z2139,Z2900⟩,⟨⟨Z780,Z3981,Z780,Z780⟩,Z1538,Z2354,Z3200⟩⟩,⟨⟨⟨Z141,Z3557,Z141,Z141⟩,⟨Z972,(R Z4097 u60 60),Z972,Z972⟩,(R u100 Z1797 100),Z2571⟩,⟨⟨(R u65 Z437 65),Z3783,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1159 85),(R u101 Z1995 101),Z2766⟩,⟨⟨(R Z639 u5 5),Z3925,(R Z639 u5 5),(R Z639 u5 5)⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2174,(R u57 Z2924 57)⟩,⟨⟨Z796,Z4002,Z796,Z796⟩,(R u63 Z1563 63),Z2375,Z3303⟩⟩,⟨⟨⟨Z181,Z3615,Z181,Z181⟩,⟨Z1027,Z4127,Z1027,Z1027⟩,(R (R u100 Z1866 100) u108 108),Z2620⟩,⟨⟨Z478,Z3831,Z478,Z478⟩,Z1200,(R u100 Z2043 100),Z2803⟩,⟨⟨Z693,Z3943,Z693,Z693⟩,(R u21 Z1467 21),Z2230,(R u57 Z2954 57)⟩,⟨⟨Z818,Z4024,Z818,Z818⟩,(R u28 Z1611 28),Z2395,Z3319⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3432,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z898,(R Z4047 u60 60),Z898,Z898⟩,(R u37 (R u1 Z1672 1) 37),(R Z2456 u64 64)⟩,⟨⟨Z300,Z3712,Z300,Z300⟩,⟨(R u21 Z1078 21),Z4150,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R u37 Z1907 37),Z2678⟩,⟨⟨Z508,Z3884,Z508,Z508⟩,Z1231,(R u57 Z2080 57),Z2865⟩,⟨⟨Z753,Z3967,Z753,Z753⟩,Z1517,Z2339,(R Z3155 u127 127)⟩⟩,⟨⟨⟨Z87,Z3506,Z87,Z87⟩,⟨Z932,Z4083,Z932,Z932⟩,(R u100 Z1753 100),(R Z2486 u108 108)⟩,⟨⟨Z369,Z3758,Z369,Z369⟩,(R u21 Z1130 21),Z1958,Z2695⟩,⟨⟨Z587,Z3910,Z587,Z587⟩,Z1296,Z2143,Z2908⟩,⟨⟨Z784,Z3987,Z784,Z784⟩,Z1542,Z2361,(R Z3207 u122 122)⟩⟩,⟨⟨⟨Z155,Z3568,Z155,Z155⟩,⟨Z985,Z4114,Z985,Z985⟩,(R u100 Z1801 100),(R Z2588 u122 122)⟩,⟨⟨Z459,Z3789,Z459,Z459⟩,(R u85 Z1169 85),(R u101 Z1999 101),Z2771⟩,⟨⟨Z648,Z3930,Z648,Z648⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2192,(R u57 Z2928 57)⟩,⟨⟨Z806,Z4008,Z806,Z806⟩,(R u91 Z1580 91),Z2380,Z3307⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3632,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1038,Z4131,Z1038,Z1038⟩,(R (R u100 Z1870 100) u108 108),Z2632⟩,⟨⟨Z489,Z3840,Z489,Z489⟩,Z1213,(R u100 Z2048 100),Z2812⟩,⟨⟨Z701,Z3948,Z701,Z701⟩,(R u85 Z1482 85),(R u37 Z2291 37),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z822,Z4028,Z822,Z822⟩,Z1634,Z2409,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3337,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z830,Z4035,Z830,Z830⟩,Z1642,Z2421⟩,⟨⟨Z261,Z3651,Z261,Z261⟩,⟨(R u85 Z1060 85),Z4137,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u101 Z1890 101),(R Z2645 u123 123)⟩,⟨⟨Z497,Z3873,Z497,Z497⟩,Z1219,Z2053,(R u63 Z2824 63)⟩,⟨⟨Z720,Z3954,Z720,Z720⟩,Z1500,(R u101 Z2311 101),(R (R (R Z3103 u92 92) u108 108) u123 123)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3451,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z920,Z4069,Z920,Z920⟩,(R u101 (R u65 Z1703 65) 101),(R Z2461 u64 64)⟩,⟨⟨Z331,Z3719,Z331,Z331⟩,⟨(R u85 Z1104 85),(R Z4156 u60 60),(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u37 Z1915 37),(R u100 Z2683 100)⟩,⟨⟨Z521,Z3897,Z521,Z521⟩,(R u57 Z1254 57),(R u121 Z2106 121),(R Z2883 u64 64)⟩,⟨⟨(R Z773 u75 75),Z3973,(R Z773 u75 75),(R Z773 u75 75)⟩,Z1527,Z2344,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3517,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z946,Z4088,Z946,Z946⟩,Z1763,Z2537⟩,⟨⟨Z402,Z3764,Z402,Z402⟩,(R u21 Z1142 21),(R u37 Z1969 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R (R (R Z615 u75 75) u92 92) u108 108),Z3916,(R (R (R Z615 u75 75) u92 92) u108 108),(R (R (R Z615 u75 75) u92 92) u108 108)⟩,Z1331,(R (R Z2166 u108 108) u122 122),(R u57 Z2915 57)⟩,⟨⟨Z789,Z3995,Z789,Z789⟩,Z1547,Z2368,(R (R u63 Z3233 63) u64 64)⟩⟩,⟨⟨⟨Z173,Z3598,Z173,Z173⟩,⟨(R u28 Z1007 28),Z4119,(R u28 Z1007 28),(R u28 Z1007 28)⟩,(R u100 Z1848 100),Z2594⟩,⟨⟨Z469,Z3823,Z469,Z469⟩,Z1187,Z2020,Z2794⟩,⟨⟨(R Z668 u69 69),Z3935,(R Z668 u69 69),(R Z668 u69 69)⟩,(R (R u28 (R Z1419 u27 27) 28) u60 60),(R (R Z2217 u108 108) u123 123),(R u121 Z2942 121)⟩,⟨⟨Z811,Z4013,Z811,Z811⟩,(R u91 Z1591 91),Z2387,(R Z3312 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3380,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4040,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R Z1653 u92 92),(R Z2432 u127 127)⟩,⟨⟨Z284,Z3666,Z284,Z284⟩,⟨(R u85 Z1066 85),Z4142,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u101 Z1895 101),Z2651⟩,⟨⟨Z501,Z3877,Z501,Z501⟩,Z1223,Z2057,Z2839⟩,⟨⟨Z725,(R Z3958 u60 60),Z725,Z725⟩,Z1507,Z2325,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3460,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z924,Z4073,Z924,Z924⟩,Z1731,Z2476⟩,⟨⟨Z335,Z3733,Z335,Z335⟩,⟨(R u85 Z1108 85),(R Z4162 u60 60),(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u101 Z1936 101),(R u100 Z2687 100)⟩,⟨⟨Z565,Z3901,Z565,Z565⟩,(R u121 Z1271 121),Z2128,Z2888⟩,⟨⟨Z777,Z3977,Z777,Z777⟩,Z1533,Z2348,Z3187⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3525,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z969,Z4094,Z969,Z969⟩,(R Z1787 u36 36),Z2562⟩,⟨⟨Z406,Z3778,Z406,Z406⟩,Z1154,(R u101 Z1985 101),Z2753⟩,⟨⟨Z619,Z3921,Z619,Z619⟩,(R Z1339 u122 122),Z2170,(R u57 Z2921 57)⟩,⟨⟨Z793,Z3999,Z793,Z793⟩,(R u63 Z1557 63),Z2372,(R u63 Z3237 63)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3611,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1021,Z4124,Z1021,Z1021⟩,(R u100 Z1860 100),Z2617⟩,⟨⟨Z474,Z3828,Z474,Z474⟩,Z1195,Z2031,Z2798⟩,⟨⟨Z679,Z3940,Z679,Z679⟩,(R u21 Z1455 21),(R (R Z2222 u75 75) u123 123),(R u57 Z2951 57)⟩,⟨⟨Z815,Z4020,Z815,Z815⟩,(R u28 Z1607 28),Z2391,Z3316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3410,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4044,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R Z1658 u92 92),Z2437⟩,⟨⟨Z293,Z3707,Z293,Z293⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4146,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u101 (R Z1904 u69 69) 101),Z2675⟩,⟨⟨Z505,Z3881,Z505,Z505⟩,Z1227,(R u57 Z2070 57),(R Z2858 u127 127)⟩,⟨⟨Z746,Z3963,Z746,Z746⟩,Z1513,Z2333,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3491,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z928,Z4077,Z928,Z928⟩,(R u100 Z1749 100),(R Z2483 u108 108)⟩,⟨⟨(R Z350 u69 69),Z3742,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1112 85),(R u101 Z1940 101),Z2691⟩,⟨⟨(R u28 Z573 28),Z3907,(R u28 Z573 28),(R u28 Z573 28)⟩,Z1288,Z2140,Z2901⟩,⟨⟨Z781,Z3982,Z781,Z781⟩,Z1539,Z2356,Z3204⟩⟩,⟨⟨⟨Z146,Z3563,Z146,Z146⟩,⟨(R u91 Z979 91),(R Z4098 u60 60),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u100 Z1798 100),Z2580⟩,⟨⟨(R u65 Z440 65),Z3784,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1166 85),(R u101 Z1996 101),Z2767⟩,⟨⟨(R Z644 u5 5),Z3926,(R Z644 u5 5),(R Z644 u5 5)⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2175,(R u57 Z2925 57)⟩,⟨⟨Z797,Z4003,Z797,Z797⟩,(R u63 Z1569 63),Z2377,Z3304⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3618,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1031,Z4128,Z1031,Z1031⟩,(R u100 Z1867 100),Z2624⟩,⟨⟨Z479,Z3833,Z479,Z479⟩,Z1201,(R u100 Z2044 100),Z2804⟩,⟨⟨Z694,Z3944,Z694,Z694⟩,Z1470,Z2236,(R u57 Z2955 57)⟩,⟨⟨Z819,Z4025,Z819,Z819⟩,(R u28 Z1617 28),(R u63 Z2398 63),Z3321⟩⟩⟩,⟨⟨⟨⟨Z35,Z3433,Z35,Z35⟩,⟨Z899,Z4048,Z899,Z899⟩,(R u37 (R u1 Z1677 1) 37),Z2457⟩,⟨⟨Z305,Z3713,Z305,Z305⟩,⟨(R u21 Z1079 21),(R Z4151 u60 60),(R u21 Z1079 21),(R u21 Z1079 21)⟩,(R u37 Z1909 37),(R u100 Z2679 100)⟩,⟨⟨Z510,Z3885,Z510,Z510⟩,Z1232,(R u121 Z2093 121),Z2869⟩,⟨⟨Z760,Z3968,Z760,Z760⟩,Z1518,Z2340,Z3158⟩⟩,⟨⟨⟨Z88,Z3508,Z88,Z88⟩,⟨Z933,Z4084,Z933,Z933⟩,(R u100 Z1754 100),(R Z2487 u108 108)⟩,⟨⟨Z379,Z3759,Z379,Z379⟩,(R u21 Z1131 21),(R u37 Z1959 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z602,Z3911,Z602,Z602⟩,(R u28 Z1299 28),Z2150,Z2909⟩,⟨⟨Z785,Z3988,Z785,Z785⟩,Z1543,Z2362,(R Z3209 u122 122)⟩⟩,⟨⟨⟨Z158,Z3569,Z158,Z158⟩,⟨Z989,Z4115,Z989,Z989⟩,Z1810,(R Z2589 u122 122)⟩,⟨⟨Z462,Z3791,Z462,Z462⟩,(R u85 Z1170 85),(R u101 Z2000 101),Z2790⟩,⟨⟨Z650,Z3931,Z650,Z650⟩,(R u28 Z1405 28),Z2193,(R u57 Z2929 57)⟩,⟨⟨Z807,Z4009,Z807,Z807⟩,Z1582,Z2381,Z3308⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3635,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1039 u92 92),Z4133,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u37 Z1873 37),Z2636⟩,⟨⟨Z491,Z3854,Z491,Z491⟩,Z1214,(R u100 Z2049 100),Z2813⟩,⟨⟨Z708,Z3950,Z708,Z708⟩,(R u85 Z1484 85),(R u37 Z2296 37),(R u57 Z3013 57)⟩,⟨⟨Z823,Z4029,Z823,Z823⟩,Z1635,Z2412,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3339,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4036,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1646,Z2426⟩,⟨⟨Z262,Z3661,Z262,Z262⟩,⟨(R u85 Z1061 85),(R Z4138 u60 60),(R u85 Z1061 85),(R u85 Z1061 85)⟩,(R u101 Z1891 101),(R Z2646 u123 123)⟩,⟨⟨Z498,Z3874,Z498,Z498⟩,Z1220,(R u100 Z2054 100),(R u63 Z2826 63)⟩,⟨⟨Z721,Z3955,Z721,Z721⟩,Z1501,(R u101 Z2313 101),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3452,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z921,Z4070,Z921,Z921⟩,(R u101 (R u65 Z1704 65) 101),Z2465⟩,⟨⟨Z332,Z3721,Z332,Z332⟩,⟨(R u85 Z1105 85),(R Z4157 u60 60),(R u85 Z1105 85),(R u85 Z1105 85)⟩,(R u101 Z1932 101),Z2684⟩,⟨⟨Z525,Z3898,Z525,Z525⟩,(R Z1256 u27 27),(R u121 Z2109 121),(R Z2884 u64 64)⟩,⟨⟨Z774,Z3974,Z774,Z774⟩,Z1529,Z2345,Z3183⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3519,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z957 u27 27),Z4089,(R Z957 u27 27),(R Z957 u27 27)⟩,Z1765,Z2541⟩,⟨⟨Z403,Z3769,Z403,Z403⟩,(R u21 Z1143 21),(R u37 Z1970 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R (R (R Z616 u75 75) u92 92) u108 108),Z3918,(R (R (R Z616 u75 75) u92 92) u108 108),(R (R (R Z616 u75 75) u92 92) u108 108)⟩,(R (R Z1336 u92 92) u122 122),(R (R Z2167 u108 108) u122 122),(R u57 Z2917 57)⟩,⟨⟨Z790,Z3996,Z790,Z790⟩,Z1550,Z2369,(R (R u63 Z3234 63) u64 64)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3604,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1012,Z4120,Z1012,Z1012⟩,(R u100 Z1851 100),Z2606⟩,⟨⟨Z471,Z3825,Z471,Z471⟩,Z1189,Z2025,Z2795⟩,⟨⟨(R Z669 u69 69),Z3936,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1447,(R (R (R Z2219 u75 75) u108 108) u123 123),(R u121 Z2943 121)⟩,⟨⟨Z812,Z4014,Z812,Z812⟩,(R u91 Z1596 91),(R u63 Z2388 63),(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3388,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4041,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R Z1654 u92 92),(R Z2433 u127 127)⟩,⟨⟨Z287,Z3668,Z287,Z287⟩,⟨(R u85 Z1068 85),Z4143,(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R u101 Z1896 101),Z2654⟩,⟨⟨Z502,Z3878,Z502,Z502⟩,Z1224,Z2061,Z2842⟩,⟨⟨Z730,Z3959,Z730,Z730⟩,Z1510,Z2329,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3463,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z925,Z4074,Z925,Z925⟩,Z1732,Z2477⟩,⟨⟨Z344,Z3735,Z344,Z344⟩,⟨(R u85 Z1109 85),Z4163,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u101 Z1937 101),Z2688⟩,⟨⟨Z566,Z3903,Z566,Z566⟩,(R u121 (R u91 Z1274 91) 121),Z2132,Z2896⟩,⟨⟨Z778,(R Z3978 u60 60),Z778,Z778⟩,Z1536,Z2349,Z3198⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3539,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z970 91),Z4095,(R u91 Z970 91),(R u91 Z970 91)⟩,(R Z1788 u36 36),Z2563⟩,⟨⟨(R u1 Z408 1),Z3780,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1156 85),(R u101 Z1986 101),Z2764⟩,⟨⟨Z621,Z3922,Z621,Z621⟩,(R (R Z1340 u92 92) u122 122),Z2171,(R u57 Z2922 57)⟩,⟨⟨Z794,Z4000,Z794,Z794⟩,Z1561,Z2373,Z3301⟩⟩,⟨⟨⟨Z178,Z3613,Z178,Z178⟩,⟨Z1022,Z4125,Z1022,Z1022⟩,(R u100 Z1863 100),Z2618⟩,⟨⟨Z475,Z3829,Z475,Z475⟩,Z1197,(R Z2034 u36 36),Z2799⟩,⟨⟨Z681,Z3941,Z681,Z681⟩,(R u21 Z1458 21),Z2224,(R u57 Z2952 57)⟩,⟨⟨Z816,Z4021,Z816,Z816⟩,Z1608,(R u63 Z2392 63),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3424,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z883,Z4045,Z883,Z883⟩,Z1659,Z2446⟩,⟨⟨(R Z295 u69 69),Z3708,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1076,Z4148,Z1076,Z1076⟩,Z1905,(R u100 Z2676 100)⟩,⟨⟨Z506,Z3882,Z506,Z506⟩,Z1228,(R u57 Z2074 57),Z2859⟩,⟨⟨Z747,Z3964,Z747,Z747⟩,Z1515,Z2335,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3500,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z929,Z4081,Z929,Z929⟩,(R u100 Z1750 100),(R Z2484 u108 108)⟩,⟨⟨(R Z352 u69 69),Z3746,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1128,(R u101 Z1941 101),(R u100 Z2692 100)⟩,⟨⟨(R u28 Z579 28),Z3908,(R u28 Z579 28),(R u28 Z579 28)⟩,(R u28 Z1289 28),Z2141,Z2906⟩,⟨⟨Z782,Z3983,Z782,Z782⟩,Z1540,Z2358,(R Z3205 u122 122)⟩⟩,⟨⟨⟨Z149,Z3564,Z149,Z149⟩,⟨(R u91 Z980 91),Z4099,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u100 Z1799 100),Z2583⟩,⟨⟨(R u65 Z441 65),Z3786,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1167 85),(R u101 Z1997 101),Z2768⟩,⟨⟨Z645,Z3927,Z645,Z645⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2179,(R u57 Z2926 57)⟩,⟨⟨Z804,Z4006,Z804,Z804⟩,(R u63 Z1573 63),Z2378,Z3305⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3619,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1036 u92 92),Z4129,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R (R u100 Z1868 100) u108 108),Z2627⟩,⟨⟨Z486,Z3835,Z486,Z486⟩,Z1202,Z2045,Z2806⟩,⟨⟨Z697,Z3946,Z697,Z697⟩,(R u85 Z1475 85),Z2276,(R u57 Z2956 57)⟩,⟨⟨Z820,Z4026,Z820,Z820⟩,(R u28 Z1618 28),(R u63 Z2399 63),Z3322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3439,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z901,Z4065,Z901,Z901⟩,(R u37 (R u1 Z1678 1) 37),(R Z2458 u64 64)⟩,⟨⟨Z308,Z3715,Z308,Z308⟩,⟨(R u21 Z1080 21),Z4152,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u37 Z1910 37),Z2680⟩,⟨⟨Z511,Z3886,Z511,Z511⟩,Z1235,(R u121 Z2096 121),Z2875⟩,⟨⟨Z766,Z3970,Z766,Z766⟩,Z1519,Z2341,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3509,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z934,Z4085,Z934,Z934⟩,Z1755,(R u57 Z2490 57)⟩,⟨⟨Z399,Z3761,Z399,Z399⟩,(R u21 Z1133 21),(R u37 Z1960 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R (R Z612 u75 75) u92 92),Z3913,(R (R Z612 u75 75) u92 92),(R (R Z612 u75 75) u92 92)⟩,(R u28 Z1300 28),Z2152,Z2910⟩,⟨⟨Z786,Z3990,Z786,Z786⟩,Z1544,Z2365,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3570,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z990,Z4116,Z990,Z990⟩,Z1811,(R Z2591 u122 122)⟩,⟨⟨Z463,Z3792,Z463,Z463⟩,(R u85 Z1171 85),Z2009,Z2791⟩,⟨⟨Z651,Z3932,Z651,Z651⟩,(R u28 Z1406 28),Z2194,(R u121 Z2939 121)⟩,⟨⟨Z808,Z4010,Z808,Z808⟩,(R u91 Z1584 91),Z2382,Z3309⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3641,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1040 u92 92),Z4134,(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u37 Z1879 37),(R Z2641 u123 123)⟩,⟨⟨Z492,Z3861,Z492,Z492⟩,Z1215,(R u100 Z2050 100),(R u63 Z2814 63)⟩,⟨⟨Z710,Z3951,Z710,Z710⟩,(R u85 Z1487 85),Z2299,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z825,Z4030,Z825,Z825⟩,Z1636,Z2413,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3341,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4037,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1647,(R Z2429 u127 127)⟩,⟨⟨Z264,Z3663,Z264,Z264⟩,⟨(R u85 Z1062 85),Z4139,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u101 Z1892 101),Z2647⟩,⟨⟨Z499,Z3875,Z499,Z499⟩,Z1221,(R u100 Z2055 100),Z2829⟩,⟨⟨Z723,Z3956,Z723,Z723⟩,Z1504,(R u101 Z2316 101),Z3105⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3454,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z922,Z4071,Z922,Z922⟩,Z1712,Z2469⟩,⟨⟨Z333,Z3722,Z333,Z333⟩,⟨(R u85 Z1106 85),Z4158,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u101 Z1933 101),(R u100 Z2685 100)⟩,⟨⟨Z530,Z3899,Z530,Z530⟩,(R u121 (R u91 Z1265 91) 121),Z2117,(R Z2885 u64 64)⟩,⟨⟨(R Z775 u75 75),Z3975,(R Z775 u75 75),(R Z775 u75 75)⟩,Z1530,Z2346,(R Z3184 u64 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3521,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z967 91),Z4092,(R u91 Z967 91),(R u91 Z967 91)⟩,Z1782,Z2553⟩,⟨⟨Z404,Z3775,Z404,Z404⟩,(R u21 Z1144 21),(R u37 Z1972 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z3919,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,(R (R Z1337 u92 92) u122 122),(R Z2168 u122 122),(R u57 Z2918 57)⟩,⟨⟨Z791,Z3997,Z791,Z791⟩,Z1551,Z2370,(R (R u63 Z3235 63) u64 64)⟩⟩,⟨⟨⟨Z175,Z3608,Z175,Z175⟩,⟨Z1018,(R Z4121 u60 60),Z1018,Z1018⟩,(R u100 Z1854 100),Z2615⟩,⟨⟨Z472,Z3826,Z472,Z472⟩,Z1191,Z2026,Z2796⟩,⟨⟨(R Z670 u69 69),(R Z3937 u60 60),(R Z670 u69 69),(R Z670 u69 69)⟩,(R u21 Z1449 21),(R (R (R Z2220 u75 75) u108 108) u123 123),(R u121 Z2944 121)⟩,⟨⟨Z813,Z4017,Z813,Z813⟩,(R Z1603 u127 127),Z2389,(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3394,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4042,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R Z1655 u92 92),(R Z2434 u127 127)⟩,⟨⟨Z288,Z3670,Z288,Z288⟩,⟨(R u85 Z1069 85),Z4144,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u101 Z1898 101),Z2660⟩,⟨⟨Z503,Z3879,Z503,Z503⟩,Z1225,Z2064,(R Z2854 u127 127)⟩,⟨⟨Z735,Z3961,Z735,Z735⟩,Z1511,Z2330,(R u63 (R u57 Z3117 57) 63)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3467,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z926,Z4075,Z926,Z926⟩,(R Z1734 u36 36),Z2481⟩,⟨⟨Z346,Z3737,Z346,Z346⟩,⟨(R u85 Z1110 85),(R Z4165 u60 60),(R u85 Z1110 85),(R u85 Z1110 85)⟩,(R u101 Z1938 101),(R u100 Z2689 100)⟩,⟨⟨(R u28 Z568 28),Z3904,(R u28 Z568 28),(R u28 Z568 28)⟩,(R u121 (R u91 Z1277 91) 121),Z2138,Z2899⟩,⟨⟨Z779,Z3979,Z779,Z779⟩,Z1537,Z2351,Z3199⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3550,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u91 Z971 91),Z4096,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u100 Z1796 100),Z2565⟩,⟨⟨Z429,Z3782,Z429,Z429⟩,(R u85 Z1157 85),(R u101 Z1987 101),Z2765⟩,⟨⟨Z622,Z3923,Z622,Z622⟩,(R u91 Z1378 91),Z2172,(R u57 Z2923 57)⟩,⟨⟨Z795,Z4001,Z795,Z795⟩,(R u63 Z1562 63),Z2374,Z3302⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3614,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1025,Z4126,Z1025,Z1025⟩,(R (R u100 Z1865 100) u108 108),Z2619⟩,⟨⟨Z477,Z3830,Z477,Z477⟩,Z1199,(R u100 Z2042 100),Z2802⟩,⟨⟨Z692,Z3942,Z692,Z692⟩,(R u21 Z1461 21),Z2227,(R u57 Z2953 57)⟩,⟨⟨Z817,Z4023,Z817,Z817⟩,Z1609,(R u63 Z2394 63),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3430,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z896,Z4046,Z896,Z896⟩,(R u37 (R u1 Z1666 1) 37),Z2450⟩,⟨⟨(R Z298 u69 69),Z3710,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u21 Z1077 21),Z4149,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u37 Z1906 37),Z2677⟩,⟨⟨Z507,Z3883,Z507,Z507⟩,Z1230,(R u57 Z2076 57),Z2862⟩,⟨⟨Z749,Z3966,Z749,Z749⟩,Z1516,Z2336,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3501,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z930,Z4082,Z930,Z930⟩,(R u100 Z1752 100),Z2485⟩,⟨⟨Z353,Z3756,Z353,Z353⟩,Z1129,Z1957,(R u100 Z2693 100)⟩,⟨⟨(R u28 Z585 28),Z3909,(R u28 Z585 28),(R u28 Z585 28)⟩,(R u28 Z1290 28),Z2142,Z2907⟩,⟨⟨Z783,Z3984,Z783,Z783⟩,Z1541,Z2359,(R Z3206 u122 122)⟩⟩,⟨⟨⟨Z152,Z3566,Z152,Z152⟩,⟨(R u91 Z982 91),Z4100,(R u91 Z982 91),(R u91 Z982 91)⟩,(R u100 Z1800 100),Z2586⟩,⟨⟨(R Z455 u75 75),Z3787,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u85 Z1168 85),(R u101 Z1998 101),Z2770⟩,⟨⟨Z647,Z3929,Z647,Z647⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2191,(R u57 Z2927 57)⟩,⟨⟨Z805,Z4007,Z805,Z805⟩,(R Z1574 u27 27),Z2379,Z3306⟩⟩,⟨⟨⟨Z184,Z3620,Z184,Z184⟩,⟨(R Z1037 u92 92),(R Z4130 u60 60),(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R (R u100 Z1869 100) u108 108),Z2630⟩,⟨⟨Z488,Z3839,Z488,Z488⟩,Z1205,Z2046,(R u63 Z2811 63)⟩,⟨⟨Z698,Z3947,Z698,Z698⟩,(R u85 Z1481 85),(R u37 Z2281 37),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z821,Z4027,Z821,Z821⟩,(R Z1630 u64 64),(R u63 Z2401 63),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3446,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z903,Z4066,Z903,Z903⟩,(R u101 (R u65 Z1692 65) 101),(R Z2459 u64 64)⟩,⟨⟨Z309,Z3716,Z309,Z309⟩,⟨(R u21 Z1082 21),Z4154,(R u21 Z1082 21),(R u21 Z1082 21)⟩,(R u37 Z1911 37),(R u100 Z2681 100)⟩,⟨⟨Z516,Z3895,Z516,Z516⟩,(R u57 Z1242 57),(R u121 Z2100 121),(R Z2880 u64 64)⟩,⟨⟨(R Z771 u75 75),Z3971,(R Z771 u75 75),(R Z771 u75 75)⟩,Z1520,Z2342,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3510,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z936,Z4086,Z936,Z936⟩,Z1757,Z2511⟩,⟨⟨Z400,Z3762,Z400,Z400⟩,(R u21 Z1140 21),(R u37 Z1961 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R (R Z613 u75 75) u108 108),Z3914,(R (R Z613 u75 75) u108 108),(R (R Z613 u75 75) u108 108)⟩,(R u28 Z1302 28),Z2161,Z2911⟩,⟨⟨Z787,Z3991,Z787,Z787⟩,Z1545,Z2366,(R u63 Z3226 63)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3587,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u28 Z991 28),Z4117,(R u28 Z991 28),(R u28 Z991 28)⟩,Z1817,(R Z2592 u122 122)⟩,⟨⟨Z465,Z3794,Z465,Z465⟩,Z1180,Z2011,Z2792⟩,⟨⟨Z656,Z3933,Z656,Z656⟩,(R u28 Z1408 28),Z2195,(R u121 Z2940 121)⟩,⟨⟨Z809,(R Z4011 u60 60),Z809,Z809⟩,(R u91 Z1585 91),Z2383,Z3310⟩⟩,⟨⟨⟨Z188,Z3644,Z188,Z188⟩,⟨(R Z1041 u92 92),Z4135,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u37 (R Z1888 u5 5) 37),(R Z2642 u123 123)⟩,⟨⟨Z495,Z3866,Z495,Z495⟩,Z1216,Z2051,(R u63 Z2815 63)⟩,⟨⟨Z712,Z3952,Z712,Z712⟩,(R u85 Z1488 85),(R u101 Z2304 101),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z826,(R Z4031 u60 60),Z826,Z826⟩,Z1640,Z2415,Z3331⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
