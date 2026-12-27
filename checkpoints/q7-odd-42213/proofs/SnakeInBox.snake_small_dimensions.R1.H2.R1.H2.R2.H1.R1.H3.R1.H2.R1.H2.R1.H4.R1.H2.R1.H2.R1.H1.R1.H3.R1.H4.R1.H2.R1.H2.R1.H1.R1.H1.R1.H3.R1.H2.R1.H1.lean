import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2652102 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 57349) (lf 57349)) (lf 55528088969221) (lf 55531042021381) (lf 136904835899561)) (node (node (lf 6198790635083801870468) (lf 10201333784) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288703013) (lf 14832738501) (lf 8121131061)) (node (node (lf 86321931657349) (lf 116560312827956) (lf 86321931657349) (lf 86321931657349)) (lf 12550856883) (lf 53332287348761) (lf 1024065)) (node (node (lf 1269787) (lf 126459138850916) (lf 1269787) (lf 1269787)) (lf 33539064504349) (lf 122610177982622) (lf 3260715))) (node (node (node (lf 4630585349) (lf 3506535) (lf 4630585349) (lf 4630585349)) (lf 30239724216359) (lf 15503843527) (lf 16980484325)) (node (node (lf 96217938927759) (lf 125354795368476) (lf 96217938927759) (lf 96217938927759)) (lf 1433647) (lf 53331750412305) (lf 16712130791)) (node (node (lf 47830433718291) (lf 12214689846) (lf 47830433718291) (lf 47830433718291)) (lf 846776247694688404) (lf 6376104027) (lf 3416479)) (node (lf 33537319477269) (lf 106115557073053) (lf 57731139264549) (lf 3424567))) (node (node (node (lf 4764803079) (lf 3473785) (lf 4764803079) (lf 4764803079)) (lf 1035923583082487942) (lf 972891882010476680) (lf 15906709681)) (node (node (lf 1204243) (lf 136350046027806) (lf 1204243) (lf 1204243)) (lf 16040452239) (lf 14430134419) (lf 16712007896)) (node (node (lf 100615582834835) (lf 14228676692) (lf 100615582834835) (lf 100615582834835)) (lf 1107986125593821334) (lf 68725718605909) (lf 3375385)) (node (lf 86441664369572614550765582) (lf 4228309023) (lf 57731273252903) (lf 3260741))) (node (node (node (lf 22541129293829) (lf 117657408552976) (lf 22541129293829) (lf 22541129293829)) (lf 8560081976655523119240) (lf 1794243) (lf 679987)) (node (node (lf 29139004497941) (lf 105564391079976) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766673) (lf 52232641372183) (lf 139104127525053)) (node (node (lf 1253401) (lf 126458065109076) (lf 1253401) (lf 1253401)) (lf 66524279119913) (lf 995415378645057692) (lf 3178789)) (node (lf 53330676293661) (lf 106115624304816) (lf 66527500755045) (lf 3391829)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162467) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88255274414894044026257412) (lf 15369609413) (lf 1908905)) (node (node (lf 9887797121270329483268) (lf 15771828248) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3020201997) (lf 6375989319) (lf 7852433461)) (node (node (lf 117108257235077) (lf 126455917625396) (lf 117108257235077) (lf 117108257235077)) (lf 33538661720085) (lf 66526963769369) (lf 8389599329)) (node (node (lf 10404368998033204142098) (lf 138553766936676) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33538661785629) (lf 53332690051105) (lf 3408175))) (node (node (node (lf 4630814725) (lf 3342701) (lf 4630814725) (lf 4630814725)) (lf 56628540203047) (lf 15503777927) (lf 139104127590573)) (node (node (lf 113811198697607) (lf 138548935098396) (lf 113811198697607) (lf 113811198697607)) (lf 7449468967) (lf 1712273) (lf 16577781943)) (node (node (lf 30238247673863) (lf 12885450816) (lf 30238247673863) (lf 30238247673863)) (lf 31339772698647) (lf 6376087579) (lf 3178761)) (node (lf 85837127663781805736280084) (lf 139100905971885) (lf 107598678076773038304280612) (lf 3359035))) (node (node (node (lf 4765048839) (lf 3219847) (lf 4765048839) (lf 4765048839)) (lf 57727112241189) (lf 1044953874766004360) (lf 130857723101360)) (node (node (lf 5570256915) (lf 12214255651) (lf 5570256915) (lf 5570256915)) (lf 26941189333009) (lf 102762089264516544363790356) (lf 8389615675)) (node (node (lf 118208171548823) (lf 1597536) (lf 118208171548823) (lf 118208171548823)) (lf 31339772813353) (lf 53332555767837) (lf 3522841)) (node (lf 999903581552459918) (lf 106115691405471) (lf 108203214782563847118798918) (lf 3227975))) (node (node (node (lf 9740061023700435124228) (lf 136349106503696) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 385069) (lf 5436448837) (lf 2023635)) (node (node (lf 46732801155093) (lf 117659019165736) (lf 46732801155093) (lf 46732801155093)) (lf 11879653521) (lf 103367511405016791359471638) (lf 1139548160517701820)) (node (node (lf 84626873552489231146975240) (lf 138552693194836) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 66524279021593) (lf 6510338139) (lf 3326245)) (node (lf 87046201075363972919820312) (lf 12953567408) (lf 15638257893) (lf 3539285)))) (node (node (node (node (lf 1204359) (lf 3391845) (lf 1204359) (lf 1204359)) (lf 125906229469349) (lf 125908377247941) (lf 876643)) (node (node (lf 17043571204103) (lf 10469269532) (lf 17043571204103) (lf 17043571204103)) (lf 11879686309) (lf 14027448519) (lf 8121147479)) (node (node (lf 117110136348821) (lf 138550545711156) (lf 117110136348821) (lf 117110136348821)) (lf 93091568007182266614972436) (lf 16711885015) (lf 3187075)) (node (node (lf 120407194837147) (lf 138553901154406) (lf 120407194837147) (lf 120407194837147)) (lf 106115557187741) (lf 6510288929) (lf 3375413))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (lf 100617059377319) (lf 14027382981) (lf 7449927727)) (node (node (lf 44531361882121) (lf 105563719991326) (lf 44531361882121) (lf 44531361882121)) (lf 11879702695) (lf 5704933395) (lf 8121131113)) (node (node (lf 47830836371475) (lf 12885688384) (lf 47830836371475) (lf 47830836371475)) (lf 93696104730989123407855654) (lf 16846135515) (lf 3211535)) (node (lf 846763051944411276) (lf 1564735) (lf 128108474179749) (lf 3309885))) (node (node (node (lf 10134610055) (lf 3408255) (lf 10134610055) (lf 10134610055)) (lf 57727649128457) (lf 876635) (lf 958515)) (node (node (lf 12013707411) (lf 786467) (lf 12013707411) (lf 12013707411)) (lf 106114751783081) (lf 102762974726248130400518164) (lf 16980599003)) (node (node (lf 100615985488019) (lf 15436636262) (lf 100615985488019) (lf 100615985488019)) (lf 35737953558553) (lf 105181121531399715726917660) (lf 3440925)) (node (lf 18144022470673) (lf 105015911309471) (lf 128108608413863) (lf 3195211))) (node (node (node (lf 11342520455) (lf 10200834072) (lf 11342520455) (lf 11342520455)) (lf 10994736881380318609442) (lf 6241755205) (lf 2056371)) (node (node (lf 46732801122309) (lf 11275165736) (lf 46732801122309) (lf 46732801122309)) (lf 3959857203) (lf 9076798002144061571222) (lf 909407)) (node (node (lf 84628054252200188107210760) (lf 136353804124246) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 4228341811) (lf 6510338127) (lf 3326247)) (node (lf 319523) (lf 680003) (lf 1908967) (lf 3490135)))) (node (node (node (node (lf 1089541) (lf 3359079) (lf 1089541) (lf 1089541)) (lf 810742502202318980) (lf 56630687948871) (lf 1925347)) (node (node (lf 9961593105863934074886) (lf 105563585773596) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11611185293) (lf 16040714439) (lf 974903)) (node (node (lf 7822230220957683957892) (lf 117659958689846) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103915996881045) (lf 14564368537) (lf 3260675)) (node (node (lf 981886983818403986) (lf 16913358972) (lf 981886983818403986) (lf 981886983818403986)) (lf 139100906021021) (lf 106993846205060452603936802) (lf 3506485))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (lf 127005875364007) (lf 15638143173) (lf 16040911023)) (node (node (lf 792713258540826760) (lf 10603986974) (lf 792713258540826760) (lf 792713258540826760)) (lf 11745419407) (lf 14430150867) (lf 136905708339416)) (node (node (lf 47832446984199) (lf 15772155968) (lf 47832446984199) (lf 47832446984199)) (lf 93696104730988573316399126) (lf 14967070875) (lf 3490067)) (node (lf 1302559) (lf 34638576148511) (lf 1044961022799544484) (lf 3440961))) (node (node (node (lf 13356032135) (lf 92368640737296) (lf 13356032135) (lf 13356032135)) (lf 89464347826477860678582280) (lf 1925325) (lf 1007699)) (node (node (lf 46730922074131) (lf 16643981347) (lf 46730922074131) (lf 46730922074131)) (lf 12953460911) (lf 990909030104334484) (lf 8389369917)) (node (node (lf 118208171532423) (lf 16913031292) (lf 118208171532423) (lf 118208171532423)) (lf 66524279136281) (lf 139103053717709) (lf 3490079)) (node (lf 53328528793617) (lf 35738221944865) (lf 9076843046387410583718) (lf 3342667))) (node (node (node (lf 11342520453) (lf 105563317338136) (lf 11342520453) (lf 11342520453)) (lf 1532079) (lf 14027432133) (lf 1126035161941164210)) (node (node (lf 117108257235091) (lf 100067638165556) (lf 117108257235091) (lf 117108257235091)) (lf 92484965266054652776169490) (lf 53332287348821) (lf 7449862207)) (node (node (lf 118757524684948) (lf 876640) (lf 118757524684948) (lf 118757524684948)) (lf 12819341499) (lf 52232641437727) (lf 3522857)) (node (lf 29140078370853) (lf 1728707) (lf 16712016101) (lf 3277149))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 155653) (lf 155653)) (lf 55528894341157) (lf 11953868503918561476612) (lf 15638241449)) (node (node (lf 15944059559941) (lf 125354526933016) (lf 15944059559941) (lf 15944059559941)) (lf 4094042157) (lf 15906480325) (lf 8389566549)) (node (node (lf 99516339658901) (lf 117659824472116) (lf 99516339658901) (lf 99516339658901)) (lf 12550824083) (lf 66526426882073) (lf 991329)) (node (node (lf 17044376608787) (lf 15301697636) (lf 17044376608787) (lf 17044376608787)) (lf 35738221977645) (lf 122610177917086) (lf 3309867))) (node (node (node (lf 4630618117) (lf 3539303) (lf 4630618117) (lf 4630618117)) (lf 30239321546759) (lf 13893165191) (lf 15906676941)) (node (node (lf 113810124972175) (lf 126454307012636) (lf 113810124972175) (lf 113810124972175)) (lf 3288719399) (lf 1513254010252525584) (lf 16712130775)) (node (node (lf 17044108140551) (lf 15772074038) (lf 17044108140551) (lf 17044108140551)) (lf 103366241058964) (lf 8255152219) (lf 3514795)) (node (lf 51131384602653) (lf 139101174472877) (lf 55531981545509) (lf 3473719))) (node (node (node (lf 4764852231) (lf 3506553) (lf 4764852231) (lf 4764852231)) (lf 1035927981531652230) (lf 1044949476048404616) (lf 15906513073)) (node (node (lf 1543675923) (lf 138549069316126) (lf 1543675923) (lf 1543675923)) (lf 8781505959783715618958) (lf 1744981) (lf 2056315)) (node (node (lf 118207768879251) (lf 14362001475) (lf 118207768879251) (lf 118207768879251)) (lf 1107989974220062870) (lf 51133398294557) (lf 3408153)) (node (lf 855771350710796430) (lf 4228243487) (lf 61029808365639) (lf 3293509))) (node (node (node (lf 22541666164741) (lf 9664462864) (lf 22541666164741) (lf 22541666164741)) (lf 1044928033423917192) (lf 1925339) (lf 111830139851395718072385586)) (node (node (lf 46731190542357) (lf 11274838056) (lf 46731190542357) (lf 46731190542357)) (lf 12953460909) (lf 103367511432038939215151174) (lf 139105000063196)) (node (node (lf 18143619768341) (lf 14227955796) (lf 18143619768341) (lf 18143619768341)) (lf 66524279119897) (lf 1135028616763637916) (lf 3195173)) (node (lf 35736342700049) (lf 106115624304816) (lf 57731273498665) (lf 3424597)))) (node (node (node (node (lf 1106053) (lf 3309923) (lf 1106053) (lf 1106053)) (lf 99517413531813) (lf 15369674949) (lf 16712016041)) (node (node (lf 86321394720901) (lf 136349643374616) (lf 86321394720901) (lf 86321394720901)) (lf 4094009357) (lf 7449731143) (lf 2023543)) (node (node (lf 117110136316053) (lf 12080472116) (lf 117110136316053) (lf 117110136316053)) (lf 93089501971846011145191444) (lf 14564384981) (lf 8389402689)) (node (node (lf 10404369013426501148690) (lf 15435915366) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 68723570810909) (lf 6510338137) (lf 3178801))) (node (node (node (lf 10000343173) (lf 3211631) (lf 10000343173) (lf 10000343173)) (lf 56628540137479) (lf 127008023109831) (lf 9298226494919463764140)) (node (node (lf 113811198828687) (lf 92369580261406) (lf 113811198828687) (lf 113811198828687)) (lf 7449600047) (lf 1728595) (lf 16577650871)) (node (node (lf 47830433718279) (lf 13087801408) (lf 47830433718279) (lf 47830433718279)) (lf 30239992635415) (lf 8255135771) (lf 3326217)) (node (lf 85837127663781805736280076) (lf 139100905971869) (lf 107598678058756990325784612) (lf 3178813))) (node (node (node (lf 10134560903) (lf 3416479) (lf 10134560903) (lf 10134560903)) (lf 26940786663433) (lf 647245) (lf 130857454665904)) (node (node (lf 82814444134824463330082835) (lf 12885426211) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35737416605737) (lf 102762974726248130400632852) (lf 1007707)) (node (node (lf 100615582834823) (lf 15301640259) (lf 100615582834823) (lf 100615582834823)) (lf 31339772813337) (lf 68725718556749) (lf 3244315)) (node (lf 999903581552427150) (lf 106115691372719) (lf 108203214782563847118798886) (lf 3293511))) (node (node (node (lf 9731907719) (lf 138548129792016) (lf 9731907719) (lf 9731907719)) (lf 483373) (lf 6241787981) (lf 2023603)) (node (node (lf 29139004465157) (lf 11275075624) (lf 29139004465157) (lf 29139004465157)) (lf 12953460881) (lf 103367511432038939215052822) (lf 139104060407996)) (node (node (lf 84628054144109948558278664) (lf 14362083414) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 4228358203) (lf 53332690001999) (lf 3162407)) (node (lf 87046201075363972919820304) (lf 12953551024) (lf 136904835916005) (lf 3359063)))) (node (node (node (node (lf 1597575) (lf 3457381) (lf 1597575) (lf 1597575)) (lf 125905424130181) (lf 125908377182341) (lf 1007723)) (node (node (lf 25840603766799) (lf 92369446043676) (lf 25840603766799) (lf 25840603766799)) (lf 12685025453) (lf 14966989007) (lf 8121147447)) (node (node (lf 117110136283269) (lf 105565330604086) (lf 117110136283269) (lf 117110136283269)) (lf 93091568025196665124454420) (lf 14564384921) (lf 3195139)) (node (node (lf 120409073885339) (lf 16643981419) (lf 120409073885339) (lf 120409073885339)) (lf 139101174472891) (lf 106389051217826615441096736) (lf 3391797))) (node (node (node (lf 11074183301) (lf 3359091) (lf 11074183301) (lf 11074183301)) (lf 96218610196615) (lf 13356277897) (lf 7449731119)) (node (node (lf 82208726765350394861289480) (lf 13087522846) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 12819243183) (lf 5839151123) (lf 8121032761)) (node (node (lf 47832446984211) (lf 125357211287616) (lf 47832446984211) (lf 47832446984211)) (lf 93696104730989123407855638) (lf 14832853147) (lf 3244303)) (node (lf 990878240020267148) (lf 35738356244535) (lf 130307497435301) (lf 3162431))) (node (node (node (lf 11208351879) (lf 3441023) (lf 11208351879) (lf 11208351879)) (lf 89462576903014139050622984) (lf 12175328519692063703106) (lf 974931)) (node (node (lf 14161191059) (lf 15301640227) (lf 14161191059) (lf 14161191059)) (lf 97318524493969) (lf 990910679573217476) (lf 16980598971)) (node (node (lf 118208171532435) (lf 16643981379) (lf 118208171532435) (lf 118208171532435)) (lf 66524816023607) (lf 139103053766869) (lf 3490077)) (node (lf 53328528793629) (lf 105015642808479) (lf 9076870068535266394310) (lf 3244363))) (node (node (node (lf 9731907717) (lf 92369177608216) (lf 9731907717) (lf 9731907717)) (lf 1433773) (lf 7315497029) (lf 1859795)) (node (node (lf 83417800140907063963435012) (lf 15771959336) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3557187603) (lf 9076770979996205891734) (lf 909375)) (node (node (lf 84628054252200188107194376) (lf 138552827412566) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 3959840795) (lf 6510338079) (lf 3375401)) (node (lf 417827) (lf 811075) (lf 15638257833) (lf 3539287)))) (node (node (node (node (lf 872488965) (lf 3408231) (lf 872488965) (lf 872488965)) (lf 1026915284316102788) (lf 56630687883271) (lf 2056427)) (node (node (lf 9961593105864873598982) (lf 10469531676) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 15906218149) (lf 16040845519) (lf 7986798679)) (node (node (lf 1237015) (lf 12214599734) (lf 1237015) (lf 1237015)) (lf 103366241173668) (lf 136903762026649) (lf 3293443)) (node (node (lf 1286173) (lf 138555109113976) (lf 1286173) (lf 1286173)) (lf 106115557138605) (lf 15504023779) (lf 3522869))) (node (node (node (lf 1006706695) (lf 3375481) (lf 1006706695) (lf 1006706695)) (lf 127005338427527) (lf 14564237449) (lf 16040714415)) (node (node (lf 7674638247921714299016) (lf 125354929586206) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040452263) (lf 14698586323) (lf 16712122600)) (node (node (lf 84022336846697872777953286) (lf 136352327729216) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 855784546461073558) (lf 9224371956933029675162) (lf 3178773)) (node (lf 52229017165847) (lf 4228341815) (lf 1062975421309026468) (lf 3547567))) (node (node (node (lf 1122313) (lf 98965710602256) (lf 1122313) (lf 1122313)) (lf 89464347826477860678565896) (lf 1695939) (lf 1007667)) (node (node (lf 29139004465171) (lf 16912449571) (lf 29139004465171) (lf 29139004465171)) (lf 11879702673) (lf 990910679573102740) (lf 68726792364093)) (node (node (lf 118209782210711) (lf 117661971955796) (lf 118209782210711) (lf 118209782210711)) (lf 35737953542185) (lf 121510330736797) (lf 3178785)) (node (lf 18143888220177) (lf 4362477601) (lf 9076870068535266164902) (lf 3244369))) (node (node (node (lf 92919001391241) (lf 10201096216) (lf 92919001391241) (lf 92919001391241)) (lf 1925295) (lf 14832771277) (lf 8389599349)) (node (node (lf 99516339626131) (lf 105565196386356) (lf 99516339626131) (lf 99516339626131)) (lf 12282405043) (lf 66526426882133) (lf 14093861976347205419070)) (node (node (lf 972861642219094152) (lf 1925216) (lf 972861642219094152) (lf 972861642219094152)) (lf 12819325083) (lf 6376054815) (lf 3162411)) (node (lf 55528357437477) (lf 1859779) (lf 1908965) (lf 3293533))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 548869) (lf 548869)) (lf 55528894275589) (lf 11953940561512599404548) (lf 2040041)) (node (node (lf 24740957921293) (lf 126454038577176) (lf 24740957921293) (lf 24740957921293)) (lf 7315267629) (lf 5436465223) (lf 7852564565)) (node (node (lf 117108525703317) (lf 12080382004) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 53332287332377) (lf 991297)) (node (node (lf 32437673631771) (lf 15772450916) (lf 32437673631771) (lf 32437673631771)) (lf 35738221977629) (lf 122609909481630) (lf 3326251))) (node (node (node (lf 2483200005) (lf 3178861) (lf 2483200005) (lf 2483200005)) (lf 56628540153895) (lf 15503909063) (lf 16980484301)) (node (node (lf 96217938911367) (lf 10469859356) (lf 96217938911367) (lf 96217938911367)) (lf 4228259887) (lf 1712335) (lf 16712130743)) (node (node (lf 30238650343447) (lf 136351656640566) (lf 30238650343447) (lf 30238650343447)) (lf 1499191) (lf 6241869851) (lf 3547567)) (node (lf 85835946946058649289785356) (lf 139101174472861) (lf 57731139018789) (lf 3506487))) (node (node (node (lf 2617434119) (lf 3539321) (lf 2617434119) (lf 2617434119)) (lf 1384489) (lf 1044953874094915720) (lf 130857723298000)) (node (node (lf 1812127763) (lf 11274616867) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 51132995510293) (lf 1024123)) (node (node (lf 87421443301511) (lf 14362894422) (lf 87421443301511) (lf 87421443301511)) (lf 9076653868811560468630) (lf 53332555767885) (lf 3473689)) (node (lf 999886538786652302) (lf 96111964126363120197550110) (lf 56631493189671) (lf 3342661))) (node (node (node (lf 22541666230281) (lf 125353990062096) (lf 22541666230281) (lf 22541666230281)) (lf 1044931881915957384) (lf 1053962173398220994) (lf 2056439)) (node (node (lf 29138736029701) (lf 13087604776) (lf 29138736029701) (lf 29138736029701)) (lf 11879686289) (lf 103366625961301253300994070) (lf 139105000063164)) (node (node (lf 13745439023113) (lf 15772319828) (lf 13745439023113) (lf 13745439023113)) (lf 35737953443865) (lf 1826911) (lf 3227941)) (node (lf 53328528744465) (lf 12953567420) (lf 66527500754985) (lf 3473749)))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 1204357) (lf 1204357)) (lf 125905692598437) (lf 14295801989) (lf 893035)) (node (node (lf 95118293082253) (lf 138548666662936) (lf 95118293082253) (lf 95118293082253)) (lf 7315365933) (lf 5302181903) (lf 991351)) (node (node (lf 99516339626117) (lf 15772057652) (lf 99516339626117) (lf 99516339626117)) (lf 93091568025198314593337380) (lf 136903762043093) (lf 8120967233)) (node (node (lf 87421711769747) (lf 15772467302) (lf 87421711769747) (lf 87421711769747)) (lf 95509714830349899919622172) (lf 6510321753) (lf 3277107))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (lf 88858040197222780681601030) (lf 127008023044231) (lf 1957999)) (node (node (lf 927828394321764486) (lf 98966650126366) (lf 927828394321764486) (lf 927828394321764486)) (lf 7449468943) (lf 5839167571) (lf 2039929)) (node (node (lf 47832447000599) (lf 116561118134336) (lf 47832447000599) (lf 47832447000599)) (lf 34638307581975) (lf 104576584825608357357961242) (lf 3178765)) (node (lf 85837127663781805736230924) (lf 139100905906333) (lf 107598678076771388835266596) (lf 3244349))) (node (node (node (lf 11208302727) (lf 3359103) (lf 11208302727) (lf 11208302727)) (lf 57727112241161) (lf 745549) (lf 129757943038128)) (node (node (lf 10134659219) (lf 14227767331) (lf 10134659219) (lf 10134659219)) (lf 26941055115281) (lf 102762974708232082422267924) (lf 1007675)) (node (node (lf 118207768879239) (lf 15302418532) (lf 118207768879239) (lf 118207768879239)) (lf 66524279136309) (lf 51132995575837) (lf 3277083)) (node (lf 8191210140077751713934) (lf 106115691372703) (lf 108203214755541699262988326) (lf 3342663))) (node (node (node (lf 92919001325703) (lf 85772107743256) (lf 92919001325703) (lf 92919001325703)) (lf 483375) (lf 7315529805) (lf 2056419)) (node (node (lf 46731190509573) (lf 125355600674856) (lf 46731190509573) (lf 46731190509573)) (lf 1466419) (lf 9076798002144061571270) (lf 1007727)) (node (node (lf 84628054252200188107210772) (lf 126458199326806) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 4094124083) (lf 6510338135) (lf 3211559)) (node (lf 87046201075363972919787536) (lf 565315) (lf 15638257893) (lf 3408215)))) (node (node (node (node (lf 1597587) (lf 3506533) (lf 1597587) (lf 1597587)) (lf 125906229502117) (lf 8412670172895966150788) (lf 1941739)) (node (node (lf 43432789811215) (lf 98966515908636) (lf 43432789811215) (lf 43432789811215)) (lf 15906250925) (lf 16040730831) (lf 974951)) (node (node (lf 6641530511650192507012) (lf 12214362166) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 93091568025198314593222676) (lf 136903762043033) (lf 3227907)) (node (node (lf 102815008776339) (lf 16644923512) (lf 102815008776339) (lf 102815008776339)) (lf 103916399665309) (lf 1859683) (lf 3424565))) (node (node (node (lf 13221666949) (lf 3391859) (lf 13221666949) (lf 13221666949)) (lf 127005338443943) (lf 14027382921) (lf 13503516619794991923246)) (node (node (lf 82209907429028706310520840) (lf 116558836432926) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 16040468655) (lf 6107586579) (lf 113643491687329514818043960)) (node (node (lf 30238650327047) (lf 126456722931776) (lf 30238650327047) (lf 30238650327047)) (lf 93696104703966975552176150) (lf 14967070931) (lf 3522833)) (node (lf 990895282651873428) (lf 35738356211759) (lf 1062977070778040516) (lf 3350935))) (node (node (node (lf 11208417415) (lf 3506559) (lf 11208417415) (lf 11208417415)) (lf 89464347826477860678582308) (lf 1695949) (lf 974899)) (node (node (lf 7748434236364146507923) (lf 15435874339) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702697) (lf 990910679573217428) (lf 16846119099)) (node (node (lf 118209782145171) (lf 16644595832) (lf 118209782145171) (lf 118209782145171)) (lf 31339772715033) (lf 121510733455517) (lf 3522845)) (node (lf 18144022437905) (lf 1581121) (lf 9076870068535266394278) (lf 3260747))) (node (node (node (lf 92919001325701) (lf 98966247473176) (lf 92919001325701) (lf 92919001325701)) (lf 1532077) (lf 5167947789) (lf 1859763)) (node (node (lf 86321931657363) (lf 136350717116456) (lf 86321931657363) (lf 86321931657363)) (lf 3959873587) (lf 9076798002144061472918) (lf 778303)) (node (node (lf 84122707067016) (lf 15301640288) (lf 84122707067016) (lf 84122707067016)) (lf 8254873627) (lf 6376087639) (lf 3408169)) (node (lf 811043) (lf 1614019) (lf 16712016103) (lf 3359067)))) (node (node (node (node (lf 1409359877) (lf 3424615) (lf 1409359877) (lf 1409359877)) (lf 1026919682631049348) (lf 12027736546106338197510) (lf 1941613)) (node (node (lf 87420906365063) (lf 116558702215196) (lf 87420906365063) (lf 87420906365063)) (lf 12684992653) (lf 8781650092566125265038) (lf 7986798647)) (node (node (lf 17044108140563) (lf 125356540198966) (lf 17044108140563) (lf 17044108140563)) (lf 103366241173652) (lf 16711884953) (lf 3326211)) (node (lf 33537051025429) (lf 106115557138589) (lf 1053968771944571074) (lf 3359031))) (node (node (node (lf 1543577607) (lf 3408249) (lf 1543577607) (lf 1543577607)) (lf 127005875298439) (lf 14564335753) (lf 1076488969238724782)) (node (node (lf 936845489248256136) (lf 10604077086) (lf 936845489248256136) (lf 936845489248256136)) (lf 12819226767) (lf 14295916691) (lf 16712122584)) (node (node (lf 84023517546408279781031942) (lf 138551351017536) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1107989974220161190) (lf 1810525) (lf 3211543)) (node (lf 34636696870935) (lf 34638307647519) (lf 1062977070777794724) (lf 3178821))) (node (node (node (lf 22541129293831) (lf 100065222246416) (lf 22541129293831) (lf 22541129293831)) (lf 792726454291169416) (lf 1794255) (lf 811091)) (node (node (lf 46731190509587) (lf 98967321215016) (lf 46731190509587) (lf 46731190509587)) (lf 106114751766697) (lf 1761367) (lf 139105067180253)) (node (node (lf 118209782145159) (lf 14227865684) (lf 118209782145159) (lf 118209782145159)) (lf 35737953542169) (lf 139103053717661) (lf 3211553)) (node (lf 35736342732825) (lf 96716463925156082222497824) (lf 9076870067985174806694) (lf 3277139))) (node (node (node (lf 11342585993) (lf 116558433779736) (lf 11342585993) (lf 11342585993)) (lf 128655344124076) (lf 15906513101) (lf 8121131109)) (node (node (lf 117108525670547) (lf 12080144436) (lf 117108525670547) (lf 117108525670547)) (lf 12550840499) (lf 48934106603545) (lf 1024121)) (node (node (lf 118757524684936) (lf 16643981408) (lf 118757524684936) (lf 118757524684936)) (lf 9224227824150620029082) (lf 122610245099679) (lf 3195179)) (node (lf 29139809902597) (lf 1613893) (lf 15638241449) (lf 3342685))))) (node (node (node (node (node (lf 155655) (lf 3539297) (lf 155655) (lf 155655)) (lf 88255274378863047984037892) (lf 14295867589) (lf 16712016041)) (node (node (lf 42333143965709) (lf 10201423896) (lf 42333143965709) (lf 42333143965709)) (lf 4094009381) (lf 7449747535) (lf 7852564533)) (node (node (lf 99516071190661) (lf 125356405981236) (lf 99516071190661) (lf 99516071190661)) (lf 29140480991253) (lf 66526426865689) (lf 794689)) (node (node (lf 50029859676187) (lf 136354743648356) (lf 50029859676187) (lf 50029859676187)) (lf 68723839311925) (lf 6510338141) (lf 3522861))) (node (node (node (lf 4630683653) (lf 3244397) (lf 4630683653) (lf 4630683653)) (lf 56627600613383) (lf 14430036103) (lf 16980484269)) (node (node (lf 113810124955783) (lf 136349911810076) (lf 113810124955783) (lf 113810124955783)) (lf 7449485359) (lf 1712333) (lf 16577781975)) (node (node (lf 47830836387863) (lf 138550679928886) (lf 47830836387863) (lf 47830836387863)) (lf 31339772796967) (lf 6376087635) (lf 3383707)) (node (lf 85837127537679366701088780) (lf 103915996946589) (lf 107598678076773038304280644) (lf 3522871))) (node (node (node (lf 4764917767) (lf 3187075) (lf 4764917767) (lf 4764917767)) (lf 22542605918217) (lf 1044953874766020744) (lf 130857723297968)) (node (node (lf 3422740499) (lf 12080021539) (lf 3422740499) (lf 3422740499)) (lf 35737416622121) (lf 102762974726248130400632900) (lf 8389615707)) (node (node (lf 100615985504407) (lf 786499) (lf 100615985504407) (lf 100615985504407)) (lf 35737953558581) (lf 68725987057749) (lf 3490073)) (node (lf 999903581552459926) (lf 106115691405495) (lf 61029808136231) (lf 3211591))) (node (node (node (lf 9739988966106397196292) (lf 15771762704) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1044931881915941000) (lf 1679437) (lf 2023651)) (node (node (lf 46730922074117) (lf 116559507521576) (lf 46730922074117) (lf 46730922074117)) (lf 12953460905) (lf 103367511432038939215151126) (lf 139104999932092)) (node (node (lf 18143619768329) (lf 136353669906516) (lf 18143619768329) (lf 18143619768329)) (lf 66524816023593) (lf 53332690034775) (lf 3309861)) (node (lf 53330676293657) (lf 106115624304816) (lf 66527500738601) (lf 3490133)))) (node (node (node (node (lf 1597573) (lf 3375461) (lf 1597573) (lf 1597573)) (lf 99517145063557) (lf 15369543813) (lf 909419)) (node (node (lf 918828892453707908) (lf 86871887822876) (lf 918828892453707908) (lf 918828892453707908)) (lf 90673421238059478307602444) (lf 7449862223) (lf 8121147495)) (node (node (lf 117108525670533) (lf 136351522422836) (lf 117108525670533) (lf 117108525670533)) (lf 93091568025198314593337364) (lf 119311441764505) (lf 3162371)) (node (node (lf 102815008792731) (lf 136354877866086) (lf 102815008792731) (lf 102815008792731)) (lf 106115557187765) (lf 6510321697) (lf 3309875))) (node (node (node (lf 13221568645) (lf 3342703) (lf 13221568645) (lf 13221568645)) (lf 88859811120685952352403462) (lf 8486466157489704943750) (lf 7449927759)) (node (node (lf 927837190414786694) (lf 100066161770526) (lf 927837190414786694) (lf 927837190414786694)) (lf 91277957943850287122137102) (lf 6107603027) (lf 8121147497)) (node (node (lf 30238650327059) (lf 117660629778496) (lf 30238650327059) (lf 30238650327059)) (lf 93694038668630720082395158) (lf 14967087323) (lf 3244301)) (node (lf 121508719730837) (lf 7084401006900703232156) (lf 107598678076773038304034852) (lf 3277117))) (node (node (node (lf 13355786375) (lf 3383707) (lf 13355786375) (lf 13355786375)) (lf 57727112224777) (lf 745551) (lf 958547)) (node (node (lf 10403094675) (lf 14362001443) (lf 10403094675) (lf 10403094675)) (lf 11215908654132681342992) (lf 102762974726246480931749908) (lf 8255135803)) (node (node (lf 118209782161559) (lf 15435874371) (lf 118209782161559) (lf 118209782161559)) (lf 35737953558569) (lf 68725718556701) (lf 3375389)) (node (lf 18144022470681) (lf 106115691307167) (lf 108203214782563847118569510) (lf 3162443))) (node (node (node (lf 10268778631) (lf 86871619387416) (lf 10268778631) (lf 10268778631)) (lf 876603) (lf 5436448781) (lf 2056403)) (node (node (lf 46732801187861) (lf 126455112319016) (lf 46732801187861) (lf 46732801187861)) (lf 3691421747) (lf 8191327264458147414166) (lf 1007711)) (node (node (lf 84628054252196339615170568) (lf 15772336214) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 8254890043) (lf 53332690001951) (lf 3260711)) (node (lf 303139) (lf 581699) (lf 16712016103) (lf 3473751)))) (node (node (node (node (lf 106662426886276) (lf 3539301) (lf 106662426886276) (lf 106662426886276)) (lf 125906229436549) (lf 1630279) (lf 1958123)) (node (node (lf 43433863667727) (lf 100066027552796) (lf 43433863667727) (lf 43433863667727)) (lf 12684992677) (lf 14966972615) (lf 974935)) (node (node (lf 7822122132367603810436) (lf 116560447045686) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 99517816152213) (lf 16711885013) (lf 3252619)) (node (node (lf 837756402579759250) (lf 16912449643) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100906021045) (lf 6913040483) (lf 3473717))) (node (node (node (lf 13221798021) (lf 3539315) (lf 13221798021) (lf 13221798021)) (lf 127004935774343) (lf 14564335813) (lf 16040911055)) (node (node (lf 82209907429036952849072140) (lf 117658348077086) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12819226791) (lf 102157552558725185994768402) (lf 136905775456473)) (node (node (lf 47832447049751) (lf 12885778496) (lf 47832447049751) (lf 47832447049751)) (lf 93696104730989123407757334) (lf 16846151899) (lf 3391763)) (node (lf 990895282651824268) (lf 4362592311) (lf 1062977070778040484) (lf 3408193))) (node (node (node (lf 13355901063) (lf 3539327) (lf 13355901063) (lf 13355901063)) (lf 89464347826474012186542088) (lf 1679555) (lf 1007715)) (node (node (lf 1220629) (lf 1925155) (lf 1220629) (lf 1220629)) (lf 106114751783057) (lf 972894631594852500) (lf 2072701)) (node (node (lf 100615985488007) (lf 16912449603) (lf 100615985488007) (lf 100615985488007)) (lf 66524279136297) (lf 139103053766813) (lf 3359007)) (node (lf 53328528793625) (lf 35738356260897) (lf 8781695141208057757862) (lf 3293515))) (node (node (node (lf 10268778629) (lf 100065759117336) (lf 10268778629) (lf 10268778629)) (lf 1925293) (lf 7315628109) (lf 1728691)) (node (node (lf 99516071190675) (lf 138549740404776) (lf 99516071190675) (lf 99516071190675)) (lf 3691405331) (lf 1777753) (lf 8255168575)) (node (node (lf 972861642219094152) (lf 15435874400) (lf 972861642219094152) (lf 972861642219094152)) (lf 94905178124558541550665754) (lf 6376054863) (lf 3457321)) (node (lf 1351717) (lf 1630403) (lf 136904835915945) (lf 3178845)))) (node (node (node (node (lf 2483101701) (lf 3457383) (lf 2483101701) (lf 2483101701)) (lf 1368103) (lf 14430101703) (lf 13429788191944845393964)) (node (node (lf 113809185431687) (lf 10469769244) (lf 113809185431687) (lf 113809185431687)) (lf 15906349229) (lf 1712209) (lf 7986667575)) (node (node (lf 30238247673875) (lf 126456051843126) (lf 30238247673875) (lf 30238247673875)) (lf 99517749035156) (lf 1117012018962530456) (lf 3350935)) (node (lf 51131384569883) (lf 139101174472885) (lf 1876069) (lf 3408183))) (node (node (node (lf 2617319431) (lf 3449251) (lf 2617319431) (lf 2617319431)) (lf 819750800968704134) (lf 1044953874766020804) (lf 16040960209)) (node (node (lf 936845489248239752) (lf 15771877406) (lf 936845489248239752) (lf 936845489248239752)) (lf 16040583343) (lf 14698602707) (lf 136905708339416)) (node (node (lf 87421443301523) (lf 14227767363) (lf 87421443301523) (lf 87421443301523)) (lf 1107989974220161174) (lf 53332555817045) (lf 3277079)) (node (lf 86441664369572614550798358) (lf 4228309039) (lf 1892455) (lf 3227973))) (node (node (node (lf 22541666164743) (lf 116557896908816) (lf 22541666164743) (lf 22541666164743)) (lf 1044931881915957412) (lf 1925327) (lf 811059)) (node (node (lf 46732801122323) (lf 100066832859176) (lf 46732801122323) (lf 46732801122323)) (lf 11879686313) (lf 48934106488855) (lf 139105067049149)) (node (node (lf 6715326495144419672198) (lf 125358553464916) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 31339638497305) (lf 139103053652125) (lf 3244321)) (node (lf 53328528777241) (lf 106115691421873) (lf 1908841) (lf 3375445))) (node (node (node (lf 11342651529) (lf 117657945423896) (lf 11342651529) (lf 11342651529)) (lf 1417261) (lf 14027432077) (lf 8121131093)) (node (node (lf 117110136283283) (lf 13087703092) (lf 117110136283283) (lf 117110136283283)) (lf 12148170899) (lf 66526963769431) (lf 1024097)) (node (node (lf 118757524668552) (lf 16912449632) (lf 118757524668552) (lf 118757524668552)) (lf 1548349) (lf 122609976598687) (lf 3244331)) (node (lf 55528894308389) (lf 55531042086981) (lf 16712016101) (lf 3318163))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x267620c856b09c5 0xcee19d866b0685 0xc8a1a1c2fb067d 0x139a4cfc10d041e) (w 0x212c40849a1895a 0x13ac32984e49023 0x1d0439387eb09cb 0x3a418744eb82e2)) (q (w 0x269617786891347 0x1faa4d3c39d0639 0x213c3ce49a9909e 0xccc4d6c7411357) (w 0x3a44d7c2ef02da 0xefc11083309363 0x1d843bf820704e2 0x1c3c38a87110e2e))) (q (q (w 0x5b24d9c6990012 0x2ea4dac12d09fa 0x27e232808f013e 0x1d0205dc0cf032d) (w 0x198427341979352 0x19bc26a49b78caa 0xbbc19949b98dc6 0x21324dec1371377)) (q (w 0x19a427a484d909e 0x103426b44ef89de 0x20b43b741138226 0x195e32b86fa89eb) (w 0x241a3b7c6590df5 0x1b8a4dfc9110c42 0xf3c13e49c18cca 0x1b0c37d49c38792)))) (q (q (q (w 0x271e2cb85c8938b 0x272649d85171259 0x272e28e851912cd 0x272c445851710f9) (w 0x220428e897c939b 0x274630586c0939f 0x274e3f5884f0fbd 0x1d4232bc6570b91)) (q (w 0x1eda4eac795107e 0x274c26647b79096 0x12b433f84fb09c6 0x1c9c419866293af) (w 0x276628c895c9067 0x25aa3cac83f0f29 0x20c43f749db8a26 0x277e4d5879093bb))) (q (q (w 0x212c3f049e18662 0x220c2ff888a8fc3 0x279631085b493c7 0xc424f3c6030b69) (w 0x275418949e9869a 0x201440149eb835a 0xf743db87929007 0xdd40c547b78616)) (q (w 0x109427943758a56 0x1f8e41f87e28a57 0x133e0d684cf0ea2 0x13224f6c40709a5) (w 0x275a4f7c4ad09f2 0x17844ba49d78d22 0x27ce39e813a93e3 0x19443dc87950629))))) (q (q (q (q (w 0x1b021eec7b707ba 0x19ac18e47b78c0a 0x27d616e827c8f73 0x136a4fbc51d121d) (w 0xb9c1f549f9880e 0x27f63ce833093f7 0xc2a4f4c2ef13d1 0x1afa185c3150ca2)) (q (w 0x259a18ac60b0d4a 0x1baa4ffc90f0216 0x1c8c3a94a018c42 0x1e0c3ff87d68e47) (w 0x1af23a9c27108a6 0x1a9435e4a038d46 0x281e37f899a940b 0x1afa504c2ff0639))) (q (q (w 0xb9c1f14a0b8c16 0x283e1cf86e6941b 0x1326264864f09a1 0x1346138871f0f09) (w 0x1e161a689e113d1 0x27863c9884b1079 0x1e1617786930f09 0x9f2508c3ab0dcd)) (q (w 0x157426a4a138da6 0x111423c8446942b 0x2866148827c942f 0x5a50dc84b0f25) (w 0x1894375495592aa 0x20143cc4a1d8abe 0xc44510c7e7143f 0x25c2512c4cd1447)))) (q (q (q (w 0x1f92513c5130a3a 0x1334514c8131062 0x8c419d4a2b8b56 0x1f9e40287e6945b) (w 0x99a512c6891449 0x18743754a2f85ce 0x206642788189463 0xd02519c6210c89)) (q (w 0x9c251ac6690cee 0x1c1449847838f06 0x28e624c863c946f 0x28ee16e820b04cd) (w 0x28f631382df0c99 0x1e4c19987210f3d 0x1a044f4834d05de 0x40c0bf47218d26))) (q (q (w 0x22ce4598016947f 0x290630482e704c9 0x27e2521c3a507d5 0xedc19849f98ab6) (w 0xadc15883e0948b 0x2926080817e948f 0x94a525c40b0b71 0x15b42714253858a)) (q (w 0x293e330830e949b 0x1e82528c5170d71 0x20e438a47a1907e 0x2956004877f14a7) (w 0x295e1cb83a904f9 0x114c0048a530fa5 0x296635086ba94a7 0xbbc18645d18ba2)))))) (q (q (q (q (q (w 0x297641c87d294b7 0x293252fc2fb063d 0x1c9c3f58a618d2e 0x298e17783308fd7) (w 0xe661cc83ad04f9 0x16d21d6c71f0e39 0x1fc238ec4c707fa 0x29963d2871f900a)) (q (w 0x952504c0fb1411 0x3bc2654a6783fe 0xc42534c6890a92 0xf1c1f24a6b83ee) (w 0x29be28686b894db 0xcd24dec69f1379 0x1c943a44a7194ca 0xfa41d089c28e93))) (q (q (w 0x38c44a4a7387d6 0x1c5c38a800894eb 0x1c5e39389fc8e2b 0x1a5c26589d31499) (w 0x198426549fd895a 0x18aa53bc311149b 0x29e6323864b08fa 0x22da53dc06502e1)) (q (w 0xc6a53ec56d0ae6 0x1c943bc4a7f85f6 0x1e9e39287a68ef3 0x2912540c23504f9) (w 0xbbc1884a8386a2 0x1e6a542c0e90696 0x295413847258e4a 0x295610a8a7e8f37)))) (q (q (q (w 0x114a3bfc77f04e1 0xe3c13e47d38fa6 0xe9c1ca827c950f 0x1e4c4258742872b) (w 0x2a2640887748f27 0x23e2545c2970639 0x23ea546c35d06a2 0x2a3654689130696)) (q (w 0x2a3e34480e90621 0x26c2541c6991505 0x2a4634c81250782 0x6da53ac0e914e9) (w 0xbb41904a938116 0x2a5e31485b6952b 0x2a6634c8125066d 0x226254dc70711c1))) (q (q (w 0x1d0a54ec1e703be 0x1c3c0044a9f8fc2 0xf0454c470f8e22 0x2a862a484ca8e23) (w 0x13a23bbc8310eed 0x1a7c09689b5032e 0x12b45304aa3895a 0x2a9e53884e8954b)) (q (w 0x24f2554c3cd07c9 0x2a7c0b64aab8e0e 0x2a7c2654aad8996 0x244c1b288de955f) (w 0xd441aa88e086cb 0xc041be436586ca 0xcdc32a832e9563 0xcde09388ae865f))))) (q (q (q (q (w 0xcd232ac7071259 0x104c2dc4ab385de 0x2ade0728172956b 0x1c9e393879d0669) (w 0x287e3a38a1f061d 0x136255cc41309b5 0x15b44744abb81ae 0x3560c680d491d3)) (q (w 0x3bc344854913f9 0x2af628e86c093fb 0x1e763ce884f0ee5 0x2a9a55fc51d0d71) (w 0x28a42654aa78d3e 0xae40574a298b52 0xce453284e8815f 0xe6c5434ac18d3e))) (q (q (w 0x2b0e4ef830e950f 0x16a2562c4b909ad 0x191a563c3110cbe 0x2a8a564c64b08fa) (w 0xb5c5434aa389fa 0x1aea565c3e907ca 0xa4418d4acd8bf2 0x2b3e14a86e50ce2)) (q (w 0x2f2568c2d907d1 0x153c2654ad38142 0x2b5e17183ea95ab 0x2b660c281870ea5) (w 0x1a8456dc5ef0d75 0x55426084f295bb 0x5544aa4adf8d56 0x2b8e15883e895c3)))) (q (q (q (w 0x274e4d089d30995 0x2a1a572c2b707d1 0x9f2573c39f1332 0x9f21d0c3910742) (w 0x2abc0b54ae985c6 0x1afe2ff86be955f 0x1a94575c6050d75 0xbf410d831a95db)) (q (w 0x19742e64aef84ea 0x1bec32d833895e3 0x20fc41888530f46 0x173240ec81d103e) (w 0x1fc432f88051042 0xfac1e583a08fe3 0xe84536482187d2 0x208417182d904fa))) (q (q (w 0x20fe16c8a869043 0x1a6c27487f11581 0x29b61cd8ad68fe3 0x205240ec81d0b95) (w 0x18743724815900a 0xfac17189c29583 0x20c440f4ad787ca 0x2b660498ad895e7)) (q (w 0x60c04880930f35 0x7440df81c1030a 0x24e35086bc8123 0x5e2409c8311025) (w 0x2b8a418c17d0056 0x2b8e1cd8a871386 0xf941f582e11385 0x28605082c295eb))))))) (q (q (q (q (q (q (w 0x2a1c57189c305ae 0xc72571caf50736 0xf2c5744af78ce2 0x2ba61f283eb078e) (w 0x13a257cc2390679 0x26a441d4af195e2 0x2bf61e3827c95f7 0xc8a57fc18f06f9)) (q (w 0x1b92580c02b005a 0x1b944cc4b038c42 0x28661598a18960b 0xc7419182fd07d6) (w 0x2c2608584d6960f 0x2c22585c6750635 0xeb40044b0d8972 0x2c3e1d883e4875b))) (q (q (w 0xfac1f483cb150d 0x2c4e04e80bc9623 0xd0258ac217063d 0x9f417d8343056e) (w 0x2c6633286d3162f 0x172a58dc6fd1279 0x1aa457c4b1d8b2e 0x2a2e545831e95f3)) (q (w 0x173258fc2b10675 0xa6c3754b218b2e 0x207c4ee89a09647 0x135c205821a903f) (w 0x20543a349dd863e 0x2c961b28878902b 0x2c9e44583551249 0x1b02594c9c307d1)))) (q (q (q (w 0x12b456a4b2b939e 0x2b42596c67b09f6 0xe8c1c9827d0796 0xe8c1c9827c95a3) (w 0x1a240778ad4965f 0xf2c58f83e89663 0x274e25689d2963f 0x4240bf802f09ad)) (q (w 0x2cd61e6833a9667 0x2cde487835711f1 0x2ce61b083491249 0xda44874b37966e) (w 0xd7c4454b3b90ea 0x2cee59d8b3d86c2 0x10142298a5d0f7d 0x230c09b892694bb))) (q (q (w 0x2c4441f8ae8967f 0x16ee33685ba907f 0x18543724b118dc6 0xf9418e8b070ce2) (w 0xa6410d4b07873e 0x14c05742998062 0x18f630b863c815f 0x1672217c3f7085d)) (q (w 0xfd420a459d87f6 0x18ae30a862a882b 0x29ba51cc6171471 0x1a9435d4a6f8d46) (w 0x2c362878b0c9683 0x187a4d3c103134d 0x7c4116461f8c1a 0x8be0f8822e845b))))) (q (q (q (q (w 0x12da17cc1f305f1 0xfb420244b787e2 0x10761f7841c880b 0x18d2201c3ed0805) (w 0x18442cc46358c1e 0x81e0f782068b33 0x2692104c1ef0411 0x1a044f449a58696)) (q (w 0x2a163448a8493d3 0x2672552c4f91549 0x1a043c2499d8d36 0x291634c8a448f0b) (w 0x2b3a56ac68315a9 0xd2c5484acf8752 0x26c61a589b09523 0x207232bc6950cad))) (q (q (w 0x4c04f481d8d3a 0x26ce0f789b2813f 0x2238dc71b0011 0x1c6400447138e26) (w 0x1c6639b80ca8013 0x9c2065c7390195 0x1df413847378ef6 0x9c63c082708e73)) (q (w 0xaba147c787051d 0x1e3417c42af8f12 0xbe63c782f88ef7 0x114a1bbc7a906ed) (w 0x1f44229477d8f9e 0x1e1e3ea84528f03 0x114a3c4c7d708a5 0x1f7425b44538fb2)))) (q (q (q (w 0x14b63fa852c896f 0x16623c6c80d0b31 0x20242cc478f9016 0x1ea641a86628b33) (w 0x1d5a331c8370cc5 0x213c1bb4757909e 0x14b6427852c86ef 0x1ea238cc84b0e31)) (q (w 0x20143a347a99096 0x1d6640287588e8f 0x1d52065c8050195 0x1eec39a47558f76) (w 0xa3e3dd828e8e6b 0x1daa3d9c8470f65 0x211c39b476b908e 0x1df6423877c8e6f))) (q (q (w 0x1d8a2ccc8470b31 0x212438947639092 0x1ce642487388e27 0x1d923c0c8490f01) (w 0x20e43df47659072 0x1efe41c87c88f77 0x223e0c82d0f81 0x20b41384009905a)) (q (w 0x1e1e416878684e3 0x1f2a3e1c7ff0f85 0x1ffc3fd47c98ffe 0x1c6e3ff871a8f97) (w 0x1da23c4c7ff0f11 0x1ed43b847698f6a 0x1cae3da872a8ee3 0x5a22dc45b002d)))))) (q (q (q (q (q (w 0xfd400b43f987f2 0xfde1fb801687eb 0x5a1fdc3fb002d 0x118400b445788ae) (w 0x1ed6472801688c3 0x5a3e7c94d002d 0x24ac00b47d19282 0x1f5e4ac80168fab)) (q (w 0x5a3ecc945002d 0x252400b47dd92a2 0x5e47f80168feb 0x119200ac01508c9) (w 0x4c232400f801e 0x11960fa878c8027 0x16623c6c1f50f1d 0x13e44fe459983ea))) (q (q (w 0x27e005809e8f1f 0x1e6a3fdc1ff158d 0xc3c0fe82f305e2 0x102c22447ff8616) (w 0x544aa48058bf6 0x20264ca800f0026 0x26f2405c7a70665 0xc3a406c3c1069a)) (q (w 0x11cc3a9482d93c2 0x16a42d5860d050a 0x1a4427d89a0906b 0x19f43408906906f) (w 0x6fc56c81c09073 0x26f204ac1c1012a 0x5a423c2ef1586 0x16a200bc14b0282)))) (q (q (q (w 0x2bf2424c7971026 0xfac1f282d705c2 0x213e1e583e89097 0x2e2472c50512cd) (w 0xc6a05cc2b3057a 0x2bbc17e88ff8066 0x2b3c159827d1257 0x250658383eb07ca)) (q (w 0x6da4a2c7bd0805 0x294a0dbc3230532 0x13224a4c4b1095e 0xa54509494d953e) (w 0x1af214ac6eb0dce 0x25024a8c6a30a1a 0xa6c10d4941873e 0x19c418d831d0066))) (q (q (w 0xc724acc6eb0dce 0x9f2495c2fd1256 0x1c52170c2e105ae 0x19bc27949fd823e) (w 0x2b0e1128b1c9427 0xb8436982fd15fd 0x7bc12a4ac787ce 0x248c1704ad983e2)) (q (w 0x2439f485d90ba 0xbdc199413d827a 0x28c257ec11f15df 0x4740b64b438a7a) (w 0x194c199411d81b2 0x1f844d584cb0cc2 0x4940b687430e82 0x2d1e36986e6968b))))) (q (q (q (q (w 0x27b25a4c2250b99 0x15f440449ed8ab2 0x56c2788b4b8afe 0x12e428589ed0d56) (w 0x2d3e1118334969b 0x22e0458073017d 0xf82035c06b1625 0x48c0b84b13879a)) (q (w 0x4a44fe412380be 0x2d4606b84d493fb 0x13525a9c3b107cd 0x15fc2774b558a16) (w 0x54c0ac895496af 0x2b860ae8ae096b3 0x2d6e1f883ed098d 0x18343be88250c3d))) (q (q (w 0xb3c39b878a96bb 0x1e2e1dd8330859f 0x2d7e353842509d9 0x1e2a5b0c2850c3d) (w 0xeb43e2478b85ea 0x2d8e1f680270806 0x2825b2c2fb0639 0x7dc54a40a187a6)) (q (w 0x2d9e30885a8952b 0x2da630b82bb14ad 0x2dae15282a3065d 0x95a5b6c2a50661) (w 0x17325b7c1f103de 0xa8c58e4b71808e 0xe7c19042a7854e 0x18c073817296e7)))) (q (q (q (w 0x16a4409884096eb 0x19f434785970d6a 0x13241ff89489083 0x17225bbcb5b0996) (w 0xe744544b79891e 0x2df61f18b7b873e 0x2dc25bfc39f16c9 0x1d244224b71808a)) (q (w 0x2e0e2cb85a69703 0x128a53fc39f14fd 0x16ba251c44f089a 0x2d522d7c47108ee) (w 0x189c4e14b558972 0x2d842688828970b 0x2dec1914b878c1a 0x11de23b85a69713))) (q (q (w 0x110a5c5c4250ba5 0x1a3c5904b8d8952 0x2e3e30e86e29643 0xfd25b3c60d16cd) (w 0x189c10d4b91806e 0x9601282569727 0x2e5625c850b0a55 0x29fc0198b230435)) (q (w 0x1c2449e4b2396fe 0x541fb470d8e1a 0x2e663698afe972f 0x2e161f38b850c99) (w 0xb1e16382cb0f05 0xb2e31c82390ba9 0x5400780130fb1 0xf2c1f1496f92de)))))))) (q (q (q (q (q (q (q (w 0x3fc54589dc9737 0x13ca4eec11305fe 0x2e76355842702ba 0x20225cfc21f04ad) (w 0x2622afc55f0aae 0x2d2c27740998e62 0x1c1c49d4b5996b2 0x2b0a5d1c7031743)) (q (w 0x2a2412b4ba58d3a 0x2a262cb82250b56 0x20225d3c2d907cd 0xbac1f04ba98da2) (w 0xbac2548b8487c3 0x2b0c24585cc970b 0x89434e85970bc6 0x142c25c8b5e9587))) (q (q (w 0x5c44d687109757 0x174c15d827c8e23 0x189c33686d30bb2 0x1c422ecc6eb0dce) (w 0x10942234711824a 0x129c40449ad8be2 0x1b4c3724bad894a 0x295c31386e4975f)) (q (w 0x2dd438a4bb184fa 0x2e42091c123023a 0x1e9c4114bb38026 0x15c42b487d2976b) (w 0x1c5e38b87728ad3 0x2b8c56582bf150d 0xb6413e4acb95ea 0x2e7c1a04ae385c6)))) (q (q (q (w 0x219e17588668683 0x2e5e20f8427172d 0x11125a4c69d1691 0x16725cfca17082a) (w 0xbc21f459d8c32 0x105421f4bb7888e 0x3fe07f84d69773 0x2c7247fc8ff0639)) (q (w 0xdfc5604bbb8c5a 0x2ef626083f89583 0x1b025dfc5111405 0x2e4c18d4bc18a2e) (w 0x199433586e511fe 0x27f411583349727 0x2f0e3c1877f0e36 0x2f1620080e70991))) (q (q (w 0x274a5e1c69d1785 0x145435e4bc78cfe 0x145c3db4bc98d46 0x2f365818b929797) (w 0x2ba25e7c6210dc5 0x53c0bc4ad195a2 0x2f461ce889295d3 0x23d25e9c6230c99)) (q (w 0x23a44754bd58e06 0x2f6638188ea97af 0x2f6e5ec8a0511e9 0x28d60a78a3509e5) (w 0x237c1a687b711e9 0x1bc1fc4bdb97b6 0x2f7e38388ea97bb 0x23dc1cf85f91725))))) (q (q (q (q (w 0x2f5436086bd0dfe 0x2f8e09b883697c3 0x23745ef8be111c1 0x86a5edc8eb17b6) (w 0x10122d8c0370b62 0x86a5efc70f0f7a 0x2f6447a4be19516 0x9025edcbdb0a3a)) (q (w 0x2fa15cc2b90d52 0x4dc4e9408d811a 0x174c2e885d4817f 0x17ac2cd85b48ba3) (w 0x5440ab87b497cb 0x55e25c84f282a3 0x26825f3c0fb0f69 0x127c3244be98d36))) (q (q (w 0x90602a824097d7 0xe461c882e114e5 0x17ae35085eb0d75 0x237a5f6c6710dc5) (w 0x250446e4bef95a2 0x2f6c43988f30696 0x23dc566870711c2 0x23cc5f78bd50dfe)) (q (w 0x1bfc47b870711c2 0x2fc61cf8bcc97df 0x1a9446f834b11ba 0x1bfc47b8bef0cca) (w 0x1c1c4708bdb10e6 0x12e42694bd597aa 0x2fbe34b89d297b7 0x16c21c8c39115e9)))) (q (q (q (w 0x2f5447545b19516 0xcec02981ca9517 0xe9e1d38a5497ab 0x132a52ac10d17cd) (w 0xcc2293c5210a4e 0x13a25f3c1f103e6 0xdec50c4bf3825a 0x13525fac3eb07ca)) (q (w 0x5b25fbc4d3006a 0x77c2a48505129a 0x1bfc4a3494d81c6 0x151c3418b5a97f3) (w 0x2ff6070816c97f7 0x2ffe1a881e702d9 0x1322600c5df0d75 0x1ae2601c0e30a92))) (q (q (w 0x2fca602c51d0c0a 0x1a7c1f883ef09fa 0x3026510830e980f 0x302e087840d09b5) (w 0x174a606c703128d 0x2ac0e54c0f8842 0x304e3538b8a9823 0x5d25facbf50645)) (q (w 0x1b144194c158236 0x3066077830e982f 0x86260dc6a709e5 0xe943754c1d8536) (w 0x30861738a42983f 0x1b9a295c6a70a55 0x102c26b4c23874a 0x2ee65db8bb8984b)))))) (q (q (q (q (q (w 0x1fca613c3a30dc9 0x1c1c4a3480b9016 0x30ae39288169853 0x125e278849709e5) (w 0xc3a616c0e31545 0xcca617c8330f22 0x30c617781250696 0x5e2619c51b0d79)) (q (w 0x14146014c358a3a 0x30c61e08c30986f 0x1e9261cc6a30d75 0x3a42664c3b8eb2) (w 0x30f61f683f10d12 0x16d261fc5f90d81 0x14045f94c418816 0x310e34f83f107de))) (q (q (w 0x27b2505c51d1415 0x2852622c4b90a16 0x12e42878c47820a 0x312e25284489893) (w 0x1112626c66f0dcd 0x30ec1994c4f8852 0xbbc3d441bf837e 0x3146177830e9877)) (q (w 0x2802629c2e70c99 0xe7c4fd4c55873e 0x42c20584da98af 0xd5c2f386b498b3) (w 0x317625e84d498b7 0x317e16a8ae504bd 0x316a5d7c621175d 0x35c0bb4c5b8d26)))) (q (q (q (w 0x19fc27d86b498c3 0x319625e8c2498c7 0x176a633cc090999 0x2a5a634c6a7084a) (w 0x13042954c6b8522 0x14f406b89ee98db 0x226c507839d063a 0x24fc61e8c0311fa)) (q (w 0x2bac28b86650cd6 0x1f845fc89570f6e 0xfb462185010fda 0x2efc4a18947122a) (w 0x21ea48acc291252 0x24563028915157a 0x254a4f7c6070d75 0x191a48ac915181a))) (q (q (w 0x10fa5fcc64d092a 0x107c25285fb0816 0x30a631d86469807 0x2f6a621c51918b1) (w 0x87c12c4bdb8816 0x31be25f84f098b3 0x16d2638c6730b69 0x19cc60ec5b9183a)) (q (w 0x319607c8c6498e7 0x1ad263ac06f02f9 0x2bec2744c77907a 0x1a441f883ef0d6a) (w 0x24543528acc98f3 0x2e3a606cc0d12a6 0x1ea25c7c5a70a7a 0x1b8c47e86c3060e))))) (q (q (q (q (w 0x255c30e81f714be 0x169c2d5853d01ae 0x1a145ad84cd17f6 0xfb41f88c33127e) (w 0x1fb448a86a507e6 0xfbc3ef880f14c2 0xfbc3f5869b07e2 0x30cc49f430787e2)) (q (w 0x1fae48a86a509f2 0x238c47ec51d13a1 0xc1e3f583070bc6 0x1a941838adb129d) (w 0x252c48a870312a6 0x14bc2c14307981a 0x245435586bc8fd7 0x250c38189530a2a))) (q (q (w 0xc7a183c947060e 0x13c51a493f8216 0x31da4a1c6ab009a 0xdf24a5c3611022) (w 0xe7444d494f832a 0x1ce03984409137 0x10fc5db84830829 0x297e07489b4946b)) (q (w 0x1f4256dc9b70669 0x2594009800f002a 0x13c42168bbc8fa3 0xc6a4b2c6a709de) (w 0x2a925adc21105fa 0xb444fa4aa58832 0x8d416a826493eb 0x2fee3508abe977b)))) (q (q (q (w 0x1d4a5cac6a71729 0x862606c3bb077e 0x16d414b8c77806e 0xeac44c4c7b8b6e) (w 0x35c07187b918fb 0x22643428aa098ff 0x1ee410883ab1266 0x12b449884f7063e)) (q (w 0x2a863358511125e 0xc6413382b104c5 0x1a14499431994ae 0xc6c29e82110996) (w 0x16c0b54c818dce 0x32041d58319153a 0x1fb43a487e11542 0x31fc2b68be90fe6))) (q (q (w 0x1adc49a8a8d164a 0x199433586a10d4a 0x24c40b084f71272 0xc66288892f095a) (w 0x17242e682a90459 0x37c07883ac845b 0xdee1bd81988d6f 0x2a361b186810d69)) (q (w 0x1a7c54ec9b70665 0x2a864d489ab025a 0x2ff263fc37904f9 0x51c0564bfd839e) (w 0x146057833b00a2 0x5fa056c37b0389 0x13a2057c07f0a32 0x1e9c4d483350092))))))) (q (q (q (q (q (q (w 0xdee09c88451076 0x1ad2242c4850839 0x2942640c16d1702 0x320e4668a518c0a) (w 0x236258ac1071629 0x2362642caed0dfa 0x235c5684c878e06 0x236246bcc8511b6)) (q (w 0x235c4658aed0e0a 0x321638188d091af 0x44a5c0cb8102e5 0x1940b94c898a32) (w 0x250e4a1817c9917 0x29160f981f11489 0x2312646c12d0669 0xe7c5064c8f8c16))) (q (q (w 0xce454183190762 0x139c3f987a7066a 0x233409684ad0ada 0x1aec27b8517119e) (w 0x7c430589d1177e 0x234446b88c903e6 0x1aec2fb88d48633 0x21c219cc68b0d3a)) (q (w 0x232419c831911fa 0x29c44d0431991ae 0x21c44668355025a 0x233c2b6851d0a2e) (w 0x1aec27b868b0d46 0x23240f981f10d82 0xc6446288d111ae 0x321446c43198c0a)))) (q (q (q (w 0x139a18cc3190673 0x166c5c548d58c9e 0xc6437f88da91af 0x42c057431991a2) (w 0x236625e89dc815f 0x5ca4eec38f16b5 0x17e44694a8383b6 0x7c41a58c8c91a7)) (q (w 0x2e2e18c88c703e6 0x1ad2642c6ff11a1 0x277c5c54c8d869a 0xc6446381ef150a) (w 0x28c61bf8a309923 0x1072649c07f02e9 0x181419c4c958f8e 0x32444388339157a))) (q (q (w 0x324457688c89923 0x15744484c918672 0x32445e088cc9123 0x1baa64bc60b1783) (w 0x1874070837f1122 0x22462d48311061a 0x320e3528c911905 0xc644638349191d)) (q (w 0x46c02d8c60991f 0x1c9419a8b6f0622 0x7cc0f887a70ef2 0x177c18c88c703de) (w 0x2f0464188c9191e 0x233428d8c97118a 0x19a461941f19922 0x232a5b7cc91119a))))) (q (q (q (q (w 0xec41628a4507d2 0x26ac3bb8be715b2 0x35c18887910f2e 0x16ac1fe8b6f09ae) (w 0x7cc28d81f1102e 0x233464781f503de 0x232464b88c51922 0x1a1c5e085df1906)) (q (w 0x22420f8c319118e 0x2e2c3cf8a1b1022 0x7cc34381f110e2 0xc6446381f503de) (w 0x232464888cd191e 0x177c64288db1906 0x7be5e088d31782 0x2b4a0f8c55d0dcd))) (q (q (w 0x7bc19c41f385a6 0x30e446741ef8d2e 0x7be643860503de 0x18f20fac14318d9) (w 0xb4e323864d092a 0x14aa0f7c1ef11a1 0xe9458143198a26 0x21c61d28a1c8673)) (q (w 0x21ea448c37f07d5 0xfcc3c64307860e 0x11961f984648f1b 0xc1a2ccc3f30b31) (w 0x30f4183487b980e 0x231e2858bda918b 0x7d2464c51918c9 0x178459041f58a26)))) (q (q (q (w 0x174635085d09197 0x316a466c69118c5 0x17cc5de48cf8cfa 0x17d62fa8bfa91a3) (w 0x2102469c50b1805 0x1a7c5f948418bc2 0x29161a58a5e91b7 0xdea52fc691178d)) (q (w 0x1a1c3fd437b8d3e 0x2a262f18a888ff7 0x161256cc69f15b5 0x176a2c0c58108ba) (w 0x2a2a2c2c5d70cce 0x178c5d2436786ce 0x176e27d8a5e8baf 0x2e7a52fc3a5158d))) (q (q (w 0x2602563c445006a 0x29fa4c0c5e50bce 0x15142294adb8416 0x1a1c2d54b218a7e) (w 0x2eca5b7c59703fe 0x2bdc5084b8b802a 0x2e962ae81110756 0x1a3c2f0894b16dd)) (q (w 0x2a341b1882c8d1f 0x2dc43cd482d8d02 0xc34152836b0186 0x298c19a82550622) (w 0xbbc3d387790e4a 0x1e6e0f782250d3a 0x1e6c12a82830619 0x89417787790e4a)))))) (q (q (q (q (q (w 0xaac38b82548f37 0x89434e85e3054e 0x30c38d42a78bae 0x16ac19a802716e2) (w 0x286c40889ab0622 0xbbc34387750ee6 0x1a742cb8325122a 0x7bc11285e303fe)) (q (w 0x1e6c00e83108557 0xc9448a82ef0e4a 0x1b1c25886628e2f 0x11cc5b0871b0806) (w 0x16ac2d488350042 0x9540208717102e 0x1f0c41282ab04ae 0x245434387830e6e))) (q (q (w 0x178c2e68ac3064a 0xa9c2cb869d044a 0x175c30781ff05de 0x12d433142a783de) (w 0x252433142ab8d9e 0x2d743dd86c90806 0x100e0f784730fa6 0x198c38784af1289)) (q (w 0xa9c20186cf0556 0x16ac2d48473050a 0x24543438717102e 0x175c3078ac3064a) (w 0x173412b804104aa 0x165c34e82250bc6 0x119441942ab83de 0x12d610283108807)))) (q (q (q (w 0x1932364c1ef17bd 0xc2a172c62705ca 0x14f41bf84cb1442 0xcd2367c6e30dca) (w 0x8444708b25044a 0x18845f285bd126a 0x194434283fd1266 0x1fcc3d389d30992)) (q (w 0x4b44d087ed0fc2 0x1c5e489869f10f2 0x226450886650d75 0x15b438b853d0a92) (w 0x2d0427b851d1262 0x2724288892f0c0a 0x155c508479b8d5a 0x27bc4ac47bb8da2))) (q (q (w 0xeac5088a010cca 0x40c2b68716904b 0x13dc3dc892f01ae 0x2d0435d86c10d46) (w 0x24c449683ab0c0a 0x1a8e412853d0aba 0x24fa38bc4830dd5 0x19a43358b090b62)) (q (w 0x16c628d810b0d7a 0x20964d589a915b1 0x38c302879b0d81 0x1a8c44c8bcb125a) (w 0x1a8e3028abd10f2 0x16aa3cdc6071681 0x20d634383111856 0x65e0b681971341))))) (q (q (q (q (w 0xdae1b5836d0661 0x2516348869b131d 0x246c4bb85d711d5 0xd64096816e9297) (w 0x4400581189393 0x48420c8a528233 0x294e0f78be909c6 0x2b0e09982f70669)) (q (w 0x7bc387873b01e5 0x1cee140820881e7 0x4b446788251075 0x2332467c3570a06) (w 0x24fa56cc83715f6 0x246249fc10b17c2 0x25c257dc6910d26 0x2bee57d89250d3e))) (q (q (w 0x2c1630a87091609 0x25fc592c6fd12f9 0x2dc637e897e96bb 0x4b4099813901e5) (w 0x1c9440887fa9767 0x3a45468845107a 0x31fa5dec3610a0e 0x6cc0da82bd053a)) (q (w 0x13ba0d9c1c7038a 0xcba0e2c04b009e 0x1ca14ec3c1026e 0x1f3420e4073881a) (w 0x15d42bb87529783 0xbc44d14bc783de 0x2460f780909347 0x1c3a3ffc1ef0ffd)))) (q (q (q (w 0x7bc004470f83de 0x1c4e0f787128013 0xeb24a4c1ef1291 0x7bc38a43ad83de) (w 0x1c6e0f7871a8e2b 0x2523c1c1ef0f05 0x7bc268409583de 0x1dfe0f7877e89a3)) (q (w 0x1ce239bc1ef0e6d 0x7bc138473983de 0x2dde0f78b7684e3 0x1d4a09ec1ef0279) (w 0x7bc163475383de 0xb3e0f782ce858f 0x2d8a091c1ef0245 0x7bc5c34b6383de))) (q (q (w 0x27f60f789fc970f 0x30325e1c1ef1785 0x7bc35b4bdb83de 0x222c287897083df) (w 0x143428d887e8d6f 0x4044aa450d8d6e 0x17b446b46b781ea 0x2f7e38d878291af)) (q (w 0x2f86305807f04cd 0x2dbc2d484730c3d 0x2f960ff86870b2e 0x1a4394c70f0e51) (w 0x1a7c096819697cf 0x1fd25fdc0e317e7 0x25ec00a800f0026 0x189425386449807))))))))) (q (q (q (q (q (q (q (q (w 0x30361d68452980f 0x2202615c65f0b95 0x120438b4c338e06 0x1bac36885608903) (w 0x7fc18847178dca 0x30f63498c8c9873 0x316e132802d04bd 0x20b2631cb3b1515)) (q (w 0x2a042c24c658d1a 0x31fe27e89a098db 0x1f4a4f9c71313e5 0x30622b3c56b0ace) (w 0x136a641c689070a 0x321620681090a32 0x321e336867506f9 0x1a7c1a5812d0665))) (q (q (w 0x1f8453b4c8d85de 0x29de422883d0e4a 0x1b922eec23f0bb9 0x2662647c6150c36) (w 0x10dc2da4c918e12 0x32660fb831a992f 0x326e3e987bf0839 0x116464ec6ff1805)) (q (w 0x323c4cc846308be 0x89453143df87be 0x32863818c02993f 0x219a54cc2251531) (w 0x1854620486780ca 0x325c3604c418c32 0x185430b85f90c8a 0x1b8c6484ca38c32)))) (q (q (q (w 0x300c30a861b0ac2 0x3246231845908be 0x300c648839d1609 0x16d42db8c771882) (w 0x186430a861b04ee 0x265422c846308be 0x5ba13bc5fb1946 0x1d240b7461b81d2)) (q (w 0x9de13b8984960b 0x23ca467c225119d 0x1c0c4bd486790ce 0xeec14682a6930b) (w 0x1a541778c9f061a 0x1dcc40c89ab1436 0x7fc3ba88110b52 0xcfa620c5e30b2e))) (q (q (w 0x25ba120c33d0482 0x116422f8463177e 0x323a4c2c985132a 0x327413d899915ce) (w 0x9ee231845f08b2 0x2d8a49fcc89127d 0x26dc27383110966 0x51c45f857b15b2)) (q (w 0xcec08d88671112 0x95412d821f044e 0x20ec3bc87251352 0x1ad44208473108a) (w 0x178c1ef82c50d1e 0x7fc34389850d2a 0x2434479836104ee 0x13fc4bd43df84f6))))) (q (q (q (q (w 0x2ff21efc98507be 0x2bb44ca468f8e8e 0x310412a43df87be 0x248c112834910cf) (w 0x243434381ff07be 0x9dc2f182c504f6 0x263213bc2e711e6 0x185c2e882770bde)) (q (w 0x9de13b898d0c32 0x118c13b8ca11329 0x209213bc45908be 0xeb45e0427b825a) (w 0x1166381899487bf 0x117e19a866111b5 0x118e2db8c770b69 0x17460a180f902f5))) (q (q (w 0x17be01a80cf07ed 0x32022fbc5f714b1 0x15c21746198236 0x232c270832e80af) (w 0xa1c14685a89113 0x24e4383897a917f 0x13dc360427784ee 0x7fc343886691e7)) (q (w 0x19a433c5e3044a 0x4e457840678e52 0x222446747298836 0x206442287a7044a) (w 0x19ac18d48899076 0x185430b8646921b 0x7dc185427784ee 0x9de30282768c2b)))) (q (q (q (w 0xc3230bc9df0619 0x185a491c1ff0d0e 0x116230bc1ff0d0e 0x5ba13bc97b04ee) (w 0x16aa22cc12101b2 0x232a100c2010802 0x114a113c2270836 0x88c38a49398aee)) (q (w 0x26dc188497b8efe 0x48409583ac930b 0x10401f845e931b 0x1aa41a2403f825a) (w 0x26560878ab888bf 0x5ba4ccc21d04c1 0x96255cc05f0256 0x2bc620e80410092))) (q (q (w 0x5941d684e90f9a 0x88c3894b6380be 0x2bc45b187c704b2 0x39c06c8c7f0912) (w 0x21ec256812d11b6 0xeb420d84e896c7 0xdcc2964bc1931a 0xffc23b84c6991f)) (q (w 0x9bc3bd883288ef 0x91c58e426f8c26 0x2de23bdc60f16ce 0x1a25bcca530832) (w 0x2de43e94c9183c6 0x12b4004871504de 0x1542137c8191352 0x15425bcc7870ff2)))))) (q (q (q (q (q (w 0x138c4c685270ffa 0xfb441d89a909d2 0x12b426584cd08e2 0x111264ec83d0fc2) (w 0x113c2a8451f8a3e 0x328e1ff84c69943 0x175c561860f1819 0x2d9c3c04ca5844a)) (q (w 0x107456187c7048e 0x100401f8ca507be 0x13344e4852708e2 0x1d243d3867f0996) (w 0x20f440887e1108a 0x236c244887b1032 0x4b463f84fb095a 0x1a44466883b1352))) (q (q (w 0x39c24483de807f 0xb1462c487b81b2 0x2dec58983cd0676 0x3166493893d1186) (w 0x171e12c85c70df5 0x171c5b08c991081 0x171e17688290756 0x225c44c8b7b1645)) (q (w 0x31642cf85c71083 0xeac4ac45c786d2 0x21062cf88410b3e 0x230c5bd82eb1625) (w 0x2104493893d10d6 0xbe41b885c700ca 0x148c2a185411066 0x1c1418284cb0a7a)))) (q (q (q (w 0x46c42688450ef2 0x138c56c81270242 0x11dc41d89a90d22 0x20f43f088110b2e) (w 0x12b427d8369119a 0xe7c63e45c78cfe 0x16ac54a88329083 0x204441d84c50a46)) (q (w 0xbe2591c0d7107a 0x20ca5b0c65b191e 0x21045918b610d96 0x12b434883050cfe) (w 0x20ca591c8cd1076 0x31642a086c716c2 0x171c07181651646 0x11dc4c6871b04de))) (q (q (w 0x1a4433f85970402 0x1c1418284fb095a 0x1f8442287791076 0x46c466883d1022) (w 0x2b64093812b0242 0xdc417c45c786d2 0x174c5b485d886e3 0xbec35485f1068a)) (q (w 0x1b1e13b8913126a 0x1b1c591c39f12b1 0xec41b888330b2a 0x2134182867f0df6) (w 0x1a4427d84e3082e 0x16121b8c9a9095a 0x295c2f882390c72 0x244c49a82770dce))))) (q (q (q (q (w 0x1a4427d84e3082e 0x1b1e41d89a9095a 0x2d8635483cd0685 0xdc43618a0f0d8d) (w 0x14f408d87050b3e 0xf7c245871b0996 0x20f43f084cd0802 0x2b64090812b0cfe)) (q (w 0x1a4427d84e30b8e 0x233441d89a9095a 0x2d84461437186d2 0x1b1e4c88927127a) (w 0x1c141b88b618dfa 0xda456c81270236 0xa8c11743718b8e 0xc8a5b4c25704b6))) (q (q (w 0x35c3828c7d9082 0x1db45b481f701c6 0x59409080e70e26 0x2b6409585c706e2) (w 0xda446688450ef2 0x46c09385c716c2 0xdc61b4870515b2 0x2dfc53f8033022d)) (q (w 0x24c42a8819b1236 0x154208bc4c30dae 0x25fa2e3c5890dfa 0x1fdc08b85c715aa) (w 0x12242c4877b0efa 0x48422c84e91902 0x132c293826f0182 0x1c1418281610d22)))) (q (q (q (w 0xdc44d488450e92 0x80441d8819044e 0x1f84408859708ee 0x13ec1b488cd107a) (w 0x9ba08bc67f095a 0x11dc08b80d90aea 0x19fc2cb82270402 0xc1427d84ad0d22)) (q (w 0x206441e88110fc2 0xdc41b488cd1076 0x1fdc244877c822f 0x11c42938551193a) (w 0x1f8425684cb099a 0x26345904227907a 0xeb402f816e8b8f 0x1c20e477b931a))) (q (q (w 0x26343bd87c709d2 0x2d862bb84530f02 0x21143a48691126e 0x11c4293883b1352) (w 0x13ec33f84cb099a 0x233441e87e1095a 0x7dc53f4c8f86d2 0x323c5b08b671242)) (q (w 0x204442287490d22 0x11c4293883b1352 0x12b426684010996 0xda4466883d0fc2) (w 0x265a647c67f09f6 0x10046478b610dfa 0x132c266852708e2 0x13ec25686910cfe))))))) (q (q (q (q (q (q (w 0x20f43f088450e92 0xda4466883b1352 0x323e024825696c3 0x3266095805f09d2) (w 0x13a43b6816516d1 0x12b464c887b0e26 0x20ec4d488450ef2 0x2c6a64ec0d901ce)) (q (w 0x7dc07180d718fa 0x45c3828b61193a 0x13ec1b488cd06e2 0x15b448d4c7d8d22) (w 0x1bf45c44ca596fe 0x38c64e80d703ee 0x13ec1b488cd16c2 0xdc408b8c7d0d22))) (q (q (w 0x226c19141178e0a 0x16ac06b80e303ee 0xfb41f98929099a 0x175a1b8c8110fc2) (w 0x31fc40c88890df2 0x233441d89a9025a 0x2f1a1f9c3690d22 0x9640fd82a508ee)) (q (w 0x3264197865f05ea 0x21ec111837b00be 0x1de43d3867f07e6 0x20f440887e1108a) (w 0x13ec25688db007e 0x20ec4d4812d18fe 0x7ee3488369119a 0x88c1628b53065d)))) (q (q (q (w 0x175c1ce887b16c6 0x7ec3078937114a 0x236c01f8c7f01c6 0x20641b88117025a) (w 0x20ec3d387791352 0xda44668845107a 0x13ec25686910cfe 0x283c47b403f8e0a)) (q (w 0x10041378541022f 0x12b426584cd0a7a 0x4ac09088e3060a 0x1aa447785970cca) (w 0x49c45583cd0686 0x2d920fdc8df0236 0x7ec06b80e317a2 0x1aa4477859708ee))) (q (q (w 0x49c45583cd0686 0x1a4433f8ad90236 0x1c1447084fb095a 0x20ec41e88110fc2) (w 0xfc46f8a8b119a 0xf340a88bd486e3 0x1cac03481d51156 0x13a4640848908a6)) (q (w 0xe4137812108b2 0xe740db810d14aa 0x1d242cf83050d22 0x237c41d89a9108a) (w 0x149c2b2870511c2 0x100426584710a7a 0x20f43f084ad099a 0x23c433f84fb119a))))) (q (q (q (q (w 0xfc54588e306e2 0x3254274410d8b2e 0x29540fd87810072 0xe7408681b70aee) (w 0x2c8c47b8b2d1126 0x1334293853d08e2 0x12b4348867f0996 0x23c4471859f09f6)) (q (w 0x20ec4d4883d0fc2 0xfc4708a8b119a 0x6c201cc3710e0a 0xe74191829917ea) (w 0x38c44982770b3e 0x1c14470803901ae 0x13745eb4039807e 0x20ec4d4812d18fe))) (q (q (w 0xe43488a8b119a 0x1c0c4984039807e 0x82413582f8807f 0x54609086c8821b) (w 0x138c0d8c3ef0256 0x96a0dbc4711352 0x840148b7507b6 0x132c266803f036e)) (q (w 0x21143bc87490cfe 0x1a4427d883d0fc2 0x2b64466883b095a 0x14f450041fb86d2) (w 0x11a42c9893084df 0x210413784c70d92 0x210c401883d0fc2 0x26a427d84e307de)))) (q (q (q (w 0x1a4425688cd1076 0x8ba137c9330cfe 0x1cec104825904d2 0x9bc58d422f96d2) (w 0x38c07381630e0a 0x4ac090803903f6 0xfaa0fdc36915b2 0x96c162826f873e)) (q (w 0x1b2401080290533 0x4ac09088450ef2 0x1a4427183ef15b2 0x1334238883b1352) (w 0x12b427d867f0996 0xda4466883d0fc2 0xfce37e8c5886e3 0x2cd4461445987aa))) (q (q (w 0x1dc45b445d7924e 0x175c596845890f7 0x840148257043e 0x132c2668371036e) (w 0x1f8442287790cfe 0x49c096811b107a 0x12b434884fb15b2 0xdc61b488cd1076)) (q (w 0x270c059885d07cd 0x9fc13482fd0136 0x1cec10482890642 0x211439a830503ee) (w 0x9dc5bf88af073e 0x8bc20c87310532 0x1c4c3b6871b0ece 0xc14422877907de)))))) (q (q (q (q (q (w 0x12b434884fb09c6 0xfcc466883b1352 0x38c073816302ca 0x7ec1ea837101ae) (w 0x4b4090812b024e 0x1de401c8ad90236 0x2ce1b488cd108a 0x4840b1c3ed0d91)) (q (w 0x24dc2bb877c83f7 0x1b5c2a887f707b6 0xa261ed8b1b0b12 0xfb414481dd1261) (w 0x843bc802904b6 0x11c40fd8b750b12 0xe426685271572 0x19fc26588450e92))) (q (q (w 0x20f43f084ad09f6 0xa260598369119a 0x87c13786fd0bad 0x1de412d82c504ae) (w 0xa414488cd108a 0x4b409381fb0042 0x1d2455c80390236 0x132c2668471108a)) (q (w 0x1f8425684fb0cfe 0xa261b488cd107a 0x162414cc97914b9 0x5bc640848900c6) (w 0xfb4238828909d2 0x19fc26584cd0a4e 0xe427d84ad0d22 0x20f43f088450e92)))) (q (q (q (w 0xda4466883b1352 0x15b451b42898166 0x329462c43718166 0x21143bc86fd07aa) (w 0x2cc1b48371119a 0x4b408d80e301ae 0x5961448165024e 0x1de41bd8a951931)) (q (w 0xfce41d89a9108a 0xcbc19a86f91855 0xfce1f983df044a 0xfcc5bd8b651235) (w 0x20643d386fd16f6 0x26a463c84e90912 0x233434888451076 0x13ec33f84ad06d2))) (q (q (w 0x39c06c80e301ae 0x95c39d825887e7 0xdc42b683f288b3 0x2ce059828902ca) (w 0x29720b2c0210d91 0x13a40b784890042 0x9f40c781c28513 0xe9c52a82b100a6)) (q (w 0x2d941e68b130676 0x4b409388df1156 0x63e13b839d0236 0x11c463f85270511) (w 0xdc625684cb099a 0xd0c56a8665022d 0x22ac0c783cd1126 0x46c096812711be))))) (q (q (q (q (w 0x14f438288e106e2 0x12b4348867f0996 0x23b447888e309f6 0x1f8442287490072) (w 0x233441d89a9107a 0x238208bc0b31516 0x23b40c783a78e0a 0x45c07188930072)) (q (w 0x2cc47540398166 0x26a401c8c7f11d2 0x2cc54588cd1076 0xe3201cc69109ba) (w 0x7fc18582f1117e 0x165c419870511f6 0x1544227852307be 0xfbc38d87b10d22))) (q (q (w 0x7fc36d830a8167 0x1bf40594117977a 0x11c409588110e4a 0x1f8433f84cb099a) (w 0xfbc3bd87fd107a 0x26a4256869109c6 0x1d2456c81211076 0x66c27d88cd108a)) (q (w 0x2b6409581210d92 0x26a434884e307de 0x132c26684711076 0x1f8425684fb0cfe) (w 0x1bea0c7c8cd107a 0xbb432d833f0762 0x122c49a8a8f0d52 0x244c2298a5303fe)))) (q (q (q (w 0x138c1f7893711f6 0x2cc2a18705095a 0x46c42688110e4a 0x4ac2658471025a) (w 0x138c1f7877b0ffa 0x48441d89a90d22 0x1334422874915b2 0x233441e87e1095a)) (q (w 0x2252059c67f09f6 0x1a440598b2d022e 0x19fc26588450e4a 0x20f43f084ad09f6) (w 0x484364818f119a 0x138c1f78ad90256 0x11c441d89a90d22 0x13ec33f84cb099a))) (q (q (w 0x233441e87e1095a 0xe3413887ae8167 0xc2c1788283022f 0x63e49b88fb151e) (w 0x23ec0c781a30615 0x132c422872507b6 0x233441e87e1095a 0x1bf4151867f09f6)) (q (w 0xa45ba825704b6 0x19fc26680b30042 0x1de43a484fb095a 0x233441e87e1108a) (w 0x3a438288fa8167 0x58401c8c630166 0xa3430f40b38d5a 0x2ef40ff818f8616)))))))) (q (q (q (q (q (q (q (w 0x20a44228725120a 0x1a4427183ef131a 0x11c456c883b1352 0x13ec33f84cb099a) (w 0x233441e87e1095a 0x2b6441d8691036e 0x13ec33f84cb099a 0x233441e87e1095a)) (q (w 0x3a448241b78dfa 0x15420dbc1b704e3 0x1ec439b87cb08a2 0x68c141838d0f56) (w 0x2414547830b05e2 0x96c15186fd07aa 0x1334238802904ae 0x39c0318b750996))) (q (q (w 0x12b433f80b3036e 0x1c943bc874909f6 0x233441e87e1108a 0x1ab40b0803918c6) (w 0xbcc3bd89388167 0x2ef40ff8a8f0c1a 0x242c0fd8288836f 0x7ee1f68ab91352)) (q (w 0x184c30882f31065 0xa260b7837102ca 0xa241f68ab902a1 0x149c55c89a903f6) (w 0x132c266847107da 0x6dc4824151895a 0x11c41f685270e4a 0x54425684cb099a)))) (q (q (q (w 0x21143a4883d0fc2 0x1a4427d88cd1076 0x58401c8c630cfe 0x24e20a8c0b30d5a) (w 0x9c40a841b78aea 0xe448241518072 0xa2649b8bc683f7 0x123c3b685c916d1)) (q (w 0x96c15187530e72 0x117c4c5428d84ae 0x248445e85c9079a 0xa0c144828d0c1e) (w 0xbb432f82f107b2 0xa8c0fd8a8f0616 0x138412b825b043e 0x6ec23880290236))) (q (q (w 0x133429389c902de 0x39c0318b750996 0x2cc0a880050002 0x13ec25686910cfe) (w 0x211439287790e92 0x20ec40c883d0fc2 0x58401c8c63119a 0xe9c002c7030d5a)) (q (w 0xbb45cc8ae28167 0x165c1d2883307ce 0x15041ef889311ee 0x238c22785230a86) (w 0x26a434884e30996 0xf3409581211076 0x22ac09688df0166 0x13342008ad9024e))))) (q (q (q (q (w 0x12b400288dd01d2 0x318c466883d0fc2 0x13ec35681610072 0x2e120a8c2770cfe) (w 0x1e0c1508b2f0be2 0x216418589a30406 0x23c433f81db0346 0x147a0ddc27701d2)) (q (w 0x6ec0b9805b0be2 0x23bc37e88f70aa2 0x1374261815114a6 0x23c442287250e92) (w 0x105c265847107fa 0x20ec4d4869109c6 0x1c6c05981271156 0x26343fe812b0242))) (q (q (w 0x237407484cd0802 0x233441e87e1095a 0x318c56c867f09f6 0x238c35681610072) (w 0x11c40d84151800a 0xa5452383448363 0x9dc37383e70cca 0x6ec36c88f68377)) (q (w 0x2a3c18582ed06fe 0xf340a881b10052 0x49c46f88ab0166 0x2b64271811b025a) (w 0x26a442287250d22 0x132c266853d1076 0x13ec33f88dd01d2 0x233441e87e1095a)))) (q (q (q (w 0x1ab40b0803918c6 0x10464840b3800a 0x13a40b78c8102a3 0x24e4348872b131a) (w 0x26a442287490802 0x11c447888e31076 0x149c25684cb099a 0x233441e87e10166)) (q (w 0x58463184fb11c2 0xe446e80e90d5a 0x15420d8c0050cfe 0x2adc18581dd070e) (w 0x26343fb80210052 0xdc42bb84530efa 0x1d2434888e10362 0x20ec4d488450e4a))) (q (q (w 0x133423888f111c6 0x2cc29384ad0996 0x1f8400288dd01d2 0xe463188cd107a) (w 0x19fc27d86ad02c2 0x165c60b82268363 0xeb420e81db05e6 0x5bc640804100d2)) (q (w 0x1cac4c687bf09d2 0x1a442bb84530fa6 0x20ec4d488450e92 0x100429384cb08e2) (w 0x1f8425680e9099a 0x19fc27d88cd107a 0x318c46e88f111c6 0x1435681610072)))))) (q (q (q (q (q (w 0x14c1a240698166 0x23bc0c686a90f6a 0x197c0d1822d1126 0x2adc547830b05da) (w 0x263400c80210052 0x46c07488e30ee2 0x22ac09688df0256 0x71c0e58939024e)) (q (w 0x138446f88ab079a 0xdc408d812d024e 0x159429381b100d2 0x1c943a486910166) (w 0x20ec40c89a9108a 0x133423888f111c6 0x1446e80e90996 0x1f8425684fb0cfe))) (q (q (w 0xe463188cd107a 0xe638186ad02c2 0x24142cf8b2312fd 0x132c29e8a370dfa) (w 0x12b4466883d0fc2 0x1192034c67f09f6 0x2ce12b85c510f6 0x107441987c90f19)) (q (w 0x95a0c6c44f0a46 0x59411286c90052 0x1da42e284588347 0x31c29187c51066) (w 0x11c43648a5d080a 0x2df448241b1808e 0x148c2a186fb0762 0x2c7c49341bb8d22)))) (q (q (q (w 0x71e1f5839f15ce 0x24120fdcc5512fd 0x96c16281c7838e 0x19fc0d882278052) (w 0x2b6442287790236 0x20ec4d484e30832 0x12b434884fb119a 0x9ac13483c48363)) (q (w 0x1bec16282550412 0x1da42e285c30376 0x1ef43e288330f66 0x101406381310a46) (w 0x6c4010816514ba 0x21143bc867f0832 0x138c0238471109a 0x13ec466883b1352))) (q (q (w 0xf5456c84ad0d22 0x1dac3b4822e8363 0x89c20287bd0f8a 0x233442287790236) (w 0x1b1a0ddc04708e2 0x1b0c48283d5141e 0x4c43de85991066 0x840b28405018e)) (q (w 0x46c33f81b10376 0x138c02384710a7a 0x13ec466883b1352 0x6c656c84ad0d22) (w 0x1bec3618a0f12fd 0xcac0c68c9b0916 0x1b240148257065a 0x59429e884d0d22))))) (q (q (q (q (w 0x11c402381330346 0x1de433f81b1120a 0x20ec4d484e3108a 0x12b434884fb119a) (w 0xe437e830715b2 0x1f8426584cd146e 0x13ec466867f107a 0x2862034c069095a)) (q (w 0x9bc18d83e50da6 0x265c0b2c39f141e 0x24dc4d388a515aa 0x242c41982ed0e0a) (w 0x1a43098611110e 0x1f84265853d0072 0x233441d867f107a 0x9dc256869109f6))) (q (q (w 0x6361b7883280d3 0x25fa034c70300d1 0x9dc2cf86fd1282 0x14f42a781fa8363) (w 0x6ee17d89a7113e 0x2ebc10a8665162d 0x25fc1cf8a7f1606 0x6ec2ed811b0dfa)) (q (w 0x24c448d81b112ea 0x9dc01c89051102 0x1a41b383570e06 0x6c613b8b1880d3) (w 0xcfc1e383cb04f9 0x153460641bb84ee 0x920fdc0ed0a86 0x18444194025803a)))) (q (q (q (w 0x8941ef42098c26 0x89e164877e842b 0x1a406b8b07146d 0xc2a034cb71060a) (w 0x2802116c1f90706 0x122c31a422f86fe 0x1b3419886fb044a 0x9b613683bb05ea)) (q (w 0x1fea144c0691209 0x1b240c7c1ff031e 0x11c440888450e4a 0x1f8433f84cb099a) (w 0x11c1d68829107a 0x233441d89a909c6 0x2b64256869109f6 0x2b4448e428d860e))) (q (q (w 0x2dc03342c984ee 0xa0c14580b784b6 0x1b3437d428b860e 0x1234145838d0776) (w 0x1eb424283df0916 0xc321c3c3070e2a 0x1dfc04d81f90516 0xf7c64f83bf0776)) (q (w 0x1f14202844b08d2 0x3c438a873303de 0xbbc104830701be 0x7e44d943a7895a) (w 0xbcc14643c585de 0x1c940ff84010622 0x1f8425684cd108a 0x19fc27d88cd107a))))))) (q (q (q (q (q (q (w 0xbcc117830e87b3 0x211439281fd051a 0x13ec33f84cb0a7a 0x233441e87e1095a) (w 0xa3636b83d912ea 0x25d4146822f0615 0x1b5c422872507b2 0x13ec33f84cb0a7a)) (q (w 0x233441e87e1095a 0x9dc568891a845f 0xf160ff83c4851b 0xa0c12a8225070d) (w 0x7a41e2830d071a 0xa345f182ef04da 0x1f34417875f0f5a 0x3c406f81ef0e2a))) (q (q (w 0xa244bc822f01de 0x19fc36b8a3707aa 0x1de43d38039060e 0x213442287350e4a) (w 0x20ec4d484e3008e 0x12b434884fb119a 0x2412023cb7115b2 0x11e034804706c2)) (q (w 0xcb41c6828304a9 0x1c0c0234069876e 0x1fe43e08404808f 0x89a117c4710aa2) (w 0x17ec2de4227859a 0x19c12b426d8c42 0x1c543bf82270546 0x20fc48e4289860e)))) (q (q (q (w 0x3282151c277120e 0x11c436443878896 0xf921ecc4cb099a 0xe941f343f3874a) (w 0x3c40fe89e888a3 0x2de18380b688bf 0x24ca242c1ed0355 0xce444a42c98592)) (q (w 0x148e1cf8b028a3f 0x28041bf86151621 0x10464745438c42 0x11401e82568b13) (w 0x30422c4c58909d2 0x6441cc8c0307a6 0x9dc0a381b30dd2 0x110c02d83408323))) (q (q (w 0x6442ab8c03094a 0x16244f984e9082e 0x7dc333866d0cea 0x18842fd826d0b6a) (w 0x25d444f88b9028e 0x119c44083071236 0x328a0c8c3fd095a 0xb220d9c4530b5e)) (q (w 0x14f41fe897f0a86 0x28021a0c4cb099a 0x24c444f8467874a 0xc1c14c454392ea) (w 0x14f4263819101e2 0x3bc06b84ad0a86 0x22a20c8c0df01e2 0x64449e89271042))))) (q (q (q (q (w 0x15d42bb834101de 0x1594256856d0af6 0x209a0c8c2771352 0x1004179818f0e2a) (w 0x132c26683110b5e 0x15dc0d9429983fe 0x162414c81ef0aea 0x1c140c881ff16ce)) (q (w 0x13ec25686910cfe 0x1de40238039060e 0x20443f088450e4a 0x233441d89a9107a) (w 0xe24185419186c2 0x4cc06541b383f2 0x210c1c0819f078a 0x20ec104845f0f4e))) (q (q (w 0xbbc187837b0d22 0x12b427d867f0996 0x1c944f4883d0fc2 0x32e1b088cd108a) (w 0x149c065856d045d 0x20f43f084cb099a 0x19fc422872508be 0xd8425684fb119a)) (q (w 0x85610a83348197 0x12b409b857909d2 0xdda14cc0df05de 0xc244d983bb0d9a) (w 0x173a184c2ef03f2 0xd061128c9f0df2 0xe34134809b0515 0xd04232883306de)))) (q (q (q (w 0x11a4184830d04d3 0x15d42bb818908a6 0x26a414c81e9074e 0x12b417782091032) (w 0x1eac3ad81ef01de 0x1cc4004874d0e1e 0xa2e18380df0e26 0xccc11286f70805)) (q (w 0x13841344299866a 0x624184830d0532 0xe1c235857b03d2 0xa2c26385210aa2) (w 0x1cd43bc87a70e0a 0x82440c883d0fc2 0x3bc33f86911076 0x1eac3ad81ef0ffa))) (q (q (w 0x1cc4004874d0e1e 0x11c06580df0e26 0xdec422872508be 0x12b427d88cd05de) (w 0xe4183819106c2 0x62627082148197 0x32a0f4c26d1265 0x1542065c0470ada)) (q (w 0x6da10ac5af0a42 0x82410a84c707fe 0x3bc0ff84ad05de 0x6de18381ef0ffa) (w 0x15ac2b38b211945 0x37c0f78715036e 0xdec06581ff13d2 0x644177845f0412)))))) (q (q (q (w 0x13ec25686910cfe 0x20ec0238039060e 0x20443f088450e4a 0x1bf41b088cd107a) (w 0x64611285ce8197 0x52c0a0826f0fad 0x9bc47c4017802e 0x22040e38017124e)) (q (w 0xf6c12d82c51262 0x1e1c3fc8551034a 0xdb42c3830704b6 0x8401182f906e6) (w 0x101400c80030052 0xc1c3c4877d0f7a 0x149c42287550ef2 0x1f8426584cd08e2))) (w 0x13ec33f88cd107a 0x17895a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,50779349004302458756079641),(4,1805979735667294212),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,6227626728673484144964544276541618832754764227720312023875604),(18,89464347826474012186419205),(28,6198651001501764984857),(31,12885893184),(35,50779349004306307181355049),(40,7600914342913118437519),(43,1035945575865442455),(51,19948161548430509430849540),(52,28867958016372050401421255762971216944763167277079),(53,936845490187804807),(57,7969952820925654245509),(69,936845490053587077),(70,7674638263315883761800),(72,389300641935207681905832873525591345864708),(73,16711999704),(74,3189150858733424164177580376726053472253952017),(76,14462598659849064669190),(79,38884340957047103400135936313234882695),(80,71937838568131166416920721),(86,549711270947250233615007760526),(87,117110136447129),(89,402911604426822438600428409092997965217798),(91,1814678264449886407850320181292982731102233420448787382276),(92,860283745827127432),(93,837756402579759253),(95,19608465930102068645621777045735596052),(101,50779349004302458756177961),(106,63475173286816934754680979),(121,163423802254450952530827460612),(127,7969952822025031950483),(134,8194816467083355486296141260275716),(137,972894631594729605),(139,307041168638452088749129302044),(140,954862087519248519),(142,693273021504043187489376247827),(145,65968618583418611683686311699910221849),(158,212945636025492529259076435972),(168,653653801574235836525544808452),(171,9076770979996407218326),(177,3689691126247949647876),(178,9335106464569070362802),(196,231980319511140054741616868042402801705313820915843076),(198,1022574140041488761575499587634),(199,495510283129988030049272807306374804742164),(200,886400735498763035595321565225),(203,19608019702233996569353263451172159508),(209,3300651863963010210226986475856163430744604678),(216,9335183005420965167254),(217,93089354384378223936118804),(221,9076667379610442629270),(223,19608019637851744244579809760379093014),(226,999917878961578119),(244,9334935312388120674368),(247,15089819494550180372486),(248,1139548158973935773),(249,7674633757517367353480),(250,127008022667411),(253,2150165700526935801809428260470790),(256,881448370657337264749968433157),(259,10773348923201055662084),(260,15237542093418975084594),(266,484619914428539040190036082064241027481628),(275,14610298719827592028177),(278,93089686439286747905204244),(279,307039356430458420304583819268),(288,74357424264358147099312296),(297,89467041051108773781078024),(312,810700715189280789),(315,235),(317,1022566885453503851782761398297),(324,27038962371684328787810781467202397445330401542148),(326,139101173710902),(327,130870204740245898366582796),(330,9335106464568734785710),(332,37729560787594175271162140981191099420358994108438),(334,11437373169657520111647),(337,1026926824623882292),(339,7261357684282907819923501408944169),(341,487333532955966191557898434356806246760452),(343,125732343802867218601263118),(348,9113515823514512384134),(355,14905446628855839596585),(356,1139536056761712694),(357,9076843046387410460847),(359,32038895664264827462058000),(361,1062977070844739758),(368,1053948428160475281),(370,1139538263033618577),(387,548888),(389,11363464596172608667668),(394,136903694672041),(396,1040449725516685462),(407,11437260579666835849238),(411,6715326459403781218327),(412,1139548160047718557),(413,104465886920854),(417,1107989974220185750),(434,864791195288018969),(435,92367097438265),(437,93696104726487173115076646),(440,2096708343687157076980366556645598685327418915267044098068),(442,1270082716897075218),(445,933433389199311043900706537479),(456,1053948426348372113),(458,1053946228801650845),(460,1139539361270186141),(464,1053948428361777309),(470,1842008532686258180),(482,3456759796463128548495021636956875970997960708),(492,462803294846874055095127070720216266752004),(494,1318510146938183532983522861252628),(495,30830486412040401280090116),(496,106115624304785),(505,139101174481053),(506,108311694327940),(507,109411205955716),(508,116008275722372),(509,124804368744580),(514,1459221259950268420),(522,1026937276964839556),(526,1468229558850871302),(535,1035945575865442438),(552,1139516821348941981),(553,15053020595190753755202),(555,112709740839044),(556,49187358565167906968323662714765377540),(557,113809252466820),(560,120406322233476),(561,71335183677961894102401192),(562,224307217989731),(563,1139536614571647133),(571,59157542118927522824365464420080042061),(576,139101979844796),(578,3211693885309834008052624276098252147769081868),(587,9076770979996205965462),(593,184724061036560),(602,762606126775057607192802918405),(603,14757800630218742456338),(612,12544200349672429617172),(615,19275672131039408277628379748389519372),(616,1842030525603495980),(626,12617996333166656798742),(629,1906764406486890619787100750528520),(631,999917878962077846),(634,3285287),(646,977398225181523992),(655,76473782494092579695919132),(657,1139548160047718581),(659,102762974739760578751537172),(661,1040450275608510614),(662,124826092304153396034289690),(687,9335169515514481582200),(692,14610298741271156064322),(704,14967029918),(706,1071984270166769830),(708,465555461777269711263840507267469782843399),(718,15436906723),(728,9187528004530670469273),(733,1130533264211607716),(739,17614238568164834107961725334996574212),(744,7969961830870668173448),(747,76169447826614099730939934),(748,626472017450429907411179978940),(749,36573474445607390108893204),(750,4990062091780815668180820811907206),(757,16711999717),(759,896324638145159302),(762,16711999641),(763,16711999657),(779,93997708987587075187818537),(780,25091632884191240910618339889725513748),(781,693273021504043199033845661704),(783,1639378441399271468),(789,1135037413527748780),(794,1648378493358686254),(798,131407076245678),(810,116561118240852),(811,945894392933638166542572634174),(817,130568490055422470280331314),(839,1062179152141161841785389129750),(849,1139547607808778304),(859,9150292209824074612856),(863,136905708314840),(868,30225949706249592599789572),(871,344407298485793898796376122307242885414932),(902,138551350992993),(903,1751936540138848260),(904,217894373905014535678849130504),(905,1769950938648330244),(906,1787965337157812228),(907,9335115467371016847516),(908,126033542186047456325828627),(909,1823994134176776196),(910,56496977043998783962672026143597174866),(911,3514711),(912,36572293687334791498874900),(913,3514653),(914,3547445),(915,124825944559043676800860182),(916,59489889687644719326815724926044258311),(917,3350793),(922,3547409),(924,1769972931565568044),(925,10773348927599706152964),(931,3514649),(932,3547417),(938,3547421),(939,3383583),(940,3514655),(945,3219749),(946,3252517),(951,14093843957549575594046),(955,3481897),(956,3547433),(959,1783483730447679532),(960,14499618272979467206722),(961,1819512527466643500),(962,36572293687334791633207316),(963,14794766178158820032578),(964,14942340130748496445506),(965,11437512782895303286822),(966,222108194734179),(967,3579060210201176481821),(969,2531609),(970,3449141),(973,16711606441),(974,2548009),(976,3449143),(979,3547447),(980,126035018231867610875183154),(987,2040024),(988,135802303979668),(989,139102919237789),(993,3318085),(996,3318087),(999,1026900988382969956),(1000,981901280825409620),(1001,14610298737421724516418),(1002,864771401797632064),(1003,1134987379439861884),(1004,963850593599782998),(1006,1035908187637710950),(1008,3416405),(1009,3449173),(1011,3514709),(1013,122610379243678),(1016,17282053251296826546188019068156821526),(1018,80273342496864),(1021,7221300422609028972431230869250068),(1023,3434472669205577010997255577311419464090288134),(1025,3514721),(1026,1031443076219535496),(1028,1117012568181407864),(1029,103669742742809814099181590),(1030,11437526309087281061919),(1032,3416421),(1033,3481957),(1034,2924825),(1036,3383655),(1038,2231322579063310946018978504687638),(1039,108505446165401113207676950),(1040,128655813959837),(1042,1022566885453503851782761398294),(1046,2454463747326441678224943078383636),(1048,118757524684933),(1049,124826092412252981700476978),(1050,2109620692288900960889202582781972),(1051,12618117933655130808342),(1052,125356406153333),(1055,128655813959861),(1056,1139514621720789020),(1059,2352974934330993490893130210467860),(1060,93393799696301145501483044),(1061,1053948428294742161),(1062,3383679),(1063,106115154444463),(1075,31133566349611409837785129),(1080,139101979811997),(1096,12953452605),(1113,711649014467035166),(1122,1531272257522393141),(1123,125908847091925),(1124,125908376821907),(1125,13208413748962578186278),(1126,13872496536164938457144),(1127,299612623073582792313586130969),(1128,127005338443912),(1129,125908511531215),(1130,103367511535625029246705686),(1131,1108016365720871127),(1132,972894629648466067),(1133,103366404595866019574505497),(1138,9150539889658148102169),(1145,16712007769),(1150,16711491737),(1151,103366241173637),(1158,135802303979684),(1162,1491011),(1169,93091014622876103306788905),(1173,1026924081684324520),(1180,123314344738327250707513410),(1183,68916630976864702724112537),(1184,9335106468967116873896),(1185,7969961814377993781383),(1186,136354877857879),(1188,262468981064678267941168398340),(1189,108207347177530716070912096),(1190,29319587378422851043532822),(1191,75564874335441879278280851),(1192,16711868629),(1194,1116972980930379896),(1196,9335079442970970595496),(1202,8523395679932774531204),(1207,981902380337037398),(1213,17613609726801645310645872814238875652),(1216,1035953266741813289),(1218,465557455578673810629560697429427803570196),(1222,15089828501747556081668),(1226,8449599696438547423365),(1228,4706083583113257583045430704406660),(1230,103366958043227526810714191),(1231,846776247090651269),(1232,103367511432038939215175702),(1234,11363577188362450542617),(1236,3383639),(1237,3383607),(1238,1040450275608494216),(1239,19607897943394122334570776875350802452),(1240,2393542236369772647757286555721750),(1241,28317776298905680239081928889019472716925268705284),(1242,693272719272588296476533399572),(1243,12617996333166656643094),(1244,9335115471769868869780),(1245,93696104730989123407880214),(1246,93694961032856553415680031),(1247,1067452076055625780),(1248,139104798736604),(1249,1053948428495978655),(1250,14094442940699136213054),(1251,108203214782563847118823494),(1253,119307280253012),(1254,119305065365528),(1255,119305065463832),(1256,16711876777),(1257,2393611563733162676467502080507924),(1258,2531613),(1259,36573474423088291454156820),(1260,119307280056404),(1261,119307280056406),(1262,1031430430090764457),(1263,2548021),(1264,3088693),(1265,1049422284114919448),(1266,1139538264443338948),(1267,1062975421309026473),(1268,11363739315200122454036),(1269,19275672069133640936976286897315938316),(1270,1139529467276443853),(1271,16712122537),(1272,1026887242541228128),(1273,163424406791147737239764647940),(1274,1053948428160475305),(1275,977380085454536756),(1276,972894631258988692),(1277,12953551017),(1278,14647012062339038109700),(1279,9150274193224595308596),(1280,139103590645948),(1281,16711876823),(1282,16711876791),(1283,138555109081185),(1284,103366241001619),(1285,136905707823257),(1286,106115624304809),(1287,1139548159443738805),(1288,1139548159443640477),(1289,9261373529272213880982),(1290,9335025395928627650708),(1291,1044953874564694152),(1292,1053947328648847525),(1293,3416373),(1294,139101979771037),(1295,84931318742799567664070676),(1296,2793781),(1297,103065206019002957306298388),(1298,1785062519713513823478733091405844),(1299,119307280253014),(1300,157908964938879235701076567981177285410836),(1301,19275915559573569796066474858350149652),(1302,855784546259771542),(1303,1044941227764777096),(1304,139102985756733),(1305,1139541563179573456),(1306,71637415128356456358346950),(1307,12885893216),(1308,131407076188334),(1309,8560158544446727987336),(1310,1139538263033618601),(1311,972877035851686024),(1312,106114214838408),(1313,139101174366365),(1314,84628017489329076144701465),(1315,106115489980583),(1316,972863841443577989),(1317,1044961022799683748),(1318,102762974726248130400378900),(1319,93091568128783305247465492),(1320,16712122581),(1323,1139539361270243502),(1324,16712007911),(1325,93091568025198314727579684),(1326,262473514794756239832709087236),(1327,626468389160148870803238396049),(1328,12618009843965539008582),(1329,93696104730989123407880230),(1330,2810167),(1331,732891939054749636707565772838),(1332,102762273731957281459183645),(1333,93093376058319117262143508),(1334,12953493677),(1335,136904768676053),(1336,103669742715787666243502102),(1337,1053948427489239197),(1338,810733700538114069),(1339,7646755650474334818982092440109076),(1340,76171108339870595208839340),(1341,693273020434064477219409018897),(1342,117658348167263),(1343,1139516820879220900),(1344,8634116660276118233255),(1345,693273020434010430175254290440),(1346,11363577185613537116185),(1347,1053948428361834670),(1348,2353014560199572512209739983388680),(1349,11274756136),(1350,113643491687322916674248729),(1351,93090424309049696622772249),(1352,26599504225741491178561561),(1353,8117414155483744444549),(1355,9335097462319832473764),(1356,767553956484439344097144332313),(1357,105564391350312),(1358,56830784658964547859598668365763633174),(1359,2793753),(1360,1022566885453503855081363529753),(1361,215427259092119380839597547540),(1362,12618036870511105581135),(1363,1785067471473744751977227037753366),(1364,106115490046111),(1365,138551351017569),(1366,19275672138467955724196192034754838548),(1367,19275672138467955724088101795205906440),(1368,9224227824150620070042),(1369,93696104703966975753502742),(1370,8560320698775009263749),(1372,693273021577830168731614085127),(1373,990909030104334357),(1374,16712007833),(1375,136905708339353),(1376,139104999022653),(1377,93696104843579114092019731),(1378,972895731307806868),(1379,70126110225840184721842312),(1380,130857454641328),(1381,1053948427824783505),(1382,16712122597),(1383,139100369068205),(1384,139103925969079),(1385,7674638264415529607304),(1386,102763306749625409193877524),(1387,128655814000799),(1388,36573843389496063554945046),(1389,9334921796642577686697),(1390,2040039),(1391,972895730301067411),(1392,9150553435095270719608),(1393,128655813984433),(1394,106114684674215),(1396,972895729294188692),(1397,2040054),(1398,2039991),(1399,93696104730989123407626259),(1400,6612798422729536300420746847846441),(1401,3481959),(1402,1053948428294545553),(1403,138001327235220),(1404,1040435979809603759),(1405,136353804632183),(1406,93696104730989123407650835),(1407,75564874335441879278280861),(1408,103366240837765),(1409,139105000005820),(1410,130869466852455905547681800),(1411,139101174407316),(1412,7969952822025031950489),(1413,124807187701924),(1414,968391031027835033),(1415,12953550911),(1417,869298094457880735),(1418,1031423832416788613),(1422,108203214782563847118823462),(1424,123314344747336099095494722),(1425,9335079442971306139816),(1426,16644022368),(1427,9150404799263056273449),(1428,1053948427489345695),(1429,1121523858617925656),(1431,1139539361538744494),(1432,102763306749625409194074141),(1433,972894631594500229),(1435,1116992775226073129),(1436,1116992766971650089),(1437,1116991673835397161),(1438,1116976274297233449),(1439,9297978755151536250903),(1440,16712007863),(1441,139100838273117),(1442,157906306158329487247986210662206088093716),(1443,139102986404027),(1444,108202698242201285109932073),(1445,9150589481488032718968),(1446,76473708644076885393006712),(1447,767558489734897463723628347399),(1448,990910679573217301),(1450,120960709206164),(1451,7969961827575153287318),(1452,614083549412826601206813065336),(1453,1031427681311695017),(1454,16913465440),(1455,1040453574210543826),(1459,13134604256868827963428),(1460,49187399129987718734583325122975825926),(1461,11437233557518913232918),(1462,767558489734897463724165423142),(1463,107598235332395619655786537),(1464,16912425056),(1465,9334921795542864658580),(1466,693273021504043192437245681669),(1467,462803294968600701273900144005811613515780),(1468,2515281263158786803703400460992540),(1469,869298644079050780),(1471,1139516820879220884),(1472,113944505377854945593819144),(1473,107598678076773038438522948),(1474,76473192211793020410126481),(1475,37480722140567033904218156),(1477,8634058124478226407589),(1478,1044943978355630216),(1479,7221164292122016912313637610954820),(1480,108312969494662),(1481,9335165015761937146024),(1482,127008023158934),(1483,8634058129426028748932),(1485,869298094457880751),(1486,972895731106373767),(1487,70126110225840184721735812),(1488,136352327729249),(1489,16644571233),(1490,139102516584605),(1491,106115624304815),(1492,9335183041156771053688),(1493,127008492937429),(1494,136354073288824),(1495,139103590383803),(1496,9335178529859219923118),(1497,215421516141055859897210675204),(1498,2941239),(1499,1044953874766020741),(1500,70126110225840185393381574),(1501,108207678930658481849278502),(1503,2040023),(1504,556758779173054506858215528194726961496068),(1505,28317776302989068642133190450579977017154502541316),(1506,102762421323925919113617413),(1507,262472003526792244406432153644),(1508,16711868569),(1509,2040021),(1510,9335178537006179721384),(1511,139105000005852),(1513,1044961021591658672),(1516,11275280424),(1517,262470492037476332793527459884),(1518,950343643813716100),(1519,262463237744553761983627837444),(1520,1121493075581239449),(1522,7383678546517717019819654160678953),(1523,19948751844240868136501252),(1524,103366958029716727928627222),(1525,130857722839121),(1526,139104060407987),(1527,287230502265566441726428758036),(1528,9335178537006515265704),(1529,1906764406487444022121956890583060),(1531,990910679573217413),(1532,129757943029936),(1533,1906764406487444022121956890615833),(1534,693273020434118519865450110998),(1535,693275741697858329887904022548),(1536,16712122473),(1537,119860593524832),(1538,16712122521),(1539,139104194724045),(1540,103065206037019005284663316),(1541,990910679572783237),(1542,262470492037476332790507159556),(1543,9076870068535266394319),(1545,1071984270166999255),(1546,84122572750871),(1548,762606126184779812882075762717),(1549,8523368657784919343254),(1550,70126147164355531113824388),(1551,1139540462862344349),(1552,139101174309021),(1553,1139548159443738781),(1554,1031443076219551892),(1555,1139548160517480621),(1556,1062977069301235887),(1558,215427259092119380839597580313),(1559,20273120547284908781218140492195577876),(1560,11437512780696078508057),(1561,10201538584),(1562,136899466543252),(1563,12544222866020157857817),(1564,762606126775057607192803090452),(1565,1032478869355459468289500438581),(1566,113643491678315717419524149),(1567,16711983320),(1568,735371445984768881072695320617),(1569,1031445275242569881),(1570,139102651064525),(1571,9335025395928627650713),(1572,1139528917520195737),(1573,1044953874698895496),(1574,139102986592444),(1575,8560329700475564785799),(1576,93091568025198314727579668),(1577,1062977069368484009),(1579,139101174407337),(1581,1044931881915957381),(1582,990910679572709523),(1583,1044941228167471268),(1584,972861642218995733),(1585,1116991674909917241),(1586,299612924825269208975067521044),(1587,19275591001400993670946697155134767124),(1588,1071984270166909094),(1589,9335097462319832506541),(1590,589330189420618157237992784041),(1591,9076798003793396162710),(1592,1062977070777917636),(1593,70126147096801536703266948),(1594,118757524684935),(1595,887308094182588581),(1597,71335183677961894706446504),(1599,103367511432038389324652566),(1600,20106967047813607907177487843408920596),(1601,93090424349583742737989661),(1602,120960574496901),(1603,1022421581635739802),(1604,959382181498790021),(1605,693273020434064477219409002513),(1606,11437373172956055117849),(1609,92919001432212),(1611,8707908163813708079313),(1613,262474119257666047147430658054),(1615,767558491468922935149192454185)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2652102,get4 s2652102 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2652102 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa401084f516d1 0x31c09d89f30e7e 0x123c2bc84e90b92 0xc1c34880170912) (w 0x1de440c89a90cbe 0x20f43f084cd108a 0x19fc27d84ad119a 0x31e3b3810c802f)) (q (w 0x162406387c30809 0x11c400b80070002 0x1de43f084cb099a 0x19fc4668845107a) (w 0x26a427d84ad0d22 0x31e2b68046802f 0x72c04e80a700a1 0x15ec0a588b9079a))) (q (q (w 0x24145bf80f70fea 0x22044bf891b1262 0x11c2b28039018e 0x241458a83670196) (w 0x32c01c888112ea 0x5c04ec56d00a3 0xbb406580470072 0x6c40a388bc802f)) (q (w 0x18841d486e30af6 0x1f84265853d1402 0x13ec256867f107a 0x43644389971242) (w 0x260c086809d1199 0x32c02380391216 0x23340638050813b 0xbb404e80171076)))) (q (q (q (w 0x10143e18766802f 0x13a401e804508b2 0x452e80010912 0x2fb4332833e8003) (w 0x23ec37183cd028e 0x21d447c89bf115a 0x2762388a5c808b 0x1a44183883b0412)) (q (w 0x1f8426685270996 0x233433f84fb107a 0x1b0c507410d895a 0x2cc49880451066) (w 0xa4010813b09d2 0x15ec39e810d0006 0x82423880010f02 0x1a44183883b1352))) (q (q (w 0x133429384cb0a7a 0x19fc27d883d0fc2 0x12b446688450ef2 0xd0c02982b8808b) (w 0xf340a381cb0bae 0x223449388c3127a 0x15942bd80451222 0x11c06580170e0a)) (q (w 0x5e02385770072 0x14448d82fb1209 0x11c2b680cb002e 0xe633685b4802f) (w 0x24c2022c0dd03f5 0x1c1406b8905160e 0x15b400b80cb12fe 0x1bdc4194017808e))))) (q (q (q (q (w 0x14e2f485b480a3 0x144059c13315dd 0x1884499405185ee 0x13a206eca0f0dc6) (w 0x8412b841d0656 0x14441983ad0052 0x15dc4d484ad0f1a 0xa40108256821b)) (q (w 0x37209dcac3075a 0x4ec112810d0d86 0x1e243c084530f8e 0x26a418384ad0002) (w 0xbb40b241418aee 0x1c140a08209126e 0x1de43d38691120a 0x14f4293883b108a))) (q (q (w 0x19fc26584cd08e2 0x20f43f084ad09f6 0x50613b8357119a 0xa0c16681ed0349) (w 0xa4010802304b6 0xdd438283ad178e 0x1e3408680510d9a 0x1d3409d8221044a)) (q (w 0x1e1c229875d0f8e 0x15dc5bc87890f02 0x15ec0a089970002 0x132c266852708e2) (w 0x13ec25686910cfe 0x1d543bc87a7060e 0x26a441e87e1108a 0x61ab88cd1076)))) (q (q (q (w 0x1162011c02707bd 0x4ee111810d8082 0x4e4111810d09d1 0x862086c7630e26) (w 0x166c02941418c52 0x14e4838909137e 0x27a0a3c27704f9 0x9dc4e1409f84ee)) (q (w 0x69613b8a7282cb 0xe620d8c27714f1 0x9dc1ca41b784ee 0x82613b8a86838f) (w 0x2b5a134c2770741 0x9dc41f426d84ee 0x9f613b8a1884df 0x2ca2145c27715e9))) (q (q (w 0x9dc59742b984ee 0xc2613b8a5685f3 0x2502007c277001d 0x9dc425433f84ee) (w 0xd0e13b8a5e8683 0xb8214ac2770529 0x9dc00942e184ee 0x5613b80148027)) (q (w 0x17621b3c2771709 0x9dc5d8436d84ee 0xdce13b8aca86df 0x2b421bbc27715c5) (w 0x9dc410438784ee 0xe5613b8b96871b 0x27d21c8c2770721 0x9dc5c5439984ee)))))) (q (q (q (q (q (w 0xe9e13b8c6c8743 0x24da13bc2771501 0xa0416743a9960e 0xbd43b28b6b044e) (w 0xdec2c4813b15e2 0x12b408687c70046 0x26a442287790f4e 0x1072011c0271076)) (q (w 0x1c028878d0f92 0x14c1d48023000f 0x1e9c41d8307095a 0x15dc1fe80d7108a) (w 0xd5c466800109c2 0x8e33f869109f6 0x7ec4208af701b9 0x30c09c89050752))) (q (q (w 0x26a4183869109d2 0x406b87051076 0x11c2bb80050196 0x20f43f084c70a7a) (w 0x1b5c00b8357119a 0x13ec33f84ad048a 0x2104500897481bb 0xa043bf40ed81da)) (q (w 0x2bc417a876516d6 0x1f1c1bd85890276 0x1a44076810d07be 0x21143bc87a7060e) (w 0x14f42bb883b1352 0x233441e87e1098e 0x13ec33f84ad06ae 0x1c141d480dd09c2)))) (q (q (q (w 0x1b5c00b800101ae 0x91400280470196 0x1e9c41d8691000e 0xd5c4668577108a) (w 0x19fc25686d7002e 0x2414122804701ba 0x89a003c2450196 0x1c54033824b0f16)) (q (w 0xa0c2424067860e 0x1b341ba8289044e 0x19c22c832b1066 0x243a687150e76) (w 0x376183870f0ec2 0x1e0c05b81a1051d 0xcc411082470136 0x1e9c41986cd0dee))) (q (q (w 0xc1c38d87350ef2 0x7dc5b981e8816f 0x3b6176832b04aa 0x26c0d580b503d9) (w 0x9644d98221050e 0x2dc366837504b6 0x11d406e80ed1066 0xea4229846908e6)) (q (w 0x1de43d383570cfe 0xff406b87350eaa 0x243a683ad098a 0x14c18380270186) (w 0xeb4398875d08ca 0x30c09c8bb3021a 0xff4013802309d2 0x13ec34884ad000e))))) (q (q (q (q (w 0x26a44228779060e 0x41ab88cd1076 0x1406580170af6 0x15dc2ba86d70e0a) (w 0x642003c245008e 0xbb40c483310df2 0x7dc0f4839f0642 0x1c141d4806704aa)) (q (w 0x11641fe857701ae 0x2064394870f0ec2 0xc1c27d883b1352 0x89434887a71586) (w 0x32c0008027000e 0x21143bc8005008e 0x1b5c00b8357119a 0x9140658905048a))) (q (q (w 0x1141d4890a8047 0x8c263802501e6 0x1c1128ac30e52 0x438280d70aee) (w 0x13ec348867f095a 0x1418380cb008e 0x1f8442287790f4e 0x20ec40c89a9107a)) (q (w 0x1b5c00b8357119a 0x914023856d048a 0x1617a818c8003 0x2dc2003c245018d) (w 0x1e0a000c0070002 0x2c1c4824007876a 0xcfc482401792fe 0x11c2b6897f1262)))) (q (q (q (w 0x42cf82450196 0x192a000c7050dfa 0xd341bd40238c5a 0x317c104404585de) (w 0xf1c1cc40478422 0x213a029c3eb07ca 0x14c1c982f90732 0x26e2cb85a880a7)) (q (w 0x51405380ad0395 0x2b602084e8814f 0x21d205ac2711101 0x2de53a886d01de) (w 0x30e174860904c9 0x31e16a82df028d 0x51a065c12717f9 0x2b6206ec3d307a2))) (q (q (w 0xc22076c12d06b2 0x301c372864d056a 0x110a079c625094e 0xf1c0a3410d80e2) (w 0x6261f18b9b0277 0x63656d839f05ce 0x2c1a0d5c00117b1 0x187451441038206)) (q (w 0xe6413341e98a7a 0x7b610889dd0c06 0xfac0fdc2dd02c9 0xe6415c420987ca) (w 0x89e10483a30726 0x25fa09dc3cb0275 0x1c0c37e89fb073e 0x1b412e41ab8356))))))) (q (q (q (q (q (q (w 0x6ac01f424b8466 0x9c638189048357 0x165c23b41ab8356 0x6aa144c8110fc2) (w 0xe1c4bf41ab8e0a 0x16c0ba428f9262 0x1bf4382828e85bb 0x1c14381828e85bf)) (q (w 0xba6381891a851f 0x2f3c2fe86210071 0xcae10e825e8073 0x2a34619437b98b6) (w 0xba437e828e8753 0x81e1438206851f 0xa1e06b8c931101 0x11c401485a30d91))) (q (q (w 0x23aa1dac4cd0622 0x41da83d1850e 0x1c941928915008a 0x1bbc3d487030fc2) (w 0x3234059883d095a 0xd3437a83330236 0x21143d3869105de 0x19fc27d828f187a)) (q (w 0xf4426540458356 0xccc646811b008a 0xd3400086910dea 0x20f43f084ad05de) (w 0x13ec61e88450f4e 0x1c0c14781ab0cfe 0x2ce1bb83e6808b 0xc3c1bf89fb1261)))) (q (q (q (w 0x447582ef050e 0x1c0c38288450e4a 0x13ec33f8c3d01da 0xd340228ad90236) (w 0x222a000c28f0356 0x2202022c8a701c6 0x316a076c89f01c6 0x2a5a0d5c60705aa)) (q (w 0x1f4061420d841a 0x4fc0a289548187 0xa1e31c85d4828b 0x12b42668a9f1369) (w 0xb561198264851f 0x20221dac3ff16f1 0xf4637586d10c4a 0xdc21e9c63b0c91))) (q (q (w 0x1e943f087470e3e 0x17f42db43db8f3e 0x2a5c0a343df8c42 0xac41848b5b1616) (w 0x1fc301826304ce 0x105422444038422 0x2b1c02c8242880b 0x2f84131831f0562)) (q (w 0x19ac28e807f0c16 0x101202cca0b0d42 0x10165cf84550922 0xcca20ec6ff1235) (w 0x54446d44598f3e 0x1d1c38f816d02de 0x1fca0a8c351025a 0x774147445f960a))))) (q (q (q (q (w 0xeb2147c0e306a2 0x106c22989ab00a2 0x2ab429085770e82 0x7745f989b51546) (w 0x4b434f84ad06a2 0x108c252810c88d7 0xbf41058146821b 0x71e0e3831d0646)) (q (w 0xeb40a887a515f9 0x1c416a447786a2 0x71c17f82d10fae 0x2dec454831d133e) (w 0x26420e3c0d701c6 0x17dc0d8821f1776 0x262430582e71482 0x7dc06b81e885ab))) (q (q (w 0xc7c33589ee83d3 0x76c557431f8422 0x218c07d889f0a9e 0x1c403c807d0fea) (w 0x1a0c09681ed00b6 0x12b44bf891b1262 0x2e3c26340fb81ae 0xe9447d44858d0a)) (q (w 0x15243738bff112a 0xcba247c53d098a 0x54423b80490f4a 0x2de439581dd185a) (w 0xffc20084c508a6 0x12609684fd095a 0x195a0a8c0210999 0x1fbc38f8af310aa)))) (q (q (q (w 0x10642bb862f09c6 0x11de000897c88a7 0x11dc262c79b1235 0x1c1c0c6893a89c3) (w 0x449286ff1336 0x315c489418d8f36 0x63437f89270e0e 0x315c49d418d89c2)) (q (w 0x138e383847689c3 0x138227ac52f0ac1 0x11dc37f899b09c6 0x1c044bf44e18002) (w 0x150e47e84e08a4f 0x1ee448681e90dc9 0x1a1433283ab1422 0x1262ba804883d3))) (q (q (w 0x7741478bf3155a 0x1a140f4889f01da 0x4b41a884530b2e 0x12b44e7897712ea) (w 0x245434f82450002 0xedc36b85f7064a 0x7a64e884f713de 0x7a42a8c21107bd)) (q (w 0x149c2a189ef0cce 0x2ab20f4c18d09c2 0x87c40e456783b6 0x6c4038862d1482) (w 0x82c3fa83b10af6 0x243450483e31172 0x19ac1ce81a511fe 0x167c17386070d76)))))) (q (q (q (q (q (w 0xe762fb89770b2e 0xdcc193856710c5 0x206441988b9163a 0x2fbc3ef857b0de2) (w 0x227c076854f15aa 0x1a7c2568597073a 0x1b042fb897709ee 0x181c4bf86c50d06)) (q (w 0xc7a193c881025a 0x24c4193897501f6 0x1b0427b88fd1102 0x13840f483250c0e) (w 0x315c35140fb831a 0x13840f480fb063f 0x7a627b89d081f7 0x5ac02d8a3b05a9))) (q (q (w 0x26243428bef0b1e 0x24f430381c709f2 0x1fcc3a487070dfe 0x15b463f87ef15e6) (w 0x16e421d81ec838f 0x223409681c70422 0x1aec36086670a86 0x1c1c37f893d0c0e)) (q (w 0x3ec270818d0d3e 0x634383831e831b 0x241207dc4e101f6 0x63607d89110dfe) (w 0x71e07d87071209 0x99c0268a470485 0x18742d481f704be 0x2fbc05b83a50dca)))) (q (q (q (w 0x1f844088485091e 0x31fc3f987ed0e92 0x15b428e8875025a 0x241c3428597120a) (w 0x1e6c47c869f095a 0x19942fb890905ce 0x23ec4e884f70d76 0x243c303818d038e)) (q (w 0x193216ac0fb0002 0xb543108327992e 0xb9c35d89d10cce 0x63430381c711f6) (w 0x3ee00080fb121e 0x1b941f2862902c9 0x15dc0208c9a831b 0x1fb40b78c7f09d2))) (q (q (w 0x24e2020c4ad0e86 0x12b40208c7f1782 0x1124248842e8083 0x1f9c1b841c7888a) (w 0x1e443cc89a90e8e 0xdc609689a505ab 0x5b21cec6670b71 0xedc64644858f26)) (q (w 0x13a63448c6689c3 0x42a1c6ff12f9 0x266a2a7c0011336 0x13e44be45678a86) (w 0x15e63008b408ad7 0x161e34d869f123d 0xdc6074868906e1 0x162638086ff1261))))) (q (q (q (q (w 0x25fa2ccc6010d75 0x162449e85a38e0e 0x16f64e789d08b5f 0x273c2e1c9d10a9d) (w 0x30ba2e2c6ff0002 0x3a434484ad1122 0x1b142e4c34b05de 0x1a6c2cb879b1236)) (q (w 0x16bc17385f712ee 0x1bfc07d85c50a9e 0x17560fb83128b9f 0x32322ebc8fd1105) (w 0xdc41ed837f161e 0x246c2ecc12d0696 0x1a5c4ba8579122a 0x173c2a785af0d12))) (q (q (w 0x1bfc07d85c501d2 0x153c47e888c8af3 0xe4446145c58af2 0x7940eb88a910d6) (w 0xd2c4e981970a92 0xe460748689025a 0x15b41c8879b124d 0x3ec34b85c512fe)) (q (w 0xe462bc854f0b5e 0x153e20d84191819 0xe461c884f70b85 0xc441ec80290999) (w 0x15e63448a1b0fc2 0x132a051c0a30179 0x1f8464184cd076a 0x8ba1dac6891436)))) (q (q (q (w 0xc4426684cb0052 0x1e7c50d87e11906 0xbbc34484ad0666 0x170e40589a08b5f) (w 0x5ba102c20517bd 0x4ac3a187ed015a 0x132c20085c6815b 0x11622e2c4ad099a)) (q (w 0x15dc2ba83b7076a 0xed61a382ef095a 0x8ae115841b154d 0x249222ccc21114d) (w 0x11622bbc8c1026e 0x26843f687e114d2 0x1a22cc4ad0d2e 0xedc2d740078766))) (q (q (w 0xd1e1a3869f0aea 0x290c1d282d10529 0x230409b845885a3 0xe94104856d0767) (w 0x23042b780be8413 0x229c0778549044e 0x14c4928afb0412 0x137423b84e31276)) (q (w 0x41c880fb0d12 0xc041438146817f 0x1aa406e83450cea 0x1fcc39289a481bb) (w 0x2fcc63f85c307ae 0xbbc34f835d01d2 0x189c0c44209825a 0x77c556439185ce)))))))) (q (q (q (q (q (q (q (w 0xed41a343d78a92 0xeb61d68464868f 0x22121dac8fd10ed 0x1e6c1da446591fa) (w 0x16be0b283e489c7 0x2c0c1ef837f0ba9 0x1fa439286670cca 0xce443680b714d2)) (q (w 0xbbc3448305095a 0x29ac12f43df8cca 0x1bb42e5821f0652 0x20cc177868905ce) (w 0x1fa43ef87251032 0x2dc2a48a6913a6 0x1a2418284ad10da 0x15b407d82ef0d3e))) (q (q (w 0xf7c2eb8c210b2e 0x23f443c860b0d76 0x138c2fb80fb08ca 0xca435685bc8653) (w 0x7dc30582628653 0x5bc542821f00b6 0x1e9c3a48725066a 0x3a425684e70fe6)) (q (w 0x98e1a5812d05de 0x7ee0d281fb07c9 0x1a6c1efc56d04c5 0xaec0d5832a88cb) (w 0x19341f1862105f2 0x28f417381650c96 0x164c5a0849f115e 0x1f8409388010c0e)))) (q (q (q (w 0x152453481df13a6 0x3a43448305095a 0x1e6c44b41ab8ada 0x7ec3cd88ae8657) (w 0x19944f7449f824e 0x127c4e9853d0dce 0x1a240d5832b074a 0x244a0d5c56d01d2)) (q (w 0x119434d81ab0f36 0x247c34f83de8357 0xcae3cd85f70356 0x218c4d2837f0515) (w 0x2ab43f481db0e4a 0xd2c07486890996 0x26a4028804087bf 0x286c2cb84011356))) (q (q (w 0x26941b884e90f22 0x14f42a686e706fe 0x12b445c889f07be 0xbbc34f80e90d12) (w 0xc9448a834b025a 0x7ea020c5750af6 0x199445c8041074a 0x106305857b0d76)) (q (w 0x98c195893101f6 0x25dc07d83290d3e 0x17dc07d83290656 0xca407d832b098a) (w 0x7ee28e87b680a3 0x2064155426390e6 0x20d43c884010653 0x7fc2cb8c410622))))) (q (q (q (q (w 0xcae1a482ef0d12 0x68c3f385450995 0x12b418784e90f32 0x68e1a482ef0d12) (w 0x9541e2c1fd0789 0x68c1bf83e3058a 0x1dd464f83b10776 0x4cc09c85790f3e)) (q (w 0x8941778697095a 0x139a0d1c32b0692 0x2ed403343df94e2 0x219c62082570556) (w 0xd2411282ef03fe 0x35c61a80b6893f 0x1aec332833889c7 0xce6356888313c6))) (q (q (w 0xec412c879d193d 0x5d416283e500b6 0x138c1d283391486 0x68c06b80f1093e) (w 0xf7c08d81330272 0x15b413182250692 0x1a241828307095a 0x23ac131c2ef0d2e)) (q (w 0xa040fe89b28673 0x327c12c82570776 0x5f43cf877500b6 0x46c09981390af2) (w 0x8941778697095a 0x272140c32b0692 0x15e426584cd0006 0x1e7c20c85750fc2)))) (q (q (q (w 0x8ac19a8aa707be 0x12b419589e30502 0xbbc34b8689060e 0x2761a48225139e) (w 0xae2115c1390455 0x290c1f5888f0746 0x15ec3bb8259058a 0x16c19a83df0f46)) (q (w 0x278c0bc817f0236 0x3c406f822b093e 0xd2404e80d701de 0x273c3608339044a) (w 0x14435684ad04c6 0x27617786970d12 0xa520bfc6651605 0x98e1f282598566))) (q (q (w 0xf12140cadd1109 0x1fa43ef87a7000a 0x17ac45040058692 0x288c26542959146) (w 0x1af435089768673 0x138e35689cf0833 0x13a647785f510e5 0xa543cc87e714d1)) (q (w 0x1a241bf83a5061e 0x7f41d68004852b 0x1fa4392830f0622 0x96a002c34905de) (w 0x8401483eb058a 0xa5400283d9099a 0xbbc34485790eea 0x17d445140058692)))))) (q (q (q (q (q (w 0x1b9c1d889c4852b 0x122c14a83a507ca 0x14f429f85451936 0x1f9c5308a690996) (w 0x1e443cc89a9109a 0x12b400281ff0622 0x15b417786970d12 0x1609c81330692)) (q (w 0x15241d883f30529 0x1a2400289d30b86 0xd242b682ef0d2e 0x170c08d8c34800b) (w 0xa541d283e50762 0xa0400280d701de 0x138c2b684e90692 0x1a5c1838051013a))) (q (q (w 0x1a4186400585de 0x1c9464f83bb078a 0x1a617787a70ef2 0x1e6403387e702a1) (w 0xf14188825504ae 0x1e7c3ba8c9f0776 0xbbc34483070af2 0x24d2033c32b044a)) (q (w 0x19ac06a409d8bea 0x1dc35c87d518e6 0xff40bb85ff00de 0x127c263851d1266) (w 0x1fa43f98aa51642 0x46c09b80691162 0x1a24182856d07be 0x35c11288790d2e)))) (q (q (q (w 0x1eac077889903de 0x8ac18380f10e1e 0x12b417788e10692 0x27436b893101be) (w 0x1a6028800510f2 0x15b41ef813300cd 0xbbc1a4822b0d2e 0x8ba06ac225095a)) (q (w 0xc3c26584cd033e 0x15d450d87e10e32 0x4cc56183df0f3e 0x1a5c34484ad0006) (w 0xcac06a806705de 0x274115822500d2 0x1443c88e10692 0x14436b84ad05de))) (q (q (w 0x2bb443b40038d2e 0x246a001c00303f6 0x61c29640058d4a 0x19e098854f0d96) (w 0x205c40787790651 0xbbc2cb81ff0b52 0x2764fb87b680d3 0x19945e640d5873e)) (q (w 0x4c643a839f15d6 0x2763568b930139 0x2720a8c51d187d 0x35460286651606) (w 0xc02886ad0262 0x35635188fa813b 0x29a2001c003013a 0x27634480ef1446))))) (q (q (q (q (w 0x2fcc098c58f17dd 0x3a4344856d025a 0x8be0f28a7a830f 0xa0609381d7032d) (w 0x65a0c3c34b030d 0x1a242b686970262 0x20440c7413181d2 0x204c0c742959436)) (q (w 0x17143f487e50e4a 0x20a414a87ed154a 0x28ac1ff8401131a 0x1a24256859703fe) (w 0x4c61af813101d2 0x2a2a14ac1e51915 0x12a4011432986be 0x181442d85cb05d6))) (q (q (w 0xf7c3a0865f045e 0x8e0968225104a 0xf6c50d81ff1509 0x4b464683ad8f3e) (w 0x5ba1f9c0e90d12 0x1fcc5428749048e 0xbbc4d082d507be 0x3a434484ad025a)) (q (w 0x117e22f89a08917 0x13440b782990e81 0xcd454281f9048e 0xf6c16a83bb077e) (w 0x12b409682ef07e6 0x122c07486890d2e 0x1a5c48d89770656 0xb82123c91501d2)))) (q (q (q (w 0xf341a083e90726 0x49c2bd845e8533 0xd5448d42e18d2e 0x16dc1d18c768917) (w 0x24743108b030b6a 0x199436b8131093f 0x247c18289150cce 0xc350818711be)) (q (w 0x18140288aeb0d4a 0x4b440f80228263 0x1a5c256890911f2 0x19441ef40238ada) (w 0x12b4096822513a6 0x19945f8802289a3 0x23e2011c6a50d42 0x144011835517e2))) (q (q (w 0x2bac35286650006 0x63445540238262 0xc745c980d70502 0x8c46e8a8b073e) (w 0xc028856d0262 0x2bac33586650d2e 0x15ec0e781968047 0x91a098c697024e)) (q (w 0x8c57586a50d42 0x23ac02880030652 0x2e4a123c02300a2 0x13a648284e3873e) (w 0x13442bd818d1171 0x283c18e853d01ae 0x1a5c4bb8905073e 0x15ec1e085c2831b))))))) (q (q (q (q (q (q (w 0x19940c684e88a5b 0x14400286a10cd6 0x91c0118aeb0006 0x2bac35280030916) (w 0x14401188eb0046 0x1c9440987fa800b 0x902011c7e90fca 0xa020c6c33d148e)) (q (w 0x6cc3ff42418ade 0x91e09587e90e4a 0x1a2417783ad0669 0x18743fd4281825a) (w 0x1fb437587251022 0x2fbc273853d0fe6 0xcf634b8689095a 0xdfc3f987250615))) (q (q (w 0x7fc34b833d1342 0xc2c51887fa867b 0xa060748280875b 0xd94112848b81aa) (w 0x1a8435289351226 0x23844948aeb0d16 0xe0288003000a 0x139c2e5832d0df5)) (q (w 0x163f6881b10a2 0x260a028c6891875 0x35c265868502a2 0xe7c3f0866b063a) (w 0x1444858a0f0a7a 0x184434586a51242 0xcb633284ad0c26 0x90612085af1179)))) (q (q (q (w 0x260c1aa821111e1 0xa6c26586850482 0x1ee4486888701ae 0x283c372853d065a) (w 0x1f84028890b073e 0x184c256856d000a 0x1a2c33286110c1e 0x1a9449086a11316)) (q (w 0xc49b8aeb12f2 0x1631b85848007 0xa120c3c50621 0x1b44373432d9802) (w 0x13a657f8146878b 0x1f8454285a50999 0x26843f987ed0e4a 0x3a434484ad025a))) (q (q (w 0x7ce03e81f28a7f 0x2a122a2c5e311d5 0x4b414082d50492 0x92607486890d3e) (w 0x1a842ef8abd1109 0xb5628e88728503 0x21b22a6c3a30439 0x15e62568a691842)) (q (w 0x1b941f1862702c9 0xa8410182048b1f 0x163c1bf82f90626 0x4cc43781a5016e) (w 0x139c366841b026e 0x1c944d4883314c2 0xb9c2bc87e90fbe 0xc1447e82ef0ada))))) (q (q (q (q (w 0x24543458665095a 0xb541da85970d0a 0xa042f185df0d82 0x2de19686a50006) (w 0x27da099c31f10e9 0xb5405b8133063e 0x1ab414085e30d82 0x2cac19680030bbe)) (q (w 0x2de00185df0d5a 0x16dc1d1839f18ed 0x220c3108b030b6a 0x91428e86670cca) (w 0xc9a099c5df0d82 0x220c0d2c62105ce 0xb5428e86c10cce 0xc2ef86c10266))) (q (q (w 0x138a05bc0b7065a 0x247c0c38909063e 0x1a844bb86a50d42 0x4ce2cf80b7065a) (w 0x237c271818711b9 0x290c53a41878d4a 0x274c24784cc8407 0x1a1425682e70406)) (q (w 0x1fb43f087f30e92 0x23e4096856d1342 0x19940c381ab063e 0x178c2cf86a50d16) (w 0xc19680b70266 0x1514020853e830f 0x10462b89048083 0x4cc0c385451236)))) (q (q (q (w 0xcb4352868b0006 0x92424f4041816e 0x24542ef83050652 0x77c5fd4133848a) (w 0x241c482851f0ada 0x19941aa8bf10cca 0x148c48e4187848a 0x1994099818711f2)) (q (w 0x1762099c6a50cce 0x1b020c3c0e90d12 0x237c48e81ab834a 0x24543458667030e) (w 0x10409985df0d4a 0x61e001832d016e 0x1994476852311b9 0x6ac62b89068407))) (q (q (w 0x199c00185df0406 0x2dc0208133030e 0x2382020c32d0006 0x2de43c85e311fa) (w 0x21e405b81511265 0x10435089350006 0xd5424540b7865a 0x24d448a868b044a)) (q (w 0x1a9402089130d42 0x23ea099c0b7065a 0x24d4351893108ca 0xcb435289130d42) (w 0x10409988e1016e 0x2de2ef8abc8083 0xc7c17385c91215 0x184430985e311e2)))))) (q (q (q (q (q (w 0x248434d80b7110e 0x24dc2ef86bb0d4a 0xcd42e088da8267 0xd2c028879f0fda) (w 0x4b434d84ad05de 0x144291890a80a3 0x1a9449081331306 0x29644c586bb0cca)) (q (w 0x184449b80b7110e 0xc2ef80410c26 0x10631b864a8007 0x1b4c4048bad06ee) (w 0x102463b8c270da2 0x166c31085b50b6e 0x4dc29640b78bda 0x4cc13688c08267))) (q (q (w 0x27445383a50d3e 0x12b41a481ff05de 0x546000809d8006 0x5440c3c3871249) (w 0xc00080bf11ea 0x6ae19f890e82a3 0xc00080bf02a2 0x152445341518b3e)) (q (w 0x4ce17781328407 0x54423b42058d3e 0x31ac09d41518006 0x2fc18280b68493) (w 0x44c78151130e 0x2ebc0a342818006 0xf941f582b3159e 0x102438b42d5873e)))) (q (q (q (w 0xe7c08186210b6a 0x130c2f68281121e 0x5444c3859b1116 0x40e0008003131e) (w 0x5461f2824907d5 0x5062da81410b71 0x27447a82270765 0xc0c3856d0006)) (q (w 0x11640298576813b 0x2744c380b7044e 0x15b40018305131e 0x9260298924813b) (w 0x276001809d12f9 0xa0662b82d5067d 0xb5620782170b71 0xc04e8281121d))) (q (q (w 0xc9e4fd88f4813b 0xcb6348834d0265 0xece4ba85e711d5 0xddc2048bf90741) (w 0xe862db85b50da2 0xeca1dac5e712e9 0x11662ef86470c42 0x22ea1b0c3611515)) (q (w 0x4ce2d782c90266 0xe1c455832d11bd 0x2ebc09985e70b5e 0xd8434882e306ee) (w 0x4ce081809d07d6 0xddc31c870308b1 0x4cc1c982f90593 0x872099c09d0206))))) (q (q (q (q (w 0x97c62d86470c42 0xe4c17c82770c72 0xc1417389fb0746 0x11961cc8264865b) (w 0x40c2ef832d0265 0x2ebc33683a08267 0x25da196c6211606 0x27409983a18e06)) (q (w 0x241c2f388dc8267 0x177c196833f08ef 0xcfe099809d0206 0x18841bb86390c8d) (w 0xe7c23b82f90917 0x40c2ef833f0726 0x27ec19fc133013a 0x21d403f8464891f))) (q (q (w 0xe8c1c9839f04ee 0x40c2ef833f091e 0xcb44c0433f8266 0x315c477448f8bbe) (w 0xcfc484839f091e 0x40e099809d0206 0x188432382bf07d1 0xcfe13b84648267)) (q (w 0x177c2f3832d1305 0x127c4fd88f0893f 0x40c00189930002 0xcfe03f833e893f) (w 0x23c42f3848b1305 0xe8c1c982f9067e 0x177c4c58887093e 0xc08189930002)))) (q (q (q (w 0x249459b88668207 0xc145218387058a 0x2aa403388c0867f 0x2fbc492840107fe) (w 0x15241958a2b0fbe 0x229c0778a690f1e 0x7fc4be856d067e 0x2fc47a8307095a)) (q (w 0x19e2cb86851326 0x261c4c980bf0356 0x804155433f865a 0x1e8c408877715e6) (w 0x7fc2cb86850f3e 0x19c4c3448b85de 0x17ec0d5833f0bf6 0x19e4c980bf067e))) (q (q (w 0x177c2f1832d130d 0x40c03383270357 0x23409d40678006 0xcfe19688ec811b) (w 0xcfa24fc32d1175 0x178400085df13f6 0x40c03380010bca 0x274c0d1818680cf)) (q (w 0xc1c4be856d0a92 0x23d434480ef0d36 0x229c0818993017e 0x19c1cf890f074a) (w 0xddc09940bf8006 0x4ce2ef85e3130e 0xe6403f8ae508c9 0x177c445813311ea))))))))) (q (q (q (q (q (q (q (q (w 0xbe41c98103017e 0x25d205fc00300ce 0x119415d86470c42 0xddc38188eb00fe) (w 0xe4c17c80010bbe 0x17842f280671866 0x19e08180bf0002 0x2c0c29e866d0e39)) (q (w 0x1fea05fc6211402 0x1f8440884cb1686 0xb82081c6891436 0xf3443488c100ca) (w 0xec41f989250682 0x254c4c9869707ca 0x5841828b3b01d2 0x68e2b6897c8267))) (q (q (w 0x2302170c0d7160d 0x2b3c5f78b13024e 0x256410d86850a7a 0x13a219fca7f130e) (w 0xd0635483450472 0xc0338133121d 0x21a416682548267 0x1c6c1a181f70f06)) (q (w 0x35c07380450642 0x1164a9899302c2 0x13441f3853d04c5 0x23041d883bf008a) (w 0x173414e832f0836 0xbd417b87a715e6 0x1fbc3b982ed0cbe 0x2fa441283df0fe6)))) (q (q (q (w 0x4b434d8003095a 0xcb2022c22500ce 0xb364c382638bf6 0xc0d581a30089) (w 0x98c19f40458266 0x19c17082450347 0x6ae17d88ff0006 0x6ac2bd8aa91181)) (q (w 0x4cc0018045124a 0x15b447f81a2808b 0x2c9c170897d05f6 0x9140338161008a) (w 0xc19381330006 0x4ce1a58248808b 0x29a2022c0450139 0x1a2425683d7048e))) (q (q (w 0xa840b08b3b12fa 0x29d4453890f05f2 0x254c1bf839f074a 0xc02280671326) (w 0x4c415c88c0813b 0x229c0338a750746 0xc1cc839f074a 0x27447a81330726)) (q (w 0x1141cf890f00ce 0xbcc1ec40458006 0x1c943f08a8f118a 0x1fb4031805f049e) (w 0x12b441b845f0fe6 0x179c1b4867f0d22 0x247204ec0e90002 0x98c4ba413184c6))))) (q (q (q (q (w 0x5cc54f83d88267 0x22843e781db0032 0x65406e8341047a 0x194369830106fa) (w 0xf9c432837705c6 0x98c24f83cd06ce 0xda42ef867f091e 0xfb44eb40198bce)) (q (w 0x4c400c80dd87de 0x4b40958121024e 0x12b4074809d0236 0x11da04ec0010bce) (w 0xed20cac24504c6 0x19fc2568703017e 0x1fb43f080010bbe 0x2dfc098812d106e))) (q (q (w 0x2740ca85e701ae 0x54415140bf8002 0xf643368ac30262 0x9343d387e1141e) (w 0x1fb429e806300be 0x20dc2ed845f0fe6 0x177c33f8691095a 0x2740ca85e706d2)) (q (w 0x4c204ec0dd0002 0x49c2f3812d0032 0x27408d812b0242 0x2fc256800101ba) (w 0x642b681328033 0x2ca00cc0010bce 0x18e422c409d82ca 0x1c0c12283a106ee)))) (q (q (q (w 0xe4c17c80010bca 0x98c1d940198032 0x2ce4fd87030002 0x2fe54282071349) (w 0x1c843cf85a10f51 0x1a4437a86ef191a 0x425682ef025a 0x11206ec9050cfe)) (q (w 0xb2447740b38166 0x14fc13841218bc2 0xdea095c0010d22 0x4ac17441318462) (w 0x42ef859f0262 0x15b406e891a8257 0x4841cc81310256 0x29d400085df0b3e))) (q (q (w 0x1c944d2890481bb 0x4b441b87030fe6 0x484381828c8243 0x260c1b889068243) (w 0x142095c325122a 0x434883710c22 0x2414192891506b2 0x1884323863912ee)) (q (w 0x1a441ac86ef0256 0xa342b680010bbe 0xc2a000c1210ada 0xe6400040518f26) (w 0xdfc17c80dd17b2 0xe7c1d283930746 0x11403380b30032 0x191c31c82f88003)))))) (q (q (q (q (q (w 0x1165d783768033 0x4001803f1275 0xe21080048003 0x3142002c11b0399) (w 0x1294020403f869a 0x19e38380008083 0x1b74404842106d9 0x155c37340b38da2)) (q (w 0x2ce33280b281bb 0x1b9a090c06712f9 0x2964090412b8166 0x656313814682a3) (w 0x19b436982cb0dd6 0x17c40a841a38dce 0x6ae383897c82a3 0x303a103c2db15a5))) (q (q (w 0x20a40c7423d8c6e 0xbcc39288131782 0x132c19c87e90fca 0x165c51583ff0802) (w 0x3a4256868903fe 0xbc45ef418f8bc6 0x1c94419822d05e6 0x51c40b880f0542)) (q (w 0x189c36186d30b52 0x14f437586e70c3a 0x1fb40568401031e 0x178c2cb81031456) (w 0x25dc4a3897903fe 0x1a2436b84ad12ea 0x273c074800106b6 0x1a9434b86b900ce)))) (q (q (q (w 0x327a081c1510c0a 0x178c48f422d8916 0x132c19c802305de 0x8b2123c1ff0d12) (w 0x1a448d424f876e 0x91c07889770bc6 0x1b94373861d0a7a 0x19944ba835b0d12)) (q (w 0x40c30280670d76 0x40e0a88001095a 0x40c123c0671209 0x26e2f1809a8207) (w 0x1b3c3cb861d1026 0xa8e34481ff0616 0x59c1a283b107b9 0x66c10a833d0236))) (q (q (w 0x95413f821f075e 0x20a41638be504b6 0x2f045b3871b0ffa 0x2b417982f1031e) (w 0x30bc4d487771026 0x1e5c50d83ed0802 0x19c436186d30f22 0x165c151830b1456)) (q (w 0x1b5c25681ff0bc6 0xd6c344837f07aa 0x25d407486970002 0x1af435289cf12ee) (w 0x40c0a886a500ce 0x178c127891a815b 0x161c000835b12ee 0x544056806712ea))))) (q (q (q (q (w 0x2c0a056c121048e 0x1884332866718f6 0x77444f41038bf2 0x2b40818acc82a3) (w 0x155c37440ad8242 0x19c47541678da2 0x1612056c0ad031f 0x178c1954215843e)) (q (w 0x93e3a18294848f 0x96e371866d08c5 0x2a4a13fca6509cd 0x1a9c46b41018202) (w 0xe2f880028547 0x2b0a163c5e316dd 0x1a0461e42c98d3e 0xb8628785d085b7))) (q (q (w 0xb2a01fc681007d 0x17c411e42cb8d52 0xb8e1f88948847b 0x12d2174c285170d) (w 0xd5454c42f18d0e 0xbd634e8c9e85e7 0x64217bc34910cd 0x1a1410041918d3a)) (q (w 0xa9e1a482a68403 0x29da190c4fd17e5 0xd2462043278d12 0xcb61f78c9a8657) (w 0x153a053c011014d 0x1a54229433987de 0xcfe1a4848a867b 0x1a20cbc4fd032d)))) (q (q (q (w 0x1a7c1ef40698bc6 0xd0e3428b768683 0x252155c1ff0555 0xeac504409583a2) (w 0xbd61a482f483a3 0x29a195c6870655 0x178c19f40a788ba 0xd6e34683a8867f)) (q (w 0xaaa034c68700d1 0x19c48d42ab8692 0x2fa42908b7886db 0x1c7c265820108d6) (w 0x1e943f088110512 0x178c197833d0f3e 0x25d411286850b2e 0xedc256897712f2))) (q (q (w 0x1b5c1a7812d0e0e 0xad40a342018002 0xeac5d7864d0c8a 0x227c31084a905ca) (w 0x26d40f181dd10c6 0x89419787a50e8e 0x4b438383b712ee 0x8042ff8001069e)) (q (w 0x78e1b6891515ba 0x430287071655 0x63c0568aed03c6 0x78e502891a831f) (w 0x1b9c37586d30329 0x192a0dbc1b7032b 0x1312100c4a50c76 0x198a19ec18f00ce))))))) (q (q (q (q (q (q (w 0xd1c3d386130c22 0xbbc3448209191a 0x24541db8697095a 0x24140968707064a) (w 0x82600086d70e0e 0x182c1a3c0671655 0x8260c7833d0412 0x10543fa810d1805)) (q (w 0xeac0e8899f0f76 0x2ab42448048821b 0x7741478c2d0642 0x25d4342810d113e) (w 0x91425684c30dae 0xedc19289150d3e 0x27bc33280f312f2 0x41a887070c16))) (q (q (w 0x27bc3338551025a 0x182c104833d068e 0x277c17a4049831e 0x20643bb82aa81e7) (w 0xcd426f8190821b 0x63e112879f1036 0x1240e8c60511e5 0xcbc26f85cc8093)) (q (w 0x77634d879f1036 0x2792090c0490241 0x1bc22342098bf6 0xcf63938740851f) (w 0x126024856b0241 0xc02082b1047d 0x79c43641218be2 0x48400741e183c2)))) (q (q (q (w 0x13422141e78016 0x105421080030242 0x139a001c4a503ce 0xa2438f83390aea) (w 0x1fc4197879f0f4a 0x1a144bb82250bc6 0x25e4256897515ba 0x79e00083b70d3e)) (q (w 0x1ee41d5870701d9 0x411fc0d715d6 0x12427b80ad09ee 0x13f427c88808513) (w 0x1ae2197c0670563 0x246c30281e702fe 0xd9406c812d0756 0x3b4475891b01ce))) (q (q (w 0x2b4576832f1102 0x41ea80490512 0x19a056c1fb0562 0x2b4033c97d09f2) (w 0x3661cb892a815b 0x15ec09b827f0539 0x12a40f9417f8d3e 0x12438380b483cf)) (q (w 0x23f405681e90002 0x8fc02440b5815a 0x2e7a0f9c0b50002 0x164107840500ae) (w 0x1fc201831502f6 0x1374305851d0bea 0x12406b80ad0986 0x2b40f481f3016a))))) (q (q (q (q (w 0x17944bb404980ce 0x1c14000405791d6 0x25da000c04909f6 0x2d1c0a3404993e2) (w 0x3c1fd40598612 0x1b9a033c013002a 0x20441d640ad8cda 0x285205ac1ff1436)) (q (w 0x22e20f4c0fd097a 0x76c0e788630532 0x8fe2ae8c1e83e7 0x261213fc2eb08a1) (w 0x1d0c3a08a1b1352 0x2ad401984da8513 0x17c40d142998826 0x2e9c0db41a38d52))) (q (q (w 0x9641f5429d874a 0xa6c10e425987ca 0x202218ac25f18b6 0x51a197c5530ab2) (w 0x27b440442b38566 0x51a19cc66f0da2 0xe243c14297852e 0x3f44aa43478702)) (q (w 0xd463438c38869f 0x139c32784b30481 0xc9448a856d0776 0xbbc34f83350446) (w 0x286c4d589a9191a 0x264c09687430e82 0x541fa42238a02 0x90620984110026)))) (q (q (q (w 0xae21b2c3a504b1 0xae61d1839306ee 0xa7219bc12d066d 0x298a14ec1b7079e) (w 0x1fd21b6c3bf0442 0x4a1b8c0f90212 0x2d3a1bdc479092a 0x189c04e41398272)) (q (w 0x27637386eb0da6 0xd1c06d80eb0e35 0xe5e177892286fb 0x1e7c0ce8a1b06a1) (w 0xc1459b89bd037e 0x26f20cec13705de 0x2dc4c38b370c2e 0x24941778305048a))) (q (q (w 0xce417c86e68733 0x1fc02088d1065e 0x24ec44588f505ce 0x24941e083988743) (w 0x4142ae81b48733 0x6740df88a70302 0x2cdc34b83c1026e 0xdfc49282ef060a)) (q (w 0x108414781208753 0xa3e2a9832f175a 0xdfc1d4809d1181 0x8ec2c243a9870e) (w 0x134c07c843107ea 0x192c40484bb09aa 0xddc31c8201180e 0x230404e839305f2)))))) (q (q (q (q (q (w 0xa3c64283a90732 0x91405b8987070e 0x222c49d85f10742 0x140427b87070126) (w 0xc142c5859109fe 0xfac15b82f88477 0x804197439987d2 0x18241cc82648743)) (q (w 0x222c47a82e700fe 0xe8c12d43ab9276 0x7721d6c62104c6 0x248c50d818f0de6) (w 0x89417785e30b2e 0xbe41d083ac831f 0x17ec131839306ee 0x4e41be835083bb))) (q (q (w 0x208c3d3872506da 0x15744538381054e 0xbdc0c782830752 0xc144928b3705de) (w 0x7744c383871326 0x1c1c49d83ab048a 0xc14183858b0b22 0x13fc4c785011116)) (q (w 0x63e5e5823b128a 0xdbc64482730435 0xc7406c86710cee 0x2bc1cf82630646) (w 0x19a4335893e81b3 0x17ec6388c248477 0x2e82122c6210816 0x222c48789ff01b2)))) (q (q (q (w 0x63c27f85010002 0x63e2d886c081b3 0xbc206ccbcb01b1 0x12ec26942a781d6) (w 0xcf40b642f18aa6 0xc1e09682ef044a 0x2bcc1a880eb0555 0x1e7c3d18a1b0eee)) (q (w 0x285219ec34905de 0x139c06b88a70956 0xea624986488743 0xd340b68793007d) (w 0x1b845f585928757 0xe840b643ad8a7a 0x1e943a0871f0196 0xd2c0eb8c8d1542))) (q (q (w 0x2d4442343a1826e 0x1c7c273864f0956 0xebe09b89bd0f4a 0x13521dac07f1481) (w 0x1b4425d853b0176 0xe4c1bb83e88177 0xf660ee898687af 0x311c4c3833d114d)) (q (w 0xbd40bf84ab03ba 0xc1447a8349044a 0xadc1da43dd8782 0x263c1ee82f907ae) (w 0x15b41e083a11116 0x27ec46080d90d2e 0xf041d0888b07ba 0x15b434b80d91182))))) (q (q (q (q (w 0x235418743a1931e 0x1d0c3a08a1b1352 0xd2c0ef80e102da 0x72a1ebc2ef025a) (w 0x18ec05586490926 0x6621eec32f0dc2 0x2940e581c30a72 0x2fdc26a80f907ea)) (q (w 0xae413640a589a6 0xc3a0e5c3a10387 0x26a427389b70c9e 0xae63a187411436) (w 0x26a44db835107b1 0x2ff43a187411436 0xc1463188f501c2 0x12721d0c88b024e))) (q (q (w 0x18ec0548423175a 0x134c5fb880907ea 0x6dc373866f0da2 0x2a62ae887103d2) (w 0x21a215cc2b902d9 0x72c0c3424f849e 0x124405d88088397 0x192c1d38ac90dc2)) (q (w 0xeb21d3c5f30c8e 0x26f41d787a51006 0xdfc2b683c10692 0x74c1d388f5030e) (w 0x1a5c26e85811182 0xddc1d288a70746 0xe9e17c86390726 0x1e6443487470529)))) (q (q (q (w 0x7fc11c830b0142 0xf5c0708987124a 0xc1444580b718c6 0x28611388f50c72) (w 0x4fc24981990391 0x1b841ee80ab0c92 0x29209fc553065e 0x192c0a28bad0976)) (q (w 0x4fc31c85f1190a 0x18e41d381650142 0xe4c17c88a706ee 0x1a5c1bf83a50746) (w 0x2964fd80a18ada 0x32c34381ff0511 0x318c09380e1130e 0x23d4182888b016e))) (q (q (w 0x1ce407581b28197 0xab431a882b0e26 0x123402186590df6 0x215c0e084e509ce) (w 0x61450d87590e3e 0x1e7c3d287a70306 0x4dc1a489bd037e 0x23d40c382ef0782)) (q (w 0x2a445381d3014a 0x1a5c26e85811182 0x16fc2b6899312a6 0x157404e40438142) (w 0x4b4111816c814b 0x87c12980408153 0x46c0d18345065e 0xd4417689b70be2)))))))) (q (q (q (q (q (q (w 0x1d1450d89a90eee 0x19414a87430e82 0x1aa41e683e110d2 0x261c0ff80a9124a) (w 0x2dc63180e103be 0x29445383051116 0x29c2ee40a991ea 0x199433684930922)) (q (w 0xf3c31386e50c92 0x18dc1c383e702ca 0x1b94320828e814f 0xcbc05383770da6) (w 0x89c0548387013a 0x72c0508043014a 0xae2021c0d90ada 0x2761b1812701c2))) (q (q (w 0x9dc32386210629 0x1c0c02140a18be6 0x1a3c3d240439746 0x29e09b8c8d0696) (w 0x2a607081df060d 0x5b205bc0011395 0x8043a484391576 0x1b4404d8809102e)) (q (w 0xb6434381ff0cde 0x6dc4c386e70c3a 0x15741d28871183e 0x49c0eb88a703ba) (w 0x2dc44583a118c6 0x3ae2b6830511ea 0xe9445383d70491 0x2ea209fc88b06fe)))) (q (q (q (w 0x21c40db86e70402 0xf0405388a70aba 0x182409f8053124a 0x3ac17380b71116) (w 0x307a029c8c10ada 0x15741d288710256 0x189405940eb8be2 0x10419786eb0dce)) (q (w 0x229c06582e7027e 0x263c28c85f101d6 0x15b434b88c100a6 0x229c1eb818680a7) (w 0x9b4445837f074a 0x1c0c2b68053016e 0x2e8c02180d90d2e 0x14e21b864a8087))) (q (q (w 0x20ec3d389a91539 0x2ce34886b5108a 0xc6a05bc12d045d 0x59433880cb8416) (w 0xe7c1738a0d0b1e 0x2b3c022821a81d7 0x135430480528257 0x42c583405389b2)) (q (w 0x18c43178098827f 0x215c37d87130382 0x18c02f80650eb2 0x1e943d386590966) (w 0x894179817f0e22 0x26609383c106aa 0x2640a2c26f1249 0x222c47a88c112a6))))) (q (q (q (q (w 0xcbc31c80588133 0x12a4020864b05ca 0x8bc43482eb0be2 0xf041aa8aa10e82) (w 0x263c0a281270ade 0x23d409f888b0132 0x229c46081d30ade 0xf445074059974a)) (q (w 0x16204cc39f065e 0x1a5c5d1839f13f6 0x10c381890f01b2 0x16c17580a280b3) (w 0x2eb4117817110d2 0xd5411288250e82 0x4aa051c45d025a 0x29fc17d8b1311fe))) (q (q (w 0x192a095c39f01d6 0x85441241458be2 0x13ac3a08641082e 0x1b4c032822f0dca) (w 0x514175837710d2 0x28c4c78637094a 0x4ac4928b27025a 0x23d409f888b03be)) (q (w 0x3ac1cf80990ada 0x2e9445380591746 0x3640218703121e 0x1661a48a8a8087) (w 0x29a04cc69f07ad 0x941a840a38782 0x26c40b87790e4a 0x1a1c2f181ff00d2)))) (q (q (q (w 0x1c52034c22505de 0xeec3bf82cf00c2 0xb2409c836d050a 0xcf40348a6304ae) (w 0x89419582f70bc6 0xc9448a82ef0d3e 0x12141a8406183fe 0x2942053c0e103be)) (q (w 0x2f2c02140d98d4a 0x1a456089228087 0x1440b940eb85de 0x316c2a686e480a3) (w 0x308a0a2c31504be 0x1b4412041998aba 0x274201ccbcf0072 0x146c0c741a38a2e))) (q (q (w 0xc344ef880c831f 0x59417788b90367 0xdfc1c383e91236 0x7261c983770746) (w 0x7220d9c2ef0365 0x23ac4ba81c983fe 0x72e021825906c2 0x9b448d880d1171)) (q (w 0x6840ce41dd870e 0x6cc2bd8a1b06a2 0x22e41d8879f05de 0x9b41f281dd1236) (w 0x7fc4be8697070e 0x72c2ae889f0392 0x23ac4ba83611072 0x676021890512fa)))))) (q (q (q (w 0x2762bd81cf0139 0x300c31d84a50c91 0x96a0d0c5530ab2 0x6841d186210bf6) (w 0x18841c982f906ee 0xddc1e941a184c6 0x6720d9c39305f2 0x25f20cec0430342)) (q (w 0x6760ce8043146e 0x25dc4a586f1119d 0x24c20d0c91b11d6 0x10c4be87051646) (w 0x42c00b41c9833a 0x86a00bc3050dae 0xe7c17d8a7f11fe 0x218c0b283e08397))) (w 0x73e0e781db1172 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,4706091025262152837369700164223144),(2,8191210140077751648279),(3,14905446628856175190060),(4,1805979735667294212),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,9335011874132683071584),(12,76473265998790206305050800),(17,844307751627136604152753627156),(18,89464347826474012186419205),(28,9335083946572275892393),(31,11363739317949035880468),(32,127558852665520),(33,139102515896407),(34,1139536612759666865),(35,8560320680631456932009),(36,1035953266741813344),(40,1785000614852978234564148115701768),(41,71939203793845049261105300),(43,1035920281392980064),(44,92362802389045),(48,17614360282429495871688017083852202013),(51,124809201172684),(52,32644797613768524266119209),(53,936845490187804807),(57,7969952820925654245509),(69,936845490053587077),(70,515041394060995091872133292168),(72,389300641935207681905832873525591345864708),(73,16711999704),(74,389300641935232441916208542080267184160785),(76,1967626490881175717851449484615705),(77,107598678076772488547999780),(78,2454463742490701506278277685420057),(79,4422080338314117699579800034803847),(80,626469599487903020087214702761),(81,26599578012717785949642777),(82,9335011874133152882845),(83,16783471058410490938723294546621571094),(84,160630392964740320843905568956520660705305),(86,139103456428220),(87,117110136447129),(89,20106926453280817346578104861594148886),(90,8458391268877382425671391185805332),(91,5679314875989667099701046549880849),(92,860283745827127432),(93,5131999341600316051704229162893468),(95,6247705145133938837241673724141572),(97,11342758033),(99,12483698857),(101,846776247694762153),(106,1139547607807819828),(108,16711852215),(110,1139548159376588957),(117,6247608631146257103082712321138729),(118,702645111196655637),(121,11400551742402673942569),(125,6235476935654773530676),(127,7969952822025031950483),(128,8117414155484079988869),(129,9335174033409303806120),(134,8621046651157975999391358970568708),(137,972894631594729605),(139,307041168638452088749129302044),(140,954862087519248519),(142,693273021504043187489376247827),(144,1040445325591249030),(145,65968618583418611683686311699910221849),(149,1139516820879220895),(152,574473093752453557095543177385),(153,1139516821214101600),(156,767558490878600102642631122951),(157,106115691372716),(158,212945636025492529259076435972),(159,1139527816666587289),(160,626467786025566774630070681732),(162,5132068669869625429635903767519398),(163,12483674284),(168,702614322790277145),(171,9076770979996407218326),(177,3689691126247949647876),(178,106115691282591),(179,1139540462795194525),(191,26599578134316626766774303),(195,1139547058119573558),(196,869298094457880748),(198,609136019684333936175377432744),(199,1121513417351692441),(200,108202919607636518030991401),(202,139102986404014),(203,2393557092255555536847344857432084),(204,1139548158973976733),(206,9335169511114690330711),(208,7261672145537692730165050108207129),(209,16711852201),(210,76473118411324070578102441),(213,16643981377),(216,9298230997419579277484),(217,9335115465172194959549),(219,139102986289309),(221,9076667379610442629270),(223,19608019637851744244579809760379093014),(225,16980123807),(226,999917878961578119),(227,70126184012817578937352326),(228,76473708702627530852859991),(229,76472970675218252400263336),(231,58337607546849487151669273),(232,2039897),(240,702645111263600673),(241,136903693959222),(243,96218610131089),(244,1139529467276009619),(246,1031430429688012936),(247,15089819494550180372486),(248,1139548158973935773),(249,76471679358049257768853529),(250,127008022667411),(253,2039961),(256,127557241798831),(257,9150287688079015387221),(258,26599578147827425649008671),(259,936844940431990920),(260,139103590695108),(262,9335097462319832473769),(275,139101174309023),(277,255042247670922653255986462727),(278,19608222563472465505014597166687494185),(279,693275741697817789794676293649),(285,9113718510237695410329),(286,135255434215631),(287,1139540462392582301),(288,1031444175731146949),(290,1139536614303375508),(291,31133566480215799031472148),(293,6494042136800291659911),(295,69124886174960333673105761955024674836),(305,139103590424764),(308,106115557081245),(310,12953551007),(311,12953510069),(312,12080586804),(317,1022566885453503851782761398297),(318,105015844151461),(319,1139516821348786321),(320,16980123829),(323,9076843046387410395302),(325,106115489849489),(326,139101173710902),(330,693275741697817789794676277265),(331,103916332499109),(332,70126147164368727669645445),(334,1139531664957104285),(337,130857387729111),(339,93091014604860055328366597),(341,7261835529744121302002566739337220),(343,125732343802867218601263118),(344,83568857112661),(345,105015844151468),(355,13134545706772720951337),(356,11437373169657520111635),(357,1044962122311065775),(358,9335169500120110530660),(359,32038895664264827462058000),(360,1139531664957186205),(361,1062977070844739758),(362,1044961022799421573),(365,13872496536165005320245),(366,84122707066889),(367,12281913440),(368,968391028141875336),(369,32039670540121858879045636),(372,4575283464424686755886),(376,1139531116745236676),(377,93695551328666361425813529),(378,11437445230550093045801),(379,3800484172986658979881),(380,139101174472878),(388,139100905971886),(389,11363464596172608667668),(396,1040449725516685462),(399,1139547607070482496),(400,232759024658426834214059188244),(403,933434598162037657476048125972),(404,92362802372633),(405,10957829906074121445417),(406,32040297760945562395926534),(407,9335169515514951745656),(411,819741999438700567),(412,76473819473161766634635384),(413,104465886920854),(414,93997782959210404992327709),(415,93997782959226897801060393),(416,1906764406487333341657515841339414),(417,56494340006368608151984496294695583748),(419,14905446626656480772125),(423,74961259836229473207877752),(424,93091014604860055328464916),(429,13872636157100376653877),(434,139102986444957),(435,9335097442526072922257),(437,93696104726487173115076646),(438,93696104703966975753576489),(439,1139548157161939118),(440,959350843269759072),(441,106115020087441),(442,1270082716897075218),(443,12953534641),(445,1076480171736342663),(446,262463237855265752723526688774),(451,16980123831),(454,12953510045),(456,9335119960524209971369),(458,981902929958592644),(459,93091014622876103441031209),(460,139101174366375),(462,1112516666678870180),(468,1071986468653228208),(469,2454389457624683023001919437324308),(473,1026913082138239072),(474,106114214838425),(482,139102986657980),(493,28409253977494771330067935834976720441966164361236),(496,106115624304785),(506,108311694327940),(507,109411205955716),(508,116008275722372),(509,124804368744580),(522,1026937276964839556),(524,136903694008416),(526,12214837302),(535,1035945575865442438),(555,112709740839044),(557,113809252466820),(560,120406322233476),(563,1139536614571647133),(576,139101979844796),(587,9076770979996205965462),(593,184724061036560),(603,14757800630218742456338),(612,12544200349672429617172),(615,19275672131039408277628379748389519372),(624,11437373174605322559513),(625,9335165015762272690344),(631,999917878962077846),(634,1004424227167240348),(646,977398225181523992),(659,16912220225),(661,1040450275608510614),(673,16644022392),(687,9335169515514481582200),(691,16913465464),(692,14610298741271156064322),(704,14967029918),(706,1071984270166769830),(708,1572989),(716,136905708314793),(718,15436906723),(721,16912449601),(733,1130533264211607716),(757,16711999717),(759,896324638145159302),(762,16711999641),(780,25091632884191240910618339889725513748),(781,693273021504043199033845661704),(783,1639378441399271468),(789,1135037413527748780),(798,131407076245678),(810,116561118240852),(859,9150292209824074612856),(863,136905708314840),(902,138551350992993),(903,1751936540138848260),(905,1769950938648330244),(906,1787965337157812228),(907,9335115467371016847516),(909,1823994134176776196),(911,3514711),(913,3514653),(914,3547445),(931,3514649),(932,3547417),(938,3547421),(939,3383583),(940,3514655),(951,14093843957549575594046),(955,3481897),(956,3547433),(959,1783483730447679532),(961,1819512527466643500),(962,36572293687334791633207316),(970,3449141),(973,16711606441),(976,3449143),(979,3547447),(980,126035018231867610875183154),(987,2040024),(988,135802303979668),(999,1026900988382969956),(1000,981901280825409620),(1001,14610298737421724516418),(1002,864771401797632064),(1003,1134987379439861884),(1004,963850593599782998),(1006,1035908187637710950),(1008,3416405),(1009,3449173),(1011,3514709),(1013,122610379243678),(1018,80273342496864),(1026,1031443076219535496),(1028,1117012568181407864),(1030,11437526309087281061919),(1032,3416421),(1033,3481957),(1034,2924825),(1036,3383655),(1042,1022566885453503851782761398294),(1046,2454463747326441678224943078383636),(1048,118757524684933),(1050,2109620692288900960889202582781972),(1060,93393799696301145501483044),(1062,3383679),(1080,139101979811997),(1113,711649014467035166),(1123,125908847091925),(1124,125908376821907),(1125,13208413748962578186278),(1129,125908511531215),(1132,972894629648466067),(1133,103366404595866019574505497),(1138,9150539889658148102169),(1150,16711491737),(1162,1491011),(1185,7969961814377993781383),(1190,29319587378422851043532822),(1191,75564874335441879278280851),(1192,16711868629),(1194,1116972980930379896),(1196,9335079442970970595496),(1202,8523395679932774531204),(1207,981902380337037398),(1213,17613609726801645310645872814238875652),(1226,8449599696438547423365),(1228,4706083583113257583045430704406660),(1230,103366958043227526810714191),(1234,11363577188362450542617),(1236,3383639),(1237,3383607),(1238,1040450275608494216),(1239,19607897943394122334570776875350802452),(1240,2393542236369772647757286555721750),(1241,28317776298905680239081928889019472716925268705284),(1244,9335115471769868869780),(1245,93696104730989123407880214),(1248,139104798736604),(1251,108203214782563847118823494),(1254,119305065365528),(1256,16711876777),(1258,2531613),(1260,119307280056404),(1261,119307280056406),(1263,2548021),(1264,3088693),(1267,1062975421309026473),(1268,11363739315200122454036),(1269,19275672069133640936976286897315938316),(1270,1139529467276443853),(1271,16712122537),(1276,972894631258988692),(1277,12953551017),(1278,14647012062339038109700),(1279,9150274193224595308596),(1280,139103590645948),(1281,16711876823),(1283,138555109081185),(1286,106115624304809),(1287,1139548159443738805),(1289,9261373529272213880982),(1290,9335025395928627650708),(1291,1044953874564694152),(1293,3416373),(1294,139101979771037),(1295,84931318742799567664070676),(1296,2793781),(1298,1785062519713513823478733091405844),(1299,119307280253014),(1302,855784546259771542),(1303,1044941227764777096),(1304,139102985756733),(1305,1139541563179573456),(1306,71637415128356456358346950),(1307,12885893216),(1308,131407076188334),(1311,972877035851686024),(1312,106114214838408),(1313,139101174366365),(1314,84628017489329076144701465),(1316,972863841443577989),(1317,1044961022799683748),(1318,102762974726248130400378900),(1319,93091568128783305247465492),(1320,16712122581),(1324,16712007911),(1325,93091568025198314727579684),(1329,93696104730989123407880230),(1331,732891939054749636707565772838),(1332,102762273731957281459183645),(1334,12953493677),(1335,136904768676053),(1342,117658348167263),(1345,693273020434010430175254290440),(1346,11363577185613537116185),(1348,2353014560199572512209739983388680),(1349,11274756136),(1352,26599504225741491178561561),(1357,105564391350312),(1360,1022566885453503855081363529753),(1365,138551351017569),(1366,19275672138467955724196192034754838548),(1368,9224227824150620070042),(1369,93696104703966975753502742),(1372,693273021577830168731614085127),(1374,16712007833),(1375,136905708339353),(1378,972895731307806868),(1390,2040039),(1391,972895730301067411),(1392,9150553435095270719608),(1396,972895729294188692),(1398,2039991),(1401,3481959),(1404,1040435979809603759),(1408,103366240837765),(1409,139105000005820),(1411,139101174407316),(1412,7969952822025031950489),(1414,968391031027835033),(1424,123314344747336099095494722),(1426,16644022368),(1432,102763306749625409194074141),(1433,972894631594500229),(1436,1116992766971650089),(1438,1116976274297233449),(1439,9297978755151536250903),(1440,16712007863),(1442,157906306158329487247986210662206088093716),(1444,108202698242201285109932073),(1445,9150589481488032718968),(1446,76473708644076885393006712),(1450,120960709206164),(1451,7969961827575153287318),(1452,614083549412826601206813065336),(1454,16913465440),(1455,1040453574210543826),(1462,767558489734897463724165423142),(1464,16912425056),(1466,693273021504043192437245681669),(1469,869298644079050780),(1471,1139516820879220884),(1472,113944505377854945593819144),(1473,107598678076773038438522948),(1478,1044943978355630216),(1480,108312969494662),(1482,127008023158934),(1486,972895731106373767),(1487,70126110225840184721735812),(1489,16644571233),(1490,139102516584605),(1493,127008492937429),(1494,136354073288824),(1498,2941239),(1499,1044953874766020741),(1500,70126110225840185393381574),(1503,2040023),(1505,28317776302989068642133190450579977017154502541316),(1506,102762421323925919113617413),(1508,16711868569),(1509,2040021),(1511,139105000005852),(1513,1044961021591658672),(1516,11275280424),(1517,262470492037476332793527459884),(1518,950343643813716100),(1523,19948751844240868136501252),(1524,103366958029716727928627222),(1527,287230502265566441726428758036),(1531,990910679573217413),(1536,16712122473),(1537,119860593524832),(1540,103065206037019005284663316),(1541,990910679572783237),(1545,1071984270166999255),(1546,84122572750871),(1548,762606126184779812882075762717),(1549,8523368657784919343254),(1550,70126147164355531113824388),(1551,1139540462862344349),(1554,1031443076219551892),(1556,1062977069301235887),(1560,11437512780696078508057),(1563,12544222866020157857817),(1567,16711983320),(1569,1031445275242569881),(1570,139102651064525),(1572,1139528917520195737),(1573,1044953874698895496),(1574,139102986592444),(1575,8560329700475564785799),(1577,1062977069368484009),(1579,139101174407337),(1582,990910679572709523),(1584,972861642218995733),(1586,299612924825269208975067521044),(1588,1071984270166909094),(1591,9076798003793396162710),(1593,70126147096801536703266948),(1594,118757524684935),(1599,103367511432038389324652566),(1600,20106967047813607907177487843408920596),(1603,1022421581635739802),(1606,11437373172956055117849)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2652102 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x129409082eb013d 0x5c402d806510c6 0x246c0d0812d039e 0x2e9444f88eb0396) (w 0x21143a48c03073e 0x140c35a883b1032 0x1c1449880171102 0x10c1d989750cfa)) (q (w 0x49c0b6409f8d22 0x2dfc0f988b901ae 0x8f40d041218256 0xdbc332866d0242) (w 0x206404f827304ea 0x1ad4422883b0e92 0x300c00b88810a06 0x227c0e485530ab2))) (q (q (w 0x19f41d98691174a 0x674382893112ea 0x220200bc04312fa 0x24c400b8369027e) (w 0x23ac4be819d0e0a 0xe7c09940178086 0x25f400b8a370b3e 0x2ca00bc19d0086)) (q (w 0x27e09b857b0782 0xd12059c00113b1 0x246c08d82310276 0x1e9c4d4880d09ce) (w 0x165c2d38817101e 0x18ec05089770092 0x187431283fd1806 0x2ec33486770956)))) (q (q (q (w 0x2cc26a89b909b6 0xb9c4ba867d0d22 0x9e413982d1120a 0x22e42bd84dd0b02) (w 0x182410040a1844e 0x2ec3128c030167 0x160405084f71372 0x89c17384dd04f2)) (q (w 0xbe40ca40a185a2 0x42410e824a8177 0x9cc17380a106e2 0x10344cc40a18176) (w 0x14c21d84390576 0x14e13984d509b2 0x27628186910139 0x12463282ef1235))) (q (q (w 0x2ac16182350462 0x18ec04e88b902ca 0xdfc31280e11806 0x66437386e3113e) (w 0xb9c029866f0976 0x140c48280bb04e6 0x14e4be80a11102 0xeac0ed81e710c5)) (q (w 0x300c2ef8200813b 0x73c31286d11902 0x2741bf86eb0dce 0x1a4409680a31172) (w 0x2ec13982e70cfa 0x186204ec3630a06 0x4ec0f98a2d0bbe 0x19f404e891b0262))))) (q (q (q (q (w 0x2ec13982e712ea 0x1a44482850306c6 0x177c1438048813b 0x1fd448d809f0466) (w 0x2b41c888b90cca 0x2940cc810f01fa 0x27444f83a5183e 0x140c1b1805301ae)) (q (w 0x19f448280a11102 0x315c05d897d12ea 0x300c17380b280a7 0x27ea04ec5590aa6) (w 0x14c021809d05f2 0x111a029c043002e 0x14c51b409d894a 0x300a029c04312fa))) (q (q (w 0xe404fc5530ab2 0x31c61481468073 0x188433686d3041a 0x30a417c40a18bfa) (w 0x2845818a3705ce 0x14c31085fd0072 0x5e00b804312fa 0x5a01cc0cd0229)) (q (w 0x19940a240179796 0x10e30382e713de 0x5c029c70312b9 0x12943e840a18002) (w 0x19341d2887102ce 0x184162861d113a 0x258c02c82f700d2 0x5c00083d511ce)))) (q (q (q (w 0x28e27186ba80c3 0x372001c0030fa1 0xe9443880030da2 0x13dc09680a7113a) (w 0x25842fa809310fa 0x245c030805905de 0x1814051890115da 0x25744af80a112ce)) (q (w 0xe00b800111ce 0x1ae427b80a91399 0x2274480810300b2 0x2bb41d2839f122e) (w 0x259c2ff88e704c6 0x18634d8001002e 0x17fc0308a5912c1 0x2574001805312ce))) (q (q (w 0x257432a80170002 0x259a001c0170002 0x400b895d0e06 0xc7c1cc804280a7) (w 0xf54001805305ce 0x274433381a48087 0x180c38189670b32 0x5c000895d0086)) (q (w 0x5c4ae86550006 0xb6417c40038002 0x10e07980ea802f 0x26a029c3a50149) (w 0x17c402040618c3a 0x102c28c84d28083 0x28628c8c248127 0x28e301840b0885)))))) (q (q (q (q (q (w 0x29623e84790b69 0x10fa054c10918e5 0x3a027c449009e 0x2ac2055c4a5094e) (w 0x53c18c40b3878e 0x3ae5c086b4818f 0x5b2079ca4f0995 0x25ea081c50501d2)) (q (w 0x2a426941098442 0x1a6461840a989b6 0x4861c78376821f 0x1a0c0778c091661) (w 0x1940ed80ea8257 0x189c1d186ea8263 0x24040008902827f 0x59e24c8648828b))) (q (q (w 0x1f420cac84906a1 0x2a220cec96f0002 0x199450941a183fe 0x3ae28380ea834b) (w 0x57a0e4c5070d69 0xc50341cb8016 0x13cc29a8582839f 0x8426441dd89de)) (q (w 0x201c3a480e702e6 0xfd20f3c8010fc2 0x23920aac15d02aa 0xf41a1415d8a12) (w 0x7ce5e2816d02e6 0x82e3698393129d 0x132c01e802105c5 0x8360b681730992)))) (q (q (q (w 0x1f5210ac67709d9 0x448b421b8e02 0xc041bb42239232 0x8ce3038a2e844f) (w 0x26ea11cc5f91839 0x4343cb4249869a 0xfaa086c2ef0f22 0x40a125c3e504fa)) (q (w 0x494117425383ae 0x4ae1c5812a845f 0x9cc148829b05a5 0x96e1128ab284b3) (w 0x51a12fc57d18dd 0x13ba0ddc1bb0602 0x20d213ac4990936 0x12f407f42778b2e))) (q (q (w 0x9e6244832c81ff 0x135213bc1ff04ed 0x50c279427d8aaa 0x115422e85628513) (w 0xe5420f800e851f 0xab615f81468523 0x24442618bbf0289 0x5145e58900828b)) (q (w 0xae60058114828b 0x1934325829f0559 0x1bfc0a2429f86f2 0x13e45f742ad920a) (w 0xf8a161c56d0d06 0x129c5e94227844e 0xb6417c8044858b 0x13c429b8678808b))))) (q (q (q (q (w 0x13b2068c0cd01a2 0x1112168c4b90a1e 0x1dc5ee42e59722 0xc062168c1a85f7) (w 0x28e03884230145 0x14ea008c0110571 0x29a215cc4d30bde 0x1c940778307949e)) (q (w 0xc3640087e1100e 0x2e5218ac50d09a9 0xb920aac40d02aa 0xb9628981f5084a) (w 0xaca18dc14902f9 0x58a149c3790526 0xace26684cb08e2 0x220218fc65d1069))) (q (q (w 0x443f432d8dfe 0x9042da434590fa 0x134c2aa801086c3 0x11121b7c4bb09ae) (w 0xe3e1fb83f50be2 0x2da1cac0e11505 0xd8c30d40b786aa 0x1a61a480688743)) (q (w 0x82a065c39b0195 0x17ec162420b8792 0xa262608288858b 0x4e21b6c34906d9) (w 0x19fc0e441398d3e 0xa4e149829e8393 0x2da0a5c14b1285 0x141c1d040b78a02)))) (q (q (q (w 0xaae17782aa853f 0x9da117c355045d 0x1a7411642778bc6 0x29e1af80a6845b) (w 0x10a075c67f01d5 0x13f41ed40438692 0x2234074891086bf 0xbbc1af83348743)) (q (w 0x9a40c980b286bf 0x2db412a40b38daa 0x50c0a687f48327 0x18842dd8b0284ab) (w 0x8400e883484d3 0xcac52d8257021a 0x7fc2cb82ef044a 0x43607e8c5c803b))) (q (q (w 0x152c2a0822504f1 0x4e419a88db09ce 0x1f844d589a90996 0x13f425687430e82) (w 0xbbc341812d0d3e 0x39c0b7413981d2 0x2d0449340e780c6 0xe9e57982aa84f3)) (q (w 0xcd412b87a300c6 0x18e2f181ff0656 0x286c1a880e50555 0x1e8c57987770f3e) (w 0xebe2b68340875b 0x266c1d9c70312fd 0xf4e381899a87a3 0x1a6c096822506bd))))))) (q (q (q (q (q (q (w 0x9e41e8435f8d12 0x1a8460042798bbe 0xf4447b85e31322 0xf440fd83a087af) (w 0xf5c2f5898887b3 0x7ec44643db87a2 0x26441efc35f07bb 0xf444ab899707b6)) (q (w 0x244402c83d711ee 0x21aa1ecc3d904f2 0x1d0446180b706e6 0xd5413d817f016f) (w 0x264411281fb111a 0xf642d1893d0bd6 0x13e425683d71312 0x25fc2b688f707a2))) (q (q (w 0x84159427984f2 0x1ddc3f382c904ae 0x1e443cb87991356 0x8943448a250622) (w 0x9ee25682ef0456 0x25fc27c84ad075d 0x255c1ef42b3844a 0xdce1e881ff132e)) (q (w 0x265c17a83bb1365 0x7f40ff81f905de 0xe7455f41f992ae 0x267459084c707fa) (w 0x1e7c3d287e10e3e 0xe8406f81ef03f2 0x7fc4c485f906e6 0xf444ab899703ee)))) (q (q (q (w 0x16411588f70d12 0x25fc27c891105de 0x305415941ef895a 0x95c44680d700b6) (w 0x286c3bb8a850622 0x1a2413c879f0f46 0xbbc02c88f7044a 0x1a0fcc1ef1222)) (q (w 0xdfc136893d0706 0xb7412b4007932e 0x1c52d87970eee 0x255c06b80f10e36) (w 0x8415540078d12 0x20643bb825704f6 0x289418887910f2e 0x4b459f888d000e))) (q (q (w 0x7e417a83350236 0x1a2434f832504f2 0x16411588f7044a 0x25fc27c891105de) (w 0x9ea003c1ef095a 0x1c16480df067e 0x25fc27c822503de 0x244402c827911ee)) (q (w 0x1662b6897e800f 0x37e4c88add07a1 0x2dc49e4007800e 0x15b4383817f104a) (w 0x1c4bf84f9095a 0x23dc1aa812d044a 0x1e1e883dd01be 0x249a05bc1fb07a1))))) (q (q (q (q (w 0x1e1e8800715da 0x37e0748127032d 0x2232078caed07a1 0x30c43540b7816e) (w 0xc841a081e5043e 0xbbc096834b00b2 0x2dc07480f1124e 0x1c4bf84f9095a)) (q (w 0x77c5bd83ea80b3 0xff42528442816f 0xaec266863d1472 0x7b44c481b10d0a) (w 0xb9c0b5805b1482 0x38c5bd831c8187 0x1f8405b80c301ae 0x31fc3f987ed0e92))) (q (q (w 0x249c27c84ad025a 0x25fc2b686970f36 0x3ec2ef86a105ce 0x27bc33580cb132e) (w 0xf4402c8145000e 0x2dc55e888c816f 0x16407d85df07a2 0x25fc5558997000e)) (q (w 0x296c1be89e8800f 0xf4a02cc34d0d02 0x2de057897f031e 0x31d2061cbc91335) (w 0x30a065c14d0a26 0x25a400389730766 0xb452540b7816e 0x1aa016c67318e6)))) (q (q (q (w 0x243a035c2eb0952 0x5da061c2ad04e2 0x11fc04740f18292 0x9cc16b80b9017a) (w 0xf9409083e8811f 0xb9c02381b0817b 0x1de40c940478736 0x1b9207dc2210f4e)) (q (w 0x1c0c4b541218366 0x21fc284896a824f 0x5ae14080c2828b 0x1ad406b84f709a9) (w 0x2044392883d007e 0x30a0bbc34d102e 0x1c244b4417f873e 0x534180418f8006))) (q (q (w 0x437f80068327 0x18b402389fa832f 0x215417986fb11d6 0x2fa43f9871f0f4e) (w 0x257409b857b0d8a 0x25ac4bb88b912fe 0x25cc0038968808f 0x11c0d8c6ff026f)) (q (w 0x2f40b283b115ba 0xa0435d868b14da 0xcb41408137083a 0x181427b8281026e) (w 0x9bc3db85110a2e 0xb3a023c1fb0186 0x4b416140bd80ca 0x8cc15b829683db)))))) (q (q (q (q (q (w 0xde4149843d1482 0xb9c4e883e907d6 0x79454841ef8c0a 0x218445b895b1232) (w 0x404c889c83cb 0x1bfc09b83a50446 0x4ec0b28a7d03ca 0xe8c0d8409986fe)) (q (w 0xfac14984a90132 0x14445e5860507d2 0x75c06f40998f6e 0x239a06fc8af122e) (w 0x31fc45a885f045e 0x32343a087a50e3e 0x29f434b80df1542 0xf1c1e481e5066e))) (q (q (w 0x6c206fc3290762 0xbac06f83e50726 0x2f2c0f7809906ee 0x7b204cc7b70a22) (w 0x18a06fc0e90a8e 0xcc11c4063844a 0x18142058c251496 0x26402341e58a2e)) (q (w 0xdb41b580bc8133 0x7412b860d050a 0x1a417b832b075a 0xbbc34a81ff0bc6) (w 0xeb417a40bd844a 0x74404c41ed85de 0x14441a281b08133 0x1ab44e687b68363)))) (q (q (q (w 0x130c0d887b683a3 0x2660fd809903a2 0x246a0d8c0e906bd 0x25720e8c09915da) (w 0x199c33481e50362 0xcd41d689750d7e 0xbbc1948305044a 0x106409688eb12f2)) (q (w 0x1a6448a8a0312d6 0x1fd406087128363 0x12a4035808b0eba 0x19443181eb05d6) (w 0x39c5228ab902de 0x25fc0958139113e 0x3a400084ad1172 0x25ac4ae812d040a))) (q (q (w 0x6c427b85110a2e 0x744177897911d6 0x7bc1948aed122a 0x11c04c888107aa) (w 0xadc121404783f6 0xd2c34e806280d7 0x108c21f406385de 0x266113818c8117)) (q (w 0x3062f88425176d 0x17a431080450c99 0x4ae10382f881cf 0x25aa09cc70316e1) (w 0x1c04498418d8006 0x7461e58af88363 0x149a0f2c00312fd 0x10ac2c241eb8006))))) (q (q (q (q (w 0x7fc41a41ef8c6e 0xdec22341f985de 0x22320fec4450b0a 0x5245ab4205865a) (w 0x88625d827c840f 0xfe2026c04d0b09 0x1540fe4223801e 0x7ac4b540558096)) (q (w 0x7f6009822283d7 0x2892111c1d71521 0xd2c4d74227863e 0x14ec06783f48457) (w 0x24f2067c4d317ee 0xae426a422f8b12 0x5e2119c6d10aa6 0x107c103426d8292))) (q (q (w 0x9c62f88c6884df 0x5e1f4801707c9 0x2a2106c0e90419 0x30a054c5190816) (w 0x11c54d41118222 0x9ce4758bd911ea 0x2e5213cc2ff0185 0xc74061427b829a)) (q (w 0x42e08580c284fb 0x452140c3230185 0x3dc0614115860a 0x41e08380c281ef) (w 0x30a107c20f0185 0xbf40614285862e 0x84610880c28527 0x86210bc2170185)))) (q (q (q (w 0xc1410e4219860a 0xa5e51f80c2843b 0x30a156cb010185 0x2c3406142b39612) (w 0xae618480c2856f 0x30a161c8d90185 0x256406141138226 0xb5e62180c28593)) (q (w 0x31ca16eca0f0185 0x1ee406142f3860a 0x466182811885fb 0x30a057c0af0185) (w 0xc140a042ff960e 0xb5616a80c28283 0x8e211dc23b0185 0xc1401c4239860a))) (q (q (w 0x3fe07f80c28073 0x42180c30506dd 0x2dc0614011860a 0xb6182802c816f) (w 0x3062054c3050151 0x2445f340c385de 0x5a40e083890076 0xd3a048c2a7061e)) (q (w 0x3f422b43059816 0x2fdc01c43099816 0xc760bf827c862f 0x4ce498813312fd) (w 0x5b2000c001000d 0x1f840794007943e 0x16d2079c6891436 0xc7e20486230bf6)))))))) (q (q (q (q (q (q (q (w 0x135c019829b0431 0x199c334839d0b6a 0x2ac22442198d72 0x11c49743218bf6) (w 0xc96383896a8647 0xd4416380270555 0xa4c125402785de 0xa4e19283228497)) (q (w 0x282155c12712e2 0xbec40240a1820a 0x2a2191c5191192 0x12940fe40a98bf6) (w 0x232425d832588f6 0x7f2054c0a90646 0x279c222847d0922 0x19cc28c840b0c06))) (q (q (w 0xc8c46482fb0976 0xc9416b40a98152 0x232425d83230152 0xb5e2f68c4e8153) (w 0x112421f806f07ed 0x111403f823880df 0x23241fb895507f6 0x2a4599840b0566)) (q (w 0x86211cc5fb0a32 0x146405482b311fa 0x154c2b3840b0bf6 0x24c23d82390026) (w 0x2ccc2fd806f094a 0x102c46485190152 0x4c2a981388433 0x1bc252809308f6)))) (q (q (q (w 0x8644648b330bf6 0x86620585190152 0x11142b1807f0281 0x8641fb846107f6) (w 0x2ccc2fd806f08f6 0x2a415980a10126 0x1be20588c90a32 0x158c033862106c1)) (q (w 0x140c1b1805080cf 0x218c440838b03b6 0x1c0c4b5897f113e 0x292c0d1856703ee) (w 0x12a402d85fb00de 0x24e5288a0680a3 0x25f44bf80470361 0x14433381390126))) (q (q (w 0xac040803909de 0x14bc2a98c2501ae 0x12a425280670976 0x102c222843f08f6) (w 0x19a028c5fb00de 0x17ec2058c4505e2 0x6345b8408191a6 0x3092050c7030127)) (q (w 0x102c03c802b005a 0x2840408b70805b 0x29bc2b340a98e06 0x20605480810bf6) (w 0x25c400180a90acd 0xa3a054c0810152 0x10bc21a84991466 0x2040548add038e))))) (q (q (q (q (w 0x1462fd840b00a2 0x914339831f0ac5 0x1440088301184a 0x452028c06f0816) (w 0x136c33984bd0532 0x1bc205805109a6 0x312c00940518bf6 0xbcc1fc831f00e2)) (q (w 0x265408686730976 0x1442fd840b09a6 0xfe425280a28103 0x102c25e81fd05e6) (w 0x129404540a38bf6 0x1c344aa408b8026 0x16d43218bcb07d6 0xfdc1fd87f5087e))) (q (q (w 0x28c61280fd035e 0x156c2aa808b0aba 0x102c2fd80510102 0x28c01683208147) (w 0x102c02880810aaa 0xb5422d402d8bf6 0x88433981fd0116 0x17ec08889f9184a)) (q (w 0x146205802d01fe 0x116c1fc806709a5 0xb407f85fb08ae 0x13a033c0510816) (w 0x44a040c08b094e 0x19a045c2d50ce6 0xb4045840b0102 0xda454540678bf6)))) (q (q (q (w 0x28e28181448103 0xbc4054c1390acd 0x199c35c80670816 0x71422240fd8bf6) (w 0x73c4b8410d884e 0xeca0a0c97d0223 0x13416b41458e12 0x19ec098404d8852)) (q (w 0x227c43188eb00ae 0x28c0a2808112fe 0x4340a0804d040a 0x18fc33c8bcb0d16) (w 0x292c2da8211050a 0x14c402784a901fa 0x309426980d70a5e 0x19c25d82f108c2))) (q (q (w 0xb407f80510116 0xb62fd806f0816 0x136016850b0141 0x502027c6210271) (w 0xb428b850b009a 0x1460c48924805b 0x30a033c7010001 0x27844f440818e4a)) (q (w 0x340e5408b85b6 0x28e0fb82688143 0x75c09283c10455 0xbe437540fd8d32) (w 0x4360158ac481ff 0x4c608f81290e1d 0x50622a845d0ac1 0x51634480e9000d)))))) (q (q (q (q (q (w 0xfd412a842702ad 0x1bc11d82c30226 0x12e428782b7015e 0x2f245ae40af8556) (w 0x626140811382fe 0x6220d1cbc91649 0x2f244be41af820e 0x25dc21282148363)) (q (w 0x50430e87eb0136 0x1e7c40882c90dca 0xbb433883570666 0x2f2413e82fd12fa) (w 0x9cc0d180b702fe 0x1a640d781f7041e 0xa5c13688b90782 0x5ec0a7891b0236))) (q (q (w 0x25744ba8685020e 0x68e05584408283 0x6220d7c26704e5 0x5060838141042e) (w 0x44e0a081130559 0x25f409c810705fd 0x2bc15581130a2a 0x41e37e80b6815f)) (q (w 0x1fd407b8279063a 0x2be15581b1015e 0x41a07bca0d04e5 0x32c057410782fe) (w 0x5ac05b40af8556 0x2d22057c0af0dfe 0x5344aa4113976a 0x92c13e41418286)))) (q (q (q (w 0x41e08381898502 0x150a026c04d12b9 0x6240bf80b7020e 0x7ec2a140b7808e) (w 0x2572083c0af0002 0x42c05789ff031e 0x41a05bc0b703f6 0x2bc05b80010dfa)) (q (w 0x1b60368272815f 0x299a05bc14d02f9 0xee41de877705d2 0x1e1436b84730f2e) (w 0x4142b1827706a2 0xbbc56284d301ae 0x1a40ff85e1069a 0x11143048273044a))) (q (q (w 0xfd41fb845708c2 0x1f3c459838f0fba 0x2bc03782e1016e 0x25d2082c5130636) (w 0x141c40c804d138e 0x38401f882d0f22 0x41e48d82ef0d1a 0x25d441180810099)) (q (w 0xed4139801d0322 0x220448d834d0d02 0x227c0bf837f020e 0x25dc15d862d074a) (w 0x20620b82f90c72 0x188462984351481 0xaec04080570092 0xe1c040c2f90c72))))) (q (q (q (q (w 0x15f400880ce820f 0x27c6018b550da2 0x13dc4ae8c450972 0x3840c6882d0392) (w 0xeaa008c881113e 0x1b8c0ed8533000a 0x12a4368857d10c6 0xb1462985071806)) (q (w 0x15c0248621009a 0x18e431d80110bbe 0xb041ac8693031a 0x20f417782b5057e) (w 0x26ac08788b91436 0x227c070803f0f22 0x246c0bf837f074a 0x197c1a840059102))) (q (q (w 0xff407085ab0023 0x142c50a84d7113e 0x13634381ff0972 0xbec11e8a171805) (w 0x15e2f886730a6a 0x33e2bf857d1805 0x12e462282330521 0xce4373410b884e)) (q (w 0x74404c414d865e 0x4fc05d83910276 0x7840a888808133 0x5fe382897c82a3) (w 0x6262c187eb0789 0x25540c7c7030fe9 0xc3ec4191977e 0x116c0c7880912a2)))) (q (q (q (w 0x6c63eb845708c2 0x11840d881910339 0x6463eb845b08ae 0xa4a0cec60904e5) (w 0xc0c10541c58006 0x72e289826e838f 0x9220e7c69906d9 0xd241cb41d18d26)) (q (w 0x7f628c8b3283c3 0x30a102c5050445 0xd2411640c38d12 0x34606980d08417) (w 0x7e2069c6890619 0xaf404741f98692 0x762f1801c811f 0x2f2013c349004d))) (q (q (w 0x1a4c0bb40bd8692 0x83e303827282ef 0x9ca108c2e704e5 0x17cc13942158bfa) (w 0x1ee03d8272842f 0x9ca03ec07d04e5 0x1d4139407f80fe 0x1c6038827280eb)) (q (w 0x9ca10cc23104e5 0x8dc1394221846a 0x84e10982728447 0x9ca03cc07904e5) (w 0x994139422d84ba 0x8ce13082728463 0x1112106c6890419 0x2e3211ac51300fe))))))) (q (q (q (q (q (q (w 0x111211bc19d00fa 0x74211cc07f033a 0x11c10d423b8782 0x63c0c8c9550322) (w 0x5bc00f8310831f 0x76c07540e581ca 0xd0c0b140e381c6 0x243a6818b089e)) (q (w 0x222075c0c5007a 0x15a413585930942 0x29a423a82e301d6 0x1cb43cc87e7186e) (w 0x4f43878715134a 0x3cc3a18173007a 0x34e06280e901a6 0x4f40d689d51349))) (q (q (w 0x1d0c0b9803d01a6 0xf606280e901e6 0x6c4f58661099d 0x6e344801f0042) (w 0x1d443f18795060d 0x5cc00d803d0352 0x3a434480f30e86 0x7cc2b886fa8037)) (q (w 0x73c53180bf0552 0x26ac42687e30f2a 0xefc074874f0ea2 0x8cc10b898e803f) (w 0x298c108821f0452 0xefc3d08021839e 0xe1449d871b068e 0x18cc37d403d83ee)))) (q (q (q (w 0x30dc23a820d0ad2 0x1fa43d38020817f 0x7dc01e8853017e 0x1c54074817300b6) (w 0x24ec38d8347077e 0x1f9c05f4021870a 0xf63c88799109a 0xefc01e80210621)) (q (w 0x3a438a871b068e 0x215c05f40218d12 0xf63cf87a70fc2 0x8456e8bbf12d9) (w 0x401e8a630452 0x1c0c17786990716 0xe041c4877f077e 0x298c15486fa8043))) (q (q (w 0x1fa43ef87a7109a 0x113c2268529041a 0x7c01081a70316 0xefc3a5869901d2) (w 0x7e1c083890efe 0x15a404480b10b25 0x1bbc2c940218e5e 0x20040d3802108de)) (q (w 0x132c3f487e10eaa 0x5cc00f865906ea 0x1d2c1c480e90d12 0xaa42b486fa803f) (w 0x298c4d983ff0cb2 0x21341888c3714d2 0x1d0450d87e11356 0x1d841df801f0e86))))) (q (q (q (q (w 0xbbc4fe81310efe 0x1a2408f81290d32 0x7e1c4838101d2 0x860238bbf125d) (w 0x6944c780610241 0xb44c3850b172a 0xac02581b0807b 0xff45628441019a)) (q (w 0x142c4cd803d058e 0xe9406e402b83fe 0x28845e2403d8da2 0x12e177834b054e) (w 0xd2c0ef801f0035 0x19740ca401f824a 0x1a2401184cb0cc2 0xf545d1402383fe))) (q (q (w 0x1fc0ce844680c3 0x28545ce83048113 0x2c625c855d0a16 0x20c40a580f5031d) (w 0x2da05fc14f15d2 0x3e40c740b780da 0x53c11d891a818b 0x78411040cd8236)) (q (w 0x174c05680bb06fe 0x24c431680d384e2 0x1a3438286fb0272 0x3762f884250d4e) (w 0x17c421286a701a5 0x18e431f80fe81a7 0x34e382893101a6 0x215c06e86c512fe)))) (q (q (q (w 0x15943f583c11436 0x25d448d879f0f4e 0x103c0a780cd09da 0x2ac22281dd097e) (w 0x6e40608077094a 0x17c421286a70a26 0xc6402b896481d7 0x10940fa80eb04aa)) (q (w 0x4e202bc5130d4e 0x13bc0d287eb179e 0x8e4252840f04aa 0x22628981b90112) (w 0xdfc1d280c3113d 0x1bf438289310266 0xbd43cf8a1b0272 0x25dc1a683c10112))) (q (q (w 0x1bc4ae859f00ae 0x77417d809c80df 0x1aac0a78adf09e6 0x6e42fd806f1236) (w 0x13409c406f8a26 0xd440e480d712ba 0x204450d83630bce 0x1364d5883b0f3e)) (q (w 0x38444f81e90271 0x218c4ae81d502d2 0x1c403e829f02be 0x1340ce844700b6) (w 0x22e408787a50e8e 0x46c44083630d1a 0x672044c91b05de 0x3045db897700c6)))))) (q (q (q (q (q (w 0x2240a98159031e 0x25d408d82df1236 0x3a411340899102 0xff4203895d0a0e) (w 0x3ae0ff85e706c6 0x3fe05e83b703d9 0x55c21f80eb1771 0x3ae44089750112)) (q (w 0x33c60184bf16bd 0x22e407584a7094a 0x1a34177804d021e 0x3fc4bb85f10d4e) (w 0x25d433e888106c6 0x22c074895c809b 0x132045c4f70a16 0x19f407f8977084a))) (q (q (w 0x179c0ff808b06c6 0x6ba026c88112ea 0x83c360408b80b6 0x25f4501896a81d7) (w 0x58427b85070562 0x47e023893081ff 0x25f4498816b0271 0xe45aa4129823e)) (q (w 0x374362897f007a 0x1e7c3d38a1b10ae 0x246c05083c1021e 0x25f4016897502c2) (w 0x15945ca8931008e 0x2dc2050c8b91756 0x300c3f580a1070e 0x22425384a5019e)))) (q (q (q (w 0x13dc5ca84251756 0x3fc4ae802d02c2 0x4a4498804712fa 0x25f41c381388113) (w 0x4e206ec0470143 0x20540b44131988a 0x3840ed811b1706 0x193444f82750c3a)) (q (w 0x1bf44bf81e90c96 0x1c403e87f510c6 0x111c5db83fd00b6 0x300c14884a5087e) (w 0xd8c4ba868709ee 0x5840268211033a 0x12406e891b0262 0x25f40448977005a))) (q (q (w 0x25740948931008e 0x5dc5c1404d81fe 0x1b8c373861d06fe 0xbc404f86d107fa) (w 0x4e403ec45d0d0e 0x12406e891b009a 0x25d44be808912ee 0x24c427b802d008e)) (q (w 0x3fc4ae84b90252 0x13dc03180ea809b 0x30fc4ba4089825a 0x13dc352891b0112) (w 0x25f456e89770252 0x376026896b0a06 0x140c4be84f70d7d 0x25d404481e281d7))))) (q (q (q (q (w 0x2b744bb80dd01d6 0x1344b5850312fa 0x5f2026c12909ee 0x7ec050408980fe) (w 0x28602688811262 0xea206ec0cd1171 0x32c44040eb8936 0x97c05540cb809a)) (q (w 0x22e40c78bb70292 0x7d421286a70be2 0x25f405784f700ae 0x24c4026888103f6) (w 0x3c445c40ab8196 0x82c10881ae81e3 0x25d402480f10782 0x103c01a8b9112ba))) (q (q (w 0x3403b8445081a 0x7ec4be80af09ee 0x246c498804d1102 0x2ac4bb80cb0142) (w 0x1fc0828b9e801b 0x25d437e897f0086 0x28448d83c100de 0x24c40fd897d015e)) (q (w 0x13040d280ab12ee 0x32c00687f504aa 0xd627b804d1102 0x16c4ba83fd0341) (w 0x129c50b831f087e 0xd445c8089019e 0x1fd427782890cce 0x1a0427b800d04aa)))) (q (q (q (w 0x2bc050891b069a 0x13444081fb12fa 0x2ac4bb80cb1262 0xdc4123895c801b) (w 0x941d3403581ae 0xf0417a87850f46 0x95c02d803501e2 0x8944ba81ff0656)) (q (w 0x13dc2ef819d0bf6 0x2bc050891b069a 0x13444081fb12fa 0x2ac4bb80cb1262) (w 0x10e08982f4804b 0x87c1988bb51195 0x165c02182110462 0x2bc177834d0bc2))) (q (q (w 0x1e1412a8c6080df 0x6bc10f81f70426 0x25f405782110462 0x204322407783f6) (w 0x82413186210862 0x179402185950272 0x13dc037897500ee 0x2bc050891b0d1a)) (q (w 0x13444081fb12fa 0x105c05589771262 0x25d2037c025001a 0x16542cb81390412) (w 0x1fc21985e50086 0x2bc050891b00de 0x13444081fb12fa 0x105c05589771262))))))))) (q (q (q (q (q (q (q (q (w 0x191a021c025001a 0x98c31080450102 0x284012800d0272 0x13444081fb12fa) (w 0x16c078400d9262 0x7fc195803504ae 0x1794112800d12ea 0xf0445c81490112)) (q (w 0x32c05589770086 0x13dc050891b069a 0x22040fd897d015e 0x25f40498931009a) (w 0x36026888103f6 0x9660182910139 0x5fc5df81eb0019 0xbc086400d801a))) (q (q (w 0xd340578930805f 0x1374049403586a6 0x4e2021c1fb12fa 0x10ec0d7404d8006) (w 0x33c0c4406f9772 0xbe40378bab00ef 0x109402086390272 0x134093804f0092)) (q (w 0x1934241864b1262 0xae403b404f8bbe 0x18ac5d580410c72 0x49c20a8049043a) (w 0x13401b85b30536 0x192c3268483009e 0x24c410887050bbe 0x39c09c40378e0a)))) (q (q (q (w 0x17942f3897712ea 0x5aa026c7051262 0xf0409281d51362 0x25740c781c71172) (w 0x218c285807900e2 0x8dc21f84431102 0x18e42128147046a 0x1884313891b0092)) (q (w 0x3409c818d070e 0x193432580370d5e 0x1c14498804d0422 0x8d400240378bbe) (w 0x98c32382d3020e 0x8442ef80490c42 0x822026c387031a 0xbe4372404f8b36))) (q (q (w 0x22e2037c63f0c72 0x3b41d88165168a 0x27c299895d190e 0x51c17c80bb0a7a) (w 0x191c2c286270442 0xf444f81db00de 0x22043688211001a 0xf40378c12807b)) (q (w 0x246c0268425046a 0x4e40c683870da2 0x24c435986b10bbe 0x12942538c030e0a) (w 0xf601b84a910c6 0x25dc4ba804f0271 0xf601e85e50bce 0x634368806f0545))))) (q (q (q (q (w 0x179c4bb89750272 0x300c38289310bca 0x13601b84a5094e 0x25d406989df03a1) (w 0x22e45e782dd0782 0x2d7c08d80cf0a5e 0x63425f86d10a56 0x246c25284a71806)) (q (w 0x13ba027c139070e 0xb4c297800504aa 0x18841318bcf0c8e 0x1b440278049081e) (w 0x177c09c818d070e 0x10c425284a71806 0x84401b803d086e 0x163828931009a))) (q (q (w 0xddc01bc49102cd 0x1b4436984ed1806 0xf637286650cde 0x25d40b2835101ed) (w 0xbbc1ac86210c4e 0x3a43d3810f1172 0x211439289a506fe 0x5ac0b0800d06b6)) (q (w 0x227c04580e28093 0x129c2528c030aae 0x6741b3864d10c6 0x9a44ba83510422) (w 0x1bac29e84c907fa 0x2a141bf81f70092 0xd6434980e9134a 0x20f43f0872505de)))) (q (q (q (w 0x21143d3810f1172 0x5ac0b0800d06b6 0x33c285803c8093 0x92026c6eb0ab2) (w 0x2eac285897700fa 0x218c1ca805b033a 0x594067835107c2 0x1884313862512ea)) (q (w 0x38401f837f009a 0x257425c8053113e 0x1c9408788b90092 0xbbc42287a70e92) (w 0x341ac816b06b6 0xa340b0818d000a 0xc9c24080a2804b 0x344ae871701de))) (q (q (w 0x227c500853d0c42 0x125c06780dc8093 0x143c2ac809f007a 0x280431080af031a) (w 0xf6581866f0cca 0x11401e8a430091 0xe1c48d8035015e 0x290a01ec8450f4e)) (q (w 0x15c45c40498422 0x300c21589db040e 0x1360c680030aae 0x10942f880d31469) (w 0x25dc02686eb13b6 0x312450e8049004e 0x1c943bc818d0006 0x206441e8811108a)))))) (q (q (q (q (q (w 0xb6c01e89751076 0x3400283871236 0xe0128881015e 0x299c12b805d059d) (w 0xe0402c80db0212 0x7fc1a880fb0712 0x1c94153877903c2 0x8441f5402785de)) (q (w 0x25d4001889f004e 0xd416d8845007a 0x251c34683871236 0xf54002800d12f2) (w 0xe0128881015e 0xdc090849305a1 0x135437086df013e 0x35c4ae84b90a1e))) (q (q (w 0x2114392803f0186 0x634006803505b6 0xe9444f837f015e 0x9e14682f905b2) (w 0x124c45c80cd09dd 0x27c01b81b3040e 0x257428784d50dc2 0x1c9401f80c301ae)) (q (w 0xd416d88450f4e 0x9c33486ab1236 0xe9417c889f05b2 0x2204057800306fe) (w 0x14006818d004a 0xfaa001ca370272 0x6413140058746 0x6602285e90c42)))) (q (q (q (w 0x9610b8221050d 0x63a001c7030005 0x3e0078013002a 0x4e0368075031d) (w 0x94a00ac04312d5 0x544404027824a 0x13541848038802b 0x10fc02a807908f6)) (q (w 0x12e42128b95088a 0xbe201ac4070a16 0x294007403d8432 0x1934323866d0c76) (w 0x2d2c0858b58807f 0x10e2858c4517ee 0x12e407c81930321 0x3c2ce80d0809b))) (q (q (w 0x45424b8c45118e 0x6aa007c4b90072 0xc5c26a4039977e 0x137401c8020809f) (w 0x2f3c310803e8043 0x1a4518801c807f 0x119c49d40558d0e 0x2fdc0aa800e80af)) (q (w 0x3e2858b5509a6 0x12e429e86ab0162 0x14f41b240598042 0x263c0278b9480bb) (w 0xb44c380550a16 0x14f402c892500ba 0x2cf425c80391276 0x12e4007404f8042))))) (q (q (q (q (w 0xf3c1f3400f8d56 0x8fc1d2809880b3 0x1760cc86710cca 0x5c425b803b0011) (w 0x163406480e50382 0x286c3a387590a4a 0x1e7c3d281bf0f52 0x43c09283c10b2e)) (q (w 0x23044c7857303ae 0x254c05d8053004a 0xe9429e80ad0986 0x1a1c0cc86c30cca) (w 0x2302004c69905de 0x24492402581fa 0x137402b898700ba 0x2601c893b0a7a))) (q (q (w 0x241a580991249 0x8fc0cc86650ce2 0xe449d83a50a7a 0x1b4401f400992fa) (w 0x2ec1088bcf042a 0xee01c893b0a7a 0xc3a01fc4b90085 0x1e7c0df8a1b033e)) (q (w 0x1a6408781250782 0x23042b980e105de 0x10e0ef853d007e 0x25f4021800f1249) (w 0x261c3438009114e 0x14f4445804f0076 0xd2c0c340098042 0x222c01c893b0012)))) (q (q (q (w 0x16405d40098042 0x814028403b874a 0xe94108803b1182 0x2cc404403b827e) (w 0x263c165823d028e 0x204405a809b0bbe 0x9fc43482950e86 0x81449286ab0276)) (q (w 0x2cf40ff829d1182 0x2b430e89870076 0x4fc60f88711402 0x3a4344815d0a7a) (w 0x152445383a51116 0x24ec4be800912ce 0x25f450380390042 0x2dc06240098042))) (q (q (w 0x12e4286831517ee 0x80c0b084dd12ce 0x125a010c53d0092 0x2fdc26982410282) (w 0x229c2a489670a1a 0xe944e0866f0da2 0x13745008621179e 0xee49d81610a7a)) (q (w 0x165c2f181f91249 0x6441fe898f0296 0x134c06b80f9009a 0x12e4286831517ee) (w 0x58429e84dd12ce 0x137451340438012 0x14e440440498012 0x21a2026c49709e2))))))) (q (q (q (q (q (q (w 0x5040df810103b2 0x6d40c0804d0236 0x12462681930d6e 0x1a434c898f0d4e) (w 0x2ce41e0857305de 0xe3430e88c1124a 0xe944388c1f053a 0x261c0218549114e)) (q (w 0x14f44cd80210076 0x25f401c893b0012 0x245e4897d0dfe 0x1d2400f816c8013) (w 0x3840ef880703ce 0x2a12010c5050696 0x286c4d58bc30052 0xd2014c4b10712))) (q (q (w 0x2eac10b8b4b0afa 0x2eb45db8b58806b 0xfc5a585530216 0x142c622819d0073) (w 0x229c07080fd1182 0xeec1df80288077 0x1c55687430e82 0x77c4a6816d0456)) (q (w 0x1a741a582ef01c2 0x12c16640078d12 0x1c00d801f06fe 0x137407e803b12ce) (w 0x77c4a989930012 0x281c1a588a701c2 0x6e6228038800f 0x1d1c3ac81830121)))) (q (q (q (w 0x1e7c3d281bf1436 0x77c08785730782 0x1a1c1a582ef01c2 0x264c00d88c1024a) (w 0xb44c3819d12a6 0x13dc0ae8a070037 0x1e453869d000e 0xf3419d803d07c5)) (q (w 0xe1c503402982b6 0x25f44c78007124a 0x128443440079116 0x12bc11b859317b6) (w 0xff41ff86f50712 0x25341158145155a 0x844c3804b003e 0x259c0ae80190d12))) (q (q (w 0xd2c34c8425006a 0x1374014892505de 0x8444a989930012 0x229c070897d03be) (w 0x572003c0071116 0x1a6407e84f70036 0x1c4608387124a 0x222c45380e112fa)) (q (w 0x2d52003c97d140e 0x35c07489670aba 0x53410081b68037 0x13dc0ae819d0aba) (w 0x6c0e18024803f 0x84400383a5003e 0x159c0c3888b12fa 0x13ba003c97d1746))))) (q (q (q (q (w 0x230408d8b4b0216 0x38417780fd014e 0x311401689870a16 0x1f8452683508037) (w 0x263a00fc6891436 0x2d2c4928bab017a 0xb44c38687169a 0x125c1974021988a)) (q (w 0x49449286ab001e 0x142c25c888b0236 0x125c0398ae0804b 0x3c2a9832f0522) (w 0x263c03189250d56 0x19443484a9135a 0x263a014c16900b6 0x1540a682d90082))) (q (q (w 0x15741d28925036e 0x261c285893b0162 0xbc0d14035805a 0xa4424b8ae1081a) (w 0x1aac0078553065e 0x142c622801b124a 0x1c4be888b0972 0x12a4127400f914e)) (q (w 0x1141bf864d01e6 0x6e13185fb0c42 0x1dba017c12b0515 0x132c0de84870ca6) (w 0x1c8c3f381a903e6 0x1a24070830b0f32 0x204c00885ac8073 0x1f9423684690e4a)))) (q (q (q (w 0x1a240f987d30fd2 0x4600f874303fe 0x8c128824d055d 0x112c24380970c3e) (w 0xe241a383c30022 0x15cc2c984a30072 0x4743ed88270e36 0x12a401788c10246)) (q (w 0x5cc434805b00be 0x21445ba8103052a 0x7fc00f87431002 0x3c4b3801b130e) (w 0x254c4c980090dae 0x229c49d80e103be 0x222c4be8007167a 0x25f4030897d140e))) (q (q (w 0x2b84060898e801f 0x107c25284970056 0xdfc492814d0d56 0x20444d5830b021e) (w 0x12e43a187411436 0xb44c381ff0d0e 0x230401280290dae 0x1c59e89ed0042)) (q (w 0x13dc45380e103be 0x57401689870972 0x24ec445897d001e 0x25f4030897d140e) (w 0xdc07584ec801f 0x2c0c2af86650cde 0xe9431080451402 0x8601a8a068023)))))) (q (q (q (q (q (w 0x12a4175808d04fd 0x9c434805b124a 0x7c3a1829502e6 0x6c460898703ae) (w 0x57449d80090386 0x3c010896701d2 0x222c4be8007167a 0x25f4030897d140e)) (q (w 0xb840fe818e800f 0x144c4b384b9016e 0xd241a8400f80fe 0xcc047401b85de) (w 0xfac0ba822d05f2 0x84403d8399002e 0xbe401880b8803f 0x5c1f58141045a))) (q (q (w 0x84403d801f0732 0x1e0c1508242802f 0x6140bd871b0232 0x6a408d8135025e) (w 0x20c3ab8723012a 0x1e443cc8085010e 0x7e177831313d6 0xf8c10e800b00d5)) (q (w 0x21a400f837f04c6 0x1426180ef0d12 0x1bfc4cd800f002e 0x254c00489250782) (w 0x6bc0fb82311326 0x229c0e9819d0422 0x1fc18d88c10ae6 0x6ea002c0070a26)))) (q (q (q (w 0x53c355821904b2 0x84411881af000a 0x24ec003807f033a 0xf040e588c0800b) (w 0xcf402a82f5065e 0x229c003802d130e 0x2302004cb39124a 0x96c1e0811b039a)) (q (w 0x26ac29984f505ea 0x30c3688791179e 0xdfc5d682c1057e 0x193432382d3058a) (w 0x17ec022862104c6 0x259c0778247130e 0x1a5449d88a70012 0x1459c8925131e))) (q (q (w 0xe1c4be8a0712fa 0x1844be8a071276 0x88c172400592fa 0x84403f81af0462) (w 0xbec4d640098be2 0x52412f852b175a 0x2e0fa86a70a26 0x9ec25c81fd12a9)) (q (w 0x7bc0ee400f83ea 0xcc4199821f0236 0x261c00d87911356 0x3c4b3801901de) (w 0x1a641e086ff1336 0x229c4928b3905de 0x230435385f10a26 0x244be84250016))))) (q (q (q (q (w 0x2600380051276 0x31c0ee86730479 0x10943538513029e 0x3c3838008801f) (w 0x1c002800b12fa 0x5e407a8012800b 0x4c524400982fa 0x1400481430282)) (q (w 0xeec08b4009800e 0x82c00e82a50506 0x1a244c382f70bc6 0x266c62489670022) (w 0x2ce4492819b1326 0x1c002893b017e 0x263c4be86ff0012 0x260d580070a26))) (q (q (w 0x307c056863f1825 0x645dc8bad0aae 0x144c62483a510e2 0x266c5d185f1084a) (w 0x1c00480050dfe 0x444002cbbf12fa 0x606f8000800f 0x712003c00712f9)) (q (w 0xa4a004c007000a 0x25fa005c007000a 0x71449e400f838a 0x140e289268023) (w 0x11c0084013800e 0x1622008c007000a 0x460088007008e 0x5b41bf81f102a1)))) (q (q (q (w 0x5e1ae8161061e 0x35c0708a15113d 0x1a1c293800d002e 0x29444ba86650cd2) (w 0x1c1c4ae8517005a 0x1e7c3d28a1b0e8e 0xbbc008800709c2 0x4c006c00b025a)) (q (w 0x4c38580108027 0x83c5a0800d1236 0x19c008400d800e 0x24ca006c00d0016) (w 0x4031892d005a 0x11c49a8913025a 0x34005800715ba 0x1c1c000c007023e))) (q (q (w 0x34380800e801b 0x36400280070002 0x65c4964001800e 0x1c023800b0002) (w 0x47c003400b8e0e 0x1c0409b400b8016 0x2c00080050012 0x1bfc0e283dc8003)) (q (w 0x540028001000e 0x600180050002 0x40b5400581aa 0x2e8c001897c8003) (w 0xc00080a88007 0x1c1c002822e8003 0xe00080470002 0x41498bbf0001)))))))) (q (w 0xe2c4800303ca 0x180470001 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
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
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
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
  intro h36 h63 h64 h80 h81 h92 h100 h112 h120 h122
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2652102 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,(R u1 Z3 1),(R u1 Z3 1)⟩,Z899,Z1732,Z2688⟩,⟨⟨Z188,(R Z3931 u112 112),Z188,Z188⟩,(R u21 Z1077 21),(R u101 Z1936 101),(R u57 Z2950 57)⟩,⟨⟨Z496,Z4039,Z496,Z496⟩,(R u121 Z1274 121),Z2230,(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨Z618,Z4141,Z618,Z618⟩,Z1506,(R (R Z2431 u112 112) u127 127),Z3522⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3791,(R u1 Z39 1),(R u1 Z39 1)⟩,Z941,(R u100 Z1797 100),(R u120 Z2790 120)⟩,⟨⟨Z334,Z3953,Z334,Z334⟩,Z1129,Z2020,(R u121 Z3027 121)⟩,⟨⟨Z516,Z4059,Z516,Z516⟩,(R Z1339 u122 122),(R u37 Z2278 37),Z3331⟩,⟨Z683,Z1540,Z2545,Z3575⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3862,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z985 u81 81),(R u100 Z1866 100),(R u120 Z2898 120)⟩,⟨⟨Z406,Z3978,Z406,Z406⟩,(R u85 Z1171 85),(R u121 Z2106 121),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z541,Z4082,Z541,Z541⟩,(R Z1391 u92 92),Z2335,Z3432⟩,⟨Z749,(R u63 Z1572 63),Z2604,Z3637⟩⟩,⟨⟨⟨Z153,Z3908,Z153,Z153⟩,Z1038,(R u101 Z1898 101),(R u57 Z2928 57)⟩,⟨⟨Z471,Z4019,Z471,Z471⟩,Z1222,Z2188,Z3204⟩,⟨⟨Z565,Z4117,Z565,Z565⟩,Z1409,(R Z2377 u112 112),Z3488⟩,⟨Z793,(R (R Z1653 u80 80) u92 92),Z2649,Z3708⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3765,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z908,(R u100 Z1750 100),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R Z270 u5 5),Z3935,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1082 21),(R u37 Z1969 37),(R u57 Z2956 57)⟩,⟨⟨Z500,Z4043,Z500,Z500⟩,Z1305,Z2242,(R u64 Z3276 64)⟩,⟨⟨(R Z640 u5 5),Z4146,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1517,Z2439,Z3538⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3817,(R u1 Z45 1),(R u1 Z45 1)⟩,Z954,(R u100 Z1801 100),Z2797⟩,⟨⟨Z345,Z3959,Z345,Z345⟩,(R u21 Z1142 21),(R u120 (R u100 Z2056 100) 120),(R u121 Z3040 121)⟩,⟨⟨Z520,Z4065,Z520,Z520⟩,Z1349,(R u37 Z2291 37),Z3351⟩,⟨Z694,Z1544,Z2563,Z3589⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,(R u1 Z104 1),(R u1 Z104 1)⟩,Z993,(R u100 Z1870 100),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u1 Z424 1),Z3985,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1188,Z2139,(R u57 Z3112 57)⟩,⟨⟨Z545,(R Z4086 u112 112),Z545,Z545⟩,Z1396,Z2342,Z3439⟩,⟨(R Z774 u80 80),Z1582,Z2615,Z3645⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3915,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1044 21),(R u37 Z1906 37),(R u121 Z2937 121)⟩,⟨⟨Z475,Z4024,Z475,Z475⟩,(R u120 Z1227 120),Z2194,(R Z3209 u122 122)⟩,⟨⟨Z586,Z4122,Z586,Z586⟩,Z1414,(R u63 Z2385 63),Z3496⟩,⟨Z800,(R (R (R Z1657 u80 80) u92 92) u128 128),(R u120 Z2674 120),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3776,(R u65 Z25 65),(R u65 Z25 65)⟩,Z924,Z1755,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z305,Z3941,Z305,Z305⟩,(R u85 Z1103 85),(R u101 Z1985 101),(R u57 Z3002 57)⟩,⟨⟨Z504,Z4048,Z504,Z504⟩,Z1312,(R u100 Z2257 100),Z3318⟩,⟨⟨Z648,Z4152,Z648,Z648⟩,Z1529,(R u64 Z2454 64),Z3563⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,Z967,(R u100 Z1845 100),(R u63 Z2824 63)⟩,⟨⟨Z366,Z3966,Z366,Z366⟩,(R u85 Z1156 85),(R u57 Z2074 57),(R u64 Z3063 64)⟩,⟨⟨Z525,(R Z4070 u112 112),Z525,Z525⟩,Z1363,(R u101 Z2310 101),Z3384⟩,⟨(R Z718 u80 80),Z1553,Z2583,Z3603⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3882,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1008,(R u37 Z1885 37),(R u57 Z2918 57)⟩,⟨⟨(R u65 Z440 65),(R Z3999 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1213,Z2143,(R u121 Z3137 121)⟩,⟨⟨Z550,Z4090,Z550,Z550⟩,Z1400,Z2353,Z3454⟩,⟨Z779,Z1591,Z2630,Z3663⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3920,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1910 37),(R u121 Z2941 121)⟩,⟨⟨Z479,Z4028,Z479,Z479⟩,(R u57 Z1242 57),Z2219,(R u64 (R u63 Z3219 63) 64)⟩,⟨⟨Z590,Z4130,Z590,Z590⟩,(R u21 Z1458 21),(R u63 Z2390 63),Z3506⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1677 1) 37),(R u120 (R u100 Z2679 100) 120),Z3722⟩⟩⟩,⟨⟨⟨⟨Z35,Z3784,Z35,Z35⟩,(R Z930 u81 81),Z1782,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z323 u5 5),Z3946,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1108 85),(R u101 Z1996 101),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z510,Z4055,Z510,Z510⟩,Z1331,(R u100 Z2264 100),Z3323⟩,⟨⟨(R Z669 u69 69),Z4159,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1536,Z2511,Z3569⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,Z980,(R u100 Z1858 100),(R u120 Z2839 120)⟩,⟨⟨(R Z400 u80 80),(R Z3972 u112 112),(R Z400 u80 80),(R Z400 u80 80)⟩,(R u85 Z1167 85),(R u121 Z2093 121),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z532,Z4074,Z532,Z532⟩,Z1367,(R u101 Z2317 101),Z3408⟩,⟨Z724,Z1565,(R Z2591 u122 122),Z3616⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3900,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1014,(R u101 Z1892 101),(R u57 Z2924 57)⟩,⟨⟨Z463,Z4011,Z463,Z463⟩,(R u120 Z1217 120),(R Z2168 u122 122),(R u64 Z3174 64)⟩,⟨⟨Z556,Z4100,Z556,Z556⟩,Z1404,Z2372,Z3465⟩,⟨Z786,Z1620,Z2644,Z3670⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3925,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1066 85),(R u101 Z1932 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z489,Z4034,Z489,Z489⟩,Z1256,Z2224,(R u63 Z3231 63)⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4135 u112 112),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,(R u85 Z1475 85),Z2400,Z3515⟩,⟨Z894,(R u101 (R u65 Z1703 65) 101),(R u120 Z2684 120),Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,(R u1 Z5 1),(R u1 Z5 1)⟩,Z901,(R Z1734 u36 36),(R u100 Z2689 100)⟩,⟨⟨Z258,Z3932,Z258,Z258⟩,(R u21 Z1078 21),(R u101 Z1937 101),(R u57 Z2952 57)⟩,⟨⟨Z497,Z4040,Z497,Z497⟩,(R u121 Z1280 121),Z2233,(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨Z619,Z4142,Z619,Z619⟩,Z1511,(R (R Z2432 u112 112) u127 127),Z3524⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3792,(R u1 Z42 1),(R u1 Z42 1)⟩,Z944,(R u100 Z1798 100),(R u120 Z2791 120)⟩,⟨⟨Z335,Z3954,Z335,Z335⟩,(R u21 Z1130 21),(R (R Z2034 u36 36) u56 56),(R u121 Z3028 121)⟩,⟨⟨Z517,Z4060,Z517,Z517⟩,(R (R Z1340 u92 92) u122 122),(R u37 Z2284 37),Z3337⟩,⟨Z687,Z1541,Z2551,Z3577⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3863,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z988 u81 81),(R u100 Z1867 100),(R u120 Z2901 120)⟩,⟨⟨(R u1 Z408 1),Z3979,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1180,Z2117,Z3105⟩,⟨⟨Z542,Z4083,Z542,Z542⟩,(R Z1392 u92 92),Z2336,Z3433⟩,⟨(R Z771 u80 80),(R u63 Z1573 63),Z2606,Z3639⟩⟩,⟨⟨⟨Z155,(R Z3909 u112 112),Z155,Z155⟩,(R Z1039 u92 92),(R u101 Z1901 101),(R u57 Z2929 57)⟩,⟨⟨Z472,Z4020,Z472,Z472⟩,(R u120 Z1223 120),Z2191,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z566,Z4118,Z566,Z566⟩,Z1410,(R Z2379 u112 112),Z3489⟩,⟨Z794,(R (R Z1654 u92 92) u128 128),Z2651,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R u65 Z19 65),(R u65 Z19 65)⟩,Z920,(R u100 Z1752 100),(R u100 Z2693 100)⟩,⟨⟨Z284,Z3937,Z284,Z284⟩,(R u21 Z1084 21),(R u37 Z1970 37),Z2999⟩,⟨⟨Z501,Z4044,Z501,Z501⟩,Z1309,(R u100 Z2251 100),(R u64 Z3280 64)⟩,⟨⟨(R Z644 u5 5),Z4148,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1519,(R u64 Z2441 64),Z3545⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3820,(R u65 Z63 65),(R u65 Z63 65)⟩,Z956,Z1808,Z2804⟩,⟨⟨Z346,Z3963,Z346,Z346⟩,(R u21 Z1144 21),Z2064,(R u121 Z3041 121)⟩,⟨⟨Z521,Z4066,Z521,Z521⟩,Z1355,(R u37 Z2296 37),Z3359⟩,⟨Z695,Z1545,Z2565,Z3598⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R u65 Z116 65),(R u65 Z116 65)⟩,Z995,(R u37 Z1873 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z429,Z3987,Z429,Z429⟩,Z1193,Z2140,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z546,Z4087,Z546,Z546⟩,Z1397,Z2346,Z3445⟩,⟨(R Z775 u80 80),Z1584,Z2616,Z3649⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3916,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1046 21),(R u37 Z1907 37),(R u121 Z2938 121)⟩,⟨⟨Z476,(R Z4025 u112 112),Z476,Z476⟩,(R u120 Z1228 120),Z2195,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z587,(R Z4124 u112 112),Z587,Z587⟩,(R u21 Z1449 21),Z2387,Z3498⟩,⟨Z801,(R (R (R Z1658 u80 80) u92 92) u128 128),Z2675,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3780,(R u65 Z27 65),(R u65 Z27 65)⟩,Z925,Z1758,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z308,Z3943,Z308,Z308⟩,(R u85 Z1104 85),(R u101 Z1986 101),(R u57 Z3003 57)⟩,⟨⟨Z505,Z4050,Z505,Z505⟩,Z1313,(R u100 Z2258 100),Z3319⟩,⟨⟨Z654,Z4156,Z654,Z654⟩,Z1530,Z2457,Z3564⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3833,(R u65 Z69 65),(R u65 Z69 65)⟩,Z968,(R u100 Z1848 100),(R u63 Z2826 63)⟩,⟨⟨Z374,Z3968,Z374,Z374⟩,(R u85 Z1157 85),(R u57 Z2080 57),(R u64 Z3070 64)⟩,⟨⟨Z528,Z4071,Z528,Z528⟩,Z1364,(R u101 Z2311 101),Z3385⟩,⟨(R Z719 u80 80),Z1554,Z2586,Z3606⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3883,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1010,(R u37 (R Z1888 u5 5) 37),(R u57 Z2921 57)⟩,⟨⟨(R u65 Z441 65),Z4001,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1214,(R Z2164 u122 122),(R u121 Z3138 121)⟩,⟨⟨Z551,Z4097,Z551,Z551⟩,Z1401,Z2361,Z3456⟩,⟨Z781,Z1596,Z2641,Z3665⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3922,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1060 85),(R u37 Z1911 37),(R u121 Z2942 121)⟩,⟨⟨Z480,Z4029,Z480,Z480⟩,(R u57 Z1245 57),Z2220,(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨Z591,Z4131,Z591,Z591⟩,(R u21 Z1464 21),(R u63 Z2392 63),Z3508⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1678 1) 37),(R u120 Z2680 120),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3786,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z932 u81 81),Z1785,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z326 u5 5),Z3947,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1109 85),(R u101 Z1998 101),(R u57 Z3013 57)⟩,⟨⟨Z512,(R Z4056 u112 112),Z512,Z512⟩,(R (R Z1336 u92 92) u122 122),Z2265,Z3325⟩,⟨⟨Z671,Z4165,Z671,Z671⟩,Z1537,(R u121 Z2516 121),Z3570⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3858,(R u1 Z89 1),(R u1 Z89 1)⟩,Z981,(R u100 Z1859 100),(R u120 Z2842 120)⟩,⟨⟨Z402,Z3973,Z402,Z402⟩,(R u85 Z1168 85),(R u121 Z2096 121),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨Z533,Z4076,Z533,Z533⟩,(R Z1388 u92 92),Z2325,Z3412⟩,⟨Z731,(R u63 Z1566 63),(R Z2592 u122 122),Z3620⟩⟩,⟨⟨⟨Z141,Z3901,Z141,Z141⟩,Z1015,(R u101 Z1894 101),(R u57 Z2925 57)⟩,⟨⟨Z465,Z4013,Z465,Z465⟩,(R u120 Z1218 120),(R Z2169 u122 122),Z3178⟩,⟨⟨Z557,Z4114,Z557,Z557⟩,Z1405,Z2373,Z3469⟩,⟨Z788,(R u64 Z1626 64),Z2645,Z3691⟩⟩,⟨⟨⟨Z184,Z3926,Z184,Z184⟩,(R u85 Z1068 85),(R u101 Z1933 101),(R u57 Z2947 57)⟩,⟨⟨Z491,Z4035,Z491,Z491⟩,(R u121 Z1265 121),Z2226,(R u63 Z3237 63)⟩,⟨⟨(R Z615 u92 92),(R Z4136 u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,(R u85 Z1487 85),(R u63 Z2401 63),Z3517⟩,⟨Z896,(R u101 (R u65 Z1704 65) 101),(R u120 (R u100 Z2685 100) 120),Z3747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,(R u1 Z7 1),(R u1 Z7 1)⟩,Z903,(R Z1735 u36 36),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z261,Z3933,Z261,Z261⟩,(R u21 Z1080 21),(R u37 Z1959 37),(R u57 Z2954 57)⟩,⟨⟨Z498,(R Z4041 u112 112),Z498,Z498⟩,Z1288,Z2236,(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨Z621,Z4143,Z621,Z621⟩,Z1512,(R (R Z2433 u112 112) u127 127),Z3525⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3810,(R u1 Z43 1),(R u1 Z43 1)⟩,Z945,(R u100 Z1799 100),(R u120 Z2793 120)⟩,⟨⟨Z343,Z3955,Z343,Z343⟩,(R u21 Z1131 21),(R u120 (R u100 Z2043 100) 120),(R u121 Z3029 121)⟩,⟨⟨Z518,Z4062,Z518,Z518⟩,Z1341,(R u37 Z2285 37),Z3339⟩,⟨Z692,Z1542,Z2557,Z3578⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3864,(R u1 Z102 1),(R u1 Z102 1)⟩,Z989,(R u100 Z1868 100),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u1 Z417 1),Z3981,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1182,Z2135,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z543,Z4084,Z543,Z543⟩,Z1393,Z2340,Z3436⟩,⟨(R Z772 u80 80),Z1574,Z2610,Z3641⟩⟩,⟨⟨⟨Z158,Z3910,Z158,Z158⟩,(R Z1040 u92 92),(R u101 (R Z1904 u69 69) 101),(R u121 Z2935 121)⟩,⟨⟨Z473,Z4021,Z473,Z473⟩,(R u120 Z1224 120),Z2192,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z567,Z4119,Z567,Z567⟩,Z1411,Z2382,Z3491⟩,⟨Z795,(R (R (R Z1655 u80 80) u92 92) u128 128),Z2656,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R u65 Z21 65),(R u65 Z21 65)⟩,Z922,(R u100 Z1753 100),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z287,Z3938,Z287,Z287⟩,(R u21 Z1085 21),(R u37 Z1971 37),(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨Z502,Z4045,Z502,Z502⟩,Z1310,Z2252,(R u64 Z3283 64)⟩,⟨⟨Z645,Z4149,Z645,Z645⟩,Z1524,(R u64 Z2447 64),Z3559⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,Z957,Z1811,Z2806⟩,⟨⟨(R Z348 u69 69),Z3964,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1145 21),(R u57 Z2067 57),Z3052⟩,⟨⟨Z522,Z4068,Z522,Z522⟩,Z1358,Z2299,Z3372⟩,⟨Z697,Z1546,Z2566,Z3601⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3880,(R u65 Z117 65),(R u65 Z117 65)⟩,Z999,(R u37 Z1875 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u65 Z434 65),Z3995,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1194,Z2141,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z547,Z4088,Z547,Z547⟩,Z1398,Z2347,Z3446⟩,⟨Z776,Z1585,Z2618,Z3651⟩⟩,⟨⟨⟨Z175,Z3918,Z175,Z175⟩,(R u21 Z1050 21),(R u37 Z1908 37),(R u121 Z2939 121)⟩,⟨⟨Z477,Z4026,Z477,Z477⟩,Z1235,Z2217,(R u64 (R u63 Z3213 63) 64)⟩,⟨⟨Z588,Z4126,Z588,Z588⟩,(R u21 Z1452 21),(R u63 Z2388 63),Z3500⟩,⟨Z802,(R u37 (R u1 Z1666 1) 37),(R u100 Z2676 100),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3782,(R u65 Z32 65),(R u65 Z32 65)⟩,Z927,Z1763,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z309,Z3944,Z309,Z309⟩,(R u85 Z1106 85),(R u101 Z1987 101),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z506,Z4051,Z506,Z506⟩,Z1314,Z2259,Z3321⟩,⟨⟨Z656,Z4157,Z656,Z656⟩,Z1532,Z2488,Z3566⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3835,(R u65 Z70 65),(R u65 Z70 65)⟩,Z969,(R u100 Z1851 100),(R Z2829 u56 56)⟩,⟨⟨Z376,Z3970,Z376,Z376⟩,(R u85 Z1159 85),(R u57 Z2083 57),Z3076⟩,⟨⟨Z529,Z4072,Z529,Z529⟩,Z1365,(R u101 Z2313 101),Z3399⟩,⟨(R Z720 u80 80),Z1558,(R Z2588 u122 122),Z3613⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3885,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1011,(R u101 Z1889 101),(R u57 Z2922 57)⟩,⟨⟨Z455,Z4003,Z455,Z455⟩,(R u120 Z1215 120),(R Z2166 u122 122),(R u121 Z3150 121)⟩,⟨⟨Z554,Z4098,Z554,Z554⟩,Z1402,Z2362,Z3458⟩,⟨Z782,Z1606,Z2642,Z3666⟩⟩,⟨⟨⟨Z181,Z3923,Z181,Z181⟩,(R u85 Z1062 85),(R u37 Z1912 37),(R u121 Z2943 121)⟩,⟨⟨Z486,Z4031,Z486,Z486⟩,(R u57 Z1248 57),Z2221,(R u64 (R u63 Z3221 63) 64)⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4133 u112 112),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,(R u21 Z1467 21),(R u63 Z2394 63),Z3509⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1692 65) 101),(R u100 Z2681 100),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3787,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z934 u81 81),(R Z1788 u36 36),Z2753⟩,⟨⟨Z331,Z3950,Z331,Z331⟩,(R u85 Z1110 85),Z2009,(R u57 Z3014 57)⟩,⟨⟨Z513,Z4057,Z513,Z513⟩,(R (R Z1337 u92 92) u122 122),(R u100 Z2269 100),Z3327⟩,⟨Z677,Z1538,(R Z2537 u81 81),Z3572⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3859,(R u1 Z90 1),(R u1 Z90 1)⟩,Z982,(R u100 Z1862 100),(R Z2858 u127 127)⟩,⟨⟨(R Z404 u80 80),Z3975,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u85 Z1169 85),(R u121 Z2100 121),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨Z538,Z4077,Z538,Z538⟩,(R Z1389 u92 92),Z2329,Z3424⟩,⟨Z736,Z1570,(R Z2593 u122 122),Z3632⟩⟩,⟨⟨⟨Z147,Z3902,Z147,Z147⟩,(R Z1036 u92 92),(R u101 Z1895 101),(R u57 Z2926 57)⟩,⟨⟨Z466,Z4017,Z466,Z466⟩,Z1219,Z2170,Z3192⟩,⟨⟨Z558,(R Z4115 u112 112),Z558,Z558⟩,Z1406,Z2374,Z3470⟩,⟨Z789,Z1627,Z2646,Z3703⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3929,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1934 101),(R u57 Z2948 57)⟩,⟨⟨Z492,Z4036,Z492,Z492⟩,(R u121 Z1268 121),Z2227,(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4138 u112 112),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,Z1496,Z2421,Z3519⟩,⟨Z897,Z1712,(R u120 Z2686 120),Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3764,(R u1 Z9 1),(R u1 Z9 1)⟩,Z906,(R u100 Z1749 100),(R u120 Z2691 120)⟩,⟨⟨Z262,Z3934,Z262,Z262⟩,(R u21 Z1081 21),(R u37 Z1961 37),(R u57 Z2955 57)⟩,⟨⟨Z499,Z4042,Z499,Z499⟩,Z1296,Z2239,(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨Z622,Z4145,Z622,Z622⟩,Z1513,(R u64 Z2438 64),Z3534⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3813,(R u1 Z44 1),(R u1 Z44 1)⟩,Z946,(R u100 Z1800 100),(R u120 Z2794 120)⟩,⟨⟨Z344,Z3958,Z344,Z344⟩,(R u21 Z1133 21),(R u120 (R u100 Z2049 100) 120),(R u121 Z3039 121)⟩,⟨⟨Z519,Z4063,Z519,Z519⟩,Z1343,(R u37 Z2287 37),Z3341⟩,⟨Z693,Z1543,Z2562,Z3579⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3866,(R u1 Z103 1),(R u1 Z103 1)⟩,Z992,(R u100 Z1869 100),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u1 Z420 1),Z3983,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1187,Z2138,(R u57 Z3111 57)⟩,⟨⟨Z544,(R Z4085 u112 112),Z544,Z544⟩,Z1395,Z2341,Z3437⟩,⟨(R Z773 u80 80),Z1580,Z2613,Z3644⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3913,(R Z163 u36 36),(R Z163 u36 36)⟩,(R Z1041 u92 92),Z1905,(R u121 Z2936 121)⟩,⟨⟨Z474,Z4023,Z474,Z474⟩,(R u120 Z1226 120),Z2193,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z570,Z4121,Z570,Z570⟩,Z1412,Z2383,Z3495⟩,⟨Z796,(R (R Z1656 u80 80) u128 128),Z2662,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3775,(R u65 Z23 65),(R u65 Z23 65)⟩,Z923,(R u100 Z1754 100),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z298 u69 69),Z3940,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1102,(R u37 Z1972 37),(R u57 Z3001 57)⟩,⟨⟨Z503,Z4047,Z503,Z503⟩,Z1311,Z2253,Z3317⟩,⟨⟨Z647,Z4151,Z647,Z647⟩,Z1527,(R u64 Z2451 64),Z3560⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3825,(R u65 Z65 65),(R u65 Z65 65)⟩,Z962,Z1817,(R u63 Z2823 63)⟩,⟨⟨(R Z349 u69 69),Z3965,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1154,(R u57 Z2070 57),(R u64 Z3057 64)⟩,⟨⟨Z524,Z4069,Z524,Z524⟩,Z1362,(R u101 Z2304 101),Z3375⟩,⟨Z716,Z1547,Z2567,Z3602⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1005,(R u37 Z1879 37),(R u57 Z2917 57)⟩,⟨⟨(R u65 Z437 65),Z3997,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1206 u56 56),Z2142,(R u57 Z3124 57)⟩,⟨⟨Z548,Z4089,Z548,Z548⟩,Z1399,Z2348,Z3451⟩,⟨Z778,Z1587,Z2619,Z3661⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3919,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u21 Z1057 21),(R u37 Z1909 37),(R u121 Z2940 121)⟩,⟨⟨Z478,Z4027,Z478,Z478⟩,(R u57 Z1239 57),Z2218,(R u64 (R u63 Z3214 63) 64)⟩,⟨⟨Z589,Z4128,Z589,Z589⟩,(R u21 Z1456 21),Z2389,Z3503⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1672 1) 37),(R u120 Z2678 120),Z3721⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3783,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z929,Z1765,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z320,Z3945,Z320,Z320⟩,(R u85 Z1107 85),(R u101 Z1995 101),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z507,Z4054,Z507,Z507⟩,Z1322,(R u100 Z2263 100),Z3322⟩,⟨⟨(R Z665 u69 69),Z4158,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1533,(R u57 Z2490 57),Z3568⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3841,(R u65 Z71 65),(R u65 Z71 65)⟩,Z972,(R u100 Z1855 100),(R u120 Z2838 120)⟩,⟨⟨Z377,Z3971,Z377,Z377⟩,(R u85 Z1166 85),Z2086,Z3086⟩,⟨⟨Z531,Z4073,Z531,Z531⟩,Z1366,(R u101 Z2316 101),Z3403⟩,⟨(R Z723 u80 80),(R u63 Z1560 63),(R Z2589 u122 122),Z3615⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3886,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1013,(R u101 Z1890 101),(R u57 Z2923 57)⟩,⟨⟨Z459,Z4006,Z459,Z459⟩,Z1216,(R Z2167 u122 122),Z3158⟩,⟨⟨Z555,Z4099,Z555,Z555⟩,Z1403,Z2365,Z3460⟩,⟨Z784,Z1609,Z2643,Z3668⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3924,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1064 85),(R u37 Z1913 37),(R u121 Z2944 121)⟩,⟨⟨Z488,Z4032,Z488,Z488⟩,(R u57 Z1251 57),Z2223,(R u63 Z3227 63)⟩,⟨⟨(R Z613 u80 80),(R Z4134 u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,Z1470,(R u63 Z2399 63),Z3512⟩,⟨Z883,(R u101 (R u65 Z1698 65) 101),Z2682,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3789,(R u1 Z38 1),(R u1 Z38 1)⟩,Z936,(R u100 Z1796 100),(R Z2777 u56 56)⟩,⟨⟨Z333,(R Z3952 u112 112),Z333,Z333⟩,(R u85 Z1111 85),Z2011,(R u57 Z3015 57)⟩,⟨⟨Z515,Z4058,Z515,Z515⟩,(R (R Z1338 u92 92) u122 122),(R Z2272 u112 112),Z3328⟩,⟨Z681,Z1539,Z2541,Z3574⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z983 u81 81),(R u100 Z1865 100),(R u120 Z2888 120)⟩,⟨⟨(R Z405 u80 80),Z3976,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u85 Z1170 85),(R u121 Z2102 121),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z539,Z4081,Z539,Z539⟩,(R Z1390 u92 92),Z2330,Z3427⟩,⟨Z747,(R u63 Z1571 63),Z2594,Z3635⟩⟩,⟨⟨⟨Z149,Z3907,Z149,Z149⟩,(R Z1037 u92 92),(R u101 Z1896 101),(R u57 Z2927 57)⟩,⟨⟨Z469,Z4018,Z469,Z469⟩,(R u120 Z1221 120),Z2179,Z3194⟩,⟨⟨Z559,Z4116,Z559,Z559⟩,Z1408,Z2375,Z3471⟩,⟨Z790,Z1634,Z2647,Z3707⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3930,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1076,(R u101 Z1935 101),(R u57 Z2949 57)⟩,⟨⟨Z495,Z4037,Z495,Z495⟩,(R u121 Z1271 121),Z2229,(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4139 u112 112),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,Z1500,Z2426,Z3521⟩,⟨Z898,Z1729,(R u100 Z2687 100),Z3756⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
