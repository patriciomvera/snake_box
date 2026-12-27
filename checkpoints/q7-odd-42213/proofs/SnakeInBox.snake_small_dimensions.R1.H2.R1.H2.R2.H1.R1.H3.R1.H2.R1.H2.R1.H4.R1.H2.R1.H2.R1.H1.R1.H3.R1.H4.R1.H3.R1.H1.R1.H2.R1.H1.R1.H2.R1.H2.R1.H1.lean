import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2753261 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 126453501706256) (lf 286725) (lf 286725)) (lf 12684992653) (lf 14430150867) (lf 62129722499121)) (node (node (lf 113809185431687) (lf 16912449571) (lf 113809185431687) (lf 113809185431687)) (lf 105015642841255) (lf 123709890978005) (lf 16846119099)) (node (node (lf 87421711769747) (lf 16913031292) (lf 87421711769747) (lf 87421711769747)) (lf 140200551768223) (lf 12986944727638820388896) (lf 3522833)) (node (lf 99517145063557) (lf 1695939) (lf 132506789388457) (lf 3539287))) (node (node (node (lf 10000343173) (lf 126454307012636) (lf 10000343173) (lf 10000343173)) (lf 16040452239) (lf 102762974726248130400518164) (lf 1007733)) (node (node (lf 82814444134824463330082835) (lf 16644374568) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12685107355) (lf 9298167940976811278492) (lf 1153060608667254972)) (node (node (lf 8117414157133615890572) (lf 14362173526) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1614019) (lf 1876069) (lf 3211559)) (node (lf 100617059377319) (lf 14832738501) (lf 1925347) (lf 3539301))) (node (node (node (lf 1188959098322862084) (lf 15771877406) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 132503030833321) (lf 103367511432038939215052822) (lf 1859763)) (node (node (lf 99516339626131) (lf 139650057355316) (lf 99516339626131) (lf 99516339626131)) (lf 8389107757) (lf 52232641437727) (lf 1148555359906676926)) (node (node (lf 2214846481) (lf 15772450916) (lf 2214846481) (lf 2214846481)) (lf 8412670172895966150788) (lf 108203214782563847118798886) (lf 3522875)) (node (lf 97318121824421) (lf 14966972615) (lf 139104127590605) (lf 3391859))) (node (node (node (lf 15944059559941) (lf 14362001443) (lf 15944059559941) (lf 15944059559941)) (lf 1482805) (lf 1810525) (lf 17181909224)) (node (node (lf 47830836371463) (lf 14362001475) (lf 47830836371463) (lf 47830836371463)) (lf 4228341791) (lf 122609976598687) (lf 3162371)) (node (node (lf 417827) (lf 16913358972) (lf 417827) (lf 417827)) (lf 15637995717) (lf 62129454243941) (lf 3260747)) (node (lf 1532067) (lf 123709085573265) (lf 132507192058063) (lf 3441023)))) (node (node (node (node (lf 1335429) (lf 139647641436176) (lf 1335429) (lf 1335429)) (lf 7449468967) (lf 14430134419) (lf 13577312604388730732592)) (node (node (lf 113810124955783) (lf 98967321215016) (lf 113810124955783) (lf 113810124955783)) (lf 12752183462) (lf 139103053766813) (lf 14020088513050675347516)) (node (node (lf 981886983952629915) (lf 123159530176596) (lf 981886983952629915) (lf 981886983952629915)) (lf 516157) (lf 123709890896033) (lf 3211543)) (node (lf 125905692565637) (lf 1925339) (lf 16712081641) (lf 3318163))) (node (node (node (lf 11074117765) (lf 138548935098396) (lf 11074117765) (lf 11074117765)) (lf 3288719377) (lf 120960574963908) (lf 974899)) (node (node (lf 14161240211) (lf 12080144436) (lf 14161240211) (lf 14161240211)) (lf 16845889723) (lf 53332690034775) (lf 14093884496544902398014)) (node (node (lf 86441664369572614550765582) (lf 138552827412566) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1613893) (lf 107598678076773038304280644) (lf 3195179)) (node (lf 127005875314855) (lf 14832738445) (lf 62129722662989) (lf 3457383))) (node (node (node (lf 9731907719) (lf 139648580960286) (lf 9731907719) (lf 9731907719)) (lf 1080961229026328744) (lf 14430126278) (lf 8389566549)) (node (node (lf 12147990677) (lf 117659958689846) (lf 12147990677) (lf 12147990677)) (lf 68723570745373) (lf 140202833862875) (lf 141304358969585)) (node (node (lf 6509830173) (lf 139653278580836) (lf 6509830173) (lf 6509830173)) (lf 12027664488512300269574) (lf 108203214782563297027211302) (lf 3473729)) (node (lf 792726454291169416) (lf 16040714383) (lf 9298240007368015970476) (lf 3219847))) (node (node (node (lf 9887797121270329483268) (lf 15301640227) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 93091568025196665124454420) (lf 68725718605909) (lf 2056315)) (node (node (lf 10805747849) (lf 15301640259) (lf 10805747849) (lf 10805747849)) (lf 8523341879) (lf 8265145767599913156766) (lf 3252619)) (node (node (lf 1466531) (lf 139654083887216) (lf 1466531) (lf 1466531)) (lf 15637979273) (lf 1621357445551800360) (lf 3211601)) (node (lf 3288703013) (lf 14027432081) (lf 132507191861423) (lf 85771570872336)))) (node (node (node (node (lf 1597575) (lf 98966515908636) (lf 1597575) (lf 1597575)) (lf 12819243183) (lf 48933972369477) (lf 141303419363561)) (node (node (lf 1187857) (lf 116559507521576) (lf 1187857) (lf 1187857)) (lf 450601) (lf 139103322218653) (lf 141304224768221)) (node (node (lf 85837127663781805736230924) (lf 15772319828) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 499761) (lf 1013431976714698912) (lf 3440925)) (node (lf 8412526040113556504708) (lf 6241787981) (lf 9150666052579048063144) (lf 3490145))) (node (node (node (lf 1105927) (lf 98966650126366) (lf 1105927) (lf 1105927)) (lf 7583703085) (lf 1761367) (lf 811091)) (node (node (lf 46732801122323) (lf 123157382692916) (lf 46732801122323) (lf 46732801122323)) (lf 4094124061) (lf 69825498701911) (lf 141304358887615)) (node (node (lf 999887088878043278) (lf 15033262176) (lf 999887088878043278) (lf 999887088878043278)) (lf 14295867589) (lf 128108474179749) (lf 3227955)) (node (lf 127005875298439) (lf 7449747535) (lf 68726792429645) (lf 3309935))) (node (node (node (lf 9731907717) (lf 12080930868) (lf 9731907717) (lf 9731907717)) (lf 3959873587) (lf 8255152219) (lf 7852433461)) (node (node (lf 14295670933) (lf 12214689846) (lf 14295670933) (lf 14295670933)) (lf 103915996946589) (lf 123710025162911) (lf 141304224751841)) (node (node (lf 15100813471) (lf 16644882534) (lf 15100813471) (lf 15100813471)) (lf 13893165191) (lf 131407143526599) (lf 3178821)) (node (lf 1044931881915941000) (lf 62128917192781) (lf 62129856897103) (lf 3416479))) (node (node (node (lf 918828891648401540) (lf 876579) (lf 918828891648401540) (lf 918828891648401540)) (lf 103366241173668) (lf 53332555767837) (lf 8523833435)) (node (node (lf 1212552) (lf 1925187) (lf 1212552) (lf 1212552)) (lf 69823216705567) (lf 9371950412022486253726) (lf 3416479)) (node (lf 55528894308389) (lf 127556637982856) (lf 136905372803303) (lf 3473749)) (node (lf 7315234829) (lf 16175079633) (lf 9372026984762366017742) (lf 92368640737296)))) (node (node (node (node (lf 2483134469) (lf 116558702215196) (lf 2483134469) (lf 2483134469)) (lf 11745419407) (lf 102762089264516544363790356) (lf 8892402629997261095088)) (node (node (lf 7674638247921714299016) (lf 126455112319016) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4228341811) (lf 139103053652125) (lf 1153060609606910172)) (node (node (lf 121506572181645) (lf 139652204838996) (lf 121506572181645) (lf 121506572181645)) (lf 565315) (lf 1859683) (lf 3408159)) (node (lf 56628540203047) (lf 7315496973) (lf 876643) (lf 3391845))) (node (node (node (lf 13355786375) (lf 117658348077086) (lf 13355786375) (lf 13355786375)) (lf 7583703057) (lf 103367511432038939215151174) (lf 2056419)) (node (node (lf 10182836931262867980292) (lf 15772057652) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 4094074925) (lf 69825364451415) (lf 1153061709118554334)) (node (node (lf 1318945) (lf 138553498501216) (lf 1318945) (lf 1318945)) (lf 14295801989) (lf 1062975421309026468) (lf 3522869)) (node (lf 1384489) (lf 7449731087) (lf 132507057823917) (lf 3457393))) (node (node (node (lf 11342585993) (lf 1597475) (lf 11342585993) (lf 11342585993)) (lf 12148170899) (lf 14832853147) (lf 7986798679)) (node (node (lf 117110136283269) (lf 138550679928886) (lf 117110136283269) (lf 117110136283269)) (lf 851282596235411612) (lf 140202699612375) (lf 1157564759124410592)) (node (node (lf 1008894837821505680) (lf 16108052592) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 127008023109831) (lf 1044962122311188646) (lf 3342663)) (node (lf 1532077) (lf 15101206735) (lf 69826438291535) (lf 3539325))) (node (node (node (lf 25840603766799) (lf 16107044899) (lf 25840603766799) (lf 25840603766799)) (lf 103366241058964) (lf 68725718556749) (lf 16980599003)) (node (node (lf 17044376608787) (lf 16107724912) (lf 17044376608787) (lf 17044376608787)) (lf 140200551866527) (lf 106389051217826615441096736) (lf 3383707)) (node (lf 88255274378863047984037892) (lf 1695949) (lf 136904835915945) (lf 3408215)) (node (lf 15906250925) (lf 5839167571) (lf 9372022478413690945710) (lf 13087408144))))) (node (node (node (node (node (lf 286727) (lf 15771762704) (lf 286727) (lf 286727)) (lf 15906349229) (lf 14698586323) (lf 13577312605488510992464)) (node (node (lf 96217938927759) (lf 16912769148) (lf 96217938927759) (lf 96217938927759)) (lf 104465887019174) (lf 139103322218715) (lf 9372081034554964132026)) (node (node (lf 102815008792731) (lf 17046683715) (lf 102815008792731) (lf 102815008792731)) (lf 860289795624386718) (lf 123710025212065) (lf 3490067)) (node (lf 125906229469349) (lf 1794255) (lf 16712016101) (lf 3391835))) (node (node (node (lf 11074084997) (lf 15771861020) (lf 11074084997) (lf 11074084997)) (lf 1450033) (lf 121510330785941) (lf 958547)) (node (node (lf 10403094675) (lf 138549740404776) (lf 10403094675) (lf 10403094675)) (lf 16845873339) (lf 9298154428528259072156) (lf 2089087)) (node (node (lf 1302559) (lf 15772336214) (lf 1302559) (lf 1302559)) (lf 1630403) (lf 59930162520133) (lf 3227943)) (node (lf 96218610196615) (lf 15906480325) (lf 2056427) (lf 3359079))) (node (node (node (lf 1188972292462395396) (lf 131951999451166) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 132503030833297) (lf 103367511432038389123694614) (lf 1728691)) (node (node (lf 117108525670547) (lf 12214362166) (lf 117108525670547) (lf 117108525670547)) (lf 8389107741) (lf 69825364418591) (lf 141304359002361)) (node (node (lf 6509830175) (lf 131956697071716) (lf 6509830175) (lf 6509830175)) (lf 1630279) (lf 108202919607636519910162470) (lf 3350935)) (node (lf 128104447402149) (lf 16040714439) (lf 139104127590573) (lf 3252619))) (node (node (node (lf 24740957921293) (lf 14362632278) (lf 24740957921293) (lf 24740957921293)) (lf 3557187621) (lf 53332555817045) (lf 2097401)) (node (node (lf 47832447049751) (lf 14362894422) (lf 47832447049751) (lf 47832447049751)) (lf 8523341883) (lf 140202699579551) (lf 3187075)) (node (node (lf 811043) (lf 17046683755) (lf 811043) (lf 811043)) (lf 13356277897) (lf 57731273498665) (lf 3293515)) (node (lf 1925307) (lf 132505178595473) (lf 132507192058031) (lf 3473791)))) (node (node (node (node (lf 1597573) (lf 86871887822876) (lf 1597573) (lf 1597573)) (lf 7449600047) (lf 14698569875) (lf 132507192107241)) (node (node (lf 927837190414786694) (lf 100066832859176) (lf 927837190414786694) (lf 927837190414786694)) (lf 104465887019174) (lf 123709890928845) (lf 14020088513050675216444)) (node (node (lf 981886983818403986) (lf 125358553464916) (lf 981886983818403986) (lf 981886983818403986)) (lf 4228358193) (lf 141302345474209) (lf 3277083)) (node (lf 125906229436549) (lf 1053962173398220994) (lf 136905372803241) (lf 3375457))) (node (node (node (lf 11074183301) (lf 139648446742556) (lf 11074183301) (lf 11074183301)) (lf 7583703087) (lf 120960574963860) (lf 1007715)) (node (node (lf 945853788618653843) (lf 13087703092) (lf 945853788618653843) (lf 945853788618653843)) (lf 9224227824150620029082) (lf 69825498701915) (lf 14093884496544365527102)) (node (node (lf 105014166282395) (lf 139652339056726) (lf 105014166282395) (lf 105014166282395)) (lf 55531042086981) (lf 107598678076773038304280612) (lf 3244331)) (node (lf 127004935774343) (lf 15906480269) (lf 62129722662957) (lf 3211625))) (node (node (node (lf 11342520455) (lf 11274616867) (lf 11342520455) (lf 11342520455)) (lf 1080961229026328720) (lf 14899929286) (lf 8389566517)) (node (node (lf 14295474325) (lf 123157516910646) (lf 14295474325) (lf 14295474325)) (lf 103916399665309) (lf 123710025195679) (lf 141304358969569)) (node (node (lf 6509830161) (lf 15435915366) (lf 6509830161) (lf 6509830161)) (lf 12027736546106338197510) (lf 131407277777095) (lf 3506497)) (node (lf 1044931881915957412) (lf 8781650092566125265038) (lf 9298226494919463764140) (lf 3309947))) (node (node (node (lf 95118293082253) (lf 15302156388) (lf 95118293082253) (lf 95118293082253)) (lf 103915996995749) (lf 51133398294557) (lf 8523849851)) (node (node (lf 10738630792) (lf 15302418532) (lf 10738630792) (lf 10738630792)) (lf 4228243487) (lf 9371954918371161194654) (lf 3293443)) (node (node (lf 1859747) (lf 16913465468) (lf 1859747) (lf 1859747)) (lf 127557309087940) (lf 132506789404901) (lf 3375445)) (node (lf 4094009381) (lf 132506252353741) (lf 140203773452495) (lf 86871082516496)))) (node (node (node (node (lf 1335443) (lf 100066027552796) (lf 1335443) (lf 1335443)) (lf 11879702671) (lf 51133264076869) (lf 141303419347177)) (node (node (lf 82209907429036952849072136) (lf 117659019165736) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 434217) (lf 139103053717709) (lf 141304224653501)) (node (node (lf 103914654638235) (lf 131955623329876) (lf 103914654638235) (lf 103914654638235)) (lf 499745) (lf 1153045214564941984) (lf 3490077)) (node (lf 1368103) (lf 7315529805) (lf 1925227) (lf 3514795))) (node (node (node (lf 4764917767) (lf 100066161770526) (lf 4764917767) (lf 4764917767)) (lf 3288670225) (lf 52232775721031) (lf 811059)) (node (node (lf 46731190509573) (lf 125356405981236) (lf 46731190509573) (lf 46731190509573)) (lf 8389107771) (lf 53332690001951) (lf 141304358756543)) (node (node (lf 999903581619609754) (lf 15772418144) (lf 999903581619609754) (lf 999903581619609754)) (lf 15369609413) (lf 1062977070778040516) (lf 3391797)) (node (lf 6715398561535624495238) (lf 5436465167) (lf 68726792429613) (lf 3375473))) (node (node (node (lf 9731907717) (lf 12214255651) (lf 9731907717) (lf 9731907717)) (lf 92484965266054652776169490) (lf 8255135771) (lf 8523800679)) (node (node (lf 99516339626117) (lf 15772074038) (lf 99516339626117) (lf 99516339626117)) (lf 139100905971885) (lf 140202833862863) (lf 141304224686305)) (node (node (lf 10805813393) (lf 138553901154406) (lf 10805813393) (lf 10805813393)) (lf 15503909063) (lf 131407143297191) (lf 3342661)) (node (lf 10994736881380318609442) (lf 53331750395921) (lf 62129856897071) (lf 3441021))) (node (node (node (lf 918828892453707908) (lf 1925155) (lf 918828892453707908) (lf 918828892453707908)) (lf 103366241173652) (lf 68725987057741) (lf 8523833403)) (node (node (lf 1310856) (lf 1597547) (lf 1310856) (lf 1310856)) (lf 69823216672799) (lf 1843297) (lf 3449251)) (node (lf 55528894341157) (lf 127557309087880) (lf 16175145191) (lf 3490133)) (node (lf 11879686309) (lf 15101206673) (lf 9372026984762366017710) (lf 98965710602256)))) (node (node (node (node (lf 4630618117) (lf 117658213859356) (lf 4630618117) (lf 4630618117)) (lf 16040452263) (lf 102762974726248130400632852) (lf 9445818464107209818288)) (node (node (lf 7674638256168252850316) (lf 11275165736) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8254873627) (lf 9298167940976811344076) (lf 1153060609606910140)) (node (node (lf 6936696433977169445004) (lf 123159664394326) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 581699) (lf 6913040483) (lf 3522847)) (node (lf 56628003266567) (lf 14027432133) (lf 1007723) (lf 3424613))) (node (node (node (lf 11208351879) (lf 123155906297886) (lf 11208351879) (lf 11208351879)) (lf 97318524493969) (lf 103366625961301253300994070) (lf 2056403)) (node (node (lf 10537312403) (lf 131953475846196) (lf 10537312403) (lf 10537312403)) (lf 4094074909) (lf 52232909938719) (lf 1153061709118554302)) (node (node (lf 18144022470673) (lf 139653010145376) (lf 18144022470673) (lf 18144022470673)) (lf 15369543813) (lf 1062977070777794724) (lf 3359031)) (node (lf 26940786663461) (lf 14027448519) (lf 139104396091597) (lf 3482023))) (node (node (node (lf 1187977) (lf 1335363) (lf 1187977) (lf 1187977)) (lf 12550856883) (lf 14967070931) (lf 7986798647)) (node (node (lf 7822230220957683957892) (lf 139650191573046) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1135011022429847708) (lf 122610245099679) (lf 1157564759124345056)) (node (node (lf 1335331) (lf 2031723) (lf 1335331) (lf 1335331)) (lf 127007486173319) (lf 1071984270166769830) (lf 3162443)) (node (lf 1925293) (lf 16174948559) (lf 69826438291503) (lf 3359103))) (node (node (node (lf 43432789811215) (lf 16107462768) (lf 43432789811215) (lf 43432789811215)) (lf 1499191) (lf 51132995575837) (lf 16980598971)) (node (node (lf 32437673631771) (lf 2031683) (lf 32437673631771) (lf 32437673631771)) (lf 105015642808479) (lf 12986944728738600517664) (lf 3211529)) (node (lf 99517413531813) (lf 1679555) (lf 15638257833) (lf 3424599)) (node (lf 12684992677) (lf 6107603027) (lf 1974385) (lf 117657408552976))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 131951059927056) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433647) (lf 14295916691) (lf 13577312605488510992432)) (node (node (lf 113810124972175) (lf 17046683683) (lf 113810124972175) (lf 113810124972175)) (lf 12752183474) (lf 139103053766869) (lf 2072701)) (node (node (lf 102815008776339) (lf 17047249022) (lf 102815008776339) (lf 102815008776339)) (lf 1144019321196298414) (lf 123710025113761) (lf 3522835)) (node (lf 125905424130181) (lf 1925327) (lf 136904835899561) (lf 3490139))) (node (node (node (lf 13221568645) (lf 131951865233436) (lf 13221568645) (lf 13221568645)) (lf 3288719401) (lf 117112149942421) (lf 1007735)) (node (node (lf 12013707411) (lf 139649252048936) (lf 12013707411) (lf 12013707411)) (lf 12819325107) (lf 9298167940976408625308) (lf 14093884496544902529118)) (node (node (lf 52228882915351) (lf 131955757547606) (lf 52228882915351) (lf 52228882915351)) (lf 1728707) (lf 59930430971973) (lf 3522857)) (node (lf 127005338443943) (lf 13758931085) (lf 1941613) (lf 3408231))) (node (node (node (lf 9731907719) (lf 16644292638) (lf 9731907719) (lf 9731907719)) (lf 132503030800529) (lf 122060220809414) (lf 137454121795762)) (node (node (lf 117110136283283) (lf 13087719478) (lf 117110136283283) (lf 117110136283283)) (lf 68723570810925) (lf 69825364353055) (lf 141304359002353)) (node (node (lf 2214830097) (lf 16644866148) (lf 2214830097) (lf 2214830097)) (lf 56630687948871) (lf 108203214755541699262988326) (lf 3375425)) (node (lf 128104984289447) (lf 13893165199) (lf 139104127393965) (lf 3449251))) (node (node (node (lf 42333143965709) (lf 15033172003) (lf 42333143965709) (lf 42333143965709)) (lf 4094074901) (lf 68725987057755) (lf 2040040)) (node (node (lf 47832446984199) (lf 15033172035) (lf 47832446984199) (lf 47832446984199)) (lf 4228309039) (lf 140202699514015) (lf 3195139)) (node (node (lf 1351843) (lf 17047576702) (lf 1351843) (lf 1351843)) (lf 15637995657) (lf 62129454243881) (lf 3342667)) (node (lf 1053944579064430754) (lf 15101206733) (lf 140203907735759) (lf 3506559)))) (node (node (node (node (lf 1204359) (lf 10940022812) (lf 1204359) (lf 1204359)) (lf 7449468943) (lf 8043744303020015894674) (lf 141303419363565)) (node (node (lf 927837191354318991) (lf 11274838056) (lf 927837191354318991) (lf 927837191354318991)) (lf 450613) (lf 139103322218709) (lf 14020088513050138345532)) (node (node (lf 51131384569883) (lf 126458065109076) (lf 51131384569883) (lf 51131384569883)) (lf 4228358177) (lf 141302345375905) (lf 3375389)) (node (lf 6641602578041397330052) (lf 1679437) (lf 16175145129) (lf 3408225))) (node (node (node (lf 13221666949) (lf 10940039198) (lf 13221666949) (lf 13221666949)) (lf 3288703017) (lf 117112082825364) (lf 1007699)) (node (node (lf 1220629) (lf 116560312827956) (lf 1220629) (lf 1220629)) (lf 1548349) (lf 53332690034719) (lf 14093884494345342271550)) (node (node (lf 122608365609119) (lf 125359358771296) (lf 122608365609119) (lf 122608365609119)) (lf 55531042021381) (lf 107598678058756990325784612) (lf 3309867)) (node (lf 100617059360903) (lf 1695823) (lf 68727060930637) (lf 3211631))) (node (node (node (lf 1122439) (lf 11275624488) (lf 1122439) (lf 1122439)) (lf 1466419) (lf 122060220809414) (lf 7852564565)) (node (node (lf 12147925125) (lf 125356540198966) (lf 12147925125) (lf 12147925125)) (lf 139100906021045) (lf 123710025162959) (lf 141304358904033)) (node (node (lf 10805829789) (lf 15772467302) (lf 10805829789) (lf 10805829789)) (lf 14430101703) (lf 131407277777063) (lf 3522881)) (node (lf 1044928033423917192) (lf 1712209) (lf 1957999) (lf 3375485))) (node (node (node (lf 112710479126669) (lf 15435874339) (lf 112710479126669) (lf 112710479126669)) (lf 99517816152213) (lf 53332555767885) (lf 8389615707)) (node (node (lf 10738630792) (lf 15435874371) (lf 10738630792) (lf 10738630792)) (lf 8523341871) (lf 9371954918371161129118) (lf 3326211)) (node (node (lf 1351717) (lf 17047683198) (lf 1351717) (lf 1351717)) (lf 114362498449544) (lf 15638257893) (lf 3391829)) (node (lf 3020201997) (lf 123709085556881) (lf 140203773452463) (lf 9663963152)))) (node (node (node (node (lf 1597587) (lf 10469531676) (lf 1597587) (lf 1597587)) (lf 16040468655) (lf 48933972254741) (lf 9445818464107210014928)) (node (node (lf 114910844690577) (lf 123156577386536) (lf 114910844690577) (lf 114910844690577)) (lf 171527438237736) (lf 121510330736797) (lf 141304224522429)) (node (node (lf 88521223348365) (lf 16644735060) (lf 88521223348365) (lf 88521223348365)) (lf 1441185969645944864) (lf 1153045214564843680) (lf 3522845)) (node (lf 56628003282983) (lf 7315497029) (lf 893035) (lf 3539297))) (node (node (node (lf 4765048839) (lf 10603749406) (lf 4765048839) (lf 4765048839)) (lf 7583703081) (lf 48934106488855) (lf 679987)) (node (node (lf 46732801187861) (lf 126455917625396) (lf 46732801187861) (lf 46732801187861)) (lf 68723570860085) (lf 53332689936415) (lf 140204578824383)) (node (node (lf 999903581619609742) (lf 131956428636256) (lf 999903581619609742) (lf 999903581619609742)) (lf 13758931077) (lf 1062977070778040484) (lf 3424565)) (node (lf 8486285992611741450374) (lf 7449731143) (lf 139104396091621) (lf 3408241))) (node (node (node (lf 11342520453) (lf 12215148598) (lf 11342520453) (lf 11342520453)) (lf 12282405043) (lf 104576584825608357357961242) (lf 8523800663)) (node (node (lf 117108525670533) (lf 131953610063926) (lf 117108525670533) (lf 117108525670533)) (lf 139100905971869) (lf 123710025097375) (lf 141303956250849)) (node (node (lf 15100813469) (lf 139653412798566) (lf 15100813469) (lf 15100813469)) (lf 14430036103) (lf 1071984270166999238) (lf 3211591)) (node (lf 1433773) (lf 62128917192721) (lf 69826572574799) (lf 3473789))) (node (node (node (lf 1171471) (lf 1335403) (lf 1171471) (lf 1171471)) (lf 99517749035156) (lf 53332555702301) (lf 114248139091603012690067514)) (node (node (lf 10738630792) (lf 1925315) (lf 10738630792) (lf 10738630792)) (lf 105015911309471) (lf 53332555735073) (lf 3514795)) (node (lf 55528894275589) (lf 127557309071496) (lf 132506789404841) (lf 3539285)) (node (lf 12685025453) (lf 16174948497) (lf 8855513644349823500462) (lf 100065222246416)))) (node (node (node (node (lf 4630683653) (lf 123155772080156) (lf 4630683653) (lf 4630683653)) (lf 12819226767) (lf 102762974708232082422267924) (lf 9445818464106941382832)) (node (node (lf 7674638256168252850312) (lf 15771959336) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 94905178124558541550665754) (lf 8265136760400524181660) (lf 1153060609606779068)) (node (node (lf 8117288054694580748428) (lf 125358687682646) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 680003) (lf 15504023779) (lf 3178789)) (node (lf 56628540137479) (lf 14832771277) (lf 1941739) (lf 3457381))) (node (node (node (lf 13356032135) (lf 125354929586206) (lf 13356032135) (lf 13356032135)) (lf 132503030849705) (lf 103367511432038939215151126) (lf 2056371)) (node (node (lf 12147925139) (lf 16644472884) (lf 12147925139) (lf 12147925139)) (lf 8389107765) (lf 69825364451359) (lf 1153061709118423230)) (node (node (lf 2214846493) (lf 126459138850916) (lf 2214846493) (lf 2214846493)) (lf 125907840311429) (lf 1892455) (lf 3522871)) (node (lf 2751782949) (lf 14966989007) (lf 139104396091565) (lf 3506545))) (node (node (node (lf 11342585993) (lf 1597603) (lf 11342585993) (lf 11342585993)) (lf 12282388627) (lf 14698569883) (lf 7986667575)) (node (node (lf 47830836371475) (lf 14227767363) (lf 47830836371475) (lf 47830836371475)) (lf 1564735) (lf 140202699612319) (lf 1157564758855909600)) (node (node (lf 303139) (lf 2031851) (lf 303139) (lf 303139)) (lf 127008023044231) (lf 1071983720075411622) (lf 3195211)) (node (lf 1532079) (lf 14027448465) (lf 110620845065368920025317422) (lf 3383707))) (node (node (node (lf 87420906365063) (lf 2031651) (lf 87420906365063) (lf 87420906365063)) (lf 3691405351) (lf 68725718556701) (lf 17114816731)) (node (node (lf 50029859676187) (lf 2031811) (lf 50029859676187) (lf 50029859676187)) (lf 140200551833775) (lf 12986944728738600452128) (lf 3244301)) (node (lf 95119098552453) (lf 1794253) (lf 136905372803301) (lf 3473751)) (node (lf 11611185293) (lf 6107619411) (lf 62129856946257) (lf 123154966773776))))) (node (node (node (node (node (lf 1106053) (lf 16644177936) (lf 1106053) (lf 1106053)) (lf 7449485359) (lf 14698602707) (lf 13577312605488242360368)) (node (node (lf 96217938911367) (lf 17046986878) (lf 96217938911367) (lf 96217938911367)) (lf 12282380454) (lf 121510733455517) (lf 14020088513050675347548)) (node (node (lf 120409073901723) (lf 117661971955796) (lf 120409073901723) (lf 120409073901723)) (lf 1144019321196232862) (lf 141302345490593) (lf 3178773)) (node (lf 125906229502117) (lf 1794243) (lf 15638241449) (lf 3277149))) (node (node (node (lf 10000375941) (lf 16644276252) (lf 10000375941) (lf 10000375941)) (lf 62125695688745) (lf 121510330671253) (lf 974931)) (node (node (lf 14161191059) (lf 100067638165556) (lf 14161191059) (lf 14161191059)) (lf 12819325083) (lf 1826911) (lf 14093884496544902529086)) (node (node (lf 86441664369572614550798358) (lf 16644751446) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1859779) (lf 59930162274341) (lf 3162411)) (node (lf 100616656707719) (lf 15906611405) (lf 68727060930661) (lf 3424615))) (node (node (node (lf 92918464454791) (lf 138549069316126) (lf 92918464454791) (lf 92918464454791)) (lf 797232803100295312) (lf 14899929298) (lf 8389566565)) (node (node (lf 10537312389) (lf 116560447045686) (lf 10537312389) (lf 10537312389)) (lf 68723570810909) (lf 123710025195735) (lf 141304359002337)) (node (node (lf 53328528777233) (lf 138553766936676) (lf 53328528777233) (lf 53328528777233)) (lf 56630687883271) (lf 108203214782563847118569510) (lf 3408193)) (node (lf 128104447402121) (lf 16040845519) (lf 8855504637150434525356) (lf 3187075))) (node (node (node (lf 24740957888517) (lf 15033720928) (lf 24740957888517) (lf 24740957888517)) (lf 3557072917) (lf 53332555816989) (lf 17181909224)) (node (node (lf 10256632915856606773254) (lf 15033983072) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 4228309023) (lf 9371954918371161194702) (lf 3227907)) (node (node (lf 1368227) (lf 16644964464) (lf 1368227) (lf 1368227)) (lf 15638077637) (lf 62129454227497) (lf 3178833)) (node (lf 1417261) (lf 16174948557) (lf 140203907735727) (lf 3539327)))) (node (node (node (node (lf 1335431) (lf 92369446043676) (lf 1335431) (lf 1335431)) (lf 11879702695) (lf 1744981) (lf 132507192107217)) (node (node (lf 927837191354310790) (lf 13087604776) (lf 927837191354310790) (lf 927837191354310790)) (lf 3691421737) (lf 139103322218701) (lf 14020088509751603462204)) (node (node (lf 85837127663781805736280084) (lf 14227955796) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 516145) (lf 1153045214564942032) (lf 3391773)) (node (lf 8412490009117514285188) (lf 5436448837) (lf 16712016041) (lf 3473761))) (node (node (node (lf 13221798021) (lf 92369580261406) (lf 13221798021) (lf 13221798021)) (lf 3288702993) (lf 120960574849172) (lf 1007667)) (node (node (lf 46731190509587) (lf 117659824472116) (lf 46731190509587) (lf 46731190509587)) (lf 4094124085) (lf 53332690001999) (lf 141304358985919)) (node (node (lf 855771900802187406) (lf 126458870415456) (lf 855771900802187406) (lf 855771900802187406)) (lf 11953940561512599404548) (lf 130307766132901) (lf 3326251)) (node (lf 127005875364007) (lf 5436465223) (lf 68727060930605) (lf 3285391))) (node (node (node (lf 11342520455) (lf 12080021539) (lf 11342520455) (lf 11342520455)) (lf 3557187603) (lf 53332287348821) (lf 7852564533)) (node (node (lf 14295408773) (lf 126456051843126) (lf 14295408773) (lf 14295408773)) (lf 139100906021021) (lf 140202833862871) (lf 141304224751857)) (node (node (lf 10805829777) (lf 131956831289446) (lf 10805829777) (lf 10805829777)) (lf 15503843527) (lf 128108608413863) (lf 3547567)) (node (lf 1044931881915957384) (lf 62128917192783) (lf 69826572574823) (lf 3391869))) (node (node (node (lf 112711552868493) (lf 15436374118) (lf 112711552868493) (lf 112711552868493)) (lf 103915996881045) (lf 68725987057749) (lf 8389615675)) (node (node (lf 1310868) (lf 15436636262) (lf 1310868) (lf 1310868)) (lf 8523341855) (lf 9371954918370892693662) (lf 3350935)) (node (node (lf 55528357437477) (lf 139654889193596) (lf 55528357437477) (lf 55528357437477)) (lf 1044949476048404616) (lf 128108608659625) (lf 3424597)) (node (lf 7315365933) (lf 132505178579089) (lf 140203773255855) (lf 10939924496)))) (node (node (node (node (lf 873787397950718084) (lf 13087506460) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819226791) (lf 102762974726248130400632900) (lf 9445818464107210014896)) (node (node (lf 7674566190327676371080) (lf 125355600674856) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1531963) (lf 139103053717661) (lf 139104127525053)) (node (node (lf 121508719763613) (lf 138552693194836) (lf 121508719763613) (lf 121508719763613)) (lf 1597507) (lf 1153045214430625952) (lf 3359007)) (node (lf 56628540153895) (lf 7315628109) (lf 909419) (lf 3375461))) (node (node (node (lf 11208302727) (lf 13087522846) (lf 11208302727) (lf 11208302727)) (lf 62125695639569) (lf 52232641372183) (lf 111830139851395718072385586)) (node (node (lf 46732801122309) (lf 12080472116) (lf 46732801122309) (lf 46732801122309)) (lf 68723570860061) (lf 69825498701855) (lf 140203773386943)) (node (node (lf 999903581552459918) (lf 16644833376) (lf 999903581552459918) (lf 999903581552459918)) (lf 15369674949) (lf 1044961022799544484) (lf 3506485)) (node (lf 8486322024707295297670) (lf 5302181903) (lf 132507057823949) (lf 3441009))) (node (node (node (lf 1122437) (lf 548899) (lf 1122437) (lf 1122437)) (lf 12550840499) (lf 14967087323) (lf 8523800631)) (node (node (lf 117110136348821) (lf 16644489270) (lf 117110136348821) (lf 117110136348821)) (lf 139100905906333) (lf 140202833862815) (lf 1157564759124410608)) (node (node (lf 15100813457) (lf 16107044971) (lf 15100813457) (lf 15100813457)) (lf 15503777927) (lf 1071984270166999206) (lf 3227975)) (node (lf 1417379) (lf 12396716465226540220432) (lf 69826572574767) (lf 3506557))) (node (node (node (lf 17043571204103) (lf 1925283) (lf 17043571204103) (lf 17043571204103)) (lf 846776247694688404) (lf 68725987057693) (lf 17114833147)) (node (node (lf 1269787) (lf 16107044931) (lf 1269787) (lf 1269787)) (lf 140200551866551) (lf 12986944728738600517712) (lf 3547567)) (node (lf 88253503491431971867082756) (lf 12175328519692063703106) (lf 16712016103) (lf 3359063)) (node (lf 11879686285) (lf 8855446076609906966672) (lf 9372026984762365821102) (lf 9664225296)))) (node (node (node (node (lf 4630814725) (lf 125354795368476) (lf 4630814725) (lf 4630814725)) (lf 16040583343) (lf 102762974726246480931749908) (lf 9445818463007429755056)) (node (node (lf 1543675923) (lf 131952670539816) (lf 1543675923) (lf 1543675923)) (lf 12819341499) (lf 9298167940976811344028) (lf 1139548160517701820)) (node (node (lf 8117414157133615939732) (lf 126458199326806) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 811075) (lf 8634112179769926238370) (lf 3227941)) (node (lf 88858040197222780681601030) (lf 15906513101) (lf 1958123) (lf 3506533))) (node (node (node (lf 891803995215036551) (lf 126454441230366) (lf 891803995215036551) (lf 891803995215036551)) (lf 97318390276241) (lf 103367511405016791359471638) (lf 1859795)) (node (node (lf 14295408787) (lf 138550545711156) (lf 14295408787) (lf 14295408787)) (lf 4094009373) (lf 69825364418639) (lf 1153061708313116862)) (node (node (lf 53328528793629) (lf 15301697636) (lf 53328528793629) (lf 53328528793629)) (lf 125908377182341) (lf 108203214782563847118798918) (lf 3326265)) (node (lf 89464347790445215167578120) (lf 16040730831) (lf 132507057627309) (lf 3359091))) (node (node (node (lf 1384585) (lf 14228414548) (lf 1384585) (lf 1384585)) (lf 12550824083) (lf 9224371956933029675162) (lf 17181909224)) (node (node (lf 47832446984211) (lf 14228676692) (lf 47832446984211) (lf 47832446984211)) (lf 4228341815) (lf 140202699579599) (lf 1157563659344281824)) (node (node (lf 319523) (lf 16912449643) (lf 319523) (lf 319523)) (lf 8486466157489704943750) (lf 1908841) (lf 3244363)) (node (lf 1925295) (lf 132506252353743) (lf 140203907735783) (lf 3408255))) (node (node (node (lf 96216999387271) (lf 2031779) (lf 96216999387271) (lf 96216999387271)) (lf 93696104730988573316399126) (lf 105181121531399715726917660) (lf 17114816699)) (node (node (lf 10404369013426501148690) (lf 16912449603) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 140200551833759) (lf 12986944728738332016672) (lf 3326221)) (node (lf 125905692598437) (lf 1925325) (lf 16175145189) (lf 3490135)) (node (lf 15906218149) (lf 5839151123) (lf 62129856716849) (lf 125353990062096))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x209a33ac59b0ce9 0xab415d869f092e 0x114028801692e3 0x25d612a828492e7) (w 0x34e069818104f1 0xbcc4bbc66b0d51 0xfe421e49798cae 0x31c064818c92f7)) (q (w 0x7ec0fe811a92fb 0x189c31686a88237 0x26062bd836e92ff 0x260e0268057002d) (w 0x1ed44c2c7d10f31 0x1104313843a930f 0x110626f84448877 0x1cea313c7dd0eed))) (q (q (w 0x1f443e7473b8fba 0x1a1c4c5c78d1313 0x19042ab498d89f6 0x26462e786a6931f) (w 0xe2c03980810131 0x134c264838a8103 0x265631d842a9327 0x19dc34c49978d32)) (q (w 0x2f406680169333 0x26763ee87da9337 0x1a2c354899f8f9a 0x268633586550986) (w 0x268e266834d0895 0x269606c83390859 0x3ca4d3c9890f69 0x146c29f49a982a2)))) (q (q (q (w 0x1c3e3e8870e9357 0x199a4d6c0d10855 0x1f743b549af8b1e 0x1f443a349b18eee) (w 0x26d633b869c9367 0x1f6c4dbc7dd0f15 0x10e44d8841c9373 0x1be43df86369377)) (q (w 0x19dc169869c8f7f 0xd5401f49bd8d8e 0x1ea43dd877c937f 0x1c2c3d787609383) (w 0xbfc144470b86ee 0x271636486629387 0x1db24e3c2ff0509 0x272e3c689c98fa2))) (q (q (w 0x1dda4e6c5870a65 0x273e21c89b7936e 0x15624e8c1a90ab1 0x1e4c3c849d386a6) (w 0xc5427f874b0f23 0x1f943c884fc8e97 0x114c14d80fe93ab 0x114e1a9844881ff)) (q (w 0x1c444ebc7c50edd 0x2766088841f0e23 0x1a6a4edc3310851 0xd5422549dd8cee) (w 0x1aa24f0c4e313bf 0x133c4ef49e385d2 0x279e3ee874493cb 0xdca4f4c6c71369))))) (q (q (q (q (w 0x1f743e649eb87e2 0x39e38480e693db 0x2062384c5890ccd 0x10ba40cc81101a2) (w 0x53409849ef8662 0xeae1d5869e93e3 0x1e8c4f9c7dd0f65 0x231a4fbc60713eb)) (q (w 0x19924fcc8a701a2 0x34448a49fb8b1e 0x16d435049fd917a 0x1c4e37a871293ff) (w 0x2462500c1ff03c9 0x1d8a501c8c101a2 0x74c1bb872d0f12 0x167c2f381e4940b))) (q (q (w 0x28260d38286940f 0x314505c25904e5 0x283e1aa8016941b 0x106620c86230841) (w 0x1cbe0e986ef0e5d 0xa22508c03d0399 0x9741424a13834e 0x285e16a869c942b)) (q (w 0x111a50cc65512d9 0x5340764a1b89c6 0x32406588ac943b 0x125c21548199032) (w 0x288612a8272943f 0x288e1b8839b06e5 0x1cca512c1f303c9 0x23f400b47338fa2)))) (q (q (q (w 0x16ec3504a2790fe 0x1dc224cc4991453 0x1074515c79d0f76 0x272c2804a2d8a5a) (w 0x28c612e8016945f 0x792519c2d504e5 0x279c3ed4a3585ee 0x1086517842093cf)) (q (w 0x283a51bc7930ee5 0x141c34e4a0f8646 0x5540a6883a9473 0x5940b381cc9477) (w 0x28fe26389de947b 0x1aa2520c7dd0f45 0x190c1434a438ce2 0x291e33c845e948b))) (q (q (w 0x292651e858d10f5 0x74a525c48f0a1d 0x27cc3ed472d8e5a 0x73a526c6a713e7) (w 0x1852527c57b0356 0x7cc1254a518746 0xd5c518828694a7 0xe841c54a318352)) (q (w 0x145428b83c108ae 0x73417e8a5294ab 0x6a4529c289039e 0x87c2fa4a578af6) (w 0x264c33e86b90d7a 0x264e1ec83e50716 0x29662de82410c3d 0x20b64168837002d)))))) (q (q (q (q (q (w 0x215241bc4770221 0x296e0b38169050e 0x16340e881ff0c2d 0x28ce12a8a3294bb) (w 0x1a3a52fc7c50fa5 0x11dc3454a618b4e 0x299624a89ee94c7 0x278a533c14709f9)) (q (w 0x29a63358657133e 0x1912535c99f0d11 0x26cc3e74a6d8d22 0x29c606380f494df) (w 0x10aa539c2931121 0x14da348c6450d22 0x1a043224a75866e 0x1a2c37b87d894ef))) (q (q (w 0x29ee3e2877a94f3 0x19dc35c4a7d8fc2 0x14dc0ff85c894ff 0x1a0c3224a818a66) (w 0xb3416981e49507 0x1bc43e7868a950b 0x2a264c5868a950f 0x9d2545c62b0a55)) (q (w 0x12c421c4a8d84aa 0x272c20b4a8f8caa 0x2a4e2e085329523 0xb3e16782d703c9) (w 0x1aa254ac1710a59 0x12dc27f8a979372 0x1bbc3764a9985de 0x1bbe12c80aa8ddb)))) (q (q (q (w 0x14a254dc67d0c89 0x1db43cc84170c62 0x7ec0f24a9d8de2 0x25d413a827305ea) (w 0x189c3e64a9f84aa 0x1dfe3c9877e9543 0x792505c0c11415 0xc344bb4aa384b6)) (q (w 0x1f343f084fb0d16 0x1dec37c86f30f16 0xfe432a84390eee 0xc3623786490cd6) (w 0x106a37cc6790c89 0x1dde3288471016a 0x13ea3bdc98b0a01 0x272c27d498b939e))) (q (q (w 0x23342d388d4939f 0x2a2654484fa954b 0x2a9e30e81f90c29 0x172a554c9b709f5) (w 0x7922e5c615154e 0x16bc3444aab8cfe 0x2ab61ea84fe8b5f 0x106a557c9d70fa5)) (q (w 0x1dcc558c68b0c5a 0x1cdc37986f50fa6 0x1b9c00246f58e6a 0x192437a46e78dd2) (w 0x1bcc3b7841a8dd3 0xc36258830c8de7 0x9c237ac40714ed 0xaa4322473584aa))))) (q (q (q (q (w 0x1c9637b87248edf 0x79239ec6f70e79 0x169c44f4773834a 0x2ad616e86a69567) (w 0x1cd237bc6f70e71 0x1cac0e94739830e 0x2ade557841a8e57 0x18ac2944ab98d0e)) (q (w 0x1d7e3af83769577 0x2af616882cb03c9 0x1a2a55fca6f0d1d 0x1db43e784170c5a) (w 0x1eec3dc46f18de2 0x1824560c78f0f73 0x5b413c4ac38a02 0x18c6318852d158b))) (q (q (w 0x1082563c23f03c9 0xac139442188e2 0x2b2e0fd82729593 0x1aa2566c5c30a69) (w 0x1b840024acf8c5e 0xb744ba46e18dc6 0x2aae2d18aaa8dc7 0x2b4633e84dd0d81)) (q (w 0x2a3a569c329082d 0x1aea554c4b11552 0xfe45474ad58cee 0x26ce4d9876c95af) (w 0x14da56cc4711025 0x29e43a6433f867e 0x2a6e2058a9a94f3 0x2b6e32582bd0d11)))) (q (q (q (w 0x26a56ec2ff0d81 0x18bc345409b80d6 0x224c25888a495bf 0x30c08080aa95c3) (w 0x2b9617c86c095c7 0x2b9e2d382c30d1d 0x2ba64198291105d 0x2bae46d82911149)) (q (w 0x2bb644982911191 0x228a577c54f0cc9 0xa4c4494af18526 0x20a6238882895e7) (w 0x1dda57ac28d1115 0x28be1fc8471145e 0x1a1a57bc2ef0d51 0x10042234af98b4e))) (q (q (w 0x2bf602d80f495f7 0x3d2572c67f15c9 0x8e418a4aff80be 0x2c0e3bc843e9603) (w 0xb6a582c291114d 0x27cc3024b0783f6 0x19ac4f14b098d4a 0x10b2585c6550962)) (q (w 0x1f743cb4b0d8802 0x2bde2618af6961f 0x181210cc219011d 0x7cc1384a4d949a) (w 0x2c460fc869b0c7a 0x106a589c5cf0d49 0x3f45024b1588fa 0x2c3c3ed4b1781f6))))))) (q (q (q (q (q (q (w 0x2c3e4f986068fb7 0xc1a58cc7c50fc1 0x1e6a58dc1d503b2 0x2b2439a4a5f94be) (w 0x131c2224ac984aa 0x10242244b1d880e 0x186c2a6861e963f 0x25ec4d8841a8a9b)) (q (w 0x1a244f687a29643 0x1e8e28d85a70a82 0x1a2a4f6c5830cc9 0x2c8e23e8ab7956e) (w 0x10fa592c6490cd6 0x191c3d149c19382 0x95c0c782708f47 0x1f443d24b2783b2))) (q (q (w 0x2cae01e82869653 0x14aa596c3c30bed 0x1e943cd8545037a 0x1f3c3e987d10f8a) (w 0x2812597c5630a36 0x155a2ecc5d90bb6 0x15dc3324b318a3a 0x18143e287b69667)) (q (w 0x85c0da47b78f4e 0x190c5228285166b 0x1ede3db8540966f 0x2cd259cc03701e5) (w 0x112414382851656 0x19ac2e787a2966b 0x173c2d387b68f47 0x8c13a4b3b8a36)))) (q (q (q (w 0x25e259ec0cd01ea 0x261c3024b3f8986 0xf9428b49878a56 0x1f143cd4b41891e) (w 0x2d0e2c489588f37 0x191c2d381bd130d 0x261e2e7851b1676 0x1ea258ccb190f4d)) (q (w 0x2ca43b647a98f76 0x2cd652d8b349653 0x29c259dc5891225 0x194c4c34b4580ae) (w 0x1e603c8b16930f 0x1e725a3c5a70d11 0x84077479d8f76 0xa7c58347bb81e6))) (q (q (w 0x9e2583c27504e6 0x2f44b94b498192 0x25ce0ab80f301de 0xdb2081c1030555) (w 0x29f44bd4b4b8652 0x29c595801694fb 0x9e25a6c4470896 0x2a0a5a7c0210046)) (q (w 0x2a0e1928327070e 0x24325a8c5b50d35 0x28925a9c9130b9e 0x29f459f4a258422) (w 0x2d5632e80e30986 0x2b40648b15104d 0xe42ac4b578c92 0x2d6e068842c96b3))))) (q (q (q (q (w 0xdb25aec64104e1 0x2d7429a49939326 0x2d86320827496bf 0x2c5a376c6ed0009) (w 0x4ec087811100c6 0x2d96267844a96c7 0x2725b3c1b1050d 0x195457b4b6980fa)) (q (w 0x2db614f830696d7 0x1a8c1438975042e 0xe841a04b6f84aa 0x187c35b857f0a1e) (w 0x2dc61f8836d0c36 0xa7c59582db0406 0x25d406680d11336 0x1a1412a88fd01e2))) (q (q (w 0x5440aa8b6f12da 0x9d25b9c29111ae 0x25d414f82db03f6 0x235c12a8b7301d2) (w 0x2dce0aa86850522 0x28d24d0c2ef1341 0x11f43454a3585fa 0x9cc4fe864916eb)) (q (w 0xc543a387d10f9e 0x954130866b05de 0x15325bbc2c3108a 0x7fc01b81b507e2) (w 0x2dc22a6c27901e2 0x266c595827103fe 0x153406680d101d2 0xa1c17e82f703ca)))) (q (q (q (w 0x2dcc5bb896d12ea 0x95447e895d0372 0x54409c829111ae 0xb6a2a6c155104e) (w 0x7d41238b7183ba 0xbdc5128734848f 0x91c5bb896d12ea 0x235c4ae81b90a9a)) (q (w 0x54409c86850522 0x91e0aa882702ae 0x264a2a6c18b04e9 0x1a2c316841f0652) (w 0x2cac0d8864908fa 0x2b4074899b13fa 0x1f443b687cf04ea 0xc5416d874703f6))) (q (q (w 0x25d414382dd053e 0x25741308b6f12da 0x4e4342825511fa 0x55441382c302a2) (w 0x11f453089449327 0x9c44fe81870c92 0x1d1c3e887cf04e6 0xbf417b831503ca)) (q (w 0x2ddc4b6897505ba 0xb0c12389671326 0x4e40a88155104e 0x235c12a895d04c2) (w 0x2f44c142478522 0x23f44c1c0ef01e6 0x86c1414247848e 0x264e33b82fd0d76)))))) (q (q (q (q (q (w 0x9544ba8217050d 0xc544f386ac96df 0x1d1c18a49e78b9e 0x7923ccc7990fa2) (w 0xb4c1668b7396de 0x25ac14888d712ba 0x2c6c4ba4b79848e 0x1a6c33d8b7296f7)) (q (w 0x9c45bd818f0b6a 0xf2c1c54b7384aa 0x123c24185090a06 0xc1c2f982a90d3a) (w 0x2dbc59581b10076 0x17ce12a8975050e 0x27ce30289f30d59 0x6e43518b730be5))) (q (q (w 0x28022f9c8fd12ba 0x264c4ba869b05ee 0x266c2f9896d0cee 0x2de41398271019a) (w 0x95447e895d02a2 0x91c4b5829111ae 0x201a123c8fd1306 0x23f4123823312e6)) (q (w 0x17ce28d8540848f 0x28064ba8b6f16d9 0x9d25b9c35706e5 0x133c2234acb9596) (w 0x2dee11a89e696f3 0x2df626182ef13cd 0xa22123c663048d 0x2e060c98b7f85ba)))) (q (q (q (w 0x28041394b838d5a 0x2e1612a80ef02a2 0x2e1e01b850701e5 0x2d36066899b169a) (w 0x2e12562c2ad1589 0x2b2c51a4b898d46 0x2e244b689751717 0x27ca5c4c95d04aa)) (q (w 0x259c2d285cf0aca 0xaa44b586d30d3e 0x280418384c316ee 0x26a44a8850b108a) (w 0xb7401b81b101e6 0x9544ba828716de 0x32441381451336 0x25cc40382331712))) (q (q (w 0x27ce32a86a311fa 0x107a4d9c9b30629 0x14343e8876d1696 0xdc18a80f30e8e) (w 0xb0c324847d05ba 0x25ac4ba82871656 0x5144f9896d0d8e 0x266c4fe882707f2)) (q (w 0x8cc5c480ad0192 0x9541308973100e 0x2d34143476d91fa 0x2e2c5c249f384aa) (w 0x1db4493897513e6 0x954123895d11fa 0x8d411988048edb 0x11f432489a0900b))))) (q (q (q (q (w 0x160c0c748fd8586 0x26a45008b1b04e2 0x2a0a4d0c99b006e 0x23d419283270ede) (w 0x2e1414380cd1342 0x1b2c12a81b912ea 0x1db433282470da2 0x1dbe14888d68edb)) (q (w 0xb0c23e8a790629 0x192409c81551026 0x268628580f491eb 0xc543a6c74f0e99) (w 0xb0c53cc7e713e7 0x2ba440982ef16d6 0x19ac09c815102aa 0x231a4c1c8c51306))) (q (q (w 0x111c177840111ea 0x19ac0a8850715d2 0x2a0e177831491eb 0x13443e88ae90e8e) (w 0x514345844b0f9e 0x192423e80390586 0x3244fc899b1026 0x232447a80ef01e6)) (q (w 0x8d44b987f51306 0x236c46c88d50cd6 0x1b4436a8291118a 0x91c3b6876f0d96) (w 0xa0a123c2610372 0x28d44ba476d85ba 0x2dbc54f8a008f9f 0x1f3c47ac25504e6)))) (q (q (q (w 0x19ac34549739596 0x266e0ff86a09307 0x264e12a89931509 0x9d42168337031d) (w 0xfc42b9837293f3 0x2ba60538644953f 0x1e9a5a6c6690c89 0x9ec52d47a78f8a)) (q (w 0x32436882da8f8b 0x21fc13882750cc6 0x75c0b4816503c2 0x123421541d7848e) (w 0x194405a8b14848f 0x2e1628e855496ef 0x10b2590c3f91641 0xa4c45e4b89804a))) (q (q (w 0xc525c6c1d71717 0x2e3255fc5a7157e 0x29e457b4b8f8cc6 0x2e4632a82ef0cd6) (w 0x25da38dc74f0e35 0x261c4594a6b94d6 0x75c5998583116a 0x22ec33282350abe)) (q (w 0x1b2c0eb88bf1182 0x2e345c786d50da2 0xa3c46b41d78526 0x261e33586a6851f) (w 0x2bda54fc357153d 0xd0c1b64af78cd6 0x23641618812971b 0x254c1618820971f)))))))) (q (q (q (q (q (q (q (w 0x2e4e12a89c692a7 0x2aac0f282f90d79 0xa40fe818e972b 0x86601d82188053) (w 0x1a0a014c1650051 0x167c2fc46838b46 0x17c62cf85f08bf3 0x17d21afc32306bd)) (q (w 0xc9c28f45f58b3e 0x1036192840c8a3f 0x6ca1a0c3210681 0x59c0db41b382ce) (w 0x6d60b381b4836f 0x171a2fbc59f0bed 0x16742e445c78b3a 0x63e0b2818e8b93))) (q (q (w 0x6420c6c1650319 0x594512419182ca 0x2cb62cf8b2c944b 0x67a5cbc6d50e11) (w 0x584129419f82be 0x25f60b2897c84a7 0xd22197c319065d 0xc6c1a543498636)) (q (w 0x5de0ae81768697 0x5e22eec5970bb9 0x13c527417982ba 0x2b5e2278ad6949f) (w 0x278a5ccc6531321 0x192458a49e38cae 0x2bde32a8af6962b 0x2972588c2d31621)))) (q (q (q (w 0xc8452a4a5d8482 0x7860f08b2694ab 0x1e8a517c44f145d 0xc8c51847a38ac2) (w 0xc36227830c9463 0x2afa55cc6491571 0x19645be4abf8c8e 0x2dee3298b7a964f)) (q (w 0x17624f3c65313cd 0x9ec59a45d98b2e 0x2060088080966b 0x12375c6eb0009) (w 0x1c0c05040058dca 0x28638280a08dcb 0x74a381c72703a5 0x1cc412941d38e52))) (q (q (w 0xa763a0829c84a7 0xdda382c75b06ed 0x1d841bb47278eba 0x1cc63b183768e53) (w 0x11521bbc76506ed 0x1e1422a47418f06 0x18de3e0863688ab 0x1c5a33ac7cb0ce9)) (q (w 0x1f443a047178fba 0x18de3e886368e83 0x1152372c7930dc9 0x1d3c38a44558f26) (w 0x1c063a787008e2b 0xa72050c74f0141 0x1f1c381429d8e9e 0x1c163e387048e07))))) (q (q (q (q (w 0x74a002c7c90009 0x1f2439341d38f92 0x1c7e3e1871e8e4f 0x1d5a391c7c30e45) (w 0x1f0c129474f8f86 0x1ca63d7872884a7 0x1cc2375c7890dd5 0x1d0c37f47318f12)) (q (w 0x1cfe3a1873e8dff 0x5a1c0c381002d 0xc8400b4325864a 0x1d0e42c80168643) (w 0x5a3abc8f3002d 0xc8c00b4317862e 0xc9e19380168647 0x5a1bdc37b002d))) (q (q (w 0x223c00b4387870e 0x1d7647580168eb7 0x5a3b0c8df002d 0x241400b47639202) (w 0x1e0e47c80168ecb 0x5a3c2c8e3002d 0x23bc00b4789918a 0x1ebe47380168f27)) (q (w 0x5a3e0c8ab002d 0x205c00b47c38ff2 0x5600a838a802f 0xe2a3e3c85d0715) (w 0x441c5400b8016 0xe2e43b87c68023 0x1d0a28fc16b0a3d 0x21d43ab474382b6)))) (q (q (q (w 0xc5e42d83168eaf 0x1d6a193c16b064d 0x21ac3ae475b909a 0x1d8642f87608ebb) (w 0x1d923b1c8830ec5 0x21ec3c14765910e 0x1e1643187848f07 0x1e4a3c4c8550f11)) (q (w 0x219c3d7479390de 0x1f0642887c08f5f 0x5a3e1c7ef0f85 0x194c3d14017901a) (w 0x1f1e0a18a988f47 0x2a7a040c0070101 0xce419247c9809a 0x1234215842f080a))) (q (q (w 0x2b2c011818e8f97 0x5451347d184ea 0x1f764ae800b0022 0xb6a3f7c647168d) (w 0x9d429a82570b72 0x16040c18b6104f2 0x16dc1f586148ff3 0x13242698010901b)) (q (w 0x173c5c185f2902f 0x2166101869c90ab 0x844125485d8b8e 0x1fbc086868690d7) (w 0x1f7c38d8989024e 0x130c1798b3f0fce 0x642086c5a70cd6 0x15ec52781cd03e6)))))) (q (q (q (q (q (w 0x96413a486f8356 0x28d414248758306 0x2fc067875a910f 0xfc42c68372911f) (w 0x1af410f83029157 0x1cc2181c67714fe 0x22d2462c4c10976 0x9d246fc8bb0b9e)) (q (w 0x2042471c2550302 0xc92473c2bd0586 0x1a62475ca45034e 0xf7c287485d90ba) (w 0x10a41d1885c91df 0x23ce24689990cee 0x1934196806113b1 0xa0c17b8a2491f3))) (q (q (w 0x15d44c781cf039a 0x263a17bc1a90bbe 0x432480c5df0aea 0x1e4094410d8c8e) (w 0x1e6094807b024e 0x24162ef81a90aad 0x9c254cc79d0a55 0x78412b8a9f8056)) (q (w 0x9e4014812083c3 0x14ac31586868053 0x2cfe32389851312 0x106420b80ad0c61) (w 0x10664e489850c9a 0x9ca318c6770d79 0x15025a3c25703c2 0x2df628d85cf032e)))) (q (q (q (w 0xdda521c4ab1485 0x1a7a5c1c3cf07a2 0x18ec2244b9b8c7a 0x2e7e0cb85f2973b) (w 0x40a256c4ad09f5 0x165c302410384ae 0x10240554ba18b2a 0x30408080ab84b2)) (q (w 0x2e8e4dc84fa8183 0x12ae23184ab1486 0x12b25d2c5671289 0x25fc20d44ad88c6) (w 0x1e343c589c9133a 0x13643ee497f89f6 0x2ea633d869c974f 0x1ab25d5c5cf0be5))) (q (q (w 0xdb2179c2f3096e 0x195c5be4bad86a2 0x2ebe1d3869c96fb 0x276a220c34d0881) (w 0x136c3ee4bb18926 0x194c29f4bb389c2 0xd4c4a8851b0b9e 0x173c29f4bb58686)) (q (w 0xf442804bb78a36 0xbc617886a89773 0x5740b1852b10d1 0x2ef6056810e9777) (w 0x23fc5dfc5a70a51 0x2f0618c831f11d2 0x242c5e1c66b0fdd 0x11bc59f4bc5922e))))) (q (q (q (q (w 0x13842254bc78b4e 0x2f26337868a89c3 0x6543db42b7856e 0x2f2e31586250ba6) (w 0x2f3618e8319082d 0x1c161eb87050ecd 0x18c23b3c6c514fd 0x16642954bcf85fe)) (q (w 0x2f4e362863097a3 0x94e14c82530e55 0x59c2cf821b1509 0x16c41958a9c8533) (w 0x2f261598bc897ab 0x14a25ebc5df0c39 0x10042154bd98a36 0xe5e1cb852897b7))) (q (q (w 0x15cc5eec3530aa9 0x138c4194bdf8bbe 0x19dc2d2869897c3 0x2f462ca8bd097c7) (w 0x236a5f2cabb0d11 0xbc1904be197c2 0x54008875c97cf 0x177c36f4be98016)) (q (w 0x156a5f5c6bd0d82 0x5945f34bed8bbe 0xe3c1c98a9c97cf 0x2fbe33986a68727) (w 0x2fc616985bd13b9 0xc8a4dac6c51369 0x8b43964bf3802a 0x1b145f84225844a)))) (q (q (q (w 0x2c0088784845b 0x17725fac923002a 0x2fde35486ab0ca6 0x27e25fcc2510539) (w 0x269412c80c51596 0x2fee1aa844893f3 0x1eb4171867317ed 0x1aaa3d6c727140a)) (q (w 0x1a7a355c6ad0c4a 0x2c6435546ad8cf6 0x2e7e32b8b9f17ef 0x14a25fecbb30895) (w 0xd0c2254bff94be 0x300e1a983729803 0xf9c3ee4c058ae6 0xa8c5a34c0787b6))) (q (q (w 0x2d1e33d869a8547 0x2e525d1cba312ed 0x2fc43188a7f043e 0x1cd4564818e97e3) (w 0x302e3358a889813 0x25d45008b1b1811 0x30360088be69403 0x2772607c6390aad)) (q (w 0x7fc39a4c118d86 0x305623b84fa9827 0x305e0b4816504e1 0x112260cc46f11b1) (w 0xab43784c1b86ba 0xd545f94c1d8832 0x443c14bf3869a 0x140260fc959002a))))))) (q (q (q (q (q (q (w 0x2b0427e4c219706 0x2692612c6091847 0xcd41ba4c278802 0x30ae33686869853) (w 0xdc2616c3530895 0x6ca617ca230682 0x6ce2ac85550436 0x30c602483f506e5)) (q (w 0xdaa28fc5a10a3d 0x10b2619c373004a 0x296c59b4c35818a 0x272c20d4c3784f6) (w 0x9ca61cc4fb1397 0x30d41914a9f953e 0x309c200835506c2 0x30ee10f85f4986b))) (q (q (w 0x181261ecbaf1821 0x1ee429585f30376 0x30fe20483248377 0x26e627d89b90d49) (w 0xdc620c34106d9 0x17942e54c43864a 0x16ec2498998988b 0x179c18086ba988f)) (q (w 0x312e4c98c089893 0x313606b8abd04e5 0x1a6a627c6db0cc5 0x19dc4c98c4b1826) (w 0x1b2432f4c138d86 0x31461df85f69897 0x30d62008c350889 0x792629c1770a59)))) (q (q (q (w 0x18645728241047a 0xd41a44c558bbe 0x31562ba8c5498af 0x111260ec6471839) (w 0x15cc2aa4c5989b2 0x15d44824c5b8bbe 0x12941be849e920b 0x12960648a32893f)) (q (w 0x9ca519c3370859 0xf6428a4c5d8192 0x22a630c4d518bf 0x318e0998131043a) (w 0xf9400a8c658996 0xe0c6324c6787b2 0x144436884a298cb 0x135600a84d518c2))) (q (q (w 0xaec4f38b331131 0x2e5c44f8239028a 0xa1457a4c6985ba 0x129c26b88a518d2) (w 0x319426a837918c6 0x2f4633880f1112 0x1fc405180a50176 0x13402d875b111e)) (q (w 0x22743dd80ef01e6 0x173c3358b0889ab 0x17d435d4b098ca6 0x319e368866298cb) (w 0x169c3f783110c09 0x19942af8583112e 0x1f7c3f189890f72 0x19ac2e782ef1732))))) (q (q (q (q (w 0x1b4436588a3114a 0x227c59988990cc6 0x135626a882f172e 0x432634c6cb0cc5) (w 0x464039410d81c6 0x2740fb80270752 0x19ac5264027812e 0x1343ad40978b4e)) (q (w 0x3bc07980bd0233 0x3cc05d811883ef 0x3d21d4cb4501de 0x7dc526c057019a) (w 0x135626a88a083ef 0x2e64368866b1145 0xc543a2899d0cc6 0x31a444c88a505de))) (q (q (w 0xb0c5cb889f1666 0x227c63382391146 0x140c51c4c6b972e 0x31b636986989473) (w 0x31ac4504c6f8b6a 0x55c417880f0fe2 0x135409c815102aa 0x31ae01b875a89ab)) (q (w 0x1aaa638c255050d 0x28dc20f4c738fca 0x31de150810a98eb 0xa2463cc25d18d5) (w 0x2d6263dc7bb050a 0xdc1434b59806e 0x1340794c7d81e6 0x3206077888f18ff)))) (q (q (q (w 0x3c421683690cc9 0xa1c01b80f09907 0x10143ad8af5190b 0x2bea641cc830c86) (w 0x2ffc3474c87894e 0x2ffe32782bd0b4e 0x10f2644c05701e1 0x320a645c4fb136e)) (q (w 0x29844514c839912 0x298642a88a50d86 0x1e2c4c48a41133a 0x8ac3cc4c898f1a) (w 0x6458b852d05d6 0xddc37680670036 0x298200cc0fd01f2 0x1c4c520899d0fae))) (q (q (w 0x64087401b8e1a 0x53c417801b0222 0xf541e883cf0fe2 0x193c28d8c8909fa) (w 0x226444f88970cb2 0x224c2bb85890b06 0x222c332855f17f6 0x2234425828d0576)) (q (w 0x4e426a88951136 0x223c0188c81015a 0x6664180cb101e 0x196427e864f1911) (w 0x22641e6889f112e 0x6c41b685890b06 0x222c2af8a451656 0xa3415d86651126)))))) (q (q (q (q (q (w 0x643218401084a 0x4e426a88950cc6 0x203c4478c8101d2 0x42a00ccc830196) (w 0x1b0409b85f50706 0x96c01d81ad0362 0x271c17f89c30c7a 0x198c364828d1116)) (q (w 0x224c57084b3105e 0x135444a84a7190e 0x320c06580bf111e 0x29041a285468037) (w 0xbb417187b3140a 0x8e41ea89e70c0e 0x225a033c5cf0ca6 0x1f842c187a70be6))) (q (q (w 0x173c329855f0d56 0x1fc40f380668e1b 0x20bc12d814f03ca 0x1c3416e82ef050a) (w 0x212c44e8193035a 0x4e4426889b111a 0x3ec14e40678abe 0x1c8441781d30ce6)) (q (w 0x1f9c3f8819f029e 0x1c3411c822b0462 0xb7412689e70d56 0x212c0338289050e) (w 0x9ec01881391136 0x10045fd40678b9e 0x19c2bb8898835b 0x227c15d81ad1126)))) (q (q (q (w 0x198c36186cf114a 0x2bd440788950cca 0x11d423b84671146 0x320426a88950032) (w 0x320c065880f111e 0x111c44940198036 0x9a200dc4a70966 0x2a1c3ef4067815a)) (q (w 0x11dc16389770cd6 0x6600c88a0853b 0xb1c233c62d1511 0x1e344e4865116ee) (w 0x3ca23ac46f09f6 0x154c0da470d98f6 0x31e22a9c03d0436 0x271c4e180f30f76))) (q (q (w 0x224c57084b3105e 0x1e6602880f48e27 0x25fa447c1390e19 0x298640780b508e2) (w 0x2aca543c6cf0cc5 0x2624452868f0d92 0x13ec544878d0cd6 0x3f437f8b829567)) (q (w 0x203c41b810f00d2 0x1fc402d80f302a6 0x13f4133817307aa 0x1c543cd87910a56) (w 0xcb43ec87d30fae 0x169c5ff868f0656 0x226444b889f0a36 0x157c2bb85830b12))))) (q (q (q (q (w 0x223423782bd0cca 0x6444886511136 0x135444a81431142 0x1bfe522844884cf) (w 0xf541d481530fe1 0x113c3bb84ff101e 0x64c37f889307f2 0x1e445db85f30686)) (q (w 0x1f843f289c90f4e 0x194c2e786ab0fbe 0x226444b88a505de 0x157c2bb85830d86) (w 0x2a1c3328663113e 0x6444882671146 0x135444a81431142 0x29145778b3684cf))) (q (q (w 0x224c321844b1656 0x99c25384b30036 0x228426a8895109a 0xf5464484fc84cf) (w 0x225c44f84710576 0x157c2c4880f0fe2 0x194c0a6814f0b06 0x223c38686630cca)) (q (w 0x286c17d84a7114a 0x226459b81b5088e 0x19444268aef007a 0x1eec63580f28753) (w 0x11243218285025a 0xea61d4844b163e 0x1eec07980390eb5 0xa24223825d025a)))) (q (q (q (w 0xea437f8a45050e 0x4e40a68a608753 0x464079470d8ca2 0x97416e870d0f76) (w 0xa1c14488a515c2 0xea4449844f1386 0xb744bf88a48e1b 0xa144e384710292)) (q (w 0x1d6c05d80a5101e 0x3cc0778037015a 0x224c22787130f76 0x16246258ae08e27) (w 0xf543c6889f09f6 0x11c43bb8a2f1392 0x5340a7880f0fe2 0x113c38687130272))) (q (q (w 0x20bc1d4889307f2 0x135444a88a104ce 0x6600c88910ca2 0xc92133c3d50c11) (w 0x6457a43a9809a 0x1c362598c8a8033 0xab408ccb4f0231 0x1c4e237864d1566)) (q (w 0x113c44983650891 0xb5408c488f9122 0x223c00d87131146 0x96445086650cc6) (w 0x5343e8882f0c86 0x225407780f10272 0x6444480c909aa 0x2b0a00dc891112e))))))))) (q (q (q (q (q (q (q (q (w 0x169c08cc23907aa 0x6c4f688a08e27 0x29860a98afc8037 0x3ca559c14f01dd) (w 0x1160228aef829e 0x12dc57ac5cf0d55 0x2b9c4514afd85de 0x267457e88a50d86)) (q (w 0x2b9e3c6878b1312 0x1cbc58b866f17f1 0x1a3c11582310fb2 0xb9c16185a7157e) (w 0x1cfc36182951146 0x12d41e88b83114a 0x13ec28084ad096e 0x11c444d888d1096))) (q (q (w 0x193426a88950292 0x5dc38f86fc852b 0xcac41b81ed00d2 0x14ac294801f082a) (w 0x1f643e987150f36 0x11c416185a70d1e 0x115200fc64d0292 0x1c9c33883fb01fa)) (q (w 0x17cc01a83490eaa 0xf3c1e887a7176e 0x2bf427e87e10fca 0x229425b86530b9e) (w 0xa5400f88a30d86 0x226444f851b15ce 0x19942af85770b12 0x226c44684310cc6)))) (q (q (q (w 0x225c326814908e2 0x6400d880f13da 0x7e44884d5112a 0x162444c8ae7113d) (w 0x13ec33286630aee 0x7c449844f0966 0x225c326814908e2 0x225400d880f13da)) (q (w 0x1d6a00fc89109aa 0x11455980cd017a 0x22243f8801f105e 0x27b444b401f8032) (w 0x277a034c8910c9a 0x1ef43c884fd094e 0x8e41ea85cf0c0e 0xa544f088a4852b))) (q (q (w 0x162444f85771132 0x224423886650abe 0x33405e875b0292 0x2b844e2889e852b) (w 0x1e3428084fb07aa 0xfe4227841b1392 0x11c405682951126 0x199214ac1491122)) (q (w 0x190c3e843498b12 0x19940788583111e 0x22942e7889888ab 0x1c4c45186c30aee) (w 0x181c3318583112e 0x14043c787b90abe 0x115433283d50472 0x11c414a8349113e))))) (q (q (q (q (w 0x135444a81491122 0x64444801b101e 0x7da034c069003e 0x7c048806902b2) (w 0x6c26a80191112 0x134078401b9142 0xbc298818e803f 0x7de52f868e80d3)) (q (w 0xa56544862d1915 0x26944fc801f0eb5 0x222400d80d1109a 0x8c07844558032) (w 0x101413a801f0eb6 0x6c06884550c86 0x14da00cc0191112 0x1d44197401b96c2))) (q (q (w 0x1dec347401f8dc2 0x12d6565818e88ab 0x61c29a453184ea 0x52451745b98b72) (w 0x50c25984fe8dfb 0x1cfe17d82848e27 0x19823bdc6270879 0x100422447f18afa)) (q (w 0x1e2c316877a901f 0x1dee32a84ff0f8e 0x2c4a417ca9709f5 0x191c5df484d8ca6) (w 0xca4214488f8a36 0x226619b8428912f 0x1a9a44fc2150d7d 0xb4439c48a59632)))) (q (q (q (w 0x146c2b0852a8e73 0x12a41fe8c8a934b 0xb42154a2f88ca 0x19245e64a978852) (w 0x9645f34ae188de 0x13ea573c27904e6 0x113c25884710292 0x192423e8bcc9627)) (q (w 0x2efe2f386be969f 0x2f3635f82210269 0x2fe6259813f1915 0x10ba625c3f10a1d) (w 0x155206ac0d50672 0x9e21a7c5eb069e 0x177c35c4c6b8306 0x286e2008a1a98f3))) (q (q (w 0x31ee00a800b062d 0x3c2640c1ff0319 0x1c7c0bc4c8380be 0x321e2bb88ec82f3) (w 0x2a5618f83191529 0x3122644c5ff0d55 0xf042244c8d8cee 0x1f6c2944c8f888e)) (q (w 0x53c02c80ea9923 0x10ac1d0842c9927 0x325e0a184fa992b 0x278a64cc55f0cc9) (w 0x1dfc3f289e38cd6 0x327658c853e9937 0xc7c18d85cf1732 0x23a43238bc0993f)))))) (q (q (q (q (q (w 0x173c64e884c9943 0x3276335831f0636 0x327a089c11318ed 0x16d429a4c778aca) (w 0x328e2618c9c993f 0x30ee35c8c3b0d79 0x10bc321869504e5 0x329e0688ca596b6)) (q (w 0x287a654c4011761 0x18ec34e4cab8196 0x32c1638814995b 0xf94199836c995f) (w 0x34419b842e9963 0x2ae05e80aa9967 0x28fe4d18a3f0021 0x2d1a63dc01118f5))) (q (q (w 0x23c463d4b478b6a 0x32d6108861a98f7 0x1341aa8cb1147d 0x32c62028a32947f) (w 0x31ea65bc51d0a6d 0xdca65cc4c7099a 0xd4c2ad4cbb80be 0x13564fd84d4997b)) (q (w 0x1ea45db4cbf83ae 0x16be16085ae9983 0x23fa661c0bf062d 0x193c54a4ca19942) (w 0x331611a8606952b 0x1f5c663c2bd0d1d 0x332e20484529993 0x230c14889fb1119)))) (q (q (q (w 0x330e0678cc29187 0x23da3e8c05f0fa1 0x32c5ed4ccd8692 0x33461ed861c999f) (w 0x2fc2646c6c51919 0x230c47d4bf18d8a 0x1341de836c9187 0x6ac0e64cd38896)) (q (w 0x335e0688bda99ab 0x97420484531669 0x336e203844699b3 0x21d265ccc7b1972) (w 0x9741434875817a 0x14dc640853299bb 0xdd266fc63f1903 0x6a40e64ce187e2))) (q (q (w 0x32c605f8cb099c7 0x23ec2c1866511f5 0x339e361866299cb 0x23fc5e08a2b15c1) (w 0x1df2515c8e90c9a 0x195454788ed1982 0x339c33289030aee 0x23a418e831b1456)) (q (w 0x2b8664c8a2b889e 0x2ffa660c2871185 0x95421488a908c2 0x15140c98cc10c86) (w 0x1e5c4768a410cb2 0x339c47f8ca10aee 0x23a418f83190636 0x22a25ffc8c30abe))))) (q (q (q (q (w 0x26144468ca7152a 0x32743d289fb11fe 0x198c474831b176e 0x240c25886550abe) (w 0x2b8446e866517fe 0x23ec3328c8719ca 0x23dc1a488fa95c3 0x330c2164ae195c2)) (q (w 0x2b84470840117f6 0x1acc1de84ec97ff 0x277c1aa836d025a 0x6d4203804d18fe) (w 0xa042bb89fb166a 0xa063328663042e 0x20543cf847118e9 0xc5c05680c7152a))) (q (q (w 0x95412e80f11152 0x11245fd8b3506ca 0x19344618319063a 0xa1259ac88d0abe) (w 0x2cd43218a450502 0x13cc3328b3313f6 0x23ec67288e91186 0x2ffc46e8ae111c2)) (q (w 0x205406488f48503 0x1fbc15e82c31152 0x19ac650879d0faa 0x1b542af890311ee) (w 0x216c331866518d2 0x23fc67288e911e2 0x230c14088e518ce 0x3bc0aa88148503)))) (q (q (q (w 0xa0614088fa95c3 0x10a259ac03d1985 0x6a41434bff891a 0x3276068827498eb) (w 0x3c24b9c0d112e5 0x1bfa012c025005a 0x13b2660c0370072 0xd843324cc386fa)) (q (w 0x4b42764ce5963e 0x198c14283790d66 0x10042038a451886 0x31fc2c183670c86) (w 0x19945fd835513be 0x216c0128ce5062e 0x230c47d828117f7 0x23fc15e82689887))) (q (q (w 0x240c1438ce7049a 0x29042a28bb70326 0x5c43d087970dee 0x1964454864f152a) (w 0x3c447680ad01a2 0xda42bb88e9111a 0x199419b89fb0abe 0x113c1a488dd11ee)) (q (w 0xc7c18d8c4311c2 0x239446188fb0502 0x19941b08448952b 0x23b43298c7686c3) (w 0xc5c0d8888d05ba 0x102452288eb050a 0x23dc33583610c86 0x198c63486d51206))))))) (q (q (q (q (q (q (w 0x2a5463388ff10b6 0xa0446188fb004a 0x310e149888c86c3 0x26a432a8ca31069) (w 0x157c1b4890311da 0xa043328c691666 0x2e5c47b8c6711fe 0x23ec54a836111c2)) (q (w 0x2a5619b828086c3 0x335c5ed8caf1151 0x238432c8c8697b7 0x1fbc343846117b6) (w 0x19942d386470c4a 0x64c2a28c8697b7 0x31de2af831f0636 0xc7418d84b30871))) (q (q (w 0x328e22388e0990f 0x239441a8c870d66 0x19ac4818c6905fe 0xa24143824d0f7e) (w 0x1f545ed8c77148a 0x1e5c3ce86271482 0x1994331855f1942 0x230c18f831d11f6)) (q (w 0x23a4323868506c2 0x162c332431f952a 0x23dc14988fb111a 0x9544b9431f863e) (w 0x23c442d831f1152 0x121463d431f9186 0x11242158c950782 0xc7c47f8401088e)))) (q (q (q (w 0xc5c0d38c42911b 0x22a4140802504ba 0x328a4b9c8c304aa 0xf543a584a70962) (w 0x2c6c02287f70472 0x5244b9828905ba 0x22a418b88150576 0x190c12a825d1956)) (q (w 0x2394140802506c2 0x23dc673890318ce 0xc7c47f88c3150e 0x1df43d48c768fef) (w 0xc7418d8a8f0caa 0x22324b9c66506c2 0x23842008449166a 0x240c63388e512e6))) (q (q (w 0x23ec18f88ff19ce 0xc546448712911b 0x1dfc3a6878b0fca 0x238454787810c4e) (w 0xbec41a84b7035a 0xc5c0f282bb0292 0x9743fb88151152 0x32ac16e825504b6)) (q (w 0x22345228289050e 0x94472890311ee 0x23ec6338ce7150e 0xc74478885b0636) (w 0x23fc1b082811186 0x2fec4614317863e 0x2b4570431f8502 0x1e7c51b841d169e))))) (q (q (q (q (w 0x32e432483331782 0x2e5c4d188ff11ee 0xc6418e831f18ce 0xc5c46e83610502) (w 0x240c365850e8633 0x290421c8bb7094e 0xe841cd87970c4e 0xc6c47483411942)) (q (w 0xc5c1b08281063a 0x23dc4f680250cb2 0x23841408c67172e 0x28ac66642818632) (w 0xc64470831711ba 0x23b2140c28111ca 0x32644f682811666 0x17c079428191f6))) (q (q (w 0xc663e880f0862f 0xdb218ec2ff0515 0xf7c622405380a6 0x1d8218fc6cd06f2) (w 0x2444008800b002a 0x40e17c810286c3 0xe6e05e80cd0ec1 0x112c223835d187d)) (q (w 0x1e7e2be86648d97 0x9c23e8c2150bed 0x73a3fbc18304ae 0xd0240ac1a5047a) (w 0x273a41ac02d084e 0x4fe2388777027e 0x1924237866b1319 0x1514104819e90b7)))) (q (q (q (w 0x19ac4dc42098a7e 0x50c3f5488d88de 0xb3c35648dd8296 0x2dc37646ad83ca) (w 0x11bc37848e18162 0x101406286ee91d3 0xf641f280108ddf 0x23de51a8ad491db)) (q (w 0x80c47fc29f03c9 0x307a481c69d0d32 0x7224acc9590016 0x3162010c02b0042) (w 0xb1c5314973880e 0x33456549b98cd6 0x276e24589da9457 0x298e11083c90be9))) (q (q (w 0x2a5623b82c31511 0x304a2a6c0cd0a99 0x2a141388a3502f6 0x9540ad887316de) (w 0x147c1548ae895c3 0x69c0d481e50e86 0x954439815b02f6 0x9cc05e874295d3)) (q (w 0x21cc5b78a851592 0x17ca3a1c25502b6 0x20142e783d513ee 0x2a1c02288790fda) (w 0x194c0af8c6710ca 0x212c0d8886d0ac6 0x7843a1830710d2 0x9c4442828715d2)))))) (q (q (q (q (q (w 0x2dbc54282731592 0x2b8412a815b10e6 0x15120f0c97513da 0x45404c47439382) (w 0x23ac61b4115813a 0x111c36580bd1656 0x1acc5658a2b0896 0x21cc0ad89750f9e)) (q (w 0x1efa0adc66304aa 0x1bec39383fd0cda 0x18241e883d50082 0x174439287b5037e) (w 0x1edc3d08797130a 0x169c11a86591776 0x21a4425886d0c8e 0x21844f689fb0aee))) (q (q (w 0x21e4332855f02b6 0x5840af86630d92 0x58c0ae80030002 0x784440887110ae) (w 0x463488648003 0x1a9c16e82848003 0x173c2a087a90fc6 0x212a001c16302be)) (q (w 0x25d2020c57903ae 0x15043d487e3156a 0x10443686530b9e 0x198c2af86d510f2) (w 0x19ac0b1815f0cca 0x7844408001110a 0xe32980028083 0x157c001858910f1)))) (q (q (q (w 0x784440866b04aa 0x1994000888510da 0x19942b88c4e8007 0x78400080410006) (w 0x6bc598400190fa 0x1062468cd68007 0x2b320adc64304e9 0x161c5af415d830e)) (q (w 0x14745ee415f8306 0x58e4fd884a82c3 0x21f400088530522 0x6fe5fb85408003) (w 0x78633584b10d49 0x3aa2b8c40513f1 0x179466847258096 0x4149884e8fdb))) (q (q (w 0x20162368bb88003 0x643e800102c5 0x91a0b1c3bd0a2d 0x2c64426484b8802) (w 0xe861d08834909f 0x20521cdc0d10735 0x195c17948158aea 0x20d62b28b7c85e7)) (q (w 0x15c2429c561176d 0x19dc61e45718026 0xc7e1c2831e90af 0x21ba430c64b1371) (w 0x1b1c4794865800e 0x1bc632486f090d3 0x2f52436c64d1539 0x19341c9486f8c92))))) (q (q (q (q (w 0x89e1138bca8727 0x2f92438c0b311f1 0x158c5cf48738c8e 0x1dee258877a90f3) (w 0x13ae275838309dd 0x215a277c65310a5 0x19540f048538d86 0x215e027886483c3)) (q (w 0xe4a432c47910dd 0x159411343938722 0xa76325829c844f 0x21be1b8802d185d) (w 0x176450805d100d 0x6fa43ec04f144d 0x11b41bb41bf8ca6 0x193c296488188c6))) (q (q (w 0x3032442c51b02e2 0x400f48eb802a 0x23ce3638a7e803f 0x23e633c8489142d) (w 0x2c521f9c3f30a2d 0x18bc31a868b155e 0x83c56345178c92 0x60c3fb81cd03a2)) (q (w 0x270632c89509373 0x19124fbc94117d1 0x2e4c42349f98cee 0x211e45f88d912de) (w 0x25be02581a70399 0x36a515c39f0b8d 0x14a254ec00d000e 0x5340854ab58b52)))) (q (q (q (w 0x2e2563c135026e 0x2e600086e10e0e 0x3ba383c0cd0f31 0x12d464e4799817a) (w 0x12cc49544b581a2 0x12c44244ae1896e 0x1b02570cae11072 0x19744934ae98bda)) (q (w 0x26dc21d4b3191ae 0x26de0d181c88877 0x2692545ca8b0fdd 0x58c28941f783ee) (w 0x37c07280b882c7 0x87410088fe966b 0x4cc4f8811d023e 0x47e01e844a823b))) (q (q (w 0x281247fcb0f0d55 0x14b429583950b56 0xd4c58e49f18002 0x14e19c8052961f) (w 0x2d3e00380491881 0x12e633884b90d49 0x62352c7590695 0x2d7e0eb8759862e)) (q (w 0x13ea5bec6c7179d 0x2c5a5cfc4ff0722 0x45b14b178002 0x176600085d896c7) (w 0x12370c0010dc1 0x437640058002 0x1b9e00086e68ddb 0x1cb2375c0010dd5)))))))) (q (q (q (q (q (q (q (w 0x403c472d8002 0x1cbe000872e80f3 0x1c0a395c0010e55 0x40e947038002) (w 0x1eb600087ac83a7 0x94a502c0011409 0x411242538002 0x600088e0844b)) (q (w 0x2386200833717fd 0x1992314c629159d 0x8bc1eb4acf8b0a 0x8be3938a050ed2) (w 0x16d42de802f0321 0x163430c81d106ea 0x1cbc44084fc87af 0x165c11885ff0baa))) (q (q (w 0x2ec5134727840e 0xfd40d3802b02b2 0x16341eb81cf03a2 0x3c4079872712ce) (w 0x88c2e684f300be 0x2a5c05f83208e4f 0x1214201842b0852 0xf5c0e78c07034e)) (q (w 0x259c02f8a490b1a 0x12c0d381ce87af 0x73c2b7885c8ed3 0x1640d48461071a) (w 0x201c4a884fd140a 0x2bf42ff85d50dba 0xf5c2fd82310472 0x25ac46b8727122a)))) (q (q (q (w 0x50c27981230d46 0x290c4bb85970b9a 0xa0435486730cd2 0xbbc35582070446) (w 0x2c6c0c84207896e 0xc544fd8206871b 0x1cdc39987910e8e 0x244a103c2ef0286)) (q (w 0x621ebc9170d9e 0x27ec00c46cf8b1e 0x2542440c2930e6f 0x29264f38a438af6) (w 0x29245dbc58d12cd 0x1640d481c89493 0x8e457e880712a2 0x5b45248223176e))) (q (q (w 0xa4c00c820704d2 0xa3444088d704c2 0x12dc31486a90c42 0x742524c2ef0286) (w 0x31c5134bb780be 0x3cc0ac8bb98176 0x48c02f8bbb81e2 0x2440b6896f09e6)) (q (w 0x2f064c782868123 0x9140e84bcb8352 0x2444b3880700b2 0x29245e589510b9e) (w 0x9a40b6888111ae 0xa341498019040e 0x1aac2e6862904c2 0xbbc25b86a90c42))))) (q (q (q (q (w 0x81e0568c828123 0xa4c00c40918122 0x2f2e22b84ec9493 0x29220b0c56d02c1) (w 0x1bac39640918122 0x13fc5cf822e97ab 0x15740d48a48845f 0x249c1a984530c7e)) (q (w 0x195c4fd895111ae 0x173404886550ca6 0x292417784b70d56 0x24540658c828123) (w 0x21844c1882708de 0x2fc64148618c96 0xdd42278be7122a 0x17c1a683bb124e))) (q (q (w 0xdcc1ee8bba973f 0x2e7e02f84f3173e 0x3c427580a308bd 0x2c7c33c840b08c2) (w 0xf345f388eb09fa 0x13cc1b983711446 0x1c9c319854889d7 0xc1c328829704d2)) (q (w 0x97405f8285122a 0x3c4056802b144e 0x194c5cf84eb0686 0x64c0d481a112a2) (w 0x17c0e881cf02da 0x1a8c130886112d6 0x235c3b4895d0502 0x7f403942978446)))) (q (q (q (w 0x2640158115074a 0x23c5dd80f106ea 0x19c078407389e6 0x249c54786350c46) (w 0x1cc65d8343069a 0x7440e7816d0342 0x13fc1e6876900be 0x1bdc25b8123052e)) (q (w 0x1e9c53d87df1312 0x88c3f287910fc2 0xa3446b8a49062a 0x2443f3874d1102) (w 0x2692033c14305de 0x16344a889670c02 0x193c3ef89850af6 0x2eaa039c587128a))) (q (q (w 0x7244b386530326 0x15ec02f858d12a2 0x1cc0b681158abe 0x1f843d38587128a) (w 0x840c840738446 0x1a8448a81fb132e 0x14ac29685a50826 0x45428d816d0386)) (q (w 0x25144a886dd0c9e 0x25ac2c3857b0b1a 0x13fc27e886108c2 0x2204033855f00e6) (w 0x1e4418a82231492 0x1d344c289890f4e 0x1f9c3ef87e10fca 0xbbc35182610122)))))) (q (q (q (q (q (w 0x860a184b709e6 0x1ab431e81a1050d 0x6840f240678d3e 0x1ce31e867b050e) (w 0x2460ff81f30c31 0x146c2e78561037d 0x1cac391819e822b 0x12c4227897e833f)) (q (w 0x12a42318c388387 0xa5e25886aa83fb 0x5400580110f5d 0x1bb41bb43a59266) (w 0x27c01983af09d7 0x25ec27b801d0656 0x1e4420d84170872 0x1f843f289c914f6))) (q (q (w 0x12c432683f90fbe 0x52460a44fd8caa 0x180620484468a93 0x155a356c63d0d31) (w 0x1dca391c6410af6 0x62429d472782ce 0x39e00280e68313 0x7760ea81dd05b1)) (q (w 0x1d7a3b9c09f0171 0x2a8a430c4af0952 0x23ae14488870342 0x325a4cbca350d81) (w 0x33c2174aa388de 0x3440774b1f8672 0x1d7c3a7834a973f 0x1d3e33589908697)))) (q (q (q (w 0x176204bc5cf012d 0x1d7e3538977097a 0x197a2a3cc010a8d 0xd0c277465f8b06) (w 0x2eae23789109323 0x10f2352c6ed0d49 0xec563443d81be 0x75c00c4bbb801a)) (q (w 0x2f7605f80f097b7 0x12cc36082ff1081 0x2f962cf85a3094e 0x28e01680a30645) (w 0x32725f4c2550969 0x100454b4bf784aa 0x29142234a97891a 0x2ffe02f89a897f7))) (q (q (w 0x7ae0f581ef0a55 0x25a0f7c1570495 0x32416d40978ac2 0x78c0ed827104ea) (w 0x303602d83729803 0x1a1a60ac29111a5 0x234a343c66d08d2 0x307e16e82e90512)) (q (w 0xc5261bc03d0891 0x70429d4c3d85ba 0x174c50241c1838a 0x11bc22784fa838b) (w 0x29043cd81ba987f 0x146c3e687d30faa 0x244466788228377 0x3106230846f08ee))))) (q (q (q (q (w 0x1fbc302830b1731 0x1ea44c487b30fc6 0x173c2d387a51482 0x64c60f430b8cd6) (w 0x29044ce85f30d56 0x19942c7889c983f 0x24ce5ed8932913b 0x2cfa5a1cb430cc9)) (q (w 0x89c3c68a0502de 0xf441e7866f0cda 0x164c612898d09f6 0x89e2d3864711e2) (w 0x10bc1b4c36901e1 0x11dc4118bab0196 0x16c079459388c2 0x23c609c814b1006))) (q (q (w 0x164e2af8593044d 0x23c42c98be51829 0x227411a86c312c2 0x248c2c189411686) (w 0x19943318577129a 0x20d442a88d28b27 0x13ec3c58a41133a 0x6d241ac4b10cb2)) (q (w 0x210446982891776 0x2dec59382dd05d2 0x20d4230869f055a 0x1b6c27384b111e2) (w 0x248c331859312ca 0xe140f181df0b46 0x6e42af859d0712 0x13cc44e82350bf6)))) (q (q (q (w 0x25042bb894d1686 0xa2273c6650b06 0x30d406481530936 0xaf416188b91046) (w 0x200c16e8abf055a 0x2b0c25383d50d82 0x169c4788c41044e 0x167c2d186c312c2)) (q (w 0x157c1c4837f10ee 0x13cc44e82350372 0x160c4a08577129a 0x2d0c27386630cca) (w 0xdfe3298c1e844f 0xa4c46989751171 0xab45bd82dd05d2 0x1e2c27d84610d3e))) (q (q (w 0x25042ce85a306fe 0x13cc2fd86630db6 0x89c4b285cf11e2 0x2d0c2c18577129a) (w 0xdfe332855f113a 0xc140a7808b158d 0x10241928b370f76 0x12dc42089df088e)) (q (w 0x89c4b2837f094e 0x78c0ef887709ce 0x22740dc8389070a 0x2922045c6650aee) (w 0x118455f41df8372 0x2fa415682dd163e 0x77c45c8c0912ea 0x6e40ed829111a6))))))) (q (q (q (q (q (q (w 0x250444e8b43046a 0x113c48886650b06 0x26b2113c08b11e2 0x12d413c86430d2a) (w 0x344653833900d2 0xdfe52488b8860b 0x89c4b08663060a 0x6e40ed844f1222)) (q (w 0x22c3328583113a 0x30044be83188117 0x234c604825505b6 0x76c0ef88b90522) (w 0x160c44e81b903c6 0x129c08f41df8cca 0x19141438b7b166e 0x25d412a82ad05ba))) (q (q (w 0x21dc2d181db1812 0x2d0c44e81b90b42 0xa44469837f129a 0x23c40ef8ce712ca) (w 0x15dc2c1808b1246 0x24cc44e81b90cca 0x2b8a045c89d0372 0x18220edc40504ba)) (q (w 0x18220efc5a90726 0x11945c141e3846a 0x2132113c4fb09fe 0xb8c39643058cd6) (w 0x18ac2a0437f85da 0xe262e7884d070b 0x29c21c9c58d0c2d 0x33c07844b580aa)))) (q (q (q (w 0xca41e6836c89cf 0x22e045895c8aef 0x105a2c9c4d716f9 0x11fa1cbc32b072e) (w 0xd7a23fc7290f0e 0xdbc04e83c500fa 0x167e33786888b3b 0x1f3a2d0cb931075)) (q (w 0x22c12a828702ce 0x15cc1f8836a8b47 0xa616880288d13 0x187a168c04d0ec5) (w 0x232a394c5b50afe 0xacc2cf45a18b42 0x20ac25288da8b3f 0x23545c988428f0f))) (q (q (w 0xe245c08af49007 0x20ae0d885589047 0x1faa41ac57317d9 0x180a3f5c15102ae) (w 0xbc2301c3af076a 0x19c41bb42f18ce6 0x19ce35586a9076a 0xfa420c5c30a71)) (q (w 0x15fc29d484380fa 0xbac39548558b6a 0x374372472b85c2 0xf0c30a46e581f2) (w 0x22760a880ee90ef 0x14ca45cc5ed11e5 0x792469c51d0ad6 0x22c04041e58116))))) (q (q (q (q (w 0x23c60458a548103 0x2af2167c08b059d 0x22c54049118116 0x172e04585ca9247) (w 0x28d2499c08b1449 0x22c54249418116 0x25760458b94929b 0x264a47ac08b11e9)) (q (w 0x22c3e749618116 0x221e04588868f9f 0x2a17bc08b05ed 0x22c008400b8116) (w 0x5604580148023 0x2fc240bc08b102d 0x22c62649658116 0x26360458c5492fb))) (q (q (w 0x2fca4c9c08b1825 0x22c51f4a258116 0x240e0458902946b 0x23b247bc08b11ed) (w 0x22c4dc48ed8116 0x476045811c9373 0x265a033c08b00cd 0x22c39349978116)) (q (w 0x23ae04588ea8e4f 0x1efa039c08b00e5 0xe3c280408b84a2 0x2e4376814906ee) (w 0x39a05cc01d0502 0x22a128c281013e 0x168449d408b8cde 0x3843b9438f9162)))) (q (q (q (w 0xb9439645a18502 0xfc41f285c68ee7 0x19dc4de850f0d32 0x95418c4a3f8d8e) (w 0x443c94a5591b6 0x282538c00b002a 0x163467040a181f2 0xe842874a8180be)) (q (w 0x2a162c683f119c2 0x2af60b4816504e9 0x1af2571c2ff11d5 0x2cde17f89c70c7a) (w 0x2efa59fcc4912b9 0x7925a1c94d0602 0x25845104b7b8602 0x2e5612b830296fb))) (q (q (w 0xe9c2e38c8d12b9 0x277434e8b9502f6 0x19dc635827304f2 0x281c36043a796fa) (w 0x1bb2503c63d04ae 0x161c00d4b7d815e 0x15bc65b401b8306 0x2eee0aa8afe9757)) (q (w 0x22aa5dfcc830031 0x179c4a64be580be 0x16042da853a97d3 0x2e54180863097db) (w 0x2af46358275129a 0xc045e64bf18306 0x1ac03685c6979b 0x2ba2035c1210d3e)))))) (q (q (q (q (q (w 0x2b945bd406d8602 0x2f344ae4ae58d82 0x3240a68afe92bb 0x1b145a189b495d3) (w 0x2f360648bba9687 0x3ba014c7390051 0x12c0794bf382aa 0x1af417e89029803)) (q (w 0x1eba604c6c70cee 0x792609c0bb018e 0x2b1a60ac23d0482 0x298c563c5f50706) (w 0x30d60c18734983f 0xbee17d82f503c9 0x320a104c51b0411 0x1aa620c05f150a))) (q (q (w 0x9cc13c863d0306 0x2dc128406b85aa 0x7c390820884a3 0xf0c35c401f800a) (w 0x13a2104c35f0782 0x13a63188ad5078e 0x2662390c94111d5 0x179c30d48eb8b7a)) (q (w 0xe74166894d182a 0x19dc2dd86990d36 0x23ae36288ea9887 0xfa622c17b0e69) (w 0x3192043c1a3010e 0x2cdc31e81a909ca 0x312617f89c71386 0x16f40e881fb0d41)))) (q (q (q (w 0x3136362858d0482 0x47262aca39074d 0x2b2c3e741018202 0x954504411d84aa) (w 0x1ffc43a87c298b3 0x3196025805900aa 0x187263bc3291501 0x28aa63dc3f10b1a)) (q (w 0x17c1b8836d0b0e 0x28612780a09457 0xf6428285f514fd 0x93e1b8836d0af6) (w 0x15d42ef82410c2d 0x24e11480928c2f 0x2742643c25518e9 0x32262bd8c750c82))) (q (q (w 0x5ec038863d0755 0x9e4090827300d6 0xaac0f2406b81a6 0x48617d828880e3) (w 0xaae4a682110391 0xeae0d5856f0399 0xc522b7c6ed0ce5 0x176c2ec822f03d6)) (q (w 0xe5a0f5c51b0d56 0x8be4c289c90a36 0x24ca518ca311911 0x25bc3b482f585ea) (w 0x15044a54c8d9426 0x16642cb81930352 0x32762488c089933 0xdba650cb2b0ab1))))) (q (q (q (q (w 0x2b043034ca38652 0x329e4fd88bc9583 0x1c8c144821f1659 0x1c8e0d48c8918ea) (w 0xfe458984711395 0xaae13782aa9397 0x259c29587db15e9 0x1a7c34e85a50da6)) (q (w 0x282451347db8a36 0x282612a80cd017a 0x2c8e33582c31645 0x11ec195806513b1) (w 0x28265048c8293b3 0x19c42eb85d513e1 0x27ec5044caf8c56 0x5540794a09994e))) (q (q (w 0x72c1088288996f 0x25340d081830b0e 0x21fc4b58945186a 0x32ee0bf8acc9973) (w 0x25ea4d3c9a70fdd 0x28b264dc4b11936 0x9c4139816d015a 0x8e402e81ce999b)) (q (w 0x155a02ec1b90446 0x2ba442245e38bc6 0x2d5650488d716aa 0x2d5441382071645) (w 0xfb43ee4b2387f2 0x2aac0814b5587c2 0x17b4607410383ca 0x303e0d2857b00da)))) (q (q (q (w 0x334625981431915 0x339611e81a3039d 0x2114674c0e319a1 0x2cc446b83f915d2) (w 0x2f3449b846f0862 0x30745814ceb9412 0x2a0445583290686 0x2bfa581c05f07f2)) (q (w 0x201c4eb815716ae 0x2afc34782390fa6 0x4f458189670b4e 0x2ffc42280e305ce) (w 0x209c23e83f90586 0x28242188b3111ae 0xd1c4a84b0399d6 0x2bc19480b91302))) (q (q (w 0x10fc58a84170686 0xf3431389d70f22 0x11543e687d30fae 0x12bc51782c30d1e) (w 0x52423e83f91916 0x21c43158c5299db 0x1e743eb87050d16 0x1e343b88a370a02)) (q (w 0x52423e8c1d082e 0x8a418a4c538586 0x1d340458a0505ca 0x140440387950f16) (w 0x2812677c3cd07ea 0x1ea415b85450332 0x10fc3bc877d1312 0x26341b789510686)))))))))) (q (q (w 0x314c194852319de 0x259c430858d0e3e 0x16942d385b30b62 0x28bc25384af19da) (w 0x21fc0dc83f91916 0x17c161814908fa 0x25b44138b03126e 0x230c2188b311646)) (w 0x148e50488d719d6 0x1c7c373832d18a5 0xfe42d985b110c2 0x38fc4af0952)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089819494550180372486),(1,8781695141208258961583),(2,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(12,1376296),(13,1031432078955454612),(15,32702415020820246092765392671464899270578247090180),(16,572010483016966175),(18,1613957),(19,66800826099900788803485832),(20,544748932320315260028465684628),(32,1139534415213011125),(34,10671497351),(41,959381083127947397),(46,9150629988593361100849),(51,5132034003920272195578027513757853),(52,1049447026616762533),(53,5132043907440586469611377580548244),(54,9408965504507206557855),(56,619027450555899340452879679642),(57,9335183005420361162914),(60,3189150858733424164177580376726053472253952017),(64,4422080338314117699579800034803847),(67,7305698876043176247431),(69,1022576255735541137062188507191),(72,8892402627796626940069),(73,82209907424533353221701640),(75,314474553264290111771061502000),(77,62870636653085369849487502),(80,1072080858955935917306779172883),(81,7342691439533838475398),(85,118209647952019),(92,3925075450783719804250242116860150233167970310),(96,968373436358566035),(105,846776247090651269),(106,120960574529669),(115,19949268407121976427069444),(127,1270082716897075218),(128,549711874340253389903805710483),(129,631406246227570903356657623197),(134,2576175538829464527169595507990557),(137,981888633421389970),(138,38387564200851427920691238),(140,279807093712985204193801535505),(141,6383316631413488566420),(142,1148518522441449620),(143,122060220457095),(144,824253300950188191),(159,240188780625134525140777033757),(173,116010624778388),(174,9335097462319832539309),(175,1062975418758766761),(176,130857387729111),(177,1153045214430617760),(187,10773132750418941878276),(188,14647165178680061501444),(196,8707908163811694452869),(198,810742502202318980),(199,1026915284316102788),(200,1026919682631049348),(207,262460819745340580137078677510),(214,14430150791),(217,70126220951332925597876358),(218,1035923583082487942),(219,1035927981531652230),(221,63306876910826094671536316229660483625),(223,314470019275912684102266372134),(224,8707894634869595381927),(225,2576153251072722070489298540691476),(226,18777597050402363529304283675741339692),(233,1769972931565568044),(235,1843241),(237,959367336615452819),(238,103915929854108),(239,8458675962747652388460881894809648),(240,14093884498193632993367),(241,13577312604388730732585),(242,102266259734690),(245,707801770824261714244391682369598384657458980625876361552749307967629741647151136),(247,8855450562615200546977),(251,2535588436701712375976671587041316),(254,2352999701897524548000900513529876),(259,1384469),(260,77380661420840224095264902),(268,113260906135695),(274,1819512527466668073),(275,67797767502730360792979215978949263392),(278,1148557009375109293),(279,8458052038247732569181269674049613),(291,1139534415078768788),(295,348491518001450539732057153428059118117000),(296,25691666153878105062809606),(297,262462330902642123870004674578),(307,111225344855152483302244369),(320,67),(327,136351656091689),(330,170160791926406762045179126039182974386198),(331,14093884489946423287870),(332,1139542110049312935),(334,314474553264218049226603929629),(337,1130528863346401448),(341,5131922579947303091869184766943368),(347,14020088509750529450013),(359,1139514621251829917),(360,1134987379641188476),(376,14093884494344268242975),(377,14093884489946423025695),(378,860288146021327007),(379,9408924972107942928520),(381,860288145685758111),(385,77380661434346623051677854),(386,14093884498193834369118),(389,108505778346419773464436837),(390,4686035998007800537158),(395,1384608),(396,125356473729172),(398,1148518522240155807),(399,77078319244940828349309135),(400,887298196832829572),(401,896305396087570564),(402,950348591616016516),(403,124804368744580),(407,1459221259950268420),(415,8560320698775009263749),(416,1026937276964839556),(420,2040049),(421,262474119257666047147430658054),(423,1148545463832297679),(431,1035945575865442438),(432,981901280825409620),(436,15637979284),(443,15053020595190753755202),(445,923326993851793540),(447,1819524075560099884),(448,932334193106534532),(450,108203399286036679835312166),(451,986377388634980484),(452,7748766872050815147554488925798438),(453,119860593524899),(454,76775202121113060097900676),(455,8264708851355110244382),(457,9445818464107209556137),(459,59157542118927522824365464420080042061),(461,99515802632276),(464,125359158239381),(466,1008926177124515936),(467,5192928284427612464240964314349716),(468,950348591616041092),(469,8523427179288220205191),(491,9482747966750479745108),(505,1153045214430232721),(518,981902380739747986),(524,8458230324885248585012813404741700),(528,2352999700990719471290939779293204),(541,13023824702788266934294),(542,846786653651262990050518294547),(544,140202162667727),(553,15503909074),(554,2535588435190149223542019976560672),(563,2535588431865492539137347690135584),(570,309514329740854972839673200669),(575,2515281263158786803703400460992540),(588,9445872508949925167261),(591,1135030266232471708),(594,139100503318685),(597,314472436869243447634991497248),(598,106389051204313617334009887),(602,92919471251589),(604,14093884494345342246999),(618,16711950376),(624,118211393142943),(627,14295302277),(628,633902378470176560832933511326),(629,262470492037476332790507159556),(631,13208440776058035019846),(638,521333689767496322760230690213159968088130),(651,309512818362206001125778497556),(655,15436906723),(657,185592167023630444413833092954241990285034026336419862),(664,8412530547011919970436),(675,886432171443952325678225743910),(676,12987070831177568550941),(678,125906229543045),(681,131404995559591),(695,4259615215970007962773957382731604697251102724),(696,117110136438931),(699,108860778618949),(713,1148557008301383839),(718,38552277361872608387087029389998825608),(719,1711436585663037499),(720,26296055177628833498177540),(721,140200014946476),(727,14020088513050675388461),(732,8892375604550803300525),(739,1080994217999302828),(740,1135039063399170220),(741,633901471333153050184327495884),(748,314470321470415540720478142508),(750,13503521126143398363182),(753,8892375605650314879142),(760,1144046262788341966),(761,108203214782563847118823462),(762,1080995317645164718),(763,1144046262788145326),(764,1144045712428351662),(768,14899929235),(769,13577312604388730724423),(779,77380661380311127124451497),(787,3383639),(788,1720444882952634419),(792,1153061709319749822),(795,126035018231867610875183154),(815,17181909221),(825,67798375979971741657494453086925111358),(826,14905536733288342437946),(833,1144052860663316666),(835,14020088509751603454037),(836,1085494518890414276),(840,77682818980671849376399508),(850,30830486412040401280090116),(853,1720444884026638398),(854,1153060608667254963),(869,1040453574143000708),(871,16712015912),(880,1751936540138848260),(881,12282404927),(882,1062178850868924119162109984787),(883,1787965337157812228),(884,93394131665628081068408852),(885,1823994134176776196),(886,1842008532686258180),(887,117110136324243),(888,126035128795223068785541180),(889,127243722573444371188432916),(890,1017933926738911410),(891,3547445),(892,1139534965237235890),(894,3579060210201847570461),(895,118210789040294),(896,3547409),(897,1751958533056086060),(898,277330608654923736974124138512),(899,99516540919941),(900,17181909233),(901,10441334576763365851202),(902,2393564521407059343750799686885398),(903,3416349),(904,2793757),(905,12986944725439730024479),(906,3547421),(907,3383583),(909,3547423),(911,4997285651968299524566820540133531606945789044758158546261239986491899910),(912,1148518521837527202),(913,1144046262251085993),(914,92919471177863),(915,1040433780048076967),(916,9445872508951535943856),(917,1783483730783207455),(918,1819512527466643500),(919,1842030525603495980),(920,14942340130748496445506),(921,3416373),(922,103366375415972),(923,2039848),(924,1031424932129906845),(925,3383607),(926,3547447),(927,100617260753055),(928,126035018123768025208995866),(929,19608222563471558921442954922405707798),(933,240188780625111996147993804832),(934,3547457),(935,115457101809206640602046526),(939,80273342496875),(940,1310760),(941,756685010740740136),(942,1026900988382969956),(943,4259615217133407037068699517697311712884391967),(944,954843394345042004),(945,1134987379439861884),(946,1143994578694602878),(947,1148557009375576286),(948,1044935730676441223),(950,100617260679231),(951,16644489257),(953,14905446627756328017964),(955,102762273731957281459183645),(957,314466089676631058704939343894),(959,3514711),(961,1080944183911415920),(962,963850593599782998),(963,9372085499664435429404),(964,819735405523927094),(968,3514721),(969,1035908187637710950),(972,12148015251),(973,3449189),(974,3481957),(975,16712081637),(977,38388006967746293205008422),(979,3449191),(980,3481959),(982,519972560421519405021911862392804667146284),(983,1008886589873487968),(987,2393604140929220610521119093817382),(988,3481969),(989,1310853),(991,124826092412252981700476978),(992,810728206269186100),(993,657604719426961424),(994,1499299),(995,38387896309796549677416479),(996,132506655137927),(997,9335065928322052685958),(999,1148518522441531554),(1000,1144046262788145329),(1005,189339914821977831076138856796299415647922356211925028),(1006,136354073264332),(1013,123705862897680),(1014,9445881516150992003248),(1015,14020088513050473963580),(1016,140754200436965),(1019,1031427681311695017),(1020,76171218997788997823201428),(1025,9408920441015759192094),(1026,106389641527145573804253216),(1030,77380144857964065217847501),(1031,14430150854),(1034,1085494515534733448),(1035,1148541615004549255),(1036,81919253839900),(1041,7748766888976108686075570149974110),(1044,9297861642867715055701),(1045,8560329705973257527431),(1046,711649014467035166),(1047,2576168112700238546999185020272672),(1050,1148550411634393254),(1051,703187724824897537175839735820),(1056,9335083949869669654692),(1057,7305658338148032249991),(1059,9297726534876007923742),(1061,1139534415213011092),(1062,14093884496544566927454),(1063,13245334269153927553118),(1065,1148557009912176828),(1066,1139543212245418148),(1067,1040456870329131143),(1068,9445872513899875238061),(1069,314474552895283167754157989920),(1070,77380587633869427754893516),(1072,119687567288493311217205314),(1074,126035128849273411341033549),(1076,77078356133923176916361426),(1077,1080968925809049744),(1078,1032474637598514425730978979908),(1079,8560316187477793742984),(1080,2048751176628746425861783922286597),(1081,940942028867007175288410374204),(1082,125906229469331),(1083,77380144848956864553672903),(1084,314470019239010186554421731369),(1086,1116985626119446660),(1088,2039861),(1090,107598235332395619655786537),(1091,1148518522240204962),(1094,2576175540340953888138649257287712),(1095,107599010140684363347304516),(1099,120960574963781),(1100,125908847075538),(1102,15100797076),(1103,9445881505702812721327),(1106,13245334269154263154750),(1109,1085491218543353992),(1116,9408979015306290380975),(1121,1491011),(1122,122407650373614628820762655),(1129,1085497268072390852),(1134,86871083065377),(1135,8855473082259450224692),(1136,1139536614907371733),(1137,824258248953725061),(1139,98966516506685),(1140,1032479775975951629076266516540),(1141,1148557009375428781),(1142,123709689569415),(1143,9445818456959444811983),(1144,9445746390018014355616),(1145,1148557009174143198),(1146,1144014922814079124),(1147,77380661434355418943291554),(1148,1153060607526084765),(1150,4686035992510107738141),(1151,314470926191642825358326612016),(1152,9408924972107674493094),(1153,77380587633858430155210914),(1154,9408924972110828724393),(1160,851279847053607069),(1169,76171182117838041390874820),(1177,105015844151461),(1184,1148522920622260386),(1190,1139514621721690274),(1193,1135033560404377661),(1196,1080983771162443888),(1198,77380661294707545201705119),(1200,77380661434328480908484770),(1202,77078356138423475055640735),(1207,1044935730206638215),(1208,76473782579684614330622005),(1209,140202431144134),(1210,12752183477),(1211,14093884498194169839678),(1212,14093884498192558907423),(1213,103367511432038939215175702),(1214,7859128224801036189853),(1215,21103847432788343848839105142306635796),(1216,8523332619641111781512),(1217,14020097521899197399100),(1218,3416421),(1219,14093884498194169970750),(1220,3416445),(1221,2393564522011669832017055712854048),(1223,1071984270166614182),(1224,13208765042928458195045),(1225,631425893781140035533712720034),(1226,138003474981012),(1227,77078245444448234050519202),(1228,1153061709319864540),(1229,9445872497403912102053),(1230,3383679),(1231,3137917),(1232,1157548814124613768),(1233,15101255887),(1234,107598678099293235598630948),(1235,13614260143428863828028),(1236,15100797064),(1237,108203214782563847118823494),(1238,120960574963893),(1239,17181909161),(1240,2810197),(1241,1535761561820725280),(1242,1148557009375428796),(1243,6494042136800291520647),(1244,574473396168380401240396406920),(1245,19608465930100859682899665421626540052),(1246,9408979012007419617453),(1247,968365188880334983),(1248,136354877857879),(1249,140200014823583),(1250,17114800369),(1251,140200014921887),(1252,3416405),(1253,314471832406320128971765948436),(1254,1062975421309026473),(1255,12581116359116990382112),(1256,8560329705973257527465),(1257,1044962122311327910),(1258,14130642861308592652320),(1259,3449173),(1260,19275854672725841474703588600423022609),(1261,123709354033357),(1262,1153061709319864508),(1263,14899929223),(1264,140202162249863),(1265,1720444885033271351),(1266,140202833797255),(1267,314470925933343354736590848032),(1268,1148557008301686972),(1269,1085495068646228104),(1270,2040037),(1271,120960574922900),(1272,32519705027659348935003224510071125509804759826468),(1273,1950092727538810912),(1274,3023207),(1275,1026940575633997924),(1276,1148557008368713906),(1277,2039977),(1278,136349441753140),(1279,9445872508951536042172),(1280,9371972910776954716318),(1281,1143996227424780340),(1282,262470492037476332793191841836),(1283,631422266007385873780386922658),(1284,12282306612),(1285,103366241001619),(1286,117110606307475),(1287,968383332164452484),(1288,8560185559446818193543),(1289,104465886945415),(1290,12752183443),(1291,9445872513898734067869),(1292,139654620700759),(1293,140202162692255),(1294,87421711712392),(1295,1139527817807241364),(1296,103366375415956),(1297,127557107761288),(1298,8043748802220791185540),(1299,136349240836228),(1300,9445872508950931939516),(1301,8855504617357077479593),(1302,19275915559573569796066474858350149652),(1303,309520676712101926535528972310),(1304,1040432130579251332),(1305,125908377288852),(1306,125909182636167),(1307,3514709),(1308,9335178524913900683425),(1309,88521222914078),(1310,127554691555464),(1311,77078356079878331919204533),(1312,3383655),(1313,136355079594086),(1314,14161469606),(1315,9335052421375286984858),(1316,1376309),(1317,9445872500154973159629),(1318,12148015237),(1319,127005405552775),(1320,77380144857964063808397509),(1321,631421964144834319801950273672),(1322,9371972909675228151862),(1323,77077876478020121051398280),(1324,77380587593332631719485609),(1325,1335350),(1326,9445818464102981640328),(1327,3121509),(1328,10537304209),(1329,131957436235919),(1330,117111746961556),(1331,106389051217826614903808017),(1332,1715941285405900855),(1333,2576175541550174941234547688718396),(1334,9482765988852080984242),(1335,3121473),(1336,1035947774888738918),(1337,116559507521589),(1338,1044961022799683748),(1339,1017933926403367090),(1340,1724912746170286112),(1341,3449175),(1342,115759001083088888255914006),(1343,1153061709319880926),(1344,132506252247209),(1345,11806488197315359408159),(1346,633898146307475211740974850184),(1347,16980582641),(1348,2535603292888472296343975930331168),(1349,63145550647122476797166260155119534116),(1350,100617461989524),(1351,103367843486943064869191750),(1352,106691983639995675218427972),(1353,9335097462319832735940),(1354,309521886338924840862032855069),(1355,1139534415213011077),(1356,128452648465125391567962148),(1357,1148542164491714707),(1358,954862087519248519),(1359,103366241173637),(1360,3121495),(1361,106390084249006641569767455),(1362,8855464076159572877366),(1363,9445818464106941382829),(1364,314466089824209518745889587232),(1365,1148555905367113890),(1366,106389641527148872540094481),(1367,3121493),(1368,7708157486397560741648699153154068),(1369,10671521937),(1370,881448370989392170525762625604),(1371,2535603292888287801877792377241620),(1372,309521886043754414385807376404),(1373,107598936367221066481573956),(1374,12148039828),(1375,309519165702405850142901403680),(1376,13023910283276955811888),(1377,2292179711696774792755625400336416),(1378,99515734925349),(1379,39881687938962269401209586782764679310),(1380,103366375415941),(1381,99517749108884),(1382,9335097462319832473764),(1383,16711983273),(1384,1148548761561579679),(1385,102765963206876661629493330),(1386,1153061709319880894),(1387,12618144956902162473030),(1388,6715317457704702353462),(1389,1711436586065690677),(1390,9408965508355497320607),(1391,14020088509750529458227),(1392,1144031963700273247),(1393,9408663730893022838943),(1394,77078245444448233312239775),(1395,887312492832915590),(1396,99517145014429),(1397,139650191917182),(1398,117659959361622),(1399,10671497352),(1400,138549740404789),(1401,117659019165749),(1402,14093884491596093440062),(1403,1720444885033213983),(1404,114852565098911132782731356),(1405,14899929301),(1406,14093884491596093464607),(1407,11342708884),(1408,11806425148020893155345),(1409,2765598688825237555544357367196939491591495732),(1410,100067638149161),(1411,9298019300196190748820),(1412,314474553079800153585719427120),(1413,14093884498192760496183),(1414,118211795779732),(1415,127008694296791),(1416,1153060604975915181),(1417,12987079838376353505309),(1418,102763306749625409193877524),(1419,2150128559605231334346751075393563),(1420,3137895),(1421,139650795937950),(1422,123709756727494),(1423,14765695109),(1424,2393611563733162676467502080507924),(1426,314474552157359355011298205716),(1427,314470925933311828438882189343),(1428,2941269),(1429,109413689344135),(1430,1144046262788087982),(1431,943345977527269471525785878569),(1432,136353804632183),(1433,2040039),(1434,215421516141055859897210675204),(1435,1153061707239055519),(1436,11208491143),(1437,1121524414547886164),(1438,99517749002373),(1439,633902378359572659780545953951),(1440,1153060607928934560),(1441,631425893485965129097560735903),(1442,10738704517),(1443,9445872508951535780027),(1444,103366241058973),(1445,114362497957957),(1446,124258908258427),(1447,68916594074382001775976583),(1448,9445872513900143747260),(1449,8855473099851636269140),(1450,1117016417277452433),(1451,841874186793267153692955156562),(1452,1044962122310688903),(1453,117112082825397),(1454,124807187701924),(1455,1843360),(1456,124806717800596),(1457,3166850113202627131669033295454382120826470417),(1458,140202833797318),(1459,127005875388551),(1460,62870636594538024132477063),(1461,1720444884831887391),(1462,1144019321397559454),(1463,12282405039),(1464,1135011021691650204),(1465,1044962121102721159),(1466,114852565098911130903347229),(1467,102763306749625409194074141),(1468,140202833797330),(1469,9408699767386824523935),(1470,123615801299341883471872004),(1471,12282282047),(1472,12281438247),(1473,123314603042287727034376258),(1474,1071984270167023814),(1475,1157548814258987143),(1476,959382179284066437),(1477,16644472873),(1478,114362363740231),(1479,1135007172124975158),(1480,38388006850629059836379167),(1481,140200014946463),(1482,633902378470167533840254787742),(1483,16712081633),(1484,14093884496544566927422),(1485,1139540462862303411),(1486,16846086342),(1487,14295670944),(1488,1657386792460812336),(1489,2576175540340474259280834415018016),(1490,1117018059497611305),(1491,9408956492909435797708),(1492,1153060607593251003),(1493,1040457421158686884),(1494,936862535100989575),(1495,9445872513899875115196),(1496,139102516822221),(1497,1117015317564457119),(1498,886440029462144621684131168357),(1499,127555161366692),(1500,136349979156614),(1501,123706400809108),(1502,85839230736736790065160218),(1503,1212456),(1504,1071984270166646950),(1505,14020097521898996146236),(1506,940910600596194861120471334972),(1507,1032479775865302696979031826468),(1508,1711436585662906427),(1509,9371954918371362455710),(1510,123707206213789),(1511,9445881522747390484639),(1512,13134604256868827963428),(1513,1148557009375445182),(1514,262463237744553761983627837444),(1515,77380661380308928101482672),(1516,107598678076773038438522948),(1517,1843368),(1518,14295392392),(1519,1148550411634622679),(1520,8228216230858358964254),(1521,1153061709319733357),(1522,132506252263593),(1523,108312969494662),(1524,77078356138432821441503394),(1525,631425591586668718407550746814),(1526,9335137994714465509540),(1527,14093884494345342009403),(1528,5192928284427870871780934139846804),(1529,15100780692),(1530,981902380337037398),(1531,117110270763172),(1532,2393564521407059343750799619760150),(1533,122060220588198),(1534,1117010918779699359),(1535,15100879007),(1536,11342708871),(1537,1044962121573073032),(1538,1085494518219407496),(1539,136355616866513),(1540,77078356066365883635130530),(1541,2576175539736011349473519827648544),(1542,127557309087889),(1543,9408879931163330027679),(1544,1148557009912430780),(1545,1008892638194090080),(1546,1085469776657326242),(1547,12617949347),(1548,9297978721614351212598),(1549,127008023134343),(1550,8458212976799737115084156371116100),(1551,4868370109736605151514842136567954),(1552,67797767473017683897881850256382509088),(1553,13614134027244725207072),(1554,2292179711696774801765023678332960),(1555,118211795656837),(1556,1044949476517675141),(1557,14020088509751603462235),(1558,15503966423),(1559,8560316187477793636484),(1560,1085495066833854599),(1561,127557309087877),(1562,1031427681043259561),(1563,118211594215559),(1564,2352999702804366491168061698342932),(1565,77380661420845722727334094),(1566,1441256888145936416),(1567,106390084249006641502658592),(1568,9445818458608913596585),(1569,633902378470253114877558464674),(1570,846777347407716521),(1571,9445881522748665798861),(1572,77380661375778386613706911),(1573,1153054010859307228),(1574,77078356138422375007199368),(1575,1144052860529279200),(1576,1144046262788169902),(1578,348491518001475298532473858595339250180244),(1579,1468220762757849127),(1580,100617462030471),(1581,1148550411634622662),(1582,103366241173661),(1583,1153045214564835488),(1584,1153045213557817503),(1585,67102983767833649421090950),(1586,815244450481340432),(1587,16980582625),(1588,17114800353),(1589,1031427680908943508),(1590,9335178533710866424028),(1591,9335178533710396661980),(1592,12282405030),(1593,1927610466885681214),(1594,127005875388585),(1595,132506252025925),(1596,9445881521099398504670),(1597,9445818464106471358633),(1598,100617260630151),(1599,1310855),(1600,70126147164355531113824388),(1601,1384596),(1602,100617260531847),(1603,127005875413161),(1604,127006882062505),(1605,2393564522011669832017055712542742),(1606,1044935730206597255),(1607,14430126287),(1608,115758927359171785233547332),(1609,92919404069009),(1610,117112082899092),(1611,12986944728738600517663),(1612,108205613125040442998349928),(1613,2576175540340474232256487670341654),(1614,77078356066365881151930525),(1615,9335137996365948010660),(1616,70126220951324678992216199),(1617,1044949476047913029),(1618,9482765981703577444500),(1619,12080980020),(1620,139102651064525),(1621,139102516822173),(1622,1153060607593439420),(1623,3969705529220080230447902867665616723513917476),(1624,15369674899),(1625,125908847075509),(1626,77380144857966262831538351),(1627,15100780680),(1628,9150409318808891129956),(1629,9335097462319832473769),(1630,1071984270166909094),(1631,2040033),(1632,118209782030471),(1633,9371954918370355814558),(1634,13577312605488242360361),(1635,14020088509751603462197),(1636,15790975940827720417333),(1637,15503909011),(1638,255922417318506501220991690794211434184772),(1639,120960709206173),(1640,292183169117072673797705031702),(1641,968387732627292295),(1642,8560329674634894049415),(1643,120960709206197),(1644,118209782284435),(1645,14899962071),(1646,12282282131),(1647,70126147096801536703266948),(1648,1085495068646211720),(1649,8560329682331811217544),(1650,8892375574860163776647),(1651,17114833145),(1652,292183169117072673797705228319),(1653,5030485767082744292153997004546100),(1655,56093447212183372884805230756285606308366021258670970239322591492982127820832)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753261,get4 s2753261 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753261 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e4458a80b9082d 0x1a3c3e987d713ae 0xfe425484af0e3e 0x24a05cc2c308fa) (w 0x1bec39683b70086 0x1bac40383cd19de 0x324c2d9836f000a 0x2d5c3478329065a)) (q (w 0x27244c48865183a 0x19b433783430e02 0x262c3ca878d0c56 0x163405c8c3f1512) (w 0x11f40dc83f90bf6 0x24dc02f82c30292 0x10c459888271606 0x39406f8ceb1186))) (q (q (w 0x1650488d70a46 0x275c4038b571565 0x1a3c22a87d307aa 0xfe400289670b4e) (w 0x2c0c49b814908fa 0x1667588270586 0x1442280e30e19 0x2cc446b83f90292)) (q (w 0x209c23e8a090862 0x16581893719d6 0x289a021cbff126d 0x2f4066826f136e) (w 0x17a430d409381d6 0x2e64a68697047a 0x25b4253887f12c9 0x11c41fc8c8b0962)))) (q (q (q (w 0xc52291cae9104e 0x16a43a68a0505be 0x140456187950b56 0x4d22f4c3d50472) (w 0xc042f488070106 0x21fc156894d040a 0x8fc04e408392ce 0xc0417c83cd03ca)) (q (w 0x1f43c681350a02 0x33420d8a271392 0x201c64980ad017a 0x20c34f85a50232) (w 0x259c02f867710fe 0x253410285e88c37 0x4642d2869f055a 0x21fc30d814f100e))) (q (q (w 0x201a30dc9670cee 0x20c102814f0bd2 0x259c43f82ad129a 0x201c03e80268107) (w 0x1e3428083cd07aa 0x33420d8a271392 0xfe457f80ad017a 0x9e40bd8ae4804f)) (q (w 0x106c30380ad0b9a 0x1e343c789c90f72 0x201c1ea82390a02 0x186c0418027029e) (w 0x19dc291896700be 0x12c425484af12da 0x21fc1fc8c8b094e 0x2ba4413814908e2))))) (q (q (q (q (w 0x2f4066887c80fb 0x19ca041caff0126 0x13f4554878d045e 0xba458984ab0962) (w 0x8be0a4847107f2 0x1fb4291c4dd0fb9 0x25b43628b431886 0x163440a8951045e)) (q (w 0x201c43886ed00be 0x253411e8083029e 0x11c443f83f9055a 0x20e57488270292) (w 0x27244c283970ce5 0x2cc3c6862b0dda 0x12c427e8aa90d52 0xba44e58b130956))) (q (q (w 0x8be0a4847107f2 0x179c24e84dd0d7d 0x310c4a680830602 0x8bc4b686c510fe) (w 0x103c2798ae9104e 0x127426e8b3e8107 0x8b46218083136a 0x25b433b887f0d8a)) (q (w 0x1f406f80e5045e 0x103c2798ae9104e 0x4bc26e810a8107 0x24c05e8213026a) (w 0x1d2a049c30115fe 0x1b9c396886105be 0x21c42d585a90dd6 0x201c1ea82390232)))) (q (q (q (w 0xb341028093029e 0x17c43f82ad129a 0x2ba441384710292 0x12bc30d409387f2) (w 0x27243c684fb094e 0x9c056841b03fa 0x5244b3805f15fe 0xfe4574882708e2)) (q (w 0x289c1a18086804f 0x95c12c898b03ca 0x9cc430817b0302 0xcb405686e704f2) (w 0x1e344e484190836 0xf5408c85010b52 0x24c013814f100e 0x25b4041896700be))) (q (q (w 0x1f406f80e5045e 0x2ba441384710292 0x209a013c87f07f2 0x1f62308471142e) (w 0x10a041c9a512a1 0x2cc446b88c3004e 0x73a013c96b0862 0x17c2c68c7b0532)) (q (w 0x1b4c43f894d047a 0x130c53e8b6a8087 0x27a434e896d0cd2 0x1062021c6d30086) (w 0x24e4bd877918ee 0x25b41d383a11501 0x2e404984a70986 0x120c24787dd07be)))))) (q (q (q (q (q (w 0x148443f804308c2 0x2c5a021c0e30da6 0x49c35582310772 0x1c6c3f283150252) (w 0x25ec3c0877f0e9a 0x143a049c13d0986 0x201a05cc9370d8e 0x2d0418a81570472)) (q (w 0x129c4bd87810e9a 0x1a6442e839f0172 0x24c4b686770d8e 0x2cc4461846108f6) (w 0xb9c07185210862 0xab44b3893711ae 0x4f443f894d040a 0x42e42282d5104e))) (q (q (w 0xcac2d4886d0ef1 0x4be261809312f6 0x2e425382071641 0x2cc434c885d073e) (w 0x211407185210862 0x24dc363867711ae 0x8be11c89f28427 0x55c21f88070f02)) (q (w 0xf641e585150686 0x17bc26986bf043a 0x84c241848f0fba 0x42c097896d0d8e) (w 0xb541028827027a 0x230c1fc82ad129a 0x259c17380e310fe 0x2cc442289370086)))) (q (q (q (w 0x24a085c8d70862 0xe5c502847f057e 0x18ac22885d50bae 0x1f945b582f10d56) (w 0x1de43bf89c9130a 0x27a44b684c312f6 0x24dc4b583f908c2 0x1aac0b68cae825f)) (q (w 0x1f9413c8b6b05e2 0x1de43bf80ad130a 0x84e261897b1642 0x171c26981d90605) (w 0x2774241848f0fba 0x84c4b686c713d2 0x10c459888c3025e 0xb9c071896b0a42))) (q (q (w 0x259c49b88d7108a 0x2cc449b80430216 0x9c422896b0862 0x7ac2ee404391ae) (w 0x25b417982f1041a 0x50c17385fb136a 0x1cc43d8882705aa 0x3240a9806a8217)) (q (w 0x259c1ea880705aa 0x4a438983b30216 0x26143c587e5104e 0x11b4231874d0e36) (w 0x189c3bf846108e2 0x25ec64587810ef2 0xb9c02184b30286 0xfe4013884501c6))))) (q (q (q (q (w 0x10c459888d71186 0x16504800512d6 0x15410d82150391 0x1c941808a270d82) (w 0x319411d81c8804f 0x10e4a28183100e 0x64c02181411601 0x1d3439e82e704fe)) (q (w 0x2f3441340438f02 0x2f92035c93708fa 0x289c02581cd007a 0x16045e687f9019a) (w 0x42e43a86850306 0x14d2097cbff1089 0xb6c10181eb8b0e 0x60c13a8b6104ae))) (q (q (w 0xe6458b42138d0a 0x43c34782310456 0x1c543eb83150222 0x1dd451b84c10e9a) (w 0x84c0568b571642 0x2ffc42282e7027a 0xfe41568bcd104e 0x42c4b388d71186)) (q (w 0x42e2188b31128a 0x1f5c34785a502bd 0x2d5c4138a370586 0xfe40858c6b0192) (w 0x1ae49b806b128a 0x1c940758055144d 0x1ac071812e8217 0x6a035c8d7126e)))) (q (q (q (w 0x139426e87dd0666 0x244443a814d004e 0x9d431e887f04f2 0x9e200dc1830192) (w 0xc52013c1830426 0x28140e882e50446 0x1a3c1cc81f10b0e 0x1c543eb8837056e)) (q (w 0x1dd451b804b0e9a 0x2b40668b57144e 0x28bc64584af004e 0x6c41382c30292) (w 0x3344422818310ea 0x326c4b683f908de 0x9e19486f08037 0x80c28085390f1a))) (q (q (w 0x95c40382db07aa 0x9d45b08c9312ce 0x1a140c187f904f2 0x12bc38541f188de) (w 0x1a2c347839901fe 0x1f5c41b810f0a92 0x272451b87150f1a 0x2b45ab81fd0eea)) (q (w 0x209c161814903e2 0x38c06f884515d2 0xfe4035846f0036 0x10c459888d71186) (w 0x6e00289451412 0x2112035c2d51691 0x31bc4b38bff0126 0xab44a6863d040a))))))) (q (q (q (q (q (q (w 0xba443f827904ea 0x1ac413847b08c2 0x259a049c9450306 0x107457a832917da) (w 0x1de43bf89c90fca 0x2ffc42284c312f6 0x289c02583ab12a2 0xfe404980ad019a)) (q (w 0x251443a896b0306 0x160429a409385d2 0x10c4bd40df8b6a 0x259c5ff88450986) (w 0xab44a6824d01be 0x21fc13c827516c2 0x4ba021c9450306 0x2b459080ff8986))) (q (q (w 0x10e4b580930086 0x1f7424785c10d59 0x9d45f884d30992 0x227a049c6c70306) (w 0x68c40b81c90556 0x27a434c894d0b82 0x4be36386770306 0xd440f8c58706e5)) (q (w 0x120c24787dd07b2 0x334513804b025e 0x230c021896d0126 0x10c4598887f11ae) (w 0x10e4a2887512d6 0x2d845f8869303d5 0x792049c18304f2 0x25340af87f70b86)))) (q (q (q (w 0x189c21f8343010e 0x106c513876b0096 0x21fc1fc80ad019a 0x24c4b6408790ea) (w 0x52464584a70962 0x11c45fc8845010e 0x2cc41fc806b104e 0x10c49b81830862)) (q (w 0x2b4a021c96b128a 0x16943c685391392 0x259c1ea81190a02 0x2d8464980df100e) (w 0x1ac413814908e2 0x2b340f240878306 0x253428c87f70127 0x7340c981a30a8a))) (q (q (w 0x13ec4a884370b0e 0x12c520878d0756 0x106c513876b1392 0x52404380ad019a) (w 0x11c443a887f07f2 0x1ac4138bff126e 0x10c07188450306 0x144a2801b12d6)) (q (w 0x28242188b3111ae 0x6e11c8abe800b 0x17c5f2858d1421 0x7240ab8b388087) (w 0x2afc00d8223100e 0x334513804312ce 0xb9c09e8c83017a 0x211402f88d70586))))) (q (q (q (q (w 0x2f34413847d17fe 0x110a043c44f126e 0xd0c253841f1362 0x2a045f28a850652) (w 0x2b402f83f90d9a 0x293c3cd8082825f 0x2afc34782230fa6 0x289c09789670b4e)) (q (w 0x23f44b68c83017a 0x38c16182e7027a 0x14845e6882708fa 0x235c043816d0302) (w 0x2ffc42284311662 0x9fa041c44f126e 0x1d1c39d898915be 0xb9c09e83150e8a))) (q (q (w 0x7440c982230586 0x25140c18587039a 0x10c4598847d0106 0x38c5e6882700be) (w 0x113c49b8bff108a 0x279c4a8408391ae 0x7340e4857b0446 0x21fc156894d0346)) (q (w 0x146c6488af4810f 0x57e2bd8cd4825f 0x4bc13885a51735 0x57c4a884c3010e) (w 0x1e5c3138442825f 0x169451585290686 0x217434c84a70746 0x19dc36389bd147e)))) (q (q (q (w 0x1184209812f12da 0x209c09e852107f2 0x10c4b38845179a 0x289c0af89510a36) (w 0x2ffc64180bd019a 0x4be02f844f126e 0xcac19683b709d5 0x4a420f86710886)) (q (w 0x272431b8a7b0dca 0x1f843f2824d0e36 0x2bd413887e70fbe 0x4f41fc84c3010e) (w 0x57c4a8851b0062 0x4a403d8b62810f 0x129c4ec87170e1e 0x1afc40387450e8e))) (q (q (w 0x88c10a823b062a 0x8140d181c90556 0x4f443f82ad129a 0x205c5ca415f815a) (w 0x57c4f48271091e 0x2b4043896d0d8e 0x289c0218967025e 0xb9c64180bd019a)) (q (w 0x10c459888c307f2 0x38c5e6882700be 0x113c49b8bff108a 0x21e041896b11ae) (w 0xd041e0837d09e1 0x2a045f283f10a1e 0x123c1a0412f8da6 0x18da097ca81025e)))))) (q (q (q (q (q (w 0x1f6c3ef866904fa 0x57e28d811515ea 0x7ae2bd835710dd 0x9f431b840d1699) (w 0x2bd40af87df0906 0x254428f851b022a 0x9bc1368a2703d6 0x4bc4b38c83017a)) (q (w 0x10c459886a30986 0x211446b82e700be 0x57e0c0816d0a42 0x1b1c5408c430681) (w 0x16a420a8b6283d7 0x254428d89a50a5a 0x130451f88b908c2 0x14842278937094e))) (q (q (w 0x146c5214213840a 0x3ec1a189f1185e 0x49c221807b01fa 0x1c3c4c282130252) (w 0x1d143a387170c4e 0x253411c8205062a 0x55c62a8807055a 0x4f402f83f915fe)) (q (w 0x2ffc4228bcd104e 0x7ac4b386c70cee 0x21fc22789370a42 0x123c2e3407b881e) (w 0x1ec13789e913ba 0x57c4b686c703d6 0x21c0b6817b0302 0x230c1fc840f0a42)))) (q (q (q (w 0xb9c07184311662 0x235c43f808312d6 0x113c49b8bff108a 0x26e4566824a80f7) (w 0x289c4a6804316ba 0x7340e880cd041e 0x60c43a85871906 0x20c4b5807b128a)) (q (w 0x14227893700be 0x24a002c87f1412 0x83c4a687f716ba 0x161c021c1cd03a2) (w 0x21fc03dc18300be 0x1934324896b128a 0x2aec57c4005800a 0x79412b8c5c8107))) (q (q (w 0x244413c40879222 0x28f402140938192 0x13bc41040438306 0x1df423887a9104a) (w 0x57e1fc8a8f1552 0x2c9a002c9fb0009 0x7a430242138472 0xde41a0898083d3)) (q (w 0x156c10a87d118a2 0x13c0d58a4f06ae 0x95c0bd81e4809f 0x150210ec27304f2) (w 0x329a0ccc5d30332 0xec43024005800a 0x12c193426d8c12 0x160402180df00aa))))) (q (q (q (q (w 0x2e2021c18310ea 0x19dc34c885d073e 0x16dc199853a8173 0x9fe272852284fb) (w 0x301c2f3823d0c39 0x8b443f88f9010e 0x85c35f40878b1a 0x253460a85e7039e)) (q (w 0x1bb214cc3a7059a 0xcac382837700ee 0x105c27c80fd0766 0x27243c581270252) (w 0x1de431382e70e36 0x9fc4bd88450f02 0x2bc0598299094e 0x230c32e83f9015a))) (q (q (w 0x21fc621844f04f6 0x17c326867700fa 0x1de0a489670b1a 0x189c21f834310dd) (w 0x106c253876b0532 0xfe420780771642 0x1f443f844f0cba 0x17c4a2864d0cee)) (q (w 0x1de41389670b1a 0x209a03ec28d11ad 0xc5c422815511fa 0x1b344b6812797fe) (w 0xaae02f8cb68533 0x2ddc23e8a371991 0xaac41342b78ca2 0xfe400285a7056e)))) (q (q (q (w 0xf3430442b792ce 0x6a42bd837500ba 0x269413187be80bb 0x235c02e89510a36) (w 0x66c39642e5851a 0x10cc462801f0a8a 0x180c1a384ea8337 0x9a40b9819b0886)) (q (w 0x18bc315866d0cde 0xaf447d81b905ca 0x1744a88a410c4e 0x169c194828d11ae) (w 0x10d4070801e82e7 0x43c4e080f902e6 0x1744228951027a 0xcac14688d717fe))) (q (q (w 0x1ee420f8329065a 0x1c5452089d70f36 0x1f343e987d50dee 0x2d423e8cc70fb2) (w 0xadc155805f104e 0x23ec32881b907f2 0x259c2d38005057a 0x25ac4a28299003f)) (q (w 0xdd41dd835e80bb 0x27ec02e40f986e2 0x21fc080810a80bb 0x42e093896a8203) (w 0x161c0c2833b0a75 0xa143a68c3c82e7 0x66e20f825d0eea 0xca419d83210472)))))))) (q (q (q (q (q (q (q (w 0x2a7423e8375100e 0x4e42868157015a 0xaac07980f1104e 0x194413083f9081e) (w 0x17c2c382bd10fe 0x209a14cc6cd12ce 0xade05680b51776 0x49c4b6829900f9)) (q (w 0x1402e8acf12d6 0x2442058c0680bb 0xa1435786b10c8a 0x147c0be8a2704ba) (w 0x163417b876903a2 0x21fc390824100be 0x1436f86d900fa 0x5fc5db409180ba))) (q (q (w 0x160443f87210482 0x1b64048807d0533 0x17602e80050dbe 0x50c048c6251511) (w 0x2a844bd42e599a2 0xa3446542f39306 0x11bc25882f28607 0xb9625982e485e7)) (q (w 0x1bca02ec9fb00b9 0x260c01987d304a2 0x19441fc830d0042 0x260c534846f057a) (w 0x263a128c4b105e6 0x6a463a82890d62 0xe5e2598c9685e7 0xc8a1ccc14b0231)))) (q (q (q (w 0x2d44e543a79656 0xa3400243ab8ca2 0xede0a684b48763 0x28120dbc20f036d) (w 0x289a1dcc47908d2 0x17f455c43c184ba 0x11bc1fc866b03c2 0x27244ce878d09ee)) (q (w 0x11bc1fc841b0ed6 0x1f9441143cb8962 0x104e3be877f0f52 0x2cda085c10b126d) (w 0x1fb41af441989ae 0x16345f282f7086f 0x1caa221c05f0482 0x145c18a826902f2))) (q (q (w 0x110c4b3801f0472 0x1bdc38a811100c2 0x11f440387750e9a 0x2a7409c815716ee) (w 0xc5c64182b7104e 0x79c20c88450556 0xfe4218840f0e42 0x17432882610372)) (q (w 0x144b582bd10fe 0x42e085896d126e 0xfc45f288f11501 0x14085807c82f3) (w 0x260c4cf8b0a8217 0x2864128896c88a3 0x94623782bd0ca2 0x187c12e8a9b180d))))) (q (q (q (q (w 0x1da40be81ff144e 0xbdc120851f03a2 0x17c43f87210532 0x1402e807d0b1a) (w 0x169c3a9832e82fb 0x331c05b80010b5a 0x27244c488e90836 0x2a8c172878d01c2)) (q (w 0xaf432883f90966 0x754624400188de 0x211403e82998e42 0x9440be89670002) (w 0x21fc47d805d0216 0x1f72000c00512d6 0x49c49b410b8992 0x106446b4127889e))) (q (q (w 0x25ac093896d051a 0x110a093c44f126e 0x235c3908c83153a 0x209c47e828d12da) (w 0x10c4207817902aa 0x25ac49b887f04c2 0xca40cd832082f3 0x7440fc81c102e6)) (q (w 0x320c529817f153a 0x201c2c382390e42 0xc5c00f8157128a 0x11f447e813d12da) (w 0x235c1558827016a 0x21140bc89670762 0xfe420782bd024e 0x174002865104c2)))) (q (q (q (w 0x113c49b896b10fe 0x26ba000c00100be 0x9a2000c00100ba 0xd14275401f82da) (w 0xf0463a405d868e 0xaec1094127896a 0x55c4a88827100e 0x1c8c09c817382aa)) (q (w 0x145ff8845062e 0x1f40bcc9670d46 0x5f600080050da6 0x12d405d8c8d144d) (w 0x1eb20cdc14d15fe 0x4a435583b3041a 0x1e043bf871b0fca 0x1dec668897b0722))) (q (q (w 0x50c25584b107f2 0x25ba0e0c65505de 0x2ec5138a13071a 0x66c57f84b5041b) (w 0x3c4063820c8427 0x148402f82610336 0x1449b83ab104e 0x5f435186dd0b1a)) (q (w 0x181a0bec00500fa 0xca44dd420d87aa 0xdd426182518686 0x2ffc286884506e6) (w 0x19441fc82b7062e 0xaae2c3865500be 0x122420b8c071945 0x18e465d42e588c2)))))) (q (q (q (q (q (w 0xb92033c69f00ce 0x2aa41a1878d1392 0xab4033846109f6 0x66c42281430042) (w 0x17c43f865107f2 0x209c2da84b10b0e 0x1f4033c9370756 0x251415586a30dba)) (q (w 0x5f6000800502fa 0x1cc4087829b0ce9 0xf441e787150f7e 0x5240fe87750ed6) (w 0xaec3bb86fd08e2 0x146c1db8827016a 0x93412e8951144e 0x270c4e38a130352))) (q (q (w 0x23ec32883f905fe 0x7f4502429b92da 0xfe43a582af04ca 0xb960a184b30ca2) (w 0xb7450983c10509 0x32244a885d305ca 0x77c3038343076a 0x1e3c31387b90872)) (q (w 0x8e4389878d0f16 0xc5c0a9880707aa 0x25b439081e711f6 0x12cc09f882710fe) (w 0x4342829b108a 0x77e002893707f2 0x209c0ef80c701e1 0xa6c42284b3027e)))) (q (q (q (w 0x259c02f800507f2 0x25b436389370d8a 0xa6e0be80010d0a 0xa6c4e0857b05e5) (w 0x1403e817d12da 0x118454887128537 0x201c34f884507aa 0xca411f81f5138e)) (q (w 0x14d429d81d10c82 0xfe439085c302fe 0x1f4172c67710fe 0x259c14d89450b0e) (w 0x24dc328805f0d8a 0x40be896d0d8e 0x404422417d800a 0x21fc604896d0986))) (q (q (w 0x4060aa8491094e 0x209c24881550a25 0x5f40008005016a 0x310214dc937094e) (w 0x5e4179c4a70a42 0x327441342f782fa 0x25b420c8845027a 0x5f443f800105ee)) (q (w 0x1184481438d894e 0x18c417e86770836 0x18cc134439190fe 0xc5a1d9c651145a) (w 0xc5411c880702ae 0xaec1c887750e9a 0x18c416e8c9d104e 0x259c1c682f712da))))) (q (q (q (q (w 0x1432883f905e6 0x129c0be887f0002 0x1403e829b126e 0x120c24787dc8537) (w 0x120c1df87dc85e7 0x24dc5a085130a2a 0x209c080807c85ef 0x1f721c6c0ad016a)) (q (w 0x2d042898c610906 0x25b45e7807c876b 0x12cc42280010962 0xede00284a702fa) (w 0xadc002429b8536 0x2a040bc42b7926e 0x107446b81798652 0x25ec3bc89c9051a))) (q (q (w 0x19441fc8a1912da 0xbdc47943c1800a 0xadc1e0800102fa 0xe4217bc29b126e) (w 0x276403c87191392 0x79c17b8157100e 0xb744a082bb027a 0xfe464e8631104e)) (q (w 0x21fc47d80050ca2 0x42c9884502fa 0x24dc14d82b70782 0xe465a0893685ef) (w 0x5b44e0857b19c5 0x1bdc31383b312f6 0xfe420e87750ed6 0x2a741af44438ca2)))) (q (q (q (w 0xdd41b68c830af6 0x209c15d84430652 0xe4402f83e502aa 0xbdc26984c90fba) (w 0x141308431081e 0xadc1e0817d0002 0x1403e829b126e 0x10e40ba856e85ef)) (q (w 0x1bdc313899d0766 0xfe420e87750ed6 0x286447d80050ca2 0xaec4ec817912da) (w 0x38406e8827100e 0x4e40aa815705de 0xfe45ff8317108a 0x5e64b680050ca2))) (q (q (w 0xf0663084cb0fb9 0xa6c002817900f9 0x5e615b82f7126e 0x134c26485c50fb9) (w 0x1c842488c091332 0xeb41bb444390fe 0x123c08787dd01fa 0x118e47d84610906)) (q (w 0x43a23cc9030511 0x10e402e80fd08d6 0x11e40d489c112a2 0xecc0ba86ed08c6) (w 0x1dac37b87150c4e 0x19441fc841d0eea 0x21fc47d8001000a 0x295c104417582fa))))))) (q (q (q (q (q (q (w 0x320c540824f153a 0x27640ba832900be 0x4f418b8157100e 0x37422188270576) (w 0x1c8442281d501c2 0xfe4218840f0b26 0x21fc002865104c2 0xbdc49b829b02fa)) (q (w 0x40bc8677056e 0x7020bac00500fa 0xf540bcc0210572 0x53427f8807108a) (w 0x209c47d813902a6 0x189c3c5896d0756 0x259a0e0ca1912f6 0x215c2c689510826))) (q (q (w 0x2ec0638a270426 0xa3446b81c115fe 0x25b44bd83ab104e 0x148400282611432) (w 0x7060568afe818f 0x11842d2811912cd 0x7540d384788233 0x12d439080bb144e)) (q (w 0x1944590846115fe 0x49a109c67710fe 0x98410989c110ae 0x8e413342138a42) (w 0x31342d28967056f 0x1ee402f87211332 0x25ec590877d08c2 0x54c403887f0ca2)))) (q (q (q (w 0x46448142f78426 0x75416b869b1202 0x6a43908c750512 0x54c40382f71382) (w 0x21fc00282130272 0x4063867702fa 0x5244e740c7840e 0x31c413877708e2)) (q (w 0x1403e800507f2 0x82063c1750536 0x209c0a6884504ca 0x2b457f896d0756) (w 0x289a109c0050233 0x12d457f80bb1802 0x144b683ab104e 0xa140ea830685ef))) (q (q (w 0x1a7431e867b00e6 0xab44bf88d708c2 0x211401082ef01c6 0x84c17b8139029a) (w 0x19444b683ab104e 0x5f443f8001000a 0xb7e16f87728427 0xe4a17bc5eb14fd)) (q (w 0x126424487dd0bca 0xb5c47585bd0482 0xf54132874a8727 0x209c1c989670472) (w 0x1c840f3872b016a 0x38c07088d70dce 0x54c0a68807108a 0x2dc41381c10272))))) (q (q (q (q (w 0x400280b1016a 0x84c0be887f11f6 0x1bf424488268383 0x313452c83cd180e) (w 0x2702132c05f0b1a 0x2ec51381df10ae 0x211409f8827096a 0x2bfc13289670532)) (q (w 0x9841fc88d70e42 0x5f443f8001000a 0xec435184f30a42 0x2ca42f941df8426) (w 0x11842e681930836 0x16346268a5d039e 0x185c4e0895100be 0x235c39085bd0482))) (q (q (w 0x1944146887f07f2 0x84c0be8001000a 0x11845f142658382 0x27243dc841b0c12) (w 0xf5427f878d0f1e 0x209c0a988070472 0x194414c8845027e 0x1f409c896710fe)) (q (w 0x84c0e0826503be 0x5f4000800507f2 0x31e14d8175018e 0x24dc000838d0009) (w 0x184032805c82eb 0x27044a88111087e 0x17ac38a80a10c4e 0x106c3ee87750ed6)))) (q (q (q (w 0x240c2308483091e 0x1c84479863103aa 0x130c25d896d0cee 0x209c40388450576) (w 0x4e40aa815702a2 0x19441fc88d7062e 0x5f443f88fb000a 0x5d414684a70002)) (q (w 0x209a030c937000a 0x28605680b50202 0x118408787110835 0x240c15d813d024a) (w 0x18c40ea8827108a 0x19dc3908c9d0832 0x406253887f0ca2 0x28408080ff12d9))) (q (q (w 0xed2050c3f911ae 0x282080c93702a2 0x5f40028061051a 0x37a030c9370002) (w 0x2bd2050cc6f0c72 0x5fc039412585de 0x1ce2da8c6d0142 0xaec050c23913cd)) (q (w 0x55c4a88827100e 0xc5c391813902aa 0x2f920bac6a312ce 0x1f741ef86150786) (w 0x16d40398483091e 0x21fc17781750b02 0x7c2039cbff108a 0x23cc1df83c300be)))))) (q (q (q (q (q (w 0x120c24787dd09a6 0x19dc39085c30d32 0x21fc46b807312da 0xe441e04073926e) (w 0x40649b81510202 0x14030828d00e5 0x4063894502fa 0x66a039c3b700c3)) (q (w 0x1cba0bac8d70b0e 0x1f1c0f28b83040a 0x19a433d89670b86 0x23ec34e89ff0d42) (w 0x4640e141c190fe 0xae415781c108c2 0x8417784ab055a 0x209c0ba88450286))) (q (q (w 0x194435186550756 0x25140be8001000a 0x37a08cc061018e 0xa644e3817f0c82) (w 0xb5c39040df95c6 0x2504274417590fe 0x277434e85c30912 0x21fc06f867702ea)) (q (w 0x5d409f882682eb 0x4644b680df108a 0x141fc843111ae 0x25140be887f0002) (w 0x1cc03084f3018e 0x2ab2000c005051a 0xf5411c8ac10296 0x1ce633892e80c3)))) (q (q (q (w 0x208a063cb331041 0x37e32a8a41133a 0x18c208cc5831199 0x5d633b86bb078e) (w 0x18a20bec21b0511 0x6320e1c24d0eda 0x115c3ee418d83f6 0x7c60268a2683bf)) (q (w 0x84e19d818b0a6d 0x33405e804f144d 0x9961e68a58809f 0x2eaa14cc5ed0aad) (w 0x30ba14dc33b030a 0x26741c4438d8686 0x40442243939482 0x4440328b628763))) (q (q (w 0xed61f887288767 0xa660f287270531 0x7c21dbc3331525 0x179c47b41f180ae) (w 0x1af2167c2cf05ae 0x23dc4a085e503be 0x277434e85bd0b76 0x77e362867710fe)) (q (w 0x2e2a16bc60b11ed 0xb5a1e0c019150e 0xbe45bd42d78b7a 0x22f414988a085f3) (w 0x104e2fa8ad4878f 0x204420cc15301e5 0x1fcc3c5805b1626 0x22d42af806101be))))) (q (q (q (q (w 0x229c599866511be 0x22c446084b10522 0x222433186d10d86 0xf061e08a491176) (w 0x104a21cc39f10b9 0xa7c16c441382ea 0x10e621c869885b3 0xdb20e2c5d10389)) (q (w 0x1f741f283750a96 0x18c40ba8ad50992 0x42c28944638d8e 0x201c24883f288f3) (w 0x4e409e8141104e 0xf041e343f3926e 0x1af40ba810a878f 0x1a640ee85c11206))) (q (q (w 0x1b1c33b887f13d2 0x2a422e840c8217 0x5d612a854c8153 0x22120eec57f04f9) (w 0x195425c427d8ac6 0xed636983b488bb 0xc2a04bc653012d 0x194c3a7430b8ac2)) (q (w 0x39e14080e688f7 0x40a23fc31b0d49 0x192c66341039222 0x12463238af88913) (w 0x66224cc6c51885 0x305c10e41998cb6 0xb3e36282ce843b 0x23a216bc61305ad)))) (q (q (q (w 0xc6c1a544b58c92 0x12e622789ca8697 0x17225dc2551729 0x194c1c9405d8636) (w 0x7162cb81c48637 0x7f21c9cabd11e9 0x194c1c441fd87fa 0xff632e8ce88713)) (q (w 0x1e20ddc5650375 0x22ac12740798276 0x9cc321842a849f 0x130616a80d7092e) (w 0x7f20b4c169140d 0x1b1c12741fd889e 0x25a443d8992849f 0x135e14888da8997))) (q (q (w 0xf543b280451011 0x295428080cd017a 0x30e44e48ae10f1a 0x1e1c0a484710836) (w 0x10c44a4864d0996 0x319c49d827b07f2 0x3042265c9ed150e 0x264c4b089410b86)) (q (w 0x95436182850f8a 0x132e1e084cb09d3 0x2baa275c3f91871 0x31a265c4cb19ce) (w 0x24f432684a50972 0xf345c6815e818f 0x331402d84f50652 0x1ecc3f4841b083a))))))))) (q (q (q (q (q (q (q (q (w 0x173c06f80610ed6 0xfe432684b9104a 0x1e2c589415f8962 0x57c4a1881f01be) (w 0x129454386650abe 0x31e4f684b1018e 0x64c66289f50be5 0xdb414383cd01bf)) (q (w 0xca43d78b2b009a 0x2b241398ccd017a 0x146c326855f04aa 0x57e3328583125a) (w 0x1cfc41d813d164d 0x57c278c2ad129a 0x8d42e784a5103a 0x2a1c6338867126a))) (q (q (w 0x95459980c700e6 0x132c32a83c107f2 0x18453087f4818f 0x32454388d50b9e) (w 0x19342b184b91026 0x464332415f8962 0x46659988cf02be 0x4640afc1d71195)) (q (w 0x132c1e080c70522 0x3ba063c9fb0032 0x46651d8c7f1826 0x22c2265c4c30249) (w 0x113c44a84f58526 0x151227bc0c717b6 0x219c2784435886a 0x13c6252881d04aa)))) (q (q (q (w 0x1ecc29685770c0d 0x17cc3d28a41130a 0x2cac02682870326 0x9cc0b680bd0f5e) (w 0x95427887351592 0x24ec49a85cf0caa 0x24bc28d8a8719ce 0xa4446544f19666)) (q (w 0x159432684f109f7 0x24d411a8b33125e 0x24b2278c44f150e 0x225422784f113da) (w 0x13dc5ed84f1889e 0x31ca063c9fb018e 0x2b5c0e9877f05da 0xd0c3d585cd0962))) (q (q (w 0x27442b4855712da 0x256c29e81a9120a 0x13de2fd855f0372 0x15840e8824112cd) (w 0x25440b6894500aa 0x6a41348cbb144e 0x284c126864104ba 0x2b8c4e389c30dee)) (q (w 0xaec4b6877505fe 0x66c41383ab0eee 0x194443f83f9126e 0x256c000855f117a) (w 0xf1c5ff83c7018e 0x66e06388bd00fa 0x322427b85511781 0x172126c55f0352))))) (q (q (q (q (w 0x29ec20e8a8f065a 0x1aac3ef87e11392 0x37412689510bb2 0x447d85fb02f2) (w 0xae40fe82ef12b6 0x30e42368021055e 0x25b426183f90286 0x1c8c4a841798ca2)) (q (w 0x5e4126c9670ac2 0x256c00088bd126e 0x31c46b819b108a 0x9445404179878e) (w 0x934128c3f917ca 0x22f432888d702f2 0x28644ad83c70002 0x66c422896d0986))) (q (q (w 0x19c36e4179818e 0xabc15c84610382 0x84255897f055a 0x19444ad89370286) (w 0x235c17784c31432 0xa340bc8945078e 0x22f40cd884512da 0x19441284067818e)) (q (w 0x25b41e384c31432 0x31c45e819b108a 0x1c8c0b941c180ce 0x235c18b82ab07e6) (w 0x25b44b384f3051a 0x5e44a280670382 0x21141e388bd051a 0x77a033c0c70336)))) (q (q (q (w 0x13e20b9c87f059e 0x27243c6872104ca 0x5cc41384710eee 0x157c45e887f07f2) (w 0x50c259895b0002 0x235c0cd8845126e 0x19c36283c7018e 0x49c0a98a5282e7)) (q (w 0x215c0d4805f104e 0x259c2b08951027e 0x22f41fc88d702e6 0x256c1e380010abe) (w 0x211449b84b300ce 0x49e29080c70336 0x31c45e828d02e5 0x194402f82e4827f))) (q (q (w 0x259c4ad80010abe 0x235c0938945027e 0xf1c45e8937051a 0x1c82093c067018e) (w 0x4fe36383f114b2 0x5ce46b855f10fe 0x25040c8802f08c5 0x6a467181cf03e6)) (q (w 0x21fc290856112a2 0x8241b9402f8abe 0x42c2848ce302f3 0x110c18b8a9d02fe) (w 0xbc4a28c830e42 0x19dc2af887f00be 0x5cc4b388d70d8e 0x19c093828d005f)))))) (q (q (q (q (q (w 0x10c445e83c70002 0x19e063895b081e 0x1e2c4ce86e30d51 0x209c25c8b130c42) (w 0x12c450c8067094a 0x235c49b80c712da 0x1341b94127818e 0x130c1288bda82e7)) (q (w 0x25b43268101108a 0x1b4c27980c71432 0x18e40ae419b824e 0x25345a38b5103ca) (w 0x16d42bf8615042a 0xfc40cd8945076a 0x1b4c03380c710fe 0x173c23f419b824e))) (q (q (w 0x32e45ed41c18baa 0x13e027895083e7 0x17c2af856101e2 0x14845ed82158002) (w 0x66c4b3895b081e 0x7cc0638067024e 0x19c46b81270d0a 0x1dbc4504127818e)) (q (w 0x31c093827b0337 0x25b407f825083e7 0x339451340ff9432 0xb540698a0b043a) (w 0x24dc25c88270192 0x7cc2c6805f01fe 0x31c4b6806712ce 0x8540f940d38c9a)))) (q (q (q (w 0x103c29080d30bf6 0x34e063806712b6 0x34c4a2807b0335 0x49c13d806710fe) (w 0x2fa447b40d3818e 0x8b4362887f03be 0x49e07183b081ff 0x38c422827f167d)) (q (w 0x235c11686c50cee 0x21fc450849901fe 0x77e5d789dc8337 0x49e49b86c7024d) (w 0xbf44a0894d1889 0x15844a881a90506 0x21fc34282551972 0x6ac1ab884283e7))) (q (q (w 0x3341ea8a27100e 0x253410e8501017a 0x129c4e48c0f0f1a 0x11c44a88c390836) (w 0x209c32685610292 0x17c03d8ae9128a 0xfe40718127108a 0x40f988d710fe)) (q (w 0x31c03380d312b6 0x289c018834a824f 0x2f4066843f100a 0x253410e86270f1a) (w 0xc6036876b1392 0x123c4a882f70fb9 0x251405c85610906 0x1b1c2fd887f00f6))))) (q (q (q (q (w 0x193461c406d926e 0x209c0c38471128a 0x129425981430e6a 0x271c3e7884505a6) (w 0x2f6c3b7893704aa 0x31c43f83f91142 0x259a05cc0d300ce 0x2e40dc81270336)) (q (w 0x49e06380d300ce 0x66e0f580251501 0x21c0218077126e 0x259c36280ff11ae) (w 0x10e43f895b081e 0x5ec32082570531 0x1ae16a806b18ba 0x211425384af0061))) (q (q (w 0x7f41fe8c8b0836 0x19dc1fc814908e2 0x209c32684311662 0x25142b0895100d6) (w 0x10c0f988d700f6 0x256c000855f024e 0x21fc03380d30172 0xe8c1ba4031818e)) (q (w 0x11841f2806b8d32 0x134c2648b210fba 0x24dc363806d094e 0x1ec4a2864d0062) (w 0x10c0f98b3100be 0x19c43f8431024e 0x42af80d30cee 0x6063895b0172)))) (q (q (q (w 0x317a018c16308f1 0xe4401882f309a6 0x24da018c9370d8e 0x31c000844f17b6) (w 0x4ba033c3170087 0x7a03bca81004a 0x338c4ce87330386 0x1d143a3857b0352)) (q (w 0x8e4593831512a2 0x235c03b8967003f 0x201c15d82ef051a 0x4e40aa8157104e) (w 0x40442284c300ce 0x113c49b840f0862 0x25b4000804300be 0x148406388bd0ca2))) (q (q (w 0x201c15d801e810f 0x4e40aa8157104e 0x211426182ef062e 0x1f445e805f17fe) (w 0x24dc04386d312ce 0x25b40218001089e 0x7e06388bd0ca2 0xd7a043c29b1461)) (q (w 0x22ac1f885b510ee 0x2844b386d30b0e 0x320c54e808712a2 0xbbc15d828d11ae) (w 0x211441388070986 0x4e40a8815502ae 0x22f400f894500ce 0x24dc43f840f0862))))))) (q (q (q (q (q (q (w 0x4021805f089e 0x10a00fc0c712da 0x158402740679906 0x10c403b896700ce) (w 0x113c49b8bff081e 0x443f807b128a 0x10c13080050abe 0x7e00f80c712b6)) (q (w 0x295a027c58d027d 0x21bc078406780be 0x1de02f80070412 0x30bc10481a714a5) (w 0x1de0ab805f00ee 0x1c8401281d5049d 0x19dc003820900be 0x10c443f804f00ce))) (q (q (w 0x22f4363828d11ae 0x10c00f803102ae 0x31c000844f126e 0x290421a8078800f) (w 0x1d1418a40798e2e 0x64c28784a700f2 0xa1c16e83670742 0x8240528413049e)) (q (w 0x2a7406d81d503ce 0x1dc0038c830e42 0xfe44a289d90a36 0x19dc02f88fb12b6) (w 0x8e4207802f0272 0x27044a8880712ce 0x10c443f804f00ce 0x209c15d828d11ae)))) (q (q (q (w 0x1b1c080884502aa 0xc40ab88bd0ca2 0x113c49b8043003e 0x5e2003c0c70002) (w 0x42c6418509153a 0x13c03380070b0e 0x10c445e828d11ae 0x10c02f887f081e)) (q (w 0x55436381570cee 0x113c49b801f0062 0x66a003c0c70002 0x1ac3ee402f80f6) (w 0x134c26485030a0a 0x157c017896700da 0xc40038261000a 0x17c00f86770d8e))) (q (q (w 0x422789370086 0x103c063895b10fe 0x2b41c983c08003 0x267426540058002) (w 0x9f440e87970232 0x1cc49a88b1016a 0x13c444a893b125a 0x2a1c002844f082a)) (q (w 0x1600089ed1666 0x1e3fa805b01e1 0x23542b285cf00c2 0x7e258888b119e) (w 0x7c017c2910031 0x2a1c59980ad15d6 0x7c27d8894803f 0x22c200fc0050002))))) (q (q (q (q (w 0x7c22784f10606 0x113c1e34005800a 0xc61128314803f 0x39c37582ef05e2) (w 0x322c3a6899d0066 0xab43ca878b1552 0x2bc589814908e2 0x95441382730166)) (q (w 0x2b41fc827b094a 0x12c447d895b0002 0x286400f876f089e 0x14450893712da) (w 0x47200fcce7000b 0x113c1e38001015a 0x2284002876f10fe 0x21fc08e401f803e))) (q (q (w 0xf1c27484fa8087 0x1400f8937112a 0x1427884f4800b 0x2f6c00f8937112a) (w 0x141038000800b 0x161ab83228003 0x79200fc10708bd 0x287a027c94d1752)) (q (w 0x2662030c0c3080a 0x4d2033c67710b2 0x15b453a406b810a 0x124c3ee406d8a3a) (w 0x8440f24073890a 0x19e45d887dc80ef 0xf941ba40798c76 0x14740c2833e80f7)))) (q (q (q (w 0xc9c19189d0810b 0x2961ff843c810f 0xd6c2ae83c9007d 0x30e58d886a8173) (w 0x31e24284030851 0x31e2069c45f0fb9 0xe2c19240db8992 0x3fe22e873081cf)) (q (w 0x26aa080c0d111e9 0x22ea085c5d1068a 0x32c21741199006 0x49e06787c0823b) (w 0xcdc02f858706e9 0x4fe31f83b6825f 0xdc20b1c58714e9 0x17c6588337000a))) (q (q (w 0x1b40b28005810a 0x4409f8bb080db 0x31c1b883bb06be 0x21619b805f025e) (w 0x562063c00b0649 0xf9c00541218242 0x266c027413f87b6 0x52c3f4404f929a)) (q (w 0xf0c2fa41798292 0x252c599895a8337 0x1e743ea8ada8387 0x166c2ca817117a2) (w 0x1acc4ef41eb8c8e 0x31c45b78975036a 0x158c33181eb116e 0x27b449f89fb1136)))))) (q (q (q (q (q (w 0x7ae673895f0a7a 0x1d5c0f9c05709cd 0x256a0fec28504ba 0x258c468892103d6) (w 0xb5c2e341eb8386 0x3044429852f03fe 0x81e33089610e6a 0x26242ca859b15b5)) (q (w 0x8d42c7889a8413 0x8462af89571742 0x194c5cc8c9916fd 0x157c2cd85791296) (w 0xb7425386aa842b 0x112a10ec28917f6 0x2e64253894b0a9e 0x8962cb859b0d56))) (q (q (w 0xb744ba8a49116d 0x267410a821d044a 0x255c10887b31482 0x8462cb8a870cca) (w 0x1e944988171178d 0x141c49f890f12ae 0x27b40fe85890a86 0x163c4a587bb1136)) (q (w 0x157c1a1854f0eae 0x19942238449186e 0x22dc321825d0cc6 0x16642cb8975050a) (w 0x2ccc4a541718326 0x165c2cc855f037e 0x5c416e81930cca 0x150a0dfc21112be)))) (q (q (q (w 0x153c4a58653114a 0x112c1a186650abe 0x165c2cd81bf094e 0x5c416e81930b32) (w 0x1f7a0b8c21112be 0x95445b821d0412 0x8444af8171050e 0x5c6468895b0b2e)) (q (w 0x2e120dfc58d17b5 0x30cc19041fd8bc2 0x24840b881ea8413 0x7ae1638a8882e3) (w 0x8462d385670c09 0x19e41f888990871 0x85648a84030906 0x120c1f8865f0871))) (q (q (w 0x143c66d89270cf2 0x852112c0010906 0xfc433c84390cbe 0x85611284830a1e) (w 0x8964568001115d 0x8b6266834d0889 0x29c41908a250d11 0x4400a800b12b2)) (q (w 0x2fd40008360849b 0x9462638214849f 0x99634686210d1d 0x112c224845b09d9) (w 0x1a7c33b86dc84fb 0x16c3f942998d42 0x41608282da8537 0x9ca155c46506ed))))) (q (q (q (q (w 0x98415682c31032 0x191c2d381ba855f 0x27ec4858bc51122 0x2ccc4868b530b06) (w 0x31a448c86650caa 0x245c1578b971226 0x47a0ddc25518ce 0xe4c143839b170e)) (q (w 0x31a433181bb120e 0x92404041bb84aa 0x5641bc83bd0f3e 0x4b42768a011636) (w 0x69c59c86b3080e 0xe6c08f8c371982 0x2dbc4ba86630192 0x23d2040c255050e))) (q (q (w 0x25d40408acb1282 0x6ec12a885f120e 0x2b2c42f87ce8103 0x2ccc486424984aa) (w 0x217c12488f48573 0xb3e2c1890a8493 0xb4e59d84b1022a 0xb0c23b8abf059d)) (q (w 0x1b0c4898917046a 0x4e416989190d92 0x69c59c890d1122 0xa1c16e81930362) (w 0x92440c839b12ea 0x95413086630cca 0x20604081bb1212 0x2060408a731159)))) (q (q (q (w 0x820ddc2bb0041 0x27ec0404249857a 0x25406581208103 0x1da463f80f102fe) (w 0xdc407c803d12de 0x161c19b8005025e 0x5ac2ac400580be 0x218c1a980f982ce)) (q (w 0xdac61b82088243 0x32020b5c3531996 0xa443c442098afa 0x4c4fd875b0f8a) (w 0x2643f800f0012 0x149c217846104c9 0xf14098400f8652 0x14fa098c44b18c6))) (q (q (w 0x30aa167c54118ae 0xab413242d388ca 0xb5e3158a9885ab 0x181216dc4cf15f5) (w 0x15842e7866b134e 0x12041c542e58b4e 0x11a434542f18916 0xc0e2568c2085ef)) (q (w 0x11221a5c25513f1 0xd6e00483250646 0x15642aa821b0bed 0xd9e2c1892286c3) (w 0x106c55c82d70ee1 0xf5411b860885af 0xdc42c78a268723 0x1d6c191832100be)))))))) (q (q (q (q (w 0x289a1cdc0090526 0xa443ad43ab93f6 0x16c1b643b18756 0xadc0f187c3079a) (w 0x1a0c63483a50eb6 0x17ec19083670546 0x1f0412a86450756 0xdec1c083870736)) (q (w 0xc9c0048323064a 0x19a424887d50f72 0xec43c482550c8a 0x1f741b3875d0b4e) (w 0xc9419083270bf6 0x241bd8381070e 0x78e342839b0f82 0xe941d581d70eb5))) (q (q (w 0x1184214876108de 0xe041c381e3064a 0x78e004832106f6 0xa8e12a8a6d0cc5) (w 0x78c3b18b5b049d 0xe1c1ad83250642 0x1f04004837b0702 0xd2c1b041e38736)) (q (w 0x27dc3c983670366 0x157c2b385650fba 0x1f041d5875b03c6 0xe1c19385fb0736) (w 0xdec1c083230642 0x8520d9c009064a 0xfa41b741e38d8e 0x93e067842c842b)))) (q (w 0xd2e05e80cd0f09 0x2ada1adc0d104e5 0x1ba4134862f0c6a 0xda465243678c92) (w 0x1b4c6630cca 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,8781695141208258961583),(2,69219268278169972659003554),(3,100065490681872),(4,163),(5,119860593524869),(7,940898810617582739228304310309),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(12,1376296),(13,309519165702405850142901272593),(15,75566055071195379099197599),(16,572010483016966175),(18,1613957),(19,126037785274990669888921660),(20,544748932320315260028465684628),(23,1376311),(24,1000352269719145432245032263712),(32,1139534415213011125),(33,1148554256703725716),(34,10671497351),(39,77380587498728999716429986),(41,959381083127947397),(46,262474421489161483201370275844),(48,139102516387987),(51,1153061709319733421),(52,1049447026616762533),(53,8191286718314249969809),(54,1044962122512638121),(56,619027450555899340452879679642),(57,1139547059999383758),(59,860289795288826018),(60,1139548711078764750),(61,1044958822367002760),(62,16644489269),(64,136903426236500),(65,63145550647122476797166260155119796292),(66,76473118415829319271751849),(67,574474000446768720772995268740),(69,1022576255735541137062188507191),(72,2535595865248236584062326535585824),(73,815247201072857245),(75,38388006967746293205024816),(77,62870636653085369849487502),(80,314470925933343354736590716945),(81,7342691439533838475398),(82,103367511432038939214929939),(84,117661972979867),(85,118209647952019),(92,8523413689380193239175),(96,968373436358566035),(97,9372026958370261155984),(99,65894242622850079749456006),(105,619044981234851520566003335322),(106,120960574529669),(109,77380661420846272550281435),(111,3387454591815313466784550318899241),(115,65894242622850078675615876),(124,127558852591779),(127,8215321714056394086118746592215106),(128,1144031415622869154),(129,77075699505508196780597405),(130,76169300279688057769386131),(133,886400735609443500039659511887),(134,2576175538829464527169595507990557),(137,981888633421389970),(138,38387564200851427920691238),(140,9408920403078715703326),(141,6383316631413488566420),(142,120960574849181),(143,122060220457095),(144,127558852304982),(146,14093884491596093440031),(147,7859123705256610938932),(151,125908377272489),(152,67103315809226976193020038),(159,132505782591621),(173,116010624778388),(174,9335097462319832539309),(175,100062001020969),(176,130857387729111),(177,1031448573777354916),(180,77077913330979720920457388),(181,70126220901799928511389858),(184,7181353014),(185,127557309087879),(186,125906363785349),(187,10773132750418941878276),(188,85771571437601),(190,131404391702703),(196,8707908163811694452869),(198,851279296895164548),(199,1026915284316102788),(200,1026919682631049348),(204,108203030288100962167349295),(205,1080995317645107374),(207,262460819745340580137078677510),(214,14430150791),(217,80273342496881),(218,1035923583082487942),(219,1035927981732978822),(221,572010482547023901),(223,16175145185),(224,38387564236863727164506116),(225,876646),(226,279808000370424893023302664236),(233,1769972931565568044),(235,1843241),(237,959367336615452819),(238,132506520756388),(239,9445881522749269713084),(240,14093884498193632993367),(241,1148557008301703387),(242,102266259734690),(244,111225344864161882049978405),(245,20771662175342365051649850820803166237),(247,8855450562615200546977),(248,16644194441),(249,1745029),(251,2535588436701712375976671587041316),(254,8892375605650516467910),(259,77380661434361466257318050),(260,616566985794377865346520776836),(262,111225344864159682556985361),(264,111225787599531549271654441),(265,1044961022799421573),(266,8560212596989648576648),(268,113260906135695),(270,14094280846850437144686),(274,1139528367697461300),(275,67797767502730360792979215978949263392),(278,123709488251087),(279,15975389308679251820561),(291,1139534415078768788),(292,572025878662783007),(294,557138912068617926374031491174),(295,117112082825349),(296,1153060607929049303),(297,262462330902642123870004674578),(306,1711436585126035516),(307,111225344855152483302244369),(310,13577312604388730724400),(318,9371954913972309246110),(319,1148554259388268703),(320,67),(327,136351656091689),(330,170160791926406762045179126039182974386198),(331,14093884489946423287870),(332,76473708756679523212951740),(333,98965240840208),(334,314474553264218049226603929629),(337,76473745587109028571832501),(341,1010196854899879905402200621122),(343,815249397478228029),(347,13577312604388730871825),(348,136903425572948),(359,7261909810680282510471119617310798),(360,1134987379641188476),(361,14020088509751603503195),(362,1711471770639106140),(363,170160459457165872263167716344191502286868),(364,860291444757594268),(365,140202833797333),(367,1819512527802261548),(370,38388006967746293205008432),(376,1013431426489106595),(377,1139547060267884750),(378,860288146021327007),(379,114852565098911131306205244),(380,1148522919883980959),(381,860288145685758111),(385,555399311138960866491448108291436992266271),(386,14093884498193834369118),(389,13245334270803194994789),(390,4686035998007800537158),(395,1384608),(396,125356473729172),(397,124826276857169123925016614),(398,1148518522240155807),(399,77078319244940828349309135),(400,887298196832829572),(401,896305396087570564),(402,950348591616016516),(403,124804368744580),(407,1459221259950268420),(415,8560320698775009263749),(416,1026937276964839556),(420,2040049),(421,963869836059918422),(423,1148545463832297679),(429,117110606307506),(431,1035945575865442438),(432,76775645027646455489872070),(435,309512818362206001125912772628),(436,1139547609218064532),(443,15053020595190753755202),(445,923326993851793540),(447,1819524075560099884),(448,932334193106534532),(450,108203399286036679835312166),(451,986377388634980484),(452,945894393560867997995703713830),(453,119860593524899),(454,8560316187473632854087),(455,8264708851355110244382),(456,111225344855152483302187025),(457,139650259132564),(459,12986944727638820446239),(460,34156139369260889183813649),(464,125359158239381),(467,7342628397935618048132),(468,950348591616041092),(473,3166850113202627106908418604445470220431294481),(475,1139538264443338957),(476,2535563671855448907461402672087084),(485,2576175539736601658792478325252116),(491,9482747966750479745108),(510,29319845722928921511911455),(518,981902380739747986),(524,10537279624),(528,2352999700990719471290939779293204),(539,5192928280801204129447879286063238),(541,13023824702788266934294),(544,140202162667727),(552,314474553190431071833931874359),(553,15503909074),(554,2535588435190149223542019976560672),(563,2535588431865492539137347690135584),(570,309514329740854972839673200669),(573,14093884498193834369086),(580,1711436585126035509),(584,14020088513050473963612),(591,1135030266232471708),(594,139100503318685),(602,126035128817741066922393660),(605,77380661434346622716108958),(608,139102516584605),(618,16711950376),(619,139650191573033),(624,118211393142943),(627,14295302277),(629,2352999702804366491169161411297300),(631,13208440776058035019846),(637,123157516910633),(655,15436906723),(664,8412530547011919970436),(675,886432171443952325678225743910),(681,131404995559591),(696,117110136438931),(718,38552277361872608387087029389998825608),(719,1711436585663037499),(720,26296055177628833498177540),(721,140200014946476),(727,14020088513050675388461),(732,8892375604550803300525),(740,1135039063399170220),(741,633901471333153050184327495884),(753,8892375605650314879142),(760,1144046262788341966),(761,108203214782563847118823462),(763,1144046262788145326),(764,1144045712428351662),(768,14899929235),(787,3383639),(788,1720444882952634419),(795,126035018231867610875183154),(835,14020088509751603454037),(836,1085494518890414276),(840,77682818980671849376399508),(854,1153060608667254963),(869,1040453574143000708),(871,16712015912),(880,1751936540138848260),(885,1823994134176776196),(886,1842008532686258180),(887,117110136324243),(888,126035128795223068785541180),(890,1017933926738911410),(891,3547445),(892,1139534965237235890),(895,118210789040294),(897,1751958533056086060),(899,99516540919941),(900,17181909233),(906,3547421),(909,3547423),(919,1842030525603495980),(920,14942340130748496445506),(921,3416373),(922,103366375415972),(923,2039848),(924,1031424932129906845),(928,126035018123768025208995866),(929,19608222563471558921442954922405707798),(934,3547457),(940,1310760),(943,4259615217133407037068699517697311712884391967),(944,954843394345042004),(945,1134987379439861884),(946,1143994578694602878),(947,1148557009375576286),(951,16644489257),(961,1080944183911415920),(962,963850593599782998),(968,3514721),(972,12148015251),(973,3449189),(974,3481957),(975,16712081637),(977,38388006967746293205008422),(979,3449191),(980,3481959),(983,1008886589873487968),(987,2393604140929220610521119093817382),(988,3481969),(989,1310853),(992,810728206269186100),(993,657604719426961424),(996,132506655137927),(997,9335065928322052685958),(1006,136354073264332),(1013,123705862897680),(1015,14020088513050473963580),(1016,140754200436965),(1030,77380144857964065217847501),(1031,14430150854),(1036,81919253839900),(1044,9297861642867715055701),(1045,8560329705973257527431),(1046,711649014467035166),(1047,2576168112700238546999185020272672),(1050,1148550411634393254),(1051,703187724824897537175839735820),(1056,9335083949869669654692),(1059,9297726534876007923742),(1061,1139534415213011092),(1062,14093884496544566927454),(1063,13245334269153927553118),(1066,1139543212245418148),(1069,314474552895283167754157989920),(1076,77078356133923176916361426),(1079,8560316187477793742984),(1080,2048751176628746425861783922286597),(1081,940942028867007175288410374204),(1084,314470019239010186554421731369),(1088,2039861),(1091,1148518522240204962),(1094,2576175540340953888138649257287712),(1095,107599010140684363347304516),(1099,120960574963781),(1100,125908847075538),(1102,15100797076),(1121,1491011),(1129,1085497268072390852),(1134,86871083065377),(1135,8855473082259450224692),(1136,1139536614907371733),(1137,824258248953725061),(1139,98966516506685),(1142,123709689569415),(1143,9445818456959444811983),(1150,4686035992510107738141),(1151,314470926191642825358326612016),(1153,77380587633858430155210914),(1169,76171182117838041390874820),(1177,105015844151461),(1184,1148522920622260386),(1190,1139514621721690274),(1193,1135033560404377661),(1198,77380661294707545201705119),(1208,76473782579684614330622005),(1209,140202431144134),(1210,12752183477),(1211,14093884498194169839678),(1212,14093884498192558907423),(1213,103367511432038939215175702),(1214,7859128224801036189853),(1217,14020097521899197399100),(1218,3416421),(1219,14093884498194169970750),(1220,3416445),(1221,2393564522011669832017055712854048),(1224,13208765042928458195045),(1226,138003474981012),(1227,77078245444448234050519202),(1230,3383679),(1231,3137917),(1232,1157548814124613768),(1233,15101255887),(1234,107598678099293235598630948),(1236,15100797064),(1237,108203214782563847118823494),(1238,120960574963893),(1241,1535761561820725280),(1247,968365188880334983),(1248,136354877857879),(1249,140200014823583),(1250,17114800369),(1251,140200014921887),(1252,3416405),(1254,1062975421309026473),(1257,1044962122311327910),(1258,14130642861308592652320),(1259,3449173),(1261,123709354033357),(1263,14899929223),(1264,140202162249863),(1265,1720444885033271351),(1266,140202833797255),(1267,314470925933343354736590848032),(1269,1085495068646228104),(1270,2040037),(1271,120960574922900),(1276,1148557008368713906),(1277,2039977),(1278,136349441753140),(1280,9371972910776954716318),(1281,1143996227424780340),(1282,262470492037476332793191841836),(1286,117110606307475),(1287,968383332164452484),(1290,12752183443),(1292,139654620700759),(1293,140202162692255),(1294,87421711712392),(1296,103366375415956),(1297,127557107761288),(1298,8043748802220791185540),(1299,136349240836228),(1300,9445872508950931939516),(1305,125908377288852),(1306,125909182636167),(1307,3514709),(1308,9335178524913900683425),(1312,3383655),(1314,14161469606),(1315,9335052421375286984858),(1316,1376309),(1317,9445872500154973159629),(1318,12148015237),(1320,77380144857964063808397509),(1325,1335350),(1327,3121509),(1329,131957436235919),(1330,117111746961556),(1331,106389051217826614903808017),(1333,2576175541550174941234547688718396),(1335,3121473),(1339,1017933926403367090),(1340,1724912746170286112),(1343,1153061709319880926),(1345,11806488197315359408159),(1347,16980582641),(1348,2535603292888472296343975930331168),(1349,63145550647122476797166260155119534116),(1350,100617461989524),(1354,309521886338924840862032855069),(1355,1139534415213011077),(1358,954862087519248519),(1359,103366241173637),(1361,106390084249006641569767455),(1362,8855464076159572877366),(1363,9445818464106941382829),(1364,314466089824209518745889587232),(1365,1148555905367113890),(1367,3121493),(1368,7708157486397560741648699153154068),(1369,10671521937),(1370,881448370989392170525762625604),(1374,12148039828),(1375,309519165702405850142901403680),(1378,99515734925349),(1379,39881687938962269401209586782764679310),(1381,99517749108884),(1383,16711983273),(1384,1148548761561579679),(1387,12618144956902162473030),(1388,6715317457704702353462),(1389,1711436586065690677),(1390,9408965508355497320607),(1395,887312492832915590),(1398,117659959361622),(1399,10671497352),(1400,138549740404789),(1401,117659019165749),(1402,14093884491596093440062),(1403,1720444885033213983),(1405,14899929301),(1406,14093884491596093464607),(1408,11806425148020893155345),(1410,100067638149161),(1411,9298019300196190748820),(1412,314474553079800153585719427120),(1414,118211795779732),(1415,127008694296791),(1416,1153060604975915181),(1418,102763306749625409193877524),(1419,2150128559605231334346751075393563),(1420,3137895),(1421,139650795937950),(1422,123709756727494),(1423,14765695109),(1426,314474552157359355011298205716),(1427,314470925933311828438882189343),(1430,1144046262788087982),(1431,943345977527269471525785878569),(1432,136353804632183),(1433,2040039),(1434,215421516141055859897210675204),(1435,1153061707239055519),(1436,11208491143),(1438,99517749002373),(1442,10738704517),(1445,114362497957957),(1447,68916594074382001775976583),(1450,1117016417277452433),(1451,841874186793267153692955156562),(1452,1044962122310688903),(1453,117112082825397),(1454,124807187701924),(1455,1843360),(1456,124806717800596),(1458,140202833797318),(1459,127005875388551),(1460,62870636594538024132477063),(1462,1144019321397559454),(1463,12282405039),(1464,1135011021691650204),(1465,1044962121102721159),(1466,114852565098911130903347229),(1468,140202833797330),(1470,123615801299341883471872004),(1471,12282282047),(1472,12281438247),(1473,123314603042287727034376258),(1476,959382179284066437),(1479,1135007172124975158),(1480,38388006850629059836379167),(1481,140200014946463),(1483,16712081633),(1484,14093884496544566927422),(1485,1139540462862303411),(1486,16846086342),(1487,14295670944),(1489,2576175540340474259280834415018016),(1490,1117018059497611305),(1491,9408956492909435797708),(1494,936862535100989575),(1496,139102516822221),(1497,1117015317564457119),(1498,886440029462144621684131168357),(1500,136349979156614),(1502,85839230736736790065160218),(1503,1212456),(1504,1071984270166646950),(1505,14020097521898996146236),(1507,1032479775865302696979031826468),(1508,1711436585662906427),(1509,9371954918371362455710),(1513,1148557009375445182),(1514,262463237744553761983627837444),(1515,77380661380308928101482672),(1516,107598678076773038438522948),(1517,1843368),(1518,14295392392),(1519,1148550411634622679),(1520,8228216230858358964254),(1523,108312969494662),(1525,631425591586668718407550746814),(1527,14093884494345342009403),(1529,15100780692),(1531,117110270763172),(1533,122060220588198),(1534,1117010918779699359),(1535,15100879007),(1537,1044962121573073032),(1538,1085494518219407496),(1539,136355616866513),(1541,2576175539736011349473519827648544),(1542,127557309087889),(1548,9297978721614351212598),(1549,127008023134343),(1551,4868370109736605151514842136567954),(1553,13614134027244725207072),(1554,2292179711696774801765023678332960),(1555,118211795656837),(1556,1044949476517675141),(1558,15503966423),(1559,8560316187477793636484),(1560,1085495066833854599),(1561,127557309087877),(1562,1031427681043259561),(1564,2352999702804366491168061698342932),(1565,77380661420845722727334094),(1567,106390084249006641502658592),(1571,9445881522748665798861),(1573,1153054010859307228),(1575,1144052860529279200),(1580,100617462030471),(1581,1148550411634622662),(1587,16980582625),(1588,17114800353),(1592,12282405030),(1596,9445881521099398504670),(1598,100617260630151),(1599,1310855),(1601,1384596),(1602,100617260531847),(1603,127005875413161),(1605,2393564522011669832017055712542742),(1607,14430126287),(1610,117112082899092),(1615,9335137996365948010660),(1616,70126220951324678992216199),(1620,139102651064525),(1621,139102516822173),(1622,1153060607593439420),(1624,15369674899),(1625,125908847075509),(1626,77380144857966262831538351),(1630,1071984270166909094),(1631,2040033),(1632,118209782030471),(1633,9371954918370355814558),(1634,13577312605488242360361),(1637,15503909011),(1639,120960709206173),(1640,292183169117072673797705031702),(1641,968387732627292295),(1643,120960709206197),(1644,118209782284435),(1645,14899962071),(1646,12282282131),(1647,70126147096801536703266948),(1648,1085495068646211720),(1651,17114833145)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753261 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16241cdc50b0db5 0xd6c3218665135a 0xe963318369173e 0x2cf428583490db5) (w 0x9ac33183690a62 0xe6c077426b874a 0xda413586650afa 0x1a4332426b8cc6)) (q (w 0xe940fd826b085e 0x230448c8a0313f6 0x9ae239850080d3 0x25b20fec35903f9) (w 0x136c66d406980d2 0x29244fd896c86b3 0xe6e31787ee86d3 0x1fc2034c36900d1))) (q (q (w 0x131c66d43698daa 0x1f541cd8268874b 0x26943d0879d0dee 0x1a221cdc5a70c96) (w 0xce412743ab86a6 0xce6243842a849f 0xec620280c50855 0xed66738c691271)) (q (w 0x12821e0c6cd17ad 0x302a1e2c3790706 0xef41fb43c78962 0x28941a6800a8793) (w 0x157c33288bc87e7 0x11dc40c842a87ff 0x11ea209c40f08c2 0x267c248441d933e)))) (q (q (q (w 0xee2216c66b12f2 0xc2c27744358baa 0x101412e86908873 0x13414887c1114e) (w 0x14f428f80f100ae 0x222221ec6630a42 0x22fc21e844393f6 0x116e1748114887b)) (q (w 0x10f422ecb331169 0x118e67388be887b 0x110c43c86ff114d 0x64c3d384ef0686) (w 0x237c09281150fc2 0x89454388bb116a 0xbbc25b88bf081e 0x11a659984631182))) (q (q (w 0x11a623489ed1165 0x64c14282dd0229 0x112437f84a70c86 0xf54662446d8896) (w 0x29040a787b30fe6 0xd0c1b284ef01e6 0x22d446f88b308da 0x199459989ed114e)) (q (w 0x22ec1ff88c10522 0x103c1128a8708c6 0x110c2348831117e 0x89463388b0844b) (w 0xfcc2244225917e 0x10046548afb09b6 0xdfc1e780fe87ff 0x16a42d586070fc6))))) (q (q (q (q (w 0x17cc3db87b30f52 0x12c4329831b022a 0xc1a07fc51b0b9e 0xa940a7803f00fe) (w 0xa2414380f30f82 0x14c21e829b017e 0x1f843d384ef0686 0xf341ea87f315ea)) (q (w 0x3fc0c98b7f11fe 0x160c45988a9116e 0x12c414888a70cca 0x2ccc45a85cf0aca) (w 0x22b445f8c671162 0x23044448235044a 0x1e9c4c8405388c6 0x20c457e87e108da))) (q (q (w 0x22cc582885107fe 0x22ec02988af13da 0x2ccc45888b5150e 0x230445f888918ce) (w 0x27ec11288ad08c6 0x11bc32484ea80a7 0x89653c897681ff 0x1112152c5b711a5)) (q (w 0x8a439743078802 0x16e02d84188453 0x112a08ec11d1021 0xf54533437f894e) (w 0xffe0ac80f2879f 0x112a20cc6430899 0x86c2ac443d87e6 0x17dc1a9851d0ada)))) (q (q (q (w 0x15c1d444458be2 0x11361bc8cc28753 0x118e2f284df0ecd 0x2e220fec56b03f9) (w 0xd8c5864469819e 0x112401c87c1017e 0x3c21b1c40108d2 0xd8c0d68bdd024e)) (q (w 0x10a4051845e824f 0x2bd45c083888147 0xd8e33e8c3a835b 0x29fa1c4c6c5188d) (w 0x19dc35e8903043e 0x7aa234c6c508bf 0x7ae33584770c96 0x11b64c2898910e5))) (q (q (w 0x168c05e81871519 0x49458c84ee88f3 0xa7c0fa807688ff 0x12660a48a9480ef) (w 0x20aa169c64705a5 0x80c13844ab86ae 0x29da256c1870a6a 0x87c145440b8816)) (q (w 0x2882001c1af0006 0x29e0538975053e 0x29c32282a912e9 0x792053c2550a3a) (w 0x95428e81af095a 0x4e63880a70026 0x61c29a820304ed 0xd840d88380814f)))))) (q (q (q (q (q (w 0x147410983a70ab2 0x1eba101c01304aa 0x1e143b18765061a 0x14741098b670ec2) (w 0x12aa10fc01304aa 0xc84299429f8a3a 0x84c101829f0b6a 0x80e009851d0012)) (q (w 0x84c513421f843e 0x87c1a185590362 0xc8a10fc0130a3a 0x15540b381b10426) (w 0xa7e009851d0aae 0x2504054894d00e1 0x80c4fc86770bda 0xa7c12a851d02ba))) (q (q (w 0x14d42558be680e3 0x10341be85c91246 0x95428e8aab0c8a 0xa7c2ef80710026) (w 0xb4255832080e3 0x14740c380a70a6e 0x3282054c01304aa 0x57612a851d0362)) (q (w 0x18343308bdb043d 0xe0419083610a66 0x14740ae80870646 0x2a4038829f0026) (w 0x954001851d0426 0xcfc19040718012 0xc8c0c580878a6e 0x14742ab85550362)))) (q (q (q (w 0x57603880090026 0x62c0d9c1b30f05 0x109429b4087810e 0x25043228187014e) (w 0xc1458b2d0d6a 0x147404381b10ab2 0x1c4004801304aa 0x183c1b5400382ba)) (q (w 0x84c19b83230a66 0x240ae80030956 0xe009851d00e2 0x1722038c35d1055) (w 0x14d400582cd0bc2 0xb45f3833d04ee 0x114a043c51d0642 0x21c29b818b064a))) (q (q (w 0x6bc05481e50dea 0x9542ac855501f2 0x147400180710026 0x1be2001c00306a6) (w 0x124c34f4013880e 0x5d45b381b280e3 0xe001856b04aa 0x95456588870725)) (q (w 0xe4c05e8002810f 0x2102001c00308f2 0x449340a7830e 0x96c49940a9922a) (w 0x4065c9810081f3 0xc840d9857306e1 0xf9c1ba415d8646 0x15fc29a418b8662))))) (q (q (q (q (w 0x1b1c22f41af8b6a 0x84e53789828407 0x78a10fc4d115f5 0x197405241e38992) (w 0x1b62c3806c814b 0x1a1a027c165009d 0x196408541658c92 0x81e36182068217)) (q (w 0x21214fc00912b9 0xe2c126406d80da 0x59e0b3816a810b 0x21a07fc44f01fd) (w 0x4ec1d94087957a 0x5ae32482d68277 0x2f6a126c15516bd 0xccc15242a997fe))) (q (q (w 0x1b3433e80da854b 0xb5e52885ca81b7 0x18e4555820f0aad 0xc9600581b2861b) (w 0x7f458783330109 0x2162fd853d0756 0x80a0fec1d516e1 0xa3459a4203899e)) (q (w 0x1e344e48417003a 0xfe461f8c391916 0x1242198c46f089e 0xcec29b433d8cd6) (w 0x15b44e9433f8ada 0x154c18e435d8a3a 0x18ec321844b15ba 0x145218ec4e3088e)))) (q (q (q (w 0x228a1b0c513073a 0x22621c5c1d713f6 0x25aa1d5c4030902 0x2f43b143b38716) (w 0xa444514425819a 0x856199821488bf 0x1d0a168c05705a1 0x11e632e834701ca)) (q (w 0x30e2255c34912d5 0x21c05680c91052 0x2364029844f07f2 0x50c259896b08be) (w 0x193442383b31272 0x25ac5788583128e 0x198c4b5445f88be 0x12ac22f86a30db6))) (q (q (w 0x27ec4b586650766 0xd4c60643b392d6 0x100c24089ac88bf 0x320c2b882d08957) (w 0xe9a168c0d101e2 0x12b612a80cd017a 0x2de225cc9fb12d5 0xa4446c44c98812)) (q (w 0x3bc07984251982 0xecc49484b91146 0x2802212c2d1122e 0x4b435986db0f3e) (w 0x21c25689750896 0xe2c331829111b2 0xecc494888312d6 0x12e445182d1122e))))))) (q (q (q (q (q (q (w 0xd441b942d1884a 0xab40b681f6884b 0x7de2d3827304ea 0x12a41bb8b8304d5) (w 0x3d2113c227095e 0x146c22e426b8196 0x18940e285f288bb 0x2f240b781bd0656)) (q (w 0x29045ec82d30922 0x1ecc4c28989178e 0x169c32385670f6a 0x2c5c5de449188de) (w 0x22bc18e883101e2 0xdb41a185450cb2 0x2f640b781bd0652 0x1c54520879b134a))) (q (q (w 0x9943ec87cd0fa6 0x16c40888e70292 0xf443f9829b1182 0x173c2e985d1079a) (w 0x1244108860904ce 0x159c45488b708de 0x22c402985a70c8e 0xa44453823517b6)) (q (w 0x6e459988b508ba 0xd0c5a58bd8863b 0x9943e98b2f0f36 0x16c40888e708ee) (w 0x99c1e687f30536 0x169c32385670c12 0x8d45ed88b100a6 0x22b409388af0cb2)))) (q (q (q (w 0x2ccc45a81b9063a 0x89c2198c248537 0x2814397831307a2 0x472113cbc904ca) (w 0x174c113846108ee 0x6f419485f30a8a 0x2f64169810b02de 0x26245208791134a)) (q (w 0x1ed43d987bd130a 0x49c45786590536 0x22a445b831d115a 0x14c2d386470ace) (w 0x6e411a8bdb1162 0x22f459988b508ba 0x14e45d85831166 0x99208ec3c30b95))) (q (q (w 0x16240294127955e 0xde41c1849a80a7 0x110c0298664837b 0x12cc21d839680a7) (w 0xa6e1a1837e844f 0xd8a029c0531179 0x15ac2dc42d38706 0x1b4c525431d8a3a)) (q (w 0xf0e26f8ba686c7 0x91c54b80bf0365 0xecc48b42478802 0x136416944339252) (w 0x106e237841a85a7 0x3fa21dc66b14d5 0xcc5ea44438962 0x20bc16282b50416))))) (q (q (q (q (w 0x223464580b1016e 0x1954554866b078e 0xfe432884b10886 0x136466d420b88de) (w 0xb1624589ee856b 0x31fc0d943c781a2 0x2c3222eca4d0f32 0x33640d9449195ce)) (q (w 0xc5e63f83170f76 0x12e62b983531865 0x482265c0370511 0x102c00a41218ae6) (w 0x13a61c589388817 0x246a275ca150365 0xb0439744ed8002 0x25ec01981c08583))) (q (q (w 0x12c432a8ad703c2 0x51c0f54033889e 0x78632483ca8383 0x191c4c289891515) (w 0x191c48541eb8b4e 0x8d410843cb8c92 0xfe4227841a8423 0x106e00083b30c92)) (q (w 0x31612c80c504ed 0x191c4c289890105 0x7401940838b4e 0x26744eb80a5082e) (w 0x19243e687d30c4e 0x113c0f083f908de 0xc4c198401d8962 0x9ec46184b108a2)))) (q (q (q (w 0xce23786490cba 0x14a052c4ed1211 0x7419e41e18922 0x100c19c401d88de) (w 0x11b400781ea8627 0x2dca007c9890b4e 0x9cc02941eb96b2 0x2f1c562826484e7)) (q (w 0xcc623785a71312 0x31a19cc1490841 0x31e1f283d911da 0x206a073c00b01cd) (w 0x4419244218586 0x440734325802a 0x1214249832481cf 0x97e12f840a8923))) (q (q (w 0x2f0a205c3e50649 0xc1618284ed933e 0x1092278c2391505 0x105a212c32511da) (w 0x105e1fc844f08de 0x62206ac49701a9 0x28c215418983f2 0x7a051c679090a)) (q (w 0x8b200fc40709b6 0x158444744078802 0x13d60658a6489b7 0x1aa27bca9f00a5) (w 0xd34270406b89ca 0x13962b98cbc89c3 0x14aa27cc34d19a5 0x14a0f4c5ab03d2)))))) (q (q (q (q (q (w 0xfac1b140d781ae 0x179c65a86ba86c7 0x7de0fb805289fb 0x14a064c0c900a5) (w 0x16b422a44ff92ea 0x964029450187a2 0x119e233898a84b3 0x119633684651511)) (q (w 0xf4e2d883d308a9 0x19243ba87d91561 0x140c38a81108a07 0x5ec029450588fa) (w 0x9c6138805282f7 0x14a13ac27500a5 0x9dc02940d181a2 0x9e613c805284ef))) (q (q (w 0x14a05ec0bd00a5 0x36402940cd819a 0x6060c0805281b3 0x14a12ac25500a5) (w 0xb2c029425784ae 0xb3616680528597 0x14a0c1c18300a5 0x9840c84187830e)) (q (w 0x9be13780528323 0x14a283c9ad00a5 0x2e4c02945098e6a 0x14365ad80528a17) (w 0x14a289cb1100a5 0x2c1c02945179596 0x14864a680528a33 0x14a1c9c39300a5)))) (q (q (q (w 0x2dbc029452396ae 0x14a65ae80528a4f 0x14a296cb6100a5 0x238c02940c18182) (w 0x14c64be80528a5f 0x14a299ca0100a5 0x1ce402945379966 0x150657380528a7f)) (q (w 0x14a055c0ab00a5 0xc6402940418082 0x150e37780528633 0x14a2a2c26119bd) (w 0x335c0294549984e 0x15363cc80528a97 0x2a722a7c70700a5 0x5d4029455184c2))) (q (q (w 0x1296252805282eb 0x14a2a9c5a300a5 0x12ec029455798e2 0x5a60b480528977) (w 0x14a2accc8700a5 0x30d402941038206 0xa601480528ad3 0x14a049c09300a5)) (q (w 0x10c02944c18982 0xb6613082d88087 0x14a027c04f00a5 0x81c02942af855e) (w 0x8261308208840f 0x14a1adc35b00a5 0x9840c643b18762 0x98662c8052831b))))) (q (q (q (q (w 0x14a2b7ca0d00a5 0x21c02942a38546 0x4060808052810f 0x14a053c0a700a5) (w 0x12ac02940038006 0xb4616880528957 0x14a0adc15b00a5 0x2fdc02944ad895a)) (q (w 0x117622e80528ae3 0x14a1a5c34b00a5 0xf1c02940c5818a 0xc7618e8052878f) (w 0x2452029c33100a5 0x1341a542b98572 0x3ba198c0ef01e6 0x147419f434b8aa2))) (q (q (w 0x2ce40e381b4867f 0x9ca0e3c0f3050e 0x95c32245778c86 0xf6420545798cfe) (w 0x2814195808287b3 0x169c4c481650772 0x95c16582768107 0x42622c810882cb)) (q (w 0xc6a13bc6250709 0xacc16042cb8962 0xc6e23985008583 0xe1616186490d15) (w 0x14e21dcc4010881 0x10bc31f80cf031a 0x18b424c418d8852 0x10044ed440b8c46)))) (q (q (q (w 0x268c58e8010885f 0x24214832106aa 0x10bc2008b1f017e 0x1d7a214c4010856) (w 0x101c00a442f8cd6 0x1106214848b0902 0x1204200822d0649 0xdaa24cc4290916)) (q (w 0x2c1918321037e 0xfc4203801105e2 0x120424584410932 0x123c1f941bf8852) (w 0x136435c42f18906 0x41d943218cfa 0x101e22281608767 0x2dd2214c1570a9d))) (q (q (w 0x3b2220c649058e 0x107456d4481809a 0xa1c144825505ba 0x19ac18585f30326) (w 0xc2e2d386530b9e 0x249a20ec4ed08f5 0x84c18a4499997e 0x13b64fd89268427)) (q (w 0x173c1ea823711fd 0xa4444945018aca 0x27b4299453989da 0x13b4351812315e6) (w 0x14e44648533924e 0x232457982068a9f 0x249c4958863005e 0x81e494854f09da)))))))) (q (q (q (q (q (q (q (w 0x23222a7c4ed15e5 0x344276802f010e 0x108416e8abe805f 0x9540fb80c9050a) (w 0x2ccc48f85391192 0x19242768893046a 0x153c017890708de 0x246c1038139124e)) (q (w 0x27b4493402f8932 0x2492017c02f123a 0xbe493802f138a 0x2bb401785331255) (w 0x2924285402f89da 0x2324017883909da 0xb7427f42078a72 0x24ac3298a49044a))) (q (q (w 0x247c29c88c9040e 0x8cc09c89271666 0x13b4449814f0ff6 0xbc41c814d0842) (w 0xb743248212840f 0x292408084ff120e 0x1fec119813910c6 0x10842768893029e)) (q (w 0x246c0a6881b08ee 0x40601788390932 0x1b24531821b158d 0x18f412d825d0d82) (w 0x271c17f89c3166e 0x249c59981011256 0x81c253802f1072 0x37a080c4ed15da)))) (q (q (q (w 0x157c48e83d50b9e 0x19944f68925050e 0x126448d8a8704aa 0x53c3fd84ed1126) (w 0x24ac329802f1072 0x247c080892919ce 0x13b457689271666 0x153c19884ed1492)) (q (w 0x37e12c8272805f 0x3c2080c0cb1465 0x32c400483a901a2 0x1282103c12f1492) (w 0xe7c2e44213873a 0x27ec4e6817f180e 0x100c31f833702c6 0x2a0b1ca49040e))) (q (q (w 0xeec073421b8776 0x161c4e68371073e 0xea4201863f066e 0x8961038cb10012) (w 0xdc42a283b70435 0x634038421b8c7e 0x18ec0738491073e 0x63434f40718806)) (q (w 0x12c46118606831b 0x108c07843318b9e 0xcc20c6c63b031a 0x201c4138147046e) (w 0x228449b896712a2 0xa2c46b4147805e 0xa5c0c9819705ba 0x267432185cf0596))))) (q (q (q (q (w 0x25b44cb828e832f 0x8dc30487b3032e 0x24dc4b38951100e 0x16942e1802f1142) (w 0xefc1ee83bd031a 0x160c2bf856d00e2 0xcdc0b1821b0abe 0xf341d484010c76)) (q (w 0x100c0048207018e 0x1dba038c2251962 0x125c0a3896d132e 0x29e4508461014e) (w 0x52c35c833112d9 0x11841e680a70dbe 0x8dc4a88937005e 0x15b44508967100e))) (q (q (w 0xeec1de83710abe 0x39c1ed83bf07ba 0x1c429b839d13da 0xea410380c7044a) (w 0x18ec31f84030802 0x1c665883370012 0x122c4768bad0649 0x13444c83370756)) (q (w 0x1c41278cb10366 0x31e1ee8bac814f 0xdb424884570425 0x1341aa84f90896) (w 0x3cc04a81ce828f 0xf141ce803d07ee 0x161c036812f06e2 0x6cc0538147009a)))) (q (q (q (w 0x40444c824f1962 0x1432036c33700e2 0x1b419b80711492 0xdac026832280db) (w 0x17c104410186ea 0xc8c513832706e2 0xcdc2868cb10012 0x1b42bf8071049e)) (q (w 0x51e3cf806c825f 0x51c524800500f9 0x4bc026837106aa 0x15fc08083f10a1a) (w 0xcdc6588071049e 0x39a002c06d0012 0x31a036c4050806 0x275409240498092))) (q (q (w 0x31e1ec850e80e3 0xe1201ac035033d 0x1d5416740e788fa 0x2fbc35381d30c56) (w 0x23f41d941018ca6 0x4be044803e824b 0x20a019c0330765 0x1f7c11582310566)) (q (w 0x1b1c0f180c68107 0x123c51440c7899e 0x58e26387dc828f 0x13ba0c6c0d1010d) (w 0x267c57b4197909e 0x9dc5cc419f9786 0x74e2e78a41133a 0x620f1c1930229)))))) (q (q (q (q (q (w 0x19b417b42078ad2 0x84e60c88c68413 0x127210dcad9118d 0x62112c3790706) (w 0xe7c1b641d183a2 0x1904139422b8746 0x1574110808c846f 0x6201fc03f0172)) (q (w 0x96413a408d8306 0x4840d940b9817a 0x1534513412182ba 0x2f406f415d98fe) (w 0xe42bb844881bf 0x2cc5be403981e2 0x60e20b83b28167 0x992110cacf0031))) (q (q (w 0x20448a424f94be 0x12e025801884b3 0x2fca145c66b0881 0x11dc132428f8196) (w 0x73400c4297858e 0x124c2428010839b 0x10c466581208567 0x32a405183f28243)) (q (w 0x21a051c3550802 0x4e407942cb8192 0x33429742cf80b2 0x1f0c0a0882c85ef) (w 0xdae05e8086866f 0x98428582f7066e 0x2ce40da4261859e 0x98409c85270aae)))) (q (q (q (w 0x1ebc0a4801684c3 0x5240a1880a859f 0xe3c09e881c85ef 0x5041c7433785ee) (w 0xe7404d88dd0ffa 0x6f422c82190936 0x24c01489330236 0xcdc25280c90a62)) (q (w 0x1a8c09c825504f6 0x24293850b0ab2 0x154c0ec84ff0aae 0x4f4416402984c2) (w 0x5e06680bd002e 0x9842ac8bdb0051 0x26e09c80ee8053 0x95404d8c7d002d))) (q (q (w 0xb0c59240178272 0x46e09c8c7e8137 0xe041c38b970fb9 0x33405e837b0366) (w 0x5c08d889d0012 0x51440e40178596 0x149c04981790ffa 0x33407580510046)) (q (w 0x8e00b80090272 0xb3a028c0290725 0x14405e8045808a 0xb2c40e81450ffa) (w 0x14601180171076 0x2f417b804502f1 0xe4c01180170192 0xe4a011c02900a2))))) (q (q (q (q (w 0x4f40a1881d0192 0x5e01480170046 0x77a011c6d3028d 0x137c19240298cee) (w 0x163400c404589b2 0x46e1f883d880a3 0x42a00fc681003d 0x110c1d9410b8ac2)) (q (w 0x5e626f8c2c828f 0xeca0dec6490411 0x3fc1d941df987e 0x7600e83b281ff) (w 0x2faa104c0090d95 0xaf415742619666 0x6760ce8478855f 0x27f20a0c14109e1))) (q (q (w 0x82c1d942cb8a46 0xb3e2b0830a8417 0x221a0fbc64703ed 0x6213dc27b14b6) (w 0x8fc00c42f78b16 0x9061208018847f 0x620bdc17b0031 0x160400c430b8b0a)) (q (w 0xdee2c38018866f 0x621c0c5750031 0x91400c43858af6 0x8f611e8018848b) (w 0x6211dc23b0031 0x17c00c405980b2 0x15602a801880bf 0x62023c0470031)))) (q (q (q (w 0x68400c41818302 0x68e0d180188343 0x620d2c1a50031 0x6a400c41ab8356) (w 0x5fe0bf80188353 0x620c2c1850031 0x72c00c41a7834e 0x7260e480188397)) (q (w 0x6d200cc1cf0031 0x6e40c741b58372 0x6e60dc8590831f 0xdc20e7c653085d) (w 0x3a40e8437180be 0xbde17b866081d3 0x11421c3c25506b5 0x1994513439f8586))) (q (q (w 0xe8e0d98a270b12 0x177c00483230aa9 0xe043b283270366 0x17c0e641b38366) (w 0xc9e0d383a28647 0xeae120823d03c9 0xe0c1bc887f0879 0xe0e237848886f3)) (q (w 0x2ee41aa81a70dfd 0xcba1aac05f01e2 0x62197c5ad0b4e 0xe6c2af89510352) (w 0x192c31982630a56 0x1441b942638b4e 0x13340b1439b80be 0xede05d83a282c7))))))) (q (q (q (q (q (q (w 0xeda1ddc05901e5 0x1eec07980ef1982 0x7ac61983a2876f 0x15b428e8445077e) (w 0x6d20b0c35302c2 0x97466e828505fa 0x17c02683a31996 0x6d20f5c0f100ae)) (q (w 0x149c35983bd93be 0x2ccc149855709fe 0x232a1dfc6630e6e 0x19943678291010e) (w 0x24dc44089370192 0x101464283a2878b 0x6d414143d98c86 0xe1c642851903fa))) (q (q (w 0x1b0c14888cb04aa 0x24dc0688b330cc6 0x24da0fec3c50526 0xa441c742839666) (w 0x4f458b810e871f 0x5bc2e9838f07e7 0x844136832b082a 0x1e6c3dc84db0a56)) (q (w 0x1f643e987d50e2a 0x24b428d85a704ca 0x11f4161823513da 0xed449a855f0c92) (w 0x24dc14989c50cca 0x7f44848283125e 0x2074351893111ca 0x6ac2ad41fd878a)))) (q (q (q (w 0x1cdc49b421186ae 0x3bc02c8158871f 0x15427343b581e2 0xfde1f78098878b) (w 0x151a0fec1fd071d 0x6b410e84a70326 0x6b62e78a41133a 0x87622981a91489)) (q (w 0xa1c00c825b0755 0x100e4408936871f 0x1016066818104f1 0x64c08f84a70229) (w 0x149c2ab82dd036a 0x29220bcb3309fe 0x1b6c4968417031a 0x24bc33189ed0e6e))) (q (q (w 0x7f449d85fb1666 0x105e148873683fb 0x100c49b81fd1196 0x7f41a4893483fb) (w 0x85c0da41fd926e 0x1ebc12e8cdd050a 0x136599804d00ae 0x15e0e881b70399)) (q (w 0xa2414380f90031 0xa240d081e481f3 0x6de443894104b6 0xc9a10bc24103a1) (w 0x100e4e389c304ba 0x24e405282930319 0x24ec14888cb059e 0x29649a8b33125e))))) (q (q (q (q (w 0xb0c23e81271629 0x324484881d07f2 0x24e414985a701a2 0x3c405680a519ce) (w 0x16242c18935125a 0x1cdc21881fd0cca 0x29402684fa814b 0x69c2ab404d8e6e)) (q (w 0x49e2928264814b 0x732026c04d126d 0x69c02580f981f2 0x14841ce84fc859f) (w 0x19dc2dd80290d32 0x1442ef82108053 0x7940bd81d08423 0x178a1cec1a3006e))) (q (q (w 0xe8a210c381034a 0x2e0058011002a 0x23ba008c48f0906 0xbc45b24015899a) (w 0x14ea063c009018e 0x128a178c337011a 0x283c6708335056a 0xfc4028839b00be)) (q (w 0x2032211c1550992 0x2a9c186442f8ad6 0x72a1e0c5df0782 0xf7c005439d873a) (w 0x110602a83a2887b 0x7fc0e844438096 0x97422141f983f2 0x69c02381c8888b)))) (q (q (q (w 0x1146026891a808f 0x74222bc17b0125 0x59411e839d0882 0x2e419b80c90126) (w 0x16b40e24093811a 0x40e22b810282cb 0x71627082b50015 0x42106c2390419)) (q (w 0x108c28a401188c6 0x1b34625801107e2 0x2ec1934011899e 0xbfc0758289168a) (w 0x1d6205dc14d00be 0x5ec10b432782aa 0xcae1958ab4842f 0x15a049c0090125))) (q (q (w 0x2a01ec1cd007a 0xcec090442389b2 0xd4c1c2805f06e2 0xcfa1aec35d0356) (w 0x288c1924371830a 0xe1402f897302f2 0xd4c5b2417986a6 0x4844b9813e864b)) (q (w 0x8441c0805f02ce 0x18fc1a985df09ca 0x6a45e0412197be 0x2a09fc5df0702) (w 0x118c36280290642 0x95e12b82708643 0xe0411e81a50031 0x79412f81b28883)))))) (q (q (q (q (q (w 0xa9419f8421069e 0x1a8c28e831d011a 0x8220d9c2110702 0x5f44cb42098852) (w 0x10620bec1d505fa 0x5f414286c10336 0x1374005417d8c7a 0x108a035c06b053e)) (q (w 0x1b145e984630052 0x8461fa845e8337 0x1b3406d842f0015 0xe40f0425f8bbe) (w 0xe62a580d10d2a 0x32a402280a3060d 0x2f7450740458012 0x100402f81f30892))) (q (q (w 0x240be828483c3 0xdec0c281d082fb 0x33c1d1429f80aa 0xa960d48288819f) (w 0xbf620080d11929 0x62e028805f0315 0xc1e46b8ce711b5 0x259a18ec73706a9)) (q (w 0x1cdc03e433f8e6e 0xc7403e434f863a 0x11a41c483c2863b 0x28c5fe43558012) (w 0x6ec4228ca91766 0x24413835512da 0x28c022896c8147 0x2bec6548bb2808b)))) (q (q (q (w 0x209c02281bb108a 0x11844138471122a 0x10aa022c737069e 0x245420088270196) (w 0x1144b5846f08ee 0xc2c330404588c2 0x11639b80448147 0xbec0f2825b0509)) (q (w 0xa4c02242fb8012 0x201c3da82b6808b 0x12045a283a28617 0xf841f6800a869f) (w 0xd0c23f894486ab 0x203c42288e1094e 0x25b4200821f088e 0x1f210fc96705b6))) (q (q (w 0x220449b8155076e 0x2c6c16c4155808a 0x94400a800a85b3 0x1f200ac6d306c6) (w 0xb642dd86ad050a 0x1b4c26881630046 0x254200ac6a3002a 0x10041238c1b043e)) (q (w 0x58e0ab83ba8047 0x5b422180c30391 0x18a4134828919ba 0x25444ce87330352) (w 0x50405087450e8e 0x235c0eb8163100e 0x8c48a8651051a 0x129c4b386a30576))))) (q (q (q (q (w 0x134442282ef027a 0x2d442589148047 0x2bec48a421f815a 0x3a42af81d2848f) (w 0x2c0401580c30e8a 0xb7407889a912a2 0x64c0d487bb100e 0xe9c0b182850886)) (q (w 0x180432181d717f6 0xaec14688d7088e 0x2422589670d46 0x201c1d28b548057) (w 0xac09c81450a22 0x118400a821f0046 0x220449b8155104e 0x6fc49b40c3808a))) (q (q (w 0x25ac23e8915008a 0x22040aa88270186 0x3a600482028187 0x3a44b5847d048d) (w 0x209c061896d099e 0x114440893702aa 0x1b3c333404588c2 0x3a6152817c8187)) (q (w 0x2a0aac5d70869 0x2a0e9c495090e 0xe94005420386b2 0x6242e4421f9346) (w 0x6261bd829f0a76 0x2aaa0f2c00903c9 0x2429042478012 0xa7e00487ca84a3)))) (q (q (q (w 0xea2152c00905f1 0x2403b42d98012 0xb6e00483a680ef 0x12b217cc0090619) (w 0x24507430d8012 0x46004801086c7 0x40a014c0090051 0x241c741038012)) (q (w 0xe3e00483aa8713 0xf021cec0090739 0x240db43a58012 0xc860048320836f) (w 0x66a0d9c0090365 0x240f0419b8012 0x78612180988013 0x1eca121c0bf0885))) (q (q (w 0x1ecc10643a7835a 0x6b632985cf035a 0x5fe0fc817f0a75 0x25140d0833305f6) (w 0x6b42af856101f2 0xd640a787dd100e 0x17c0dd884509c2 0x138c17f817c8667)) (q (w 0xde626f837882fb 0x23c03783e90131 0x56411f83790fba 0x6dc15a81d502fa) (w 0x3c42a8833312da 0x259c02f83170012 0x24dc14688d712a2 0x2112004c293104e))))))))) (q (q (q (q (q (q (q (q (w 0x288c4b681bb17fa 0xd4c02f838502f2 0x209c49b80090526 0x194c1d386068013) (w 0x4e4015408f8b9e 0x8e01182f30a22 0x129c422815106c1 0x26745cc884d05de)) (q (w 0x1b5c145866b0f9a 0x259c351802312d6 0xb7400d4023816a 0x55c0748945100e) (w 0x259c079837b0272 0xdd4063896b099e 0xcd41f28b7905b2 0x87c4f284c90746))) (q (q (w 0x2544011896d0526 0xaec0df8915008a 0x8e10f83e51346 0x235c01181d70439) (w 0x264138009051a 0x564120806f07ed 0x73a011c0f3036e 0x4c2015c2ef01f6)) (q (w 0x211426881510696 0x3dc03180650056 0x1c544ce810f0222 0x1144c187d90f9a) (w 0x201c0a282bb11f6 0x209c48a80b50c96 0x5617980148057 0x17e42df82410c31)))) (q (q (q (w 0x17c1c481a105f6 0x1f7414984e100a2 0xa3446b8359180e 0x25b4010884509c2) (w 0x11641382bb0012 0x18041f38c29144d 0x14427189e1038a 0x8c3ee406580be)) (q (w 0xe241bc82b50432 0x17c032828d11ae 0x24dc022800900a2 0xb6460240238526) (w 0x332c1ac8453180e 0x209c0dd896c808b 0x8c0228845126e 0x301c0b340458012))) (q (q (w 0x316c41a89730c7e 0x8c2b98353008a 0x5400440238012 0xaa00ac0231346) (w 0x25ac01181bf02c6 0x25444b68293002a 0x540eb8010802b 0x4601181bf0012)) (q (w 0x332c3e484b9144d 0x2401183f10022 0x50c25b80708013 0xa4c18e80088023) (w 0xf6c1a6839a8013 0xde415a87dc802b 0xae04088c68047 0x2614987370011))))) (q (q (q (q (w 0x19ac1a284bf032d 0x1961a8812e808b 0xd5c0d88641007d 0x3c405f8a2716ce) (w 0x24414a403f963e 0x24622180ea80e3 0x6a4143844501f1 0x2fc06740e98702)) (q (w 0x5340ed8090819f 0x2ec406940918196 0x291403c812d0256 0x69c03280730512) (w 0x2fc0e08a2712d6 0x7cc07980f1104e 0x52c10589150122 0x25b4258895b11f6))) (q (q (w 0x235c02f8009124e 0x2bbc4034079851a 0x3c203cc05f00f2 0x209c48a80d38196) (w 0x21140a181bb0416 0x256c47d805f00f2 0x1e64b68009124e 0x76c06581f101d9)) (q (w 0x1e2076c14d122a 0x184c0b940798526 0x2ec452387dc81ef 0x4ac14e896b0566) (w 0xa2452282dd025a 0x2fc51381a700ca 0x17c1e280f101e6 0x113c48a84b11432)))) (q (q (q (w 0x2114004892700f2 0xa3446b896d0376 0x301c07b40658526 0x289c36e897106a2) (w 0x32b4189899500da 0x125c655806101aa 0x924010896b055a 0x3b427a80cb108a)) (q (w 0x113c48a8065104e 0x25b414688d700f2 0x862798009124e 0x307c120861103a1) (w 0x18f40db8b3715ba 0xbfc142825d04b6 0x1864e181a10352 0x52423b840b1315))) (q (q (w 0x1e61c2895080cb 0xa4c05fc1f30805 0x12cc422807d0042 0x2cda065c009124e) (w 0x211406580a90dbe 0x249c27984a70966 0x32e010807d0012 0xa1c0ff81fb1735)) (q (w 0x33c11f81a7008e 0x35602f80f1036e 0x3c406784270091 0x12602f80d500e6) (w 0x2fc02480d302b1 0x11a024c05f01e6 0x8fc131826902da 0xed40db80ad019e)))))) (q (q (q (q (q (w 0x2fc0ac82bd0c9e 0x1f6437b805f01e6 0x209c14b87d30f36 0x1f4024896b0b4e) (w 0x144a284f30042 0xa4c02f80d312ce 0x1260a48474808f 0x1b841c18751065d)) (q (w 0x2dc07089890de2 0x3fc038878d0162 0x113c32881431546 0x1ce1d982bd08de) (w 0x1cc42282930175 0xecc2278049104e 0x259c0658047122a 0x24493802111f6))) (q (q (w 0xb3c067404780fa 0x1f402f805101e2 0x2112039c293008e 0x129c259816d00c2) (w 0x8405a804906ce 0xaf4237844f00fa 0x249c03989150766 0xe0a024c05f0012)) (q (w 0x1744c486f1072a 0x262c3c680dd016e 0x2a8c66880ff08ca 0x2ec42281430966) (w 0x25444e08049104e 0x1f4010895b027e 0x113c1fc8651008e 0x24541d982bd08de)))) (q (q (q (w 0xa4c004892700e6 0x227412180f28043 0x123401f404782a2 0x67c593896b12a2) (w 0x201c11c8139108a 0x9ea01fc0f302ae 0x21a4363864300ce 0x11b2024c0a7091a)) (q (w 0x6c3a38461112e 0xa242af82dd062a 0x33c0d382cf148a 0x17c079813901e2) (w 0x1244b585a70472 0xaec403803f12da 0x11c079894502ae 0x259c0048927014e))) (q (q (w 0x24dc193882700be 0x26ca01fc07d0042 0x94275841f05ba 0xdec0bf40478652) (w 0x4ec08589508093 0xa2438a8a410352 0xb7417587d90f9a 0x25142d3801b0912)) (q (w 0x154411c80470092 0x6dc0b180f1100e 0x19444b3895b11f6 0xb1c23e80b507f2) (w 0x4944b6813d0766 0x209c02f89a9108a 0x1f40108937064e 0xfc48a8009124e))))) (q (q (q (q (w 0x61403d8188807f 0x642023c37b0676 0x69c19182891636 0x49448a8005019e) (w 0x209c004892712da 0x3c44d48845064e 0x17c670807d004a 0xfc0288021126e)) (q (w 0xb3c12084368093 0x3a402486cd036e 0xe6c028807d0012 0x8449b803f07e2) (w 0x26010893703ae 0x2a010c48d0151 0x1b44061403f87ba 0x1763da82668093))) (q (q (w 0x1192030c3ef0015 0xa4401540678952 0x1ee36a82f680e7 0x2614987370011) (w 0x300a03ec3eb0879 0xfa401f40a78236 0x2c623982aa807f 0x101c0b084090459)) (q (w 0x2de1d28c78816b 0x2c3c02f8385014d 0xf7c26980b6814f 0x80a05bc6cd04be) (w 0xbd400c40bb89c2 0x198a05fc289039a 0x14d201cc0090072 0x3441c940c38a52)))) (q (q (q (w 0x1dc26540cb8012 0x34e0d381cb039a 0x4cc04481070fb9 0x2f41d14089826a) (w 0xb34016823d073a 0xbc4294852d04a2 0xcdc04685b5193e 0x7c0ac402d8012)) (q (w 0x2c618838f1672 0xf40e881cd00ae 0x541ae805f03ba 0x240498337011a) (w 0xe8c02a8056802b 0x24c24f8014803f 0xb400484f3000a 0x2541e44015805e))) (q (q (w 0x94412b81e4805b 0x7440e685130346 0x94202bc0090096 0x15420281cd034a) (w 0x2e402b83a3003e 0x288c01640558012 0x73401e811f06e6 0x17c22e801f03a2)) (q (w 0x23405c835d06f6 0xbc00a84f30012 0xb61b18448802b 0x6bc42a863f0676) (w 0x5202bc0090172 0x5245d140158ede 0x113c25882e90066 0x44a019c3b308de))))))) (q (q (q (q (q (q (w 0x22409b8271020e 0xa941c7803b02d2 0x85c0e881cd04fe 0x6cc02f81dd003e) (w 0x2404680b9066e 0x113c1fc83fd108a 0xcc4b683b308de 0x2cc4002891511ae)) (q (w 0x2263b780150862 0x2561b881ab0745 0x7440fa81f90185 0x1aa061c009011a) (w 0xa94125814f042a 0x83c04a803d0186 0xdec02f81d1039a 0x2114004808d0172))) (q (q (w 0x11bc22783f907fa 0x235c019896d0766 0x2a436f8b31122a 0x1dbc27980050862) (w 0x564f680150112 0x2452035c3b3005d 0x14489890906d2 0x2413a4089802a)) (q (w 0x35600484fe812b 0x9e2074c00904e5 0x2406b40ed8012 0x2f600480bc81af) (w 0x362066c0090199 0x240bb40d98012 0x3de004825481e7 0x9ba07cc009030d)))) (q (q (q (w 0x2428340fb8012 0x42e00489fc820f 0x142a087c0090a11 0x2428641118012) (w 0x46e00485168227 0xb2a08fc00904a1 0x24293412b8012 0x30600480c0825f)) (q (w 0x13da098c00904a5 0x2429f41338012 0x4de0048540826b 0xc62055c0090155) (w 0x242a1413b8012 0x52e0048548827f 0x15320b0c0090a95 0x240ba41678012))) (q (q (w 0x5ce00484a482d3 0x4620bac0090aad 0x241c941198012 0x5f600484ba82ef) (w 0x10a0bfc0090b41 0x2402740438012 0x61600484c0809f 0xec20c3c00906b5)) (q (w 0x2420941898012 0x65e004856e8323 0x21a0d0c0090545 0x2400140878012) (w 0x6ae00481f68007 0x56a0d7c00905a1 0x24186415b8012 0x6ce00485708363))))) (q (q (q (q (w 0x3120dbc00908b9 0x241e340c58012 0x10600480408377 0x12aa029c00900a5) (w 0x2406441c18012 0x34600480d08193 0x2320e2c0090af1 0x2406f408d8012)) (q (w 0x576004815c81bf 0x6020e5c009046d 0x2400b41818012 0x636004818c802f) (w 0x5ea0e7c0090aa5 0x2405c417b8012 0x24e00480928173 0x81a014c0090051))) (q (q (w 0x241c341db8012 0x7d6004840483bb 0xdaa081c0090205 0x2410b41f78012) (w 0x29600480a483f3 0xc820cdc0090335 0x2410441fb8012 0x2600482fc83ff)) (q (w 0x2e41bd8a35003d 0x88449b4203811a 0x12c01e89eb040f 0x14f400a80b9003e) (w 0x28a00fc337011a 0xa4400f403d8daa 0x7c1108966803f 0x1eec0b383a28147)))) (q (q (q (w 0x75c051416798fe 0x7e00a801f126a 0x7c00a8283125d 0xda404289508147) (w 0x8261548844810b 0x24c413820b824a 0xda42b580b712da 0x224042802f03ae)) (q (w 0x28c1b4801f12a2 0x253c5998966810b 0xf200fc01f010a 0x232c46a88d702be) (w 0x81a00fc015003e 0x80c01ec291002a 0x1a8c00f85fb016a 0x21601e81d7007a))) (q (q (w 0x1d02044c4e912d5 0x12f423583fb01fa 0x88448a40938ce2 0x17c4d440a3800a) (w 0x209a05bc845016b 0x28c05b8327024a 0x75c11081d7124e 0x80a01ec085007a)) (q (w 0x24dc017896d064a 0x2ce201ec03d002a 0x7341d1820f03de 0x17c02381d10186) (w 0x24dc00f85fb06f6 0x7e04680b9002a 0x7a023c1451601 0x1448a803d0002)))))) (q (q (q (q (q (w 0x235a000c2910442 0x232c0eb80010442 0xe8a000c0150002 0x404681690172) (w 0x541bd80d2802b 0x5600081db011a 0x1404080051229 0xbec0ac401f8002)) (q (w 0xb6c07c8c7f1862 0x7dc09780570746 0x407b816902e6 0x3e4087403d8afe) (w 0x26740804057823e 0xf44b540859482 0xf600a81d712ce 0xbec1128bcb13bd))) (q (q (w 0x47c08780f9009e 0x5cc0fb812f0746 0x1b74000800502d2 0xf44b586a30bf6) (w 0x73a01ec01503ae 0x25b4000812f00ae 0x25da01ec96b007a 0x260c3e6899d06fe)) (q (w 0x32441382c308fa 0x7dc04382db05ba 0x192407b816901aa 0x2544329803d003e) (w 0x182027c0010006 0x8041ff809907c6 0xec01b810f00ee 0xe8c06480f912e6)))) (q (q (q (w 0x73c08882db02ea 0x5a406a81f70086 0x13c4b6800101ee 0xde00a81d712ce) (w 0x6f4132816504ed 0x29044c480e71792 0xb0c18a87450e8e 0xb740f388270326)) (q (w 0x3540e7813502ea 0x192400b893708de 0x13c4b688fb003e 0xdc2b2803d046a) (w 0x54000800312a2 0xc0eb80148007 0x2a4219400393da 0x96201bc003000a))) (q (q (w 0x2bdc3f2879103be 0xbc2598017000a 0xee00184510002 0x3fc4b680ad0085) (w 0x1401b803b122a 0xbc22884b3002e 0x21a01bc0010006 0x11bc01dcc39015a)) (q (w 0xecc1fc844f0c92 0x114425980370102 0xc0178017000a 0x1600a81d70002) (w 0x7f2001c003005d 0x209a00ac44f0412 0xde05680c90136 0x41fc83b3010e))))) (q (q (q (q (w 0x25b40888844807b 0x400f8015007a 0x64f68003000a 0x764150818f0189) (w 0x40b080ab0212 0x1632b88d68007 0x2ea00ac5730421 0x3445df40098012)) (q (w 0x3640c08094803f 0x100464781d2807b 0x34400483b502c2 0x2649389150ede) (w 0x245400486a30195 0x304064834e8013 0x3341b1886e8087 0x14402f80f1017a))) (q (q (w 0x10c422404f8002 0x4e40a48143104e 0x9f4112869c8087 0x7d406f8363173a) (w 0x1dbc0648bbe80af 0x64c08a895080c3 0x251402a81c9070a 0xed202ac00100be)) (q (w 0x47c11d805501f6 0x10b40ac81af00ae 0x259c4a288d70246 0x13c0db86a30dba) (w 0x173c03c40558002 0xf541b188ff185e 0x201c05e80cd0472 0x154422814f01e2)))) (q (q (q (w 0x17c49b88d705d2 0x402781b712ce 0x1ecc2e7820c80af 0x53c5208951100e) (w 0xdfc4228bb506a6 0x24dc4a28057096e 0x402781b712ce 0x15405d884480af)) (q (w 0x25441a9837f1446 0x259c02b855f0ac2 0x2514207805f009e 0x11c43b788d705d2) (w 0x2449b8061104e 0xf345b440558002 0x2f406683390746 0x1640a780eb015a))) (q (q (w 0x3240434057848a 0x1de06683a280c3 0x29402f80f1017a 0xa9c0bd81e480f3) (w 0xe8c05e80ab01da 0xef40ba408183ea 0x112a046c12f185a 0x2c6a04ac0870362)) (q (w 0x43c0ae818f025a 0x3dc0d7811f0266 0x4046812f01aa 0x201c00a89508133) (w 0x8d4119865312ce 0x1d344ce831512ee 0xb0c4c187d90f9a 0x1a8c04684a70132)))))))) (q (q (q (q (q (q (q (w 0x11c406a82dd002e 0x193403c8061104e 0x15449b8001128a 0x3b2004c9270012) (w 0x65c1d180d90302 0xb240318504802b 0x18639b800880ab 0x2c6c0c740638522)) (q (w 0x266066812d021e 0x4bc09d808d023e 0x235404dc0f701aa 0x162436d81b700c6) (w 0x18435186650cc6 0x3ba051c0010012 0x1fd2055c0c9029a 0x12dc17781530a02))) (q (q (w 0x5dc41981b7119e 0x2ccc35180c90156 0x18400480630bf6 0x33407840638146) (w 0x2ae300836306ca 0x1ffc1e6844d169d 0x23c0da81b1025a 0x5dc0468175035a)) (q (w 0x233411a80d5025e 0xa4459981b70aca 0x198c36d803900c2 0x2435180a30bf6) (w 0x24c502408f8002 0xf4415f82b1032a 0x279c08a87df075e 0xbbc57e847f0022)))) (q (q (q (w 0x204c10d8833096e 0x129c0f14011846a 0x354046817505ba 0x13bc14d83ce811b) (w 0x1ecc3de8a410f22 0x440a787f5041a 0x4e42e7856502e2 0x23c046821b1026)) (q (w 0x1b6c0db80390056 0x18c2fd86a30cc6 0x18405182910502 0x2640e340118012) (w 0x5dc36d8095023e 0x198c07b80d5025e 0xa4400888cf0cca 0x240308b330d46))) (q (q (w 0x4600080a30bf6 0x184148808d1195 0x44497892d0146 0xbc00080091666) (w 0x4600089448013 0x62403683510745 0x62c58f839b020e 0x18600f89148073)) (q (w 0x2a031c0090766 0x301c1b9806d823a 0x4028805f0316 0xe7a046c0d10626) (w 0x24046882708ee 0xcc48a86470d0a 0x1a8c03186850db2 0x259c00480110caa))))) (q (q (q (q (w 0x2360d4828680c7 0x23e0ee812f023d 0x6bc1d9891511ae 0x18da049c0630012) (w 0x1e342ed85b30262 0x216c5d18c8b013e 0x113c0a381df111a 0x63448a83f908de)) (q (w 0x19ac25886550a36 0x5c4a2864712b6 0x254204ac00111ae 0x3dc04a808d811a) (w 0x18c004809311ae 0x24e0d3828880c7 0x63a031c73700c5 0x3dc0d9811b03e6))) (q (q (w 0x18c085829111ae 0x245400080090766 0x235a04ac0090766 0x21c46b4099831a) (w 0x103c0858291010f 0xdc043409f80c6 0x24541fc844f0066 0x25404f80090caa)) (q (w 0x56c08d818e8067 0x458f842b0c86 0x774043c695006f 0xf640d040958cc6) (w 0x7cc543829111aa 0x4599851f006e 0xcc03181af01a2 0x19942c48c4e80c7)))) (q (q (q (w 0x1a14019809f8d46 0xf5c384406380c6 0x28e218806b1226 0x18c0518685013d) (w 0x7a019c0090066 0x241d989150522 0x235c04781ae80c7 0x241d9891500c6)) (q (w 0xcf4321819080c7 0x1f7c21d8989055e 0x12c432a89e305d2 0x442d38647081e) (w 0x26403180330012 0x245400e8010811f 0x2662278914803b 0x245446b801710b5))) (q (q (w 0x7404c80110b4e 0x242588063011e 0x18e20b801d8066 0x77433180d1010d) (w 0x1a043c001119a 0xdc230833107aa 0x233c40982350292 0x61459980d1012a)) (q (w 0x6bc39b80870ace 0x74019800900c6 0x18e3428c4e800f 0x7400386a30bf6) (w 0xe3427740078066 0x1f840e687a70302 0x116c57a805f0326 0x1b3c48584b105d2)))))) (q (q (q (q (q (w 0xcc00e806b0572 0x400380090862 0x10c400e806b0056 0x1ac03980070012) (w 0x1c00e80090862 0x17ec351801d00c6 0x13400440078066 0x6fc0274007800e)) (q (w 0x76067829e8013 0x3540978b6d0101 0x75c004402b814a 0x2e5c4934033800e) (w 0x75c19f80070066 0x3440774033800e 0x35c413406382a2 0x20615682c301d2))) (q (q (w 0x12e0d3804b017d 0xe8c08d8105027d 0x5601e8015019e 0x10c40d780210071) (w 0x1b41cd402187e2 0x1441f881c10376 0xe201ec00103ae 0xfc4068805f1342)) (q (w 0x75c0108685007a 0x209c10589148043 0x75c010803d864e 0x75c03d8033000e) (w 0x12c00a4021800e 0x259a019c0f70122 0x32fc00340218042 0xa4446640218042)))) (q (q (q (w 0x2e7451c404b8002 0x37c0fa83630896 0x7a4042406d83ae 0x1d2426289850f72) (w 0x28410287450e8e 0x173c2b0851b1602 0x254440382ad023e 0x6dc053815700da)) (q (w 0x21144ad80210bf6 0x245432681d7016a 0x44a280070082 0x209c42282e9027a) (w 0x2d412681af11ae 0x7fa020c00703ae 0x11c4bb87f5094e 0x10743a6899d119e))) (q (q (w 0x2f0c17787d90f9a 0x23344098b8f1066 0x1a1400380b50042 0x8bc3ec406d8002) (w 0x4f40ab8bc3100e 0x209c42287590586 0x10403682e9128a 0x75c010824d016a)) (q (w 0x160008005000e 0x1a8c00280b50055 0x16017800703ae 0xba423d899f01cd) (w 0x233440f893d1216 0xae000866b0042 0x8404b83110839 0x75c39b80048083))))) (q (q (q (q (w 0x167c0aa4005800e 0x26244c385af067a 0x19ac3a28747133a 0x1b601085a70c8e) (w 0x84020830f05c9 0x3ca020c0410612 0x27203dc7030e3a 0x1d40ab835500b2)) (q (w 0x50409482230ffe 0x130c09e80e31722 0x18c40f883d0586 0x1d34002828f0382) (w 0xe2c23d87e70e36 0x2ccc49e800718ce 0x401082e9128a 0x12e00088cd0096))) (q (q (w 0xe1440380a112a1 0x3bc21282ad02ae 0x74261813d030e 0x624422864305b2) (w 0x7040318107058a 0x235c41382e90216 0x842fd8c67030a 0x1c246840f000a)) (q (w 0x224020804a803b 0x16600384f3003a 0x18c4a9819f107d 0x140108b33051e) (w 0x1d600384f30112 0x209c09e810d11ad 0x84031828f108a 0x74044804b000a)))) (q (q (q (w 0x1d2031c00709e6 0x74025806300b2 0x245200ec00703ae 0x13cc1d980890092) (w 0x1a024c005000e 0xf4003404b864e 0xeea01ec01d000a 0x49402388010fd6)) (q (w 0x2434410895300da 0x1c17480410386 0x1a1401080050caa 0xd2020cb330092) (w 0x1e8c17682e30462 0x2e3c21c841d05ca 0xac02088d1119e 0x1a1401e8b330096))) (q (q (w 0x7446180210092 0x63400ec00703ae 0xae00283b3122a 0x254404982dd0839) (w 0xcc0488385002a 0x84040819f108a 0xac3428945000a 0x56000801d01ee)) (q (w 0xc1442680831611 0x19ac47d895b0986 0xac00280450b4e 0x401089450ac2) (w 0x5448a8007016e 0x75c00e80f7011a 0x13540034005800e 0x1600381d7000a))))))) (q (q (q (q (w 0x182003c05f04d5 0x5f40094015881e 0x118c01486b70016 0x4e0fd819b0d8a) (w 0x47c0d1807f137d 0xdb411583a10532 0x5641b183a307d2 0x3c406480bd019a)) (q (w 0x6dc063805f0046 0x4c002800112da 0x44b6853d0a3e 0x180403b4013800a) (w 0x138c4ef805f01e2 0x2454035896d0026 0x4e00281af002a 0xc2a00ec0d101e1))) (q (q (w 0x169c064815300a6 0x20dc0f6807a8043 0xa620884150116 0xd0c55f85ff1355) (w 0x1154422836d05ce 0x201c0a7803f0052 0x269415b8329065a 0x1e6c3dc819909b6)) (q (w 0x1f4c3ea87151482 0xb0c13287d90f9a 0x191c28d8021104e 0x17c46b865b12b6) (w 0x4400985a708de 0x259c36f82d30ac2 0x1d6400e8915009e 0x4429e805f0086)))) (q (q (q (w 0x249c4b680130d0a 0x6a00ec00509e6 0x2448a896708fa 0x235c17382c3037e) (w 0x209c05a8845027a 0x1d640ab8807049a 0x4c493801d126e 0x74c66740098022)) (q (w 0x8612784da803b 0xdd408b8351026d 0x2c1ed80390736 0x13d4003805f0626) (w 0x2872003c05101ae 0x192014c05f0192 0xb02015c4af068a 0x3c52080b10332))) (q (q (w 0xeb43da87b3184a 0x169c15b823907aa 0x13d44b3800b0ac2 0x12cc40380070626) (w 0x211409c81530132 0xc9c01480f5126e 0x4428d88c30192 0x235c4ad80090026)) (w 0x780be 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,229),(1,64987621828916231307034665),(2,127),(3,9150404802010694754344),(4,1116992770058928168),(7,1032506373524700886170258415676),(8,2031716),(9,136347764187176),(10,16644743208),(11,1499169),(12,1044931881714384936),(13,309519165702405850142901272593),(14,118211795861661),(15,1744936),(16,309519165960709828213360590908),(17,140204377301196),(18,1613957),(19,126037785274990669888921660),(20,10671595560),(21,309520676933489877017808199709),(22,118211594043524),(23,1753174),(24,1000352269719145432245032263712),(27,120960574455849),(29,3711968188877289423726288399122464),(38,15033172055),(40,16175145000),(41,1032486727631527872911997935701),(42,309511609325525762674612404241),(43,40046218635185245107418413071381889053),(45,1286289),(46,125732454690528033398718481),(47,1122344),(51,309520072249192119220941848608),(52,139649050722388),(53,14362312789),(56,20771540433842114880613154476613959702),(57,136903425425449),(60,1499176),(62,132506252427473),(69,1022576255735541137062188507191),(70,1116993324848037928),(76,1117009262330716247),(77,76776124624969174449659945),(84,139104865665236),(85,128108004565191),(89,15089819494548569759750),(91,136354541666334),(94,1220755),(100,1286293),(102,1220741),(104,1745045),(106,1556663),(109,1148550411634614491),(118,12617810068),(123,1499315),(127,3579091736499086163988),(129,1148513573162688552),(135,12617965732),(136,17114259615),(137,14295908548),(140,1148549853891444766),(144,1148550411634532392),(147,114852565022341691370676284),(149,12544902944752088580178),(157,15302279316),(165,14430150789),(174,16644309124),(177,15100682280),(179,160),(181,20771378191898561837429411250211946516),(186,1499302),(188,1148549861878718504),(191,3209873095808616931332),(193,12544308441011423191108),(198,1745079),(206,257522661627172376928806428679),(210,127005338427432),(213,53802659772108899043024988),(215,2064508),(216,13356163221),(217,14295687332),(219,1966240),(220,9150666052579048063017),(226,140202900865211),(229,15235252372),(231,17114259628),(235,1843241),(239,12986944728738264948768),(240,72845455256518530608234632),(242,12483674284),(245,140202162446484),(248,16644194441),(252,1085495065156059176),(265,9298113876332685008950),(268,113260906135695),(275,29319845722928920706408470),(276,15089914065744040394769),(290,132503030603816),(291,140204578291884),(304,77078319285472674971369662),(306,1711436585126035516),(310,13577312604388730724400),(338,140200551743647),(340,1843359),(348,14227914836),(362,1711471770639106140),(363,633901471333153050184327495877),(367,1819512527802261548),(380,77078282337941882249027756),(385,555399311138960866491448108291436992266271),(387,139100435759158),(397,309520072839514951176740634656),(399,77078319244940828349309135),(403,15100780584),(405,881448370989392170525762691149),(416,1026937276964839556),(420,2040049),(431,1035945575865442438),(443,15053020595190753755202),(444,140204377301199),(448,132506789404712),(450,15638257704),(456,111225344855152483302187025),(459,12986944727638820446239),(460,34156139369260889183813649),(461,132505111412776),(465,9798992004),(473,8322211925),(476,140202162692303),(479,140204444410039),(485,125358553669749),(489,20771540443746541889260902150129844241),(505,3166850113202627131669033295454389267786342420),(510,29319845722928921511911455),(518,981902380739747986),(525,1531277205459083284),(544,1085494515534463016),(552,15034138720),(554,2535588435190149223542019976560672),(563,170160791926406762045179126039183645704224),(602,126035128817741066922393660),(619,139650191573033),(621,13134644792563942072388),(641,130568600618777928190623764),(655,15436906723),(718,38552277361872608387087029389998825608),(885,1823994134176776196),(886,1842008532686258180),(906,3547421),(919,1842030525603495980),(920,14942340130748496445506),(923,2039848),(934,3547457),(951,16644489257),(968,3514721),(973,3449189),(988,3481969),(1079,8560316187477793742984),(1080,2048751176628746425861783922286597),(1121,1491011),(1218,3416421),(1220,3416445),(1234,107598678099293235598630948),(1248,136354877857879),(1250,17114800369),(1251,140200014921887),(1252,3416405),(1259,3449173),(1293,140202162692255),(1307,3514709),(1362,8855464076159572877366),(1369,10671521937),(1375,309519165702405850142901403680),(1384,1148548761561579679),(1433,2040039),(1459,127005875388551),(1479,1135007172124975158),(1490,1117018059497611305),(1508,1711436585662906427),(1520,8228216230858358964254),(1539,136355616866513),(1564,2352999702804366491168061698342932),(1575,1144052860529279200),(1581,1148550411634622662),(1588,17114800353),(1605,2393564522011669832017055712542742),(1648,1085495068646211720),(1651,17114833145)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753261 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0xdf40f2840d0389 0xb5c1a0800d0bce 0x7e4670835f004a 0xfc4028839b063e) (w 0x402f851f0d9a 0x6c0b188068017 0x4f40058967001b 0x25b4342884505ce)) (q (w 0x245423e82c311ae 0x24dc005c2a9000a 0x209c00f8915089e 0x4c008853d000e) (w 0xc52003c0090862 0xb7c3a6808b0452 0x106c02a85030ed6 0xddc39886ed015e))) (q (q (w 0x11bc1fc83d310e2 0x191c0a482c300ce 0xfd4194859c8037 0x17c0a78057048a) (w 0x49c25a401f80a2 0x67421f87791312 0xfe428d80e5068e 0x7c413402588de)) (q (w 0x2cc20d401f8052 0x9941bb87d313ae 0x7c4b385a70636 0x19c012801b100e) (w 0x209c161802b0292 0x11bc1fe88450052 0x4c323851b1186 0x14f44e084310022)))) (q (q (q (w 0xfe400388d712b6 0x1e0048015122a 0x24dc193800b104d 0x4429e8015000e) (w 0x1e400484310026 0x1c0908950800f 0x26002892712da 0x249c003817912a1)) (q (w 0x26002800912da 0xdba005c3b90039 0x77c1a1878d004e 0xb0c2538c0708ce) (w 0x209c1308ad10292 0x7e40818247054a 0x2a432e805f0882 0xff442289450c9a))) (q (q (w 0x264218806b08de 0xae41fc88d709e6 0x177c1c08009002a 0x144b6800712a2) (w 0xbe435d40118002 0x17b40d283010032 0x4ac559401383aa 0x1f4c1ea89d7100e)) (q (w 0x524161826508aa 0x169c0098103104e 0x17c00889670dbe 0x11bc1fe8845070a) (w 0x2a404c864d07f2 0x251400a82b900d6 0x10c44b6800712a2 0x1400484f311ae))))) (q (q (q (q (w 0x17c67040118002 0x1b3406d807d05ae 0x25b44a883810bbe 0x2a40038011126e) (w 0x40048431002a 0x4f40064013800a 0xb9c413847d0586 0x235c4a280b7064e)) (q (w 0xae40358011126e 0x242188007002a 0x26000801312ce 0x1c00480f70119) (w 0xb5408740078e6e 0x5ac51b816d0fae 0x15840d580ad0836 0x262d383f901ee))) (q (q (w 0x2694156816d01d9 0x362d38985001e 0x25a40d983490edd 0x1c002891900d2) (w 0x463b78006801f 0x4e48a89c51225 0x52c50d80030059 0xe00384010016)) (q (w 0x2354005c291000d 0x6340078011138a 0x135a007c00f0026 0x82009c007000a) (w 0x44c02d8329171e 0x6ac1c886430fea 0xdc00684610f6a 0x157c06886470b4e)))) (q (q (q (w 0x199446681af119e 0x1dbc1488ce71666 0x4c007800308a2 0x24f2001c001000e) (w 0x2e942b385651666 0xa006c001000e 0x1cc48a4003831a 0x1c0eb80070006)) (q (w 0x25b2007c40f0007 0x7840dc4013800a 0x564437806f07d2 0xe8c0ae81f116ce) (w 0x3340d880bd0432 0x5d401183790192 0x249c08881cf03d6 0x1c009801101ee))) (q (q (w 0x316a00ac00f0002 0xd0c15689c10396 0x193411380711916 0x11bc1fc844f128a) (w 0x12cc07f80ad0766 0xc200cc0010006 0x35416186eb05ba 0x64070817f01ba)) (q (w 0x26240c18bc9065a 0x1e543c6874d1392 0x2114259839701fe 0x193447d895b0222) (w 0x11bc2278017128a 0x400180070766 0x4c49b80150022 0x1e3405680528033)))))) (q (q (q (q (w 0x2114259839701fe 0x113c00b89450222 0xc00683b308de 0x4400c89670002) (w 0x75c0098937002a 0x2ac2254011800e 0x2c04d88da8027 0xd2433186db036e)) (q (w 0x1400080070022 0x4200ac00703ae 0x1fd200cc015138a 0x3240a9805300ba) (w 0xc46685a7001a 0x1054181401b8002 0xb84175872f07e6 0x2f84009401d8006))) (q (q (w 0x2694136816f003a 0x1ee43c884db0656 0x1f543eb87150f36 0x2afc13287d90fa6) (w 0x4e400d8813171e 0x199428d85a7036e 0x84c326800d046a 0x232c46a88cf035e)) (q (w 0xa4418388d1119a 0x640088b331186 0x40018007000a 0x5400883bf001e) (w 0x4e008801518d2 0xea00ac3490021 0x5c4e3883d0966 0xf2c466894901ee)))) (q (q (q (w 0x11bc01783f9089e 0x4001801300d6 0x235200bc00f000a 0x2b4029813b01ee) (w 0x12cc1cb8c390f1a 0xfe422783cb0286 0x4c035846f005e 0x3c0018001002e)) (q (w 0x21240048118801f 0x11bc017844f1066 0x14001801300d6 0x2a941cc87f48013) (w 0xc000846f11aa 0x40888c4e8003 0x3c0048167029e 0x13422780170ac6))) (q (w 0x4c0358685005e 0x1c00580150022 0x3c41f40018006 0x3446789550222) (w 0x140088b33129e 0x2ccc0058001125e 0x1c0eb80150022 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h60 h64 h75 h76 h100 h108 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753261 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3911,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1110 85),(R u121 Z2093 121),Z2875⟩,⟨⟨Z333,Z4013,Z333,Z333⟩,Z1378,Z2356,(R u121 Z3150 121)⟩,⟨⟨Z645,Z4100,Z645,Z645⟩,Z1599,(R Z2461 u64 64),Z3399⟩,⟨Z923,(R u101 Z1894 101),Z2686,Z3724⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3954,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1171 85),Z2143,(R u57 Z2915 57)⟩,⟨⟨Z429,(R Z4031 u60 60),Z429,Z429⟩,(R u85 Z1481 85),Z2379,(R Z3210 u122 122)⟩,⟨⟨Z723,Z4127,Z723,Z723⟩,(R u101 (R u65 Z1692 65) 101),Z2541,Z3500⟩,⟨Z967,(R u101 Z1936 101),(R u101 (R u85 Z2745 85) 101),Z3783⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3976,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z1221,Z2195,(R u121 Z2943 121)⟩,⟨⟨Z491,Z4049,Z491,Z491⟩,(R u32 Z1515 32),Z2400,(R Z3263 u123 123)⟩,⟨⟨(R u32 Z785 32),Z4143,(R u32 Z785 32),(R u32 Z785 32)⟩,Z1763,Z2616,Z3596⟩,⟨Z1016,(R u101 Z1995 101),Z2796,Z3835⟩⟩,⟨⟨⟨Z258,Z3997,Z258,Z258⟩,Z1288,Z2329,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z530,Z4083,Z530,Z530⟩,(R u32 Z1556 32),Z2426,Z3317⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4159,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u100 Z1847 100),Z2648,Z3666⟩,⟨(R u85 Z1069 85),Z2046,Z2838,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3917,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1142 21),(R u121 Z2106 121),(R Z2885 u64 64)⟩,⟨⟨Z344,Z4017,Z344,Z344⟩,(R (R (R Z1392 u75 75) u92 92) u123 123),Z2365,(R Z3180 u64 64)⟩,⟨⟨(R Z668 u69 69),Z4115,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u32 (R u28 Z1607 28) 32),Z2476,Z3424⟩,⟨Z928,(R u101 Z1901 101),(R u100 Z2690 100),Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3959,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u32 Z1190 32),(R (R Z2164 u108 108) u122 122),(R u57 Z2922 57)⟩,⟨⟨(R u65 Z450 65),Z4036,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1488 85),Z2383,(R Z3234 u64 64)⟩,⟨⟨Z749,Z4131,Z749,Z749⟩,Z1712,Z2562,Z3519⟩,⟨Z971,(R u101 Z1940 101),Z2765,Z3789⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3980,(R u100 Z174 100),(R u100 Z174 100)⟩,(R Z1230 u96 96),(R (R (R Z2220 u75 75) u108 108) u123 123),(R u57 Z2952 57)⟩,⟨⟨(R u76 Z497 76),Z4055,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1520,Z2411,Z3295⟩,⟨⟨(R u32 Z793 32),Z4147,(R u32 Z793 32),(R u32 Z793 32)⟩,(R Z1787 u36 36),Z2620,Z3617⟩,⟨(R Z1036 u92 92),(R u101 Z2000 101),Z2803,Z3868⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4001,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1313,Z2335,Z3105⟩,⟨⟨(R u76 Z602 76),Z4087,(R u76 Z602 76),(R u76 Z602 76)⟩,(R u32 Z1560 32),Z2430,Z3322⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4164,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u100 Z1860 100),(R (R Z2672 u36 36) u60 60),Z3690⟩,⟨(R u21 Z1077 21),(R u100 Z2050 100),Z2842,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3944,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1157 85),Z2119,Z2890⟩,⟨⟨Z353,Z4023,Z353,Z353⟩,(R u32 (R u28 Z1399 28) 32),Z2371,Z3187⟩,⟨⟨Z697,Z4119,Z697,Z697⟩,(R u32 (R u28 Z1617 28) 32),(R Z2483 u108 108),Z3454⟩,⟨Z934,(R u37 Z1907 37),Z2695,Z3762⟩⟩,⟨⟨⟨Z88,Z3964,Z88,Z88⟩,(R u32 Z1197 32),Z2170,(R u57 Z2926 57)⟩,⟨⟨Z469,Z4041,Z469,Z469⟩,(R u32 Z1503 32),Z2388,Z3246⟩,⟨⟨(R Z772 u75 75),Z4135,(R Z772 u75 75),(R Z772 u75 75)⟩,(R u100 Z1749 100),Z2583,Z3557⟩,⟨Z982,(R u37 Z1961 37),Z2770,Z3824⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3984,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u57 Z1248 57),(R u37 Z2284 37),(R u57 Z2956 57)⟩,⟨⟨(R u76 Z501 76),Z4059,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1543,Z2415,Z3302⟩,⟨⟨(R u76 Z810 76),(R Z4151 u60 60),(R u76 Z810 76),(R u76 Z810 76)⟩,(R u100 Z1798 100),Z2632,Z3632⟩,⟨(R Z1041 u92 92),Z2025,Z2812,Z3875⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4005,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1336 u92 92) u122 122),Z2342,(R u57 Z3117 57)⟩,⟨⟨(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),Z4092,(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108)⟩,Z1569,Z2434,Z3331⟩,⟨Z898,(R (R u100 Z1868 100) u108 108),Z2678,Z3712⟩,⟨(R u21 Z1086 21),(R u100 Z2054 100),Z2853,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3950,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1167 85),Z2139,Z2908⟩,⟨⟨Z402,Z4027,Z402,Z402⟩,(R u21 Z1458 21),Z2375,(R Z3205 u122 122)⟩,⟨⟨Z715,Z4123,Z715,Z715⟩,(R u37 (R u1 Z1666 1) 37),Z2488,Z3462⟩,⟨Z954,(R u37 Z1915 37),(R u37 (R u21 Z2719 21) 37),Z3776⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3971,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1202 32),Z2191,(R u121 Z2939 121)⟩,⟨⟨(R Z480 u12 12),Z4045,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u32 Z1511 32),Z2394,(R Z3258 u123 123)⟩,⟨⟨Z777,Z4139,Z777,Z777⟩,(R u100 Z1753 100),(R Z2592 u122 122),Z3570⟩,⟨Z989,(R u37 Z1974 37),Z2792,Z3829⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3990,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u121 Z1271 121),(R u101 Z2311 101),(R u57 Z3013 57)⟩,⟨⟨Z505,Z4063,Z505,Z505⟩,(R Z1547 u96 96),Z2420,(R Z3313 u96 96)⟩,⟨⟨(R Z827 u96 96),Z4155,(R Z827 u96 96),(R Z827 u96 96)⟩,Z1808,(R Z2644 u123 123),Z3651⟩,⟨(R u85 Z1062 85),(R u100 Z2042 100),Z2823,Z3879⟩⟩,⟨⟨⟨Z308,Z4009,Z308,Z308⟩,(R (R Z1340 u92 92) u122 122),Z2346,(R u121 Z3137 121)⟩,⟨⟨Z619,Z4096,Z619,Z619⟩,Z1595,Z2457,Z3341⟩,⟨Z906,(R u101 Z1889 101),Z2682,Z3718⟩,⟨(R u85 Z1106 85),(R u57 Z2067 57),Z2858,Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3913,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1111 85),(R u121 Z2096 121),(R Z2880 u64 64)⟩,⟨⟨Z334,Z4014,Z334,Z334⟩,(R (R Z1389 u92 92) u123 123),Z2358,Z3155⟩,⟨⟨Z647,Z4101,Z647,Z647⟩,(R Z1600 u96 96),Z2465,Z3408⟩,⟨Z924,(R u101 Z1895 101),(R u100 Z2687 100),Z3735⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3956,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1182,Z2150,(R u57 Z2917 57)⟩,⟨⟨(R u65 Z437 65),Z4032,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1482 85),Z2380,Z3211⟩,⟨⟨Z724,Z4128,Z724,Z724⟩,(R u101 (R u65 Z1698 65) 101),Z2547,Z3501⟩,⟨Z968,(R u101 Z1937 101),(R u101 (R u85 Z2746 85) 101),Z3784⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3977,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,Z1224,Z2196,(R u121 Z2944 121)⟩,⟨⟨Z492,Z4051,Z492,Z492⟩,(R u32 Z1516 32),Z2401,Z3291⟩,⟨⟨(R u32 Z787 32),Z4144,(R u32 Z787 32),(R u32 Z787 32)⟩,Z1765,Z2617,Z3613⟩,⟨Z1019,(R u101 Z1996 101),Z2797,Z3854⟩⟩,⟨⟨⟨Z261,Z3998,Z261,Z261⟩,(R u28 Z1290 28),Z2330,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z531,Z4084,Z531,Z531⟩,(R u32 Z1557 32),Z2427,Z3318⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4160,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u100 Z1848 100),Z2651,Z3668⟩,⟨(R u85 Z1073 85),Z2047,Z2839,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3940,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1144 21),(R u121 Z2109 121),Z2886⟩,⟨⟨(R Z349 u69 69),Z4018,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1393 u75 75) u123 123),Z2366,(R Z3181 u64 64)⟩,⟨⟨(R Z669 u69 69),Z4116,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u32 Z1608 32),Z2477,Z3446⟩,⟨Z929,(R u101 (R Z1904 u69 69) 101),Z2691,Z3758⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3960,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u32 Z1191 32),(R (R Z2166 u108 108) u122 122),(R u57 Z2923 57)⟩,⟨⟨(R Z455 u75 75),Z4037,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1496,Z2385,(R Z3235 u64 64)⟩,⟨⟨Z753,Z4132,Z753,Z753⟩,Z1729,Z2563,Z3521⟩,⟨Z972,(R u101 Z1941 101),Z2766,Z3794⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3981,(R u76 Z175 76),(R u76 Z175 76)⟩,(R Z1232 u96 96),(R (R (R Z2221 u75 75) u108 108) u123 123),(R u57 Z2953 57)⟩,⟨⟨(R u76 Z498 76),Z4056,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1532,Z2412,Z3296⟩,⟨⟨(R u32 Z797 32),Z4148,(R u32 Z797 32),(R u32 Z797 32)⟩,(R Z1788 u36 36),Z2626,Z3618⟩,⟨(R Z1037 u92 92),Z2009,Z2804,Z3871⟩⟩,⟨⟨⟨Z287,Z4002,Z287,Z287⟩,Z1319,Z2336,(R u57 Z3106 57)⟩,⟨⟨(R (R u76 (R Z612 u75 75) 76) u92 92),Z4088,(R (R u76 (R Z612 u75 75) 76) u92 92),(R (R u76 (R Z612 u75 75) 76) u92 92)⟩,(R u32 Z1561 32),Z2431,Z3325⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4165 u60 60),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R (R u100 Z1865 100) u108 108),Z2674,Z3707⟩,⟨(R u21 Z1081 21),Z2051,Z2849,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3945,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1158 85),Z2128,Z2896⟩,⟨⟨Z378,Z4024,Z378,Z378⟩,(R u32 (R u28 Z1405 28) 32),Z2372,Z3199⟩,⟨⟨Z700,Z4120,Z700,Z700⟩,(R u32 (R u28 Z1618 28) 32),(R Z2484 u108 108),Z3456⟩,⟨Z936,(R u37 Z1908 37),Z2700,Z3763⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3965,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1199 32),Z2175,(R u57 Z2927 57)⟩,⟨⟨Z477,Z4042,Z477,Z477⟩,(R u32 Z1504 32),Z2389,Z3247⟩,⟨⟨(R Z773 u75 75),Z4136,(R Z773 u75 75),(R Z773 u75 75)⟩,(R u100 Z1750 100),(R Z2588 u122 122),Z3564⟩,⟨Z983,(R u37 Z1962 37),Z2771,Z3826⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3985,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1256,(R u37 Z2296 37),(R u57 Z3010 57)⟩,⟨⟨Z502,Z4060,Z502,Z502⟩,Z1544,Z2416,Z3304⟩,⟨⟨(R u76 Z814 76),Z4152,(R u76 Z814 76),(R u76 Z814 76)⟩,(R u100 Z1799 100),Z2639,Z3641⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2026,Z2813,Z3876⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4006,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1337 u92 92) u122 122),Z2343,(R u57 Z3118 57)⟩,⟨⟨(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),Z4093,(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108)⟩,Z1572,Z2435,Z3333⟩,⟨Z901,(R (R u100 Z1869 100) u108 108),(R u100 Z2679 100),Z3713⟩,⟨(R u85 Z1103 85),(R u100 Z2055 100),Z2854,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3951,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1168 85),Z2140,Z2909⟩,⟨⟨Z403,Z4028,Z403,Z403⟩,(R u21 Z1467 21),Z2376,(R Z3206 u122 122)⟩,⟨⟨Z718,Z4124,Z718,Z718⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2490 57),Z3467⟩,⟨Z955,(R u101 Z1932 101),(R u37 (R u21 Z2720 21) 37),Z3778⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3972,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1214,Z2192,(R u121 Z2940 121)⟩,⟨⟨(R u76 Z486 76),Z4046,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u32 Z1512 32),Z2395,(R Z3259 u123 123)⟩,⟨⟨Z779,Z4140,Z779,Z779⟩,(R u100 Z1754 100),(R Z2593 u122 122),Z3572⟩,⟨Z990,(R u101 Z1985 101),Z2793,Z3830⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3991,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u121 Z1274 121),(R u101 Z2313 101),(R u57 Z3014 57)⟩,⟨⟨Z510,Z4064,Z510,Z510⟩,(R Z1550 u96 96),Z2421,(R Z3314 u96 96)⟩,⟨⟨Z830,(R Z4156 u60 60),Z830,Z830⟩,Z1810,(R Z2645 u123 123),Z3661⟩,⟨(R u85 Z1064 85),(R u100 Z2043 100),Z2824,Z3880⟩⟩,⟨⟨⟨Z309,Z4010,Z309,Z309⟩,Z1341,Z2347,(R u121 Z3138 121)⟩,⟨⟨Z621,(R Z4097 u60 60),Z621,Z621⟩,Z1596,(R Z2458 u64 64),Z3352⟩,⟨Z920,(R u101 Z1890 101),(R u100 Z2683 100),Z3719⟩,⟨(R u85 Z1107 85),(R u57 Z2070 57),Z2859,Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3914,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1129,(R u121 Z2100 121),(R Z2881 u64 64)⟩,⟨⟨Z335,Z4015,Z335,Z335⟩,(R (R (R Z1390 u75 75) u92 92) u123 123),Z2361,Z3158⟩,⟨⟨Z656,Z4102,Z656,Z656⟩,(R Z1601 u96 96),Z2470,Z3410⟩,⟨Z925,(R u101 Z1896 101),Z2688,Z3739⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3957,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u32 Z1187 32),Z2152,(R u57 Z2919 57)⟩,⟨⟨(R u65 Z440 65),Z4033,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1484 85),Z2381,(R Z3232 u64 64)⟩,⟨⟨Z737,Z4129,Z737,Z737⟩,(R u101 (R u65 Z1703 65) 101),Z2553,Z3515⟩,⟨Z969,(R u101 Z1938 101),Z2753,Z3786⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z3978 u60 60),(R u76 Z172 76),(R u76 Z172 76)⟩,Z1227,(R (R Z2217 u108 108) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z495,Z4052,Z495,Z495⟩,Z1518,Z2402,Z3292⟩,⟨⟨(R u32 Z791 32),(R Z4145 u60 60),(R u32 Z791 32),(R u32 Z791 32)⟩,Z1782,Z2618,Z3614⟩,⟨Z1022,(R u101 Z1997 101),Z2799,Z3861⟩⟩,⟨⟨⟨Z262,Z3999,Z262,Z262⟩,(R u28 Z1300 28),Z2332,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z532,Z4085,Z532,Z532⟩,(R u32 Z1558 32),Z2428,Z3319⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4161,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u100 Z1854 100),Z2654,Z3670⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u100 Z2048 100),Z2840,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3942,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1145 21),Z2112,Z2887⟩,⟨⟨(R Z350 u69 69),Z4020,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u32 (R u28 Z1395 28) 32),Z2367,(R Z3182 u64 64)⟩,⟨⟨Z681,Z4117,Z681,Z681⟩,(R u32 Z1609 32),Z2481,Z3451⟩,⟨Z930,Z1905,(R u100 Z2692 100),Z3759⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3962,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u32 Z1193 32),(R (R Z2167 u108 108) u122 122),(R u57 Z2924 57)⟩,⟨⟨Z459,Z4039,Z459,Z459⟩,Z1500,Z2386,(R Z3236 u64 64)⟩,⟨⟨Z760,Z4133,Z760,Z760⟩,Z1732,Z2565,Z3524⟩,⟨Z979,Z1958,Z2767,Z3820⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3982,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,Z1235,(R (R Z2222 u75 75) u123 123),(R u57 Z2954 57)⟩,⟨⟨(R u76 Z499 76),Z4057,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1533,Z2413,Z3298⟩,⟨⟨(R u76 Z804 76),Z4149,(R u76 Z804 76),(R u76 Z804 76)⟩,(R u100 Z1796 100),Z2627,Z3619⟩,⟨(R Z1039 u92 92),Z2011,Z2806,Z3873⟩⟩,⟨⟨⟨Z288,Z4003,Z288,Z288⟩,Z1322,Z2340,(R u57 Z3111 57)⟩,⟨⟨(R (R u76 (R Z613 u75 75) 76) u108 108),Z4089,(R (R u76 (R Z613 u75 75) 76) u108 108),(R (R u76 (R Z613 u75 75) 76) u108 108)⟩,(R u32 Z1562 32),Z2432,Z3327⟩,⟨⟨Z883,(R Z4166 u60 60),Z883,Z883⟩,(R (R u100 Z1866 100) u108 108),(R u100 Z2676 100),Z3708⟩,⟨(R u21 Z1082 21),Z2052,Z2850,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3947,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1159 85),Z2132,Z2906⟩,⟨⟨Z399,Z4025,Z399,Z399⟩,(R (R u28 (R Z1418 u12 12) 28) u60 60),Z2373,Z3200⟩,⟨⟨Z708,(R Z4121 u60 60),Z708,Z708⟩,(R (R u32 Z1630 32) u64 64),(R Z2486 u108 108),Z3458⟩,⟨Z943,(R u37 Z1911 37),(R u37 (R u21 Z2710 21) 37),Z3764⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3967,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1200 32),Z2179,(R u57 Z2928 57)⟩,⟨⟨Z478,Z4043,Z478,Z478⟩,Z1507,Z2391,Z3252⟩,⟨⟨(R Z775 u75 75),Z4137,(R Z775 u75 75),(R Z775 u75 75)⟩,(R u100 Z1751 100),(R Z2589 u122 122),Z3566⟩,⟨Z985,(R u37 Z1970 37),Z2790,Z3827⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3986,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u121 Z1265 121),Z2299,(R u57 Z3011 57)⟩,⟨⟨Z503,Z4061,Z503,Z503⟩,Z1545,Z2417,Z3307⟩,⟨⟨(R u76 Z816 76),Z4153,(R u76 Z816 76),(R u76 Z816 76)⟩,(R u100 Z1800 100),(R Z2641 u123 123),Z3644⟩,⟨(R u85 Z1060 85),Z2031,Z2814,Z3877⟩⟩,⟨⟨⟨Z300,Z4007,Z300,Z300⟩,(R (R Z1338 u92 92) u122 122),Z2344,Z3129⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z4094,(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,Z1591,Z2450,Z3337⟩,⟨Z903,(R (R u100 Z1870 100) u108 108),Z2680,Z3715⟩,⟨(R u85 Z1104 85),(R u100 Z2056 100),Z2855,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3952,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1169 85),Z2141,Z2910⟩,⟨⟨Z404,Z4029,Z404,Z404⟩,Z1470,Z2377,(R Z3207 u122 122)⟩,⟨⟨Z719,Z4125,Z719,Z719⟩,(R u37 (R u1 Z1677 1) 37),(R u121 Z2516 121),Z3488⟩,⟨Z956,(R u101 Z1933 101),(R u101 (R u85 Z2736 85) 101),Z3780⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3973,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1215,Z2193,(R u121 Z2941 121)⟩,⟨⟨(R u76 Z488 76),(R Z4047 u60 60),(R u76 Z488 76),(R u76 Z488 76)⟩,(R u32 Z1513 32),Z2398,(R Z3260 u123 123)⟩,⟨⟨(R u32 Z780 32),Z4141,(R u32 Z780 32),(R u32 Z780 32)⟩,Z1757,Z2594,Z3579⟩,⟨(R u28 Z991 28),(R u101 Z1986 101),Z2794,Z3831⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3992,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u121 Z1277 121),(R u101 Z2320 101),(R u57 Z3015 57)⟩,⟨⟨Z525,Z4081,Z525,Z525⟩,Z1553,Z2424,(R Z3315 u96 96)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4157 u60 60),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1811,(R Z2646 u123 123),Z3663⟩,⟨(R u85 Z1066 85),(R u100 Z2044 100),Z2829,Z3881⟩⟩,⟨⟨⟨Z331,(R Z4011 u60 60),Z331,Z331⟩,(R u28 Z1343 28),Z2348,(R u121 Z3143 121)⟩,⟨⟨Z622,(R Z4098 u60 60),Z622,Z622⟩,Z1597,(R Z2459 u64 64),Z3375⟩,⟨Z921,(R u101 Z1891 101),Z2684,Z3721⟩,⟨(R u85 Z1108 85),(R u57 Z2076 57),Z2862,Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3915 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1133 21),(R u121 Z2102 121),(R Z2884 u64 64)⟩,⟨⟨Z343,Z4016,Z343,Z343⟩,(R (R (R Z1391 u75 75) u92 92) u123 123),Z2362,(R Z3179 u64 64)⟩,⟨⟨Z660,Z4114,Z660,Z660⟩,(R Z1603 u96 96),Z2471,Z3412⟩,⟨Z927,(R u101 Z1898 101),(R u100 Z2689 100),Z3746⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3958 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1189,Z2161,(R u57 Z2921 57)⟩,⟨⟨(R u65 Z441 65),Z4034,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1487 85),Z2382,(R Z3233 u64 64)⟩,⟨⟨Z747,(R Z4130 u60 60),Z747,Z747⟩,(R u101 (R u65 Z1704 65) 101),Z2560,Z3517⟩,⟨Z970,(R u101 Z1939 101),Z2764,Z3787⟩⟩,⟨⟨⟨Z173,Z3979,Z173,Z173⟩,(R Z1229 u96 96),(R (R (R Z2219 u75 75) u108 108) u123 123),(R u57 Z2951 57)⟩,⟨⟨(R u76 Z496 76),Z4054,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1519,Z2409,Z3293⟩,⟨⟨Z792,Z4146,Z792,Z792⟩,Z1785,Z2619,Z3615⟩,⟨Z1025,(R u101 Z1998 101),Z2802,Z3866⟩⟩,⟨⟨⟨Z264,Z4000,Z264,Z264⟩,(R u28 Z1302 28),Z2333,(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨(R Z533 u12 12),Z4086,(R Z533 u12 12),(R Z533 u12 12)⟩,(R u32 Z1559 32),Z2429,Z3321⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4162 u60 60),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u100 Z1856 100),Z2660,Z3689⟩,⟨Z1076,(R u100 Z2049 100),Z2841,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3943,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1156 85),Z2117,Z2888⟩,⟨⟨(R Z352 u69 69),Z4021,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u28 Z1396 28),Z2369,(R Z3184 u64 64)⟩,⟨⟨Z694,Z4118,Z694,Z694⟩,(R u32 (R u28 Z1611 28) 32),(R Z2482 u108 108),Z3452⟩,⟨Z932,(R u37 Z1906 37),(R u100 Z2693 100),Z3761⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3963,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u32 Z1196 32),(R (R Z2169 u108 108) u122 122),(R u57 Z2925 57)⟩,⟨⟨Z466,Z4040,Z466,Z466⟩,(R u32 Z1501 32),Z2387,Z3241⟩,⟨⟨(R Z771 u75 75),Z4134,(R Z771 u75 75),(R Z771 u75 75)⟩,(R Z1735 u36 36),Z2580,Z3525⟩,⟨Z980,(R u37 Z1959 37),Z2768,Z3823⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3983,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u57 Z1245 57),Z2224,(R u57 Z2955 57)⟩,⟨⟨(R u76 Z500 76),Z4058,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1536,Z2414,Z3301⟩,⟨⟨(R u76 Z808 76),Z4150,(R u76 Z808 76),(R u76 Z808 76)⟩,(R u100 Z1797 100),Z2630,Z3620⟩,⟨(R Z1040 u92 92),Z2019,Z2811,Z3874⟩⟩,⟨⟨⟨Z289,Z4004,Z289,Z289⟩,Z1331,Z2341,(R u57 Z3112 57)⟩,⟨⟨(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),Z4090,(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108)⟩,(R u32 Z1563 32),Z2433,Z3328⟩,⟨⟨Z896,Z4167,Z896,Z896⟩,(R u100 Z1867 100),Z2677,Z3710⟩,⟨(R u21 Z1085 21),Z2053,Z2852,Z3899⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3948,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1166 85),Z2138,Z2907⟩,⟨⟨Z401,Z4026,Z401,Z401⟩,Z1447,Z2374,Z3204⟩,⟨⟨Z713,Z4122,Z713,Z713⟩,Z1659,(R Z2487 u108 108),Z3460⟩,⟨Z945,(R u37 Z1913 37),(R u37 (R u21 Z2716 21) 37),Z3775⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3968,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1201,Z2188,(R u57 Z2929 57)⟩,⟨⟨Z479,Z4044,Z479,Z479⟩,Z1510,Z2392,Z3257⟩,⟨⟨(R Z776 u75 75),(R Z4138 u60 60),(R Z776 u75 75),(R Z776 u75 75)⟩,(R u100 Z1752 100),(R Z2591 u122 122),Z3569⟩,⟨Z988,(R u37 Z1971 37),Z2791,Z3828⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3989,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u121 Z1268 121),(R u101 Z2304 101),(R u57 Z3012 57)⟩,⟨⟨Z504,(R Z4062 u60 60),Z504,Z504⟩,Z1546,Z2418,(R Z3312 u96 96)⟩,⟨⟨(R u76 Z821 76),Z4154,(R u76 Z821 76),(R u76 Z821 76)⟩,(R u100 Z1801 100),(R Z2642 u123 123),Z3645⟩,⟨(R u85 Z1061 85),(R Z2034 u36 36),Z2815,Z3878⟩⟩,⟨⟨⟨Z305,Z4008,Z305,Z305⟩,(R Z1339 u122 122),Z2345,(R u121 Z3132 121)⟩,⟨⟨Z618,Z4095,Z618,Z618⟩,Z1592,(R Z2456 u64 64),Z3339⟩,⟨Z904,(R u37 (R Z1888 u5 5) 37),(R u100 Z2681 100),Z3716⟩,⟨(R u85 Z1105 85),Z2061,Z2856,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3953,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1170 85),Z2142,Z2911⟩,⟨⟨(R u1 Z408 1),Z4030,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1475 85),Z2378,(R Z3209 u122 122)⟩,⟨⟨Z720,Z4126,Z720,Z720⟩,(R u37 (R u1 Z1678 1) 37),Z2537,Z3491⟩,⟨Z957,(R u101 Z1934 101),(R u101 (R u85 Z2742 85) 101),Z3782⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3974,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1220,Z2194,(R u121 Z2942 121)⟩,⟨⟨(R u76 Z489 76),Z4048,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u32 Z1514 32),Z2399,(R Z3262 u123 123)⟩,⟨⟨Z781,Z4142,Z781,Z781⟩,Z1758,Z2615,Z3587⟩,⟨Z1012,(R u101 Z1987 101),Z2795,Z3833⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z3996,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u121 Z1280 121),Z2325,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z528,Z4082,Z528,Z528⟩,(R u32 Z1554 32),Z2425,(R Z3316 u96 96)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4158,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1817,Z2647,Z3665⟩,⟨(R u85 Z1068 85),Z2045,Z2837,Z3882⟩⟩,⟨⟨⟨Z332,(R Z4012 u60 60),Z332,Z332⟩,Z1367,Z2353,(R u121 Z3144 121)⟩,⟨⟨(R Z644 u5 5),Z4099,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1598,(R Z2460 u64 64),Z3380⟩,⟨Z922,(R u101 Z1892 101),(R u100 Z2685 100),Z3722⟩,⟨(R u85 Z1109 85),(R u57 Z2080 57),Z2869,Z3910⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
