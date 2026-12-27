import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1465863 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 12819308711) (lf 68725987057749) (lf 3244331)) (node (lf 936828446616682632) (lf 175926021685296) (lf 107598678058756990325784612) (lf 3211631)) (node (lf 999903581552459918) (lf 7315497029) (lf 141303419363505) (lf 123156577386536)) (node (lf 15906218149) (lf 102762974726248130400632900) (lf 1153060609606910140) (lf 15906218149))) (node (node (lf 13221601413) (lf 12819341499) (lf 121510330736797) (lf 3178821)) (node (lf 29139004465171) (lf 125908377247941) (lf 62129454227529) (lf 3391869)) (node (lf 99517413531813) (lf 7449747535) (lf 1007667) (lf 123159664394326)) (node (lf 11745419407) (lf 1761367) (lf 140204578824415) (lf 11745419407))) (node (node (lf 11208417415) (lf 8389107741) (lf 69825364418591) (lf 3440975)) (node (lf 1237015) (lf 14430036103) (lf 139104127590605) (lf 123154966773776)) (node (lf 11745435815) (lf 53331750412361) (lf 7852433461) (lf 11745435815)) (node (lf 132503030849681) (lf 972895731106496662) (lf 1157564759124345056) (lf 132503030849681))) (node (node (lf 900799099506311300) (lf 8523341883) (lf 6510288977) (lf 3318163)) (node (lf 120407060603027) (lf 119311039013061) (lf 132507191861423) (lf 117658213859356)) (node (lf 828755251310133384) (lf 8855446076609906966728) (lf 16846119099) (lf 828755251310133384)) (node (lf 11363464594523139899412) (lf 6376104027) (lf 3178761) (lf 11363464594523139899412)))) (node (node (node (lf 9798992004) (lf 12013854871) (lf 68725718556749) (lf 3391797)) (node (lf 936845489248239752) (lf 55531042054213) (lf 129757741859012) (lf 3375473)) (node (lf 253969) (lf 15906513101) (lf 1153054011731607728) (lf 123157382692916)) (node (lf 1433647) (lf 102762974726246480931749908) (lf 2089087) (lf 1433647))) (node (node (lf 7231862348606289805445) (lf 16845889723) (lf 8265136760400524181660) (lf 3408201)) (node (lf 46732801122309) (lf 1026932878649892996) (lf 1941613) (lf 3506557)) (node (lf 125906229469349) (lf 7449731087) (lf 2056419) (lf 139652339056726)) (node (lf 8781505959783715618958) (lf 103367511405016791359471638) (lf 1153061709118554302) (lf 8781505959783715618958))) (node (node (lf 1122313) (lf 139100906021021) (lf 140202833862815) (lf 3473749)) (node (lf 118208171532435) (lf 44535120437257) (lf 1080994217999302828) (lf 1376296)) (node (lf 1433767) (lf 62128917192781) (lf 2097336) (lf 1433767)) (node (lf 1080961229026328744) (lf 53332287348821) (lf 3219847) (lf 1080961229026328744))) (node (node (lf 112710479126669) (lf 69823216705567) (lf 123709890961617) (lf 3473761)) (node (lf 846763051944411276) (lf 972888033719779464) (lf 1144046262788145326) (lf 138548935098396)) (node (lf 163831125229612) (lf 6107603027) (lf 14020088513050675347516) (lf 163831125229612)) (node (lf 11363716799950764670996) (lf 16846135515) (lf 3195163) (lf 11363716799950764670996)))) (node (node (node (lf 2483200005) (lf 101167016493206) (lf 139103322218715) (lf 3522869)) (node (lf 10134659219) (lf 55531042021381) (lf 129757741613220) (lf 3482023)) (node (lf 1351717) (lf 13758931085) (lf 958547) (lf 116561655005256)) (node (lf 4228243495) (lf 121510599237829) (lf 14093884496544902398014) (lf 4228243495))) (node (node (lf 4764803079) (lf 1548349) (lf 53332690034775) (lf 3539273)) (node (lf 117110136283283) (lf 47833655336967) (lf 68726792429645) (lf 3408255)) (node (lf 125906229436549) (lf 16040730831) (lf 1859763) (lf 139653010145376)) (node (lf 7583703087) (lf 119311441748119) (lf 17249067261) (lf 7583703087))) (node (node (lf 9740205138888510980100) (lf 139100905906333) (lf 140202699514015) (lf 3408215)) (node (lf 14429708439) (lf 99135754527523827993837576) (lf 69826572574799) (lf 1753174)) (node (lf 10920940892388331929636) (lf 62128917192721) (lf 8389615675) (lf 10920940892388331929636)) (node (lf 3557187603) (lf 119311441764553) (lf 3326211) (lf 3557187603))) (node (node (lf 918828892453707908) (lf 140200551866527) (lf 1153045214564942032) (lf 3375461)) (node (lf 8117414155484147122316) (lf 1695949) (lf 13577312605488510992432) (lf 116558836432926)) (node (lf 12483674284) (lf 14698586323) (lf 14020088509751603462204) (lf 12483674284)) (node (lf 846777897163571364) (lf 14967070875) (lf 3375401) (lf 846777897163571364)))) (node (node (node (lf 10000343173) (lf 1515701) (lf 139103322218709) (lf 3408193)) (node (lf 14161207443) (lf 112713432342661) (lf 15973761190) (lf 3449251)) (node (lf 55528894308389) (lf 8707854109071898083468) (lf 974931) (lf 139651399532616)) (node (lf 12819243183) (lf 990910679573217428) (lf 141304358985919) (lf 12819243183))) (node (node (lf 10134560903) (lf 4094074925) (lf 53332690001951) (lf 3260747)) (node (lf 117110136283269) (lf 14430052551) (lf 139104396091621) (lf 3539327)) (node (lf 1368103) (lf 16040845519) (lf 8389566549) (lf 139654083887216)) (node (lf 62125695639569) (lf 118211661586583) (lf 17249050865) (lf 62125695639569))) (node (node (lf 110510650499205) (lf 1135011022429847708) (lf 1843297) (lf 3539287)) (node (lf 10404224882845128286226) (lf 119310502125765) (lf 17114734831) (lf 2064508)) (node (lf 97318121824421) (lf 114912724066449) (lf 16980599003) (lf 97318121824421)) (node (lf 1532083) (lf 15101272277) (lf 3482023) (lf 1532083))) (node (node (lf 113810124972175) (lf 140200551768223) (lf 1876195) (lf 3506533)) (node (lf 122608365592731) (lf 1679437) (lf 141303419363565) (lf 131951999451166)) (node (lf 12685025453) (lf 14698569875) (lf 141304224653501) (lf 12685025453)) (node (lf 846777897163456660) (lf 53332555817045) (lf 3506473) (lf 846777897163456660))))) (node (node (node (node (lf 1106053) (lf 12819308695) (lf 53332555767837) (lf 3309867)) (node (lf 7674638247921714299016) (lf 1613893) (lf 107598678076771388835266596) (lf 3244399)) (node (lf 999903581552427150) (lf 7315628109) (lf 141303419347121) (lf 138549740404776)) (node (lf 15906349229) (lf 102762089264516544363790356) (lf 1153060609606779068) (lf 15906349229))) (node (node (lf 11074183301) (lf 12685107355) (lf 139103053717661) (lf 3227975)) (node (lf 46732801122323) (lf 125907840311429) (lf 62129454227497) (lf 3416479)) (node (lf 95119098552453) (lf 7449731143) (lf 811091) (lf 125358687682646)) (node (lf 16040452263) (lf 103367511432038939215151174) (lf 140204578824383) (lf 16040452263))) (node (node (lf 13355901063) (lf 68723570810909) (lf 123710025195735) (lf 3375445)) (node (lf 47830836371463) (lf 963883583378350214) (lf 139104127590573) (lf 131951059927056)) (node (lf 11342766215) (lf 62127843434569) (lf 8523800663) (lf 11342766215)) (node (lf 97318390276241) (lf 999917878962077846) (lf 3162371) (lf 97318390276241))) (node (node (lf 900812293645844612) (lf 4228243487) (lf 12986944728738600517712) (lf 3375457)) (node (lf 981886983952621714) (lf 119310502109321) (lf 17114718415) (lf 123155772080156)) (node (lf 828759099802173576) (lf 8855446076609906933904) (lf 1144052860663316666) (lf 828759099802173576)) (node (lf 11363716799950764785700) (lf 104576584825608357357961242) (lf 3178773) (lf 11363716799950764785700)))) (node (node (node (lf 1089541) (lf 12819161239) (lf 51132995575837) (lf 3424565)) (node (lf 1543675923) (lf 46734143692805) (lf 129757741858980) (lf 3408241)) (node (lf 794655) (lf 14027432077) (lf 1153054011597390000) (lf 125356405981236)) (node (lf 3288719399) (lf 102762974726248130400518164) (lf 69826438225983) (lf 3288719399))) (node (node (lf 1105927) (lf 12550824091) (lf 9298167940976811278492) (lf 3424585)) (node (lf 10182981046450943836164) (lf 1026937276964839556) (lf 68727060930661) (lf 3539325)) (node (lf 125905424130181) (lf 100949364644900102929432590) (lf 2056403) (lf 125359358771296)) (node (lf 1450033) (lf 103367511432038939215052822) (lf 1153061709118423230) (lf 1450033))) (node (node (lf 40134925950983) (lf 103915996946589) (lf 122610245099679) (lf 3490133)) (node (lf 14429642899) (lf 48933703852041) (lf 1135039063399170220) (lf 1474612)) (node (lf 1368199) (lf 62128917192777) (lf 1769656) (lf 1368199)) (node (lf 1080961229026328720) (lf 48934106603593) (lf 3227907) (lf 1080961229026328720))) (node (node (lf 112711552868493) (lf 11732696719070832476190) (lf 141302345474265) (lf 3490145)) (node (lf 990878240020267148) (lf 972891882211819656) (lf 1974385) (lf 139648446742556)) (node (lf 1433773) (lf 6107619411) (lf 14020088513050675216444) (lf 1433773)) (node (lf 103916265447589) (lf 14832853147) (lf 3211559) (lf 103916265447589)))) (node (node (node (lf 4630683653) (lf 104465954029718) (lf 123709890977949) (lf 3309887)) (node (lf 10403094675) (lf 11953940561512800755716) (lf 15235342503) (lf 3506545)) (node (lf 29140078370853) (lf 15906611405) (lf 958515) (lf 117661166649416)) (node (lf 7449468967) (lf 121510599237781) (lf 14093884496544365527102) (lf 7449468967))) (node (node (lf 2617434119) (lf 4094124085) (lf 69825498701915) (lf 3162443)) (node (lf 99516339626117) (lf 47834057990151) (lf 68726792429613) (lf 3441023)) (node (lf 810742502202318980) (lf 14966972615) (lf 1728691) (lf 138553766936676)) (node (lf 62125695672361) (lf 122610110881991) (lf 141304359002337) (lf 62125695672361))) (node (node (lf 110510650499207) (lf 851282596235411612) (lf 9371954918371161194702) (lf 3424599)) (node (lf 14429642887) (lf 99135754527527676485877768) (lf 69826572574767) (lf 1835104)) (node (lf 10920940888539839889416) (lf 114912858284177) (lf 8523833435) (lf 10920940888539839889416)) (node (lf 1482931) (lf 14564384981) (lf 3350935) (lf 1482931))) (node (node (lf 43433863536647) (lf 12819226783) (lf 1153045214430691536) (lf 3391845)) (node (lf 990895282651824268) (lf 1794253) (lf 13577312605488510795824) (lf 117658348077086)) (node (lf 1417261) (lf 14295916691) (lf 141304224768237) (lf 1417261)) (node (lf 846777897163571348) (lf 14698569883) (lf 3408169) (lf 846777897163571348)))) (node (node (node (lf 11074084997) (lf 1515689) (lf 139103322218701) (lf 3473729)) (node (lf 14161240211) (lf 125908377215173) (lf 15168225446) (lf 3187075)) (node (lf 55528088969221) (lf 1695823) (lf 974899) (lf 117661971955796)) (node (lf 11879702671) (lf 972894631594852500) (lf 141304358887647) (lf 11879702671))) (node (node (lf 11208302727) (lf 4094074909) (lf 69825498701855) (lf 3293515)) (node (lf 810733704834072708) (lf 13490512007) (lf 132507057823949) (lf 1179664)) (node (lf 161631296610310) (lf 16040714383) (lf 8389566517) (lf 139654889193596)) (node (lf 7583703057) (lf 122609976533143) (lf 17249050849) (lf 7583703057))) (node (node (lf 110512261111941) (lf 1135011022027194524) (lf 6510338129) (lf 3359067)) (node (lf 87421711769747) (lf 110514274869385) (lf 16175194319) (lf 2080894)) (node (lf 101716705222821) (lf 132506252353741) (lf 16980598971) (lf 101716705222821)) (node (lf 1466515) (lf 14564368585) (lf 3514795) (lf 1466515))) (node (node (lf 927837190414786694) (lf 1144019321196232862) (lf 1876069) (lf 3539301)) (node (lf 855771350710796430) (lf 6241787981) (lf 132507192107217) (lf 138549069316126)) (node (lf 15906250925) (lf 981902380739747986) (lf 141304224522429) (lf 15906250925)) (node (lf 12819308723) (lf 68725987057755) (lf 3522857) (lf 12819308723))))) (node (node (node (node (lf 1204357) (lf 12416508055) (lf 68725987057741) (lf 3326251)) (node (lf 936845489248256140) (lf 46734412161093) (lf 107598678076773038304034852) (lf 3285391)) (node (lf 8191210140077751713934) (lf 14027432133) (lf 1153054011731837136) (lf 109963242962996)) (node (lf 15906218125) (lf 102762974726248130400632852) (lf 1139548160517701820) (lf 15906218125))) (node (node (lf 13221666949) (lf 16845873339) (lf 139103053652125) (lf 3342663)) (node (lf 29139004465157) (lf 125908377182341) (lf 57731139051561) (lf 3441021)) (node (lf 125905692598437) (lf 5302181903) (lf 811059) (lf 131955757547606)) (node (lf 16040583343) (lf 103366625961301253300994070) (lf 140203773386943) (lf 16040583343))) (node (node (lf 13356032135) (lf 103916399665309) (lf 140202833862875) (lf 3391829)) (node (lf 1252017190627065862) (lf 1646665) (lf 130307497500845) (lf 1277980)) (node (lf 1384615) (lf 62128917192783) (lf 17248755897) (lf 1384615)) (node (lf 132503030833321) (lf 999917328870719638) (lf 3187075) (lf 132503030833321))) (node (node (lf 86321394720901) (lf 8523341871) (lf 123710025212121) (lf 3408225)) (node (lf 1286173) (lf 972891882211819716) (lf 17114718383) (lf 125354795368476)) (node (lf 828759099802157192) (lf 1728595) (lf 2072701) (lf 828759099802157192)) (node (lf 11363716799950764785684) (lf 14967087323) (lf 3227925) (lf 11363716799950764785684)))) (node (node (node (lf 1409359877) (lf 104465954128038) (lf 68725718556701) (lf 3473717)) (node (lf 1812111379) (lf 55530236715013) (lf 125909249589412) (lf 3441009)) (node (lf 794653) (lf 14832738501) (lf 974965) (lf 138550545711156)) (node (lf 4228259887) (lf 119311307530437) (lf 14093884496544902529118) (lf 4228259887))) (node (node (lf 1543577607) (lf 16845856923) (lf 9298154428528259072156) (lf 3457353)) (node (lf 99516339626131) (lf 1630279) (lf 62129722662989) (lf 3359103)) (node (lf 125906229502117) (lf 14027448519) (lf 2056371) (lf 131956428636256)) (node (lf 3288719401) (lf 122610110882003) (lf 1153061708313116862) (lf 3288719401))) (node (node (lf 40134925950981) (lf 139100905971885) (lf 140202699612319) (lf 3539285)) (node (lf 10671546503) (lf 99135754527527676485877828) (lf 1135037413527748780) (lf 1638472)) (node (lf 57727112224777) (lf 53331750363153) (lf 2056315) (lf 57727112224777)) (node (lf 1466419) (lf 53332287348809) (lf 3252619) (lf 1466419))) (node (node (lf 95118293049477) (lf 12819325087) (lf 1013431976714764496) (lf 3514795)) (node (lf 990895282651873428) (lf 972891882211803272) (lf 62129856946257) (lf 98966650126366)) (node (lf 1532077) (lf 5839151123) (lf 14020088513050138345532) (lf 1532077)) (node (lf 101716973625493) (lf 14967070931) (lf 3309863) (lf 101716973625493)))) (node (node (node (lf 4630814725) (lf 104465551376534) (lf 121510733455517) (lf 3350935)) (node (lf 14161191059) (lf 117111747322053) (lf 16040648871) (lf 3539313)) (node (lf 55528357437477) (lf 14832738445) (lf 1007735) (lf 123158724870216)) (node (lf 7449600047) (lf 119311307415701) (lf 14093884494345342271550) (lf 7449600047))) (node (node (lf 4764917767) (lf 8389107771) (lf 53332690001999) (lf 3195211)) (node (lf 117108525670533) (lf 1468216364308684806) (lf 13429734148748914294828) (lf 3473791)) (node (lf 1026915284316102788) (lf 16040714439) (lf 137454121795762) (lf 139653278580836)) (node (lf 3288670225) (lf 119311441649815) (lf 17249067249) (lf 3288670225))) (node (node (lf 110512261111943) (lf 1135011022429913260) (lf 8265145767599913156766) (lf 3473751)) (node (lf 963857191810515078) (lf 99135754527527676485861384) (lf 1648379043718479918) (lf 1867876)) (node (lf 10920940892388331929608) (lf 132506252353743) (lf 8523833403) (lf 10920940892388331929608)) (node (lf 12550840499) (lf 15101272279) (lf 3416479) (lf 12550840499))) (node (node (lf 87420906365063) (lf 17114325167) (lf 1859683) (lf 3424613)) (node (lf 87421577519247) (lf 1794255) (lf 13577312605488242360368) (lf 123155906297886)) (node (lf 7315365933) (lf 14698602707) (lf 139105067180221) (lf 7315365933)) (node (lf 828761849185206420) (lf 9224371956933029675162) (lf 3424553) (lf 828761849185206420)))) (node (node (node (lf 13221568645) (lf 12416622761) (lf 139103322218653) (lf 3522881)) (node (lf 7748434236364146507923) (lf 117111478853765) (lf 15973531814) (lf 3219847)) (node (lf 55528894341157) (lf 5436465223) (lf 1007715) (lf 125358553464916)) (node (lf 16040468655) (lf 990909030104334484) (lf 141304358887615) (lf 16040468655))) (node (node (lf 13355786375) (lf 8389107765) (lf 69825364451415) (lf 3342667)) (node (lf 954848892909928580) (lf 14430101703) (lf 132507057823917) (lf 85771570872336)) (node (lf 11745435815) (lf 8781650092566125265038) (lf 7852564565) (lf 11745435815)) (node (lf 97318524493969) (lf 999917878962176198) (lf 141304224686305) (lf 97318524493969))) (node (node (lf 110512261177481) (lf 1564735) (lf 6510321753) (lf 3440987)) (node (lf 102815008792731) (lf 119311039013063) (lf 16175194287) (lf 92369446043676)) (node (lf 6789194545579406164104) (lf 132505178579089) (lf 17114816731) (lf 6789194545579406164104)) (node (lf 1482805) (lf 15101272265) (lf 3547567) (lf 1482805))) (node (node (lf 927837191354310790) (lf 516157) (lf 107598678076773038304280644) (lf 3309933)) (node (lf 999886538786652302) (lf 7315529805) (lf 132507192107185) (lf 139648580960286)) (node (lf 12684992677) (lf 1744981) (lf 139104127525053) (lf 12684992677)) (node (lf 12416606375) (lf 68725718605909) (lf 3162411) (lf 12416606375))))) (node (node (node (node (lf 1204359) (lf 12819259559) (lf 68725987057693) (lf 3375413)) (node (lf 936845489248256136) (lf 42336097181701) (lf 130307497435301) (lf 3342703)) (node (lf 253981) (lf 14832771277) (lf 1085498367919390896) (lf 117659824472116)) (node (lf 8707709976289488437388) (lf 102762974708232082422267924) (lf 1153060608667254972) (lf 8707709976289488437388))) (node (node (lf 13221798021) (lf 12819325083) (lf 9298167940976811344076) (lf 3375433)) (node (lf 46732801187861) (lf 954875284611965060) (lf 62129453998121) (lf 3473789)) (node (lf 99517145063557) (lf 7449862223) (lf 679987) (lf 138552827412566)) (node (lf 16040452239) (lf 103367511432038939215151126) (lf 1153061709118554334) (lf 16040452239))) (node (node (lf 7305658333200028598407) (lf 139100906021045) (lf 123710025097375) (lf 3424597)) (node (lf 10671546515) (lf 44535120453641) (lf 139104127393965) (lf 1294366)) (node (lf 11342766215) (lf 53331750395977) (lf 2097368) (lf 11342766215)) (node (lf 132503030833297) (lf 1777753) (lf 3195139) (lf 132503030833297))) (node (node (lf 95118293082253) (lf 8523341855) (lf 123710025179345) (lf 3440993)) (node (lf 121508719730829) (lf 936859236700815496) (lf 16040714415) (lf 131951865233436)) (node (lf 385069) (lf 5839167571) (lf 14020088513050675347548) (lf 385069)) (node (lf 11363716796102272647188) (lf 14832853203) (lf 3211543) (lf 11363716796102272647188)))) (node (node (node (lf 4630585349) (lf 104465954128022) (lf 105181121531399715726917660) (lf 3506485)) (node (lf 5570224147) (lf 55531042086981) (lf 1062975421309026468) (lf 3457393)) (node (lf 794641) (lf 15906480325) (lf 1007733) (lf 139650057355316)) (node (lf 7449485359) (lf 117112149942421) (lf 14093884496544902529086) (lf 7449485359))) (node (node (lf 2617319431) (lf 9224227824150620029082) (lf 1826911) (lf 3490121)) (node (lf 117108525670547) (lf 47834058006599) (lf 62129722662957) (lf 3383707)) (node (lf 125905692565637) (lf 14966989007) (lf 1859795) (lf 138553498501216)) (node (lf 62125695688745) (lf 119311441748167) (lf 1148555359906676926) (lf 62125695688745))) (node (node (lf 40134926016521) (lf 139100905971869) (lf 122609976598687) (lf 3359063)) (node (lf 118208171532423) (lf 99135164195684672269221896) (lf 1957999) (lf 1736788)) (node (lf 10920688686960707141640) (lf 62127843385361) (lf 8523849851) (lf 10920688686960707141640)) (node (lf 3959857203) (lf 53332287332425) (lf 3293443) (lf 3959857203))) (node (node (lf 112711552835717) (lf 17114325179) (lf 1153045214564942040) (lf 3342691)) (node (lf 990895282651873420) (lf 181425459019852) (lf 13577312605488510992464) (lf 109961766567966)) (node (lf 1532079) (lf 14430150867) (lf 114852565098911132447113276) (lf 1532079)) (node (lf 103915996881045) (lf 16846151899) (lf 3326247) (lf 103915996881045)))) (node (node (node (lf 9463472261) (lf 12416622761) (lf 139103053766813) (lf 3375425)) (node (lf 10403111059) (lf 125907840344261) (lf 15973761222) (lf 3252619)) (node (lf 29139809902597) (lf 15906480269) (lf 974947) (lf 138551887888456)) (node (lf 11879702695) (lf 990910679573217476) (lf 141304358985967) (lf 11879702695))) (node (node (lf 4765048839) (lf 68723570860085) (lf 69825498701911) (lf 3244363)) (node (lf 117110136348821) (lf 13893181639) (lf 13429788191944442740780) (lf 3506559)) (node (lf 1026919682631049348) (lf 13893165199) (lf 8389566565) (lf 138554572243056)) (node (lf 7583703081) (lf 122609976631495) (lf 17249067233) (lf 7583703081))) (node (node (lf 92918464454789) (lf 1135011022429913244) (lf 9371954918371161129118) (lf 3490135)) (node (lf 1269787) (lf 114912455614661) (lf 1648386740299874350) (lf 1966192)) (node (lf 10920940892388331913224) (lf 132505178595473) (lf 17114833147) (lf 10920940892388331913224)) (node (lf 12148170899) (lf 14564384969) (lf 3449251) (lf 12148170899))) (node (node (lf 96217938927759) (lf 17114325151) (lf 23757357155) (lf 3457381)) (node (lf 105014032031895) (lf 14631420108) (lf 13577312604388730732592) (lf 125354929586206)) (node (lf 11879686309) (lf 14430134419) (lf 141304224653533) (lf 11879686309)) (node (lf 846776247694688404) (lf 1810525) (lf 3457321) (lf 846776247694688404)))) (node (node (node (lf 11074117765) (lf 1531963) (lf 139103053717709) (lf 3547567)) (node (lf 1220629) (lf 125907571875973) (lf 130857051930790) (lf 3375485)) (node (lf 55528894275589) (lf 6376005711) (lf 1007699) (lf 131955623329876)) (node (lf 12819226791) (lf 990910679573102740) (lf 141304358756543) (lf 12819226791))) (node (node (lf 13355835527) (lf 8389107757) (lf 69825364418639) (lf 3359055)) (node (lf 954862087049461892) (lf 13893165191) (lf 139104396091565) (lf 116557896908816)) (node (lf 96218610196615) (lf 1712209) (lf 7852564533) (lf 96218610196615)) (node (lf 132503030849705) (lf 999917878962176150) (lf 17248952545) (lf 132503030849705))) (node (node (lf 756683911430455428) (lf 4228341791) (lf 6510321745) (lf 3277149)) (node (lf 120407194837147) (lf 119310502125705) (lf 140203907735727) (lf 109961632350236)) (node (lf 828759099802173604) (lf 132505178546321) (lf 17114816699) (lf 828759099802173604)) (node (lf 33538661720085) (lf 1008925627905638600) (lf 3383707) (lf 33538661720085))) (node (node (lf 97316510998665) (lf 516145) (lf 107598678076773038304280612) (lf 3342701)) (node (lf 999903581552459926) (lf 6241755205) (lf 141303419363537) (lf 116559507521576)) (node (lf 11611185293) (lf 51132995510293) (lf 1153060609606910172) (lf 11611185293)) (node (lf 12416606359) (lf 53332555767885) (lf 3195179) (lf 12416606359))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x164239ec1d3041d 0xd9c1d3473f8a9e 0x5f40bf80e88e83 0x146428f85908e87) (w 0x1d1e35186728e8b 0xe961d585190749 0x189c1d5c6af0c9d 0x1a8c3504749874a)) (q (w 0xc4418680f08e97 0xc541f282f68e9b 0x126218ac0e901da 0x88c07143e58a62) (w 0x223a7c0eb01e6 0xe5c1cc8025015e 0x1d4e2ab857e8ea3 0x1d561b383cb0709))) (q (q (w 0x1a7c3abc6af0d59 0x150c220856b0b22 0xa741cd47598a9e 0x1b341ed86ce8eb7) (w 0x1b341ee86d28ebb 0x193c35786428ebf 0x1d8e35186188ec3 0x160a3b2c69d0c69)) (q (w 0x1abc33147678aae 0x1dae2d885468ed3 0x182a3b6c7310e5e 0x9dc109476f8d32) (w 0x148c2404771828a 0x1dd613b820e8ee7 0x19943bbc6a30c89 0x1dd63ba86da8ef3)))) (q (q (q (w 0x126a3b4c7690c9d 0x19b4335477b828a 0x1df63b186088cd7 0x191a3bfc2b90781) (w 0x147c2c647818d32 0x16023c2c3a30f07 0x179c06247878aae 0x73c2c6826a8f13)) (q (w 0x144c0f0426b8a42 0x1abc34441e183d2 0x1e2e25c858683d3 0xbbc30186610c75) (w 0x75c0f9478d82d2 0x1e4605880088f1f 0xc9619283290f09 0xca61c185110715))) (q (q (w 0xe0e0b485d30c09 0x160a1c5c5250901 0x108c1cc4605849e 0x105421082f68f0b) (w 0x1e560bb81708f27 0x183a3cbc6a30c11 0x79c3ccc64b0cda 0x19223cec3870f37)) (q (w 0xe1c3cfc6770d22 0x51424e47a18902 0x1e9612781f28f47 0x5c23d3c13d0425) (w 0x12ac36a47a984de 0x1eb6336864a8f57 0x15223d7c5410f39 0x8742a447b18b62))))) (q (q (q (q (w 0x1ed625485868f67 0x8423dbc5530b21 0x105c17b47b98a66 0x1ef629383868f77) (w 0x1ab2301c60302d1 0x51c0b141e983d2 0xde407083f48f7f 0xfd60e987a481c3)) (q (w 0x1d423d2c76f0d49 0x1a6435247c18f26 0x1f163d2856a8f87 0x15aa3c8c0b90f21) (w 0xfa429a47c7880e 0x1f2e05a839e8f93 0xbdc0048421052a 0x1f363e0837106e6))) (q (q (w 0x1b5a3e7c2b90da1 0x1b2a3e8c6db0b6a 0x43436247d38432 0x1f5e1b787c10fab) (w 0x1f6636783cf0d99 0xaf41e380450fae 0x1b523e7c7cf0da2 0x1f5e25484ab0916)) (q (w 0x1a823edc1450d91 0xf1c2a347638ec6 0x182435185f28fbb 0x6dc25181e302a2) (w 0xf2436746a38232 0xfc422947df8f9e 0x3ee08180fb0666 0x15aa3f0c29b0919)))) (q (q (q (w 0x182c2eb86a508ba 0x4643f086d488bb 0x153c22e47e38222 0x16d42dc86db0db2) (w 0x1f961b882f688bb 0x1b1417687c106b2 0x43c086829b0d76 0x1a8c0a786d50092)) (q (w 0x17cc22e86d7036e 0xf1c0f186090baa 0x14d426087e48fcf 0x1b542ad829b0912) (w 0x1f9629d853f0db2 0xbdc004830f0f95 0x108c1b883730b0a 0x1b64362855b0f82))) (q (q (w 0x1fa6118823d0476 0xe7c3f5c0b50fa9 0x1f2a3f6c295083e 0x2408686c50842) (w 0x7823e5c29506e6 0x27c2e0845d88ba 0x14d41cd855f0ab6 0x151c22c82950f96)) (q (w 0xf1c3f487e50fc6 0x1f962b085348f97 0x5c43e582f706e2 0x86c0a481fd0d92) (w 0x1f7c2a58493008a 0xf3436682b7078e 0x27c22e47cb8f9e 0x1b641cc85c10a76)))))) (q (q (q (q (q (w 0x14d42ac83e90aba 0xf1c2a3845906e2 0x1f1436c445d8fc6 0x27c1fb841f03c2) (w 0x53a3f4c39b072e 0x17540c385f30356 0xbb435080490036 0xc4c183856b04ae)) (q (w 0x1fac1cf83f70842 0x243f6806f0db2 0x1f9c29087e906e6 0x1f8c0b681dd078e) (w 0x130c244406f852a 0x14ec29f86d90daa 0x117417b829500de 0x152c2a3813903fa))) (q (q (w 0x43c35d406f878e 0xa54176835908bb 0x1be03787da8fcf 0xdc42c284c705ed) (w 0x1b143e084230a56 0x8c411e823b0db2 0x124c02287cb00de 0x1b3415b87df078e)) (q (w 0x152c3e987cf079a 0x1f140f1406f878e 0x1f1629d8243080e 0x16d436a86a30dad) (w 0x153c00d86db0fc2 0x14ec3f187c50fce 0xf6c11d87ed0db2 0x10dc2d786da8f8b)))) (q (q (q (w 0x177c32783a3085e 0x146c290856b0d3e 0x1b6429d84070f8a 0x804364823b0fda) (w 0x152c09c86cb0436 0x152a3e5c3db0a8e 0x1f2a3e7c3db0432 0x148429387e90a56)) (q (w 0xa5409c87c50a26 0x86c36487e30476 0x1b2c1ed854b0a8e 0x1b6429d87e88a27) (w 0xe5c29a841f0a9a 0x1f8c289800906e6 0x86c0fe86c90476 0x152c02282ad052a))) (q (q (w 0x792289c6cb07b6 0x193c30583a30a4e 0x1a7c35285df0bae 0x27c2a184370ad6) (w 0x1b6c29d8243080e 0xfa42ae86d90732 0xfa61b8854d0ab2 0xfa43e2c1fd0a69)) (q (w 0x1b2c28982f706e2 0x152c3e686c50f9e 0xae415b83db0da2 0x124c24a8045055a) (w 0x4443eb43e980de 0x6dc253815109ee 0x42c36345138696 0x8b4082c1050f97))))) (q (q (q (q (w 0x144c36b85b50ac6 0x1a842ea85f30d16 0x804364823d0ad6 0x1b6429d82050436) (w 0xcdc19983f70846 0x15343e0875105ea 0x124c02281390a56 0x151c2a583e90d9a)) (q (w 0x144e08686c50d96 0x135417787650d01 0x163420283fb04ca 0x1a7c359856b0e7e) (w 0x193c32985df0bae 0x10dc2a784eb0746 0x16bc36d85c10a86 0x1b44161831b0666))) (q (q (w 0x7f429a836506de 0x1164156823d0402 0x1b2c36c853b008a 0xb0c1b787c08ea3) (w 0xa0c1664765808a 0x129c2ef839f0c4e 0x1b5c32780b50696 0x150c21b83a30012)) (q (w 0xd941b985b90846 0x16bc29a87510db6 0x114156820103fa 0x1b340378493092a) (w 0xccc28985470a96 0x1b143b282bd0da2 0x144e3ed83e9021a 0x1acc3a8c6990ca5)))) (q (q (q (w 0x152c10c85128ecb 0x1f0608187ca8a27 0x1f023e6c6990c55 0x16b23e7c2050402) (w 0x155c2d347db8402 0x1f8e02786ba8fbf 0x18043f3c6970b95 0x12243d547e98002)) (q (w 0x1fae24486d48f57 0x122424681810995 0x1fbe2b185348fdb 0xe72126c24d02e1) (w 0x7d40fc85330af6 0xe8c29381e68af7 0x177c2ea864f0c12 0x4640a885f10be6))) (q (q (w 0x8c09946098a7e 0x1b54244848d0986 0x27c3c886cb0c12 0x17d23f8c6c9055a) (w 0x13dc0a8868d0d32 0x122424684a90222 0xd941fb839c8fe7 0x193c33383a308c6)) (q (w 0x17c42fa85df0bae 0x1b2a3fac4370a86 0x1b5408881190af6 0x9322bdc7f302a2) (w 0x1fce0f9824d848e 0xab43f887f50af5 0x150c24980450272 0x13ac2c485c1086e))))))) (q (q (q (q (q (q (w 0x15ee36481b708b2 0x9743f8c0fb0d8d 0xe943a280c10216 0x177c32786ad0746) (w 0x15ec14182cd0c4e 0xd2c0a286c9094e 0xccc3e7854908b2 0xfa436682c3066e)) (q (w 0x1624156804500de 0xf4c36884370a86 0x99c3f8457b8a26 0xe9439f80c104ba) (w 0x189c2ef864f0d5a 0x162422c82ad059a 0x1fc636884370a86 0xdac1f180d70201))) (q (q (w 0x172431a82ef07f6 0x99426a86c70d02 0x1cfc2c6825d04ce 0x10dc2a1865d0d66) (w 0x1f9c31b40d78a9e 0x23c32ec2ef0002 0xe94025804d06d6 0x18ac32982d10746)) (q (w 0x1fc41a380d70bae 0x1b4421b8543055a 0x163413284d48fcf 0x1fd62a7873f0fe3) (w 0x40c103826d0fdd 0x30400080c30d8e 0x30c00a81528187 0xbbc31b85cd0b96)))) (q (q (q (w 0xe941b2836b011e 0x175c2fa86530746 0x4e41a382c901ae 0x1b6421b85430b12) (w 0xb4c3e680d68fdf 0x159a007c00f050e 0xbfc18085df0d3e 0x18dc3fa82ef0d5a)) (q (w 0x172c2e485cd0d02 0xdac04780c30b8e 0x150c2c483650a22 0x118a143c6d90a9e) (w 0x175c33180d705fe 0x10dc32786530bbe 0xe8c14383a48fef 0x1f9c3f7800f0fee))) (q (q (w 0x1b4421b8543055a 0x18c043400f8db2 0x43c35d82870016 0x12241d183a50a06) (w 0x11415682830fee 0x1b6436b84370a86 0x1b3436484a50daa 0x35c2028462850f)) (q (w 0x3123f3c4370cce 0x171c2e485e70216 0x23c1d140c58002 0xe94025804d018a) (w 0x175c3158653059e 0x1b3415682870fce 0x1b2436c84370a86 0x83c1148562811f))))) (q (q (q (q (w 0x2c00481db0a6a 0x18dc2e685cb0186 0xdac1b680c105de 0x194c1d183a506ca) (w 0x23c1a380d70bae 0x1b3415686c9001e 0xcb419b831b05ea 0x162402282c30666)) (q (w 0x1b6436884370a86 0x15ec36b85b9028a 0xcdc19987cf0a92 0xfa428983d30586) (w 0x3e022849300de 0x76c29a8599041d 0x1754350856a811f 0x31615287ec8187))) (q (q (w 0x129c21c87490599 0x31c36480c10d8e 0x241a58145011e 0x1fb40628283071a) (w 0x1b5c2498045055a 0x35e0e981f4811f 0x44408c86cb0f22 0x1a342eb85f502a2)) (q (w 0x51436481b709ee 0x23c36a84ab0942 0x16d436c86d70696 0x152400786db0b62) (w 0xbc419b83330f9e 0x144c1e986d10586 0x11409c83e90d9a 0x12ac3e8400f80de)))) (q (q (q (w 0x23e2b585710a9e 0x150c143c4370745 0xa2425487ea86cb 0x1f3c2a5438d8506) (w 0xe8416183df066e 0xb14007804508b2 0x81c10487c087d3 0xbdc1ba85590a6a)) (q (w 0x124c1f486d1057a 0xb341c684f68a27 0x1b241c6c4a7036e 0x1304244457b828a) (w 0x166614182890daa 0x1aec36280690101 0x554087810d0092 0xb3431785db0bf2))) (q (q (w 0x51436484a7036e 0x4e415685130b32 0x3c367806f0926 0x144e2dc86d70696) (w 0x924128814902e1 0x100c36280f30bcf 0x19141c38381013e 0x128416686290baa)) (q (w 0x166424486d50a7a 0xc1418383090616 0x1164156851306c2 0x3c367806f0926) (w 0xfa436882bd058a 0x144e2dc86d70696 0x926124825102e1 0x27c20186c501e6)))))) (q (q (q (q (q (w 0x175432283870702 0x14f425082cd0c52 0xc2c2cc84890daa 0xd8418283070612) (w 0x1b5c1a582c508b2 0x1d2621287ba8beb 0x2426380250631 0x37404982f702e2)) (q (w 0x92407980ef01be 0x156407043198e92 0x1a403282f70012 0x1b14070c7490632) (w 0x1ec03e85f5021a 0x11415685130342 0x3c367806f0926 0x16e41f486d1057a))) (q (q (w 0x1b2408c848080f7 0x1b2c2ea81c30ce6 0x8c0598629030e 0x12840b88009059a) (w 0x3bc36a855b0126 0x1664244858501e6 0xd8418283090616 0x1b5c16282ad06c6)) (q (w 0x1f2a03ec2490e92 0x124c03e845d01c2 0x148c28886d70696 0x116402286d1057a) (w 0x174c2e841878292 0xd8e0eb809c8617 0x16e41f4806f030d 0x1f5400786cf00f6)))) (q (q (q (w 0x61e291847c80f7 0x7cc136817d02e1 0x14460e9873d03ea 0x1724340845b0fe9) (w 0x14641b482ef0c6a 0x13ac20085390702 0x144e35885b50db6 0x174605980ad0011)) (q (w 0x1f4c36281d303e6 0x8c411e82410d96 0x17d60ec85348ba7 0xbdc0b883750ac2) (w 0x1b5424484bb097a 0x144a339c2830512 0x1a842ea83470682 0x15ac35285d70c8e))) (q (q (w 0x1b6c2a785390ba6 0x14421a3c4010b6a 0x1b1c36587d301a2 0xb340a6810b03c6) (w 0x149c04f8347059e 0x191c33983810652 0x17542eb86290c16 0x174c2b586a10d4a)) (q (w 0x1bc2498045055a 0x100429c86d1057a 0x514364800f0d9e 0x16d436d854f07d2) (w 0x5360a4807b0db2 0xe32167c66b08c5 0x12221a3c6290d16 0x1b5425483810506))))) (q (q (q (q (w 0x15ac04785710a3e 0xd1c2ea86450d42 0x53436b834b0ba6 0x1bc2498045055a) (w 0x1b3c36c84010a72 0x1ec0a286c9001e 0x23e1d5869e80f7 0x195a0a6c4a90f55)) (q (w 0x174c2b8438d8cda 0xe04141814d07d3 0x14e41b386430d3e 0x16417645138802) (w 0x36c3ba80090a8a 0x9dc2d780ff0a5a 0xa0c35d86c50d8e 0xcfc1a8810d0216))) (q (q (w 0x199432384630702 0x1a8435285d50bae 0x145406085d30ad6 0x177c32783a3074a) (w 0x14e415683670a26 0x13da32bc5890802 0x188414984a308b6 0xbe417786330b8a)) (q (w 0x16bc0db855d05ee 0x5340a282770d92 0xe041c282830026 0x17542eb868b0c8e) (w 0x124c24a86a10d4a 0x1b5c1b382b700de 0x1b3c36c84010a72 0x1b1c2188435001e)))) (q (q (q (w 0x1b3415c86d10872 0xde42ae87c488b7 0xa5c2a5800905ee 0x53436a82d9004e) (w 0x116c1f487d70956 0x170429c84010cae 0x124c02284590db2 0x1b4436b8495056e)) (q (w 0x1b3c03d86cd0572 0x3821f4c06f001e 0x1aec36286c70292 0xcfc1a8810d0216) (w 0x1b6c21b804508c6 0x2b43c740e18da2 0x9742a6859086a3 0x24404a820f0a6a))) (q (q (w 0x26c076445b83b6 0x195e2c8854d0a6a 0x99c10780c70d8d 0x76c22d865704ba) (w 0x1b1c06d80ec88b7 0x182232bc65704ce 0x1224304c6d50946 0xe1c29a82830ae6)) (q (w 0x150432b809f012a 0x4e40ed845b0fa6 0x1acc32785df0c86 0x150c1d186530bae) (w 0x9241b385b10db6 0x1234304445b836e 0x182604f80250046 0x128c32bc11902a1)))))))) (q (q (q (q (q (q (q (w 0x3c41f985348eeb 0x130400f857305ee 0xa7c078c48d0912 0x7f430487750daa) (w 0x150c09c82ad0fa6 0x5c23c7c5b10db6 0x130c078879183b2 0x18243ba86d50912)) (q (w 0xfd2078c249055a 0x3c436547ab8166 0x1e3c2a582d90f56 0x9240db845b0012) (w 0x1b140a281490d92 0x198c07083f70806 0xe8c32785df0be2 0x16c436d8543086e))) (q (q (w 0x11409c86d707d2 0x1b441b382b70926 0x1b3c03d86cd0572 0x386156806f001e) (w 0x1acc2b5827d0e7d 0x194c2ef85d70d3e 0x1004078c3a30c9e 0x150c21b854f0a72)) (q (w 0x16d42dc86db0db2 0xae4368836701c2 0x1bc156807b0d9a 0x3c203dc00f0d9e) (w 0x14e42a783670a86 0x174c2b540e18802 0x3621f4c69f01e3 0xda41f18385011a)))) (q (q (q (w 0x17a431a864705de 0x1a0435285c90bae 0x43413e87f50ad6 0x14e42a784630682) (w 0x1cfc13382610802 0x175435080f0811b 0xbdc17c808d0cca 0x1cfc13386c70896)) (q (w 0x100429c854f085e 0x175c35280f0811b 0x52433983810c8e 0x196c356808d0a32) (w 0xae436683e90bbe 0x14e420080e10da2 0x16e436d86d90a9e 0x11415684eb0b6a))) (q (q (w 0x3c367806f0926 0x23603d8333085e 0x1b3c24982ad0af5 0x199c2eb862b001e) (w 0x118c33485d90d1e 0x10bc04686d70696 0xc5206cc06f00f6 0x27c08686c50bce)) (q (w 0x193c2ef8643070a 0x114c2a183f10746 0x10bc22c85b10db6 0x1b441b3807b0666) (w 0x1b3c06c86cd0572 0x3c6156806f001e 0xbe636587d30e79 0x44418ac48d0da9))))) (q (q (q (q (w 0xa0c17c81e30eea 0x17cc30586470702 0x1a8435285d50bae 0x174c364856b036e) (w 0x145428d80c1028a 0x177c32783a3074a 0x1b642e085130b3e 0x11409c845901e2)) (q (w 0xd9c03d842f0926 0x36436682b90da2 0x3c367808d0dae 0x14d206cc2ad00de) (w 0x114c1f6855903a6 0x1f4c2a540f18742 0x3c436883b307c7 0x14e436586d90b62))) (q (q (w 0xe1a078c3330a82 0xc6404f807d0a46 0x19142cc806901e6 0x175417b84570d76) (w 0x14d41a38559021e 0x5240fe86c90492 0x1b342a5834b028a 0xab415c83b3076e)) (q (w 0x23436b8333008a 0x16c420186c507ee 0x3c406c84010db2 0x1164249806f00f6) (w 0xa203ec00f0d9e 0x1b40c082df05b2 0x152c0db85850c12 0x92417c800902e2)))) (q (q (q (w 0x76c0ec81fd0d92 0x5140a482070412 0x150c1f685590a6a 0x1f436882c308a6) (w 0x1b1436c85b10db6 0x3641fb84030802 0xccc04686d701e2 0x1164156807b085e)) (q (w 0x1bc24980450272 0x14d2014c00f0d9e 0x29c1c2407b8ab2 0x5c203ec5410806) (w 0x15642ad82f7098e 0x1d2412485870b06 0x1b5a06cc149011b 0x159c254814d0a0a))) (q (q (w 0x36436c84010a9e 0xf7c15b82d905ba 0x124c24a84590a8e 0x150434f83a10052) (w 0x177c321807d0d8a 0x10dc2a183a30c9e 0x3c3678367055a 0x1f4c2a440d980de)) (q (w 0x15aa06cc02901b2 0x3742b140f18a9e 0x1b1c07f808d01be 0x14d4086810b0d8a) (w 0xecc0a4820103fa 0x151c2a483af076a 0x1b4415e80290926 0x1202046c6db01b2)))))) (q (q (q (q (q (w 0x1f6a06cc119094a 0x1b442a385490766 0x46418a414d86ce 0xe8c28d81e30222) (w 0x177c2eb864f0c16 0x15ac16c869f0d4a 0xecc2a682c30da2 0x16b42d4842f0666)) (q (w 0x114156823d0402 0x124c0a287d30d92 0x2340a6840100de 0x151c24a800f0d9e) (w 0x16a2037c0290a92 0x5362ab85490402 0x53436c853900dd 0x3c3678029011a))) (q (q (w 0xecc2a3400f892a 0x175c35285668053 0xe12037c3850c8e 0x5ec282408d86ce) (w 0xa42d6414d8a12 0xbe61e985468053 0x55218ac55f02e1 0x18bc2ed85f9036e)) (q (w 0x556253834b05a6 0x17e418cc66d0c5d 0xebe1448380868f 0xe121dbc7810d49) (w 0x1a94325856b0a3e 0x182c30785d70bb6 0x17342e5800087d3 0xfa629c83e887db)))) (q (q (q (w 0xfc62eb86470709 0x15ac0f286a50a4e 0xa1a229c53907d2 0xd9c2a183850ec2) (w 0x115e1ef8546850f 0x38207fc0dd01fd 0xdd43f240e1886e 0x14161c1868688b7)) (q (w 0x144e0a48791041d 0x17ea2bdc1d303e1 0x5040b845998bba 0xd2c25382d28b3f) (w 0x172e2ee86108b93 0x35a2e6c7e902d1 0xfa40f245d78432 0x5a22ecc53907d3))) (q (q (w 0xedc1c245db8c02 0x177e31b82ee8bbb 0x92e125824502e1 0x1a841c0851f0ad5) (w 0x1a3a2eac5d50c8a 0x16c439a45e78d22 0x1d1c31445e98e66 0x17ee0db87748bf3)) (q (w 0x18a300c02303e5 0x5f40f946098036 0x1846348862c8c17 0x1cf2316c2190af5) (w 0x130c245462f8432 0x123414183868c6f 0x191e29085908c8b 0x170e2e285c30001))))) (q (q (q (q (w 0xe922e2c6910bed 0x155c2d4465b8182 0x19a61b383648ccf 0x1412339c5210b19) (w 0x16440ca84d504c2 0xa5c244468f8b1a 0x1ab60e987f28d43 0x12323c7c3db0a95)) (q (w 0x8f42b447bb854a 0x1f3e290856a8f8b 0x1f461b981db0a69 0x1f5e05780db0139) (w 0x19b633686790909 0x14223edc6af0be1 0xdcc3c247e58b72 0x90c05383e88f0b))) (q (q (w 0x12ac2b343e98a76 0x141628284d48fcf 0x13b411b8321032a 0x118c2c6873f02ea) (w 0x198c35985670ad6 0x194c35786990d3e 0x14ec2a186690c9e 0x14d20bac4010a9e)) (q (w 0x5d2115c22d0456 0x88c12a4175886e 0x15a434886a68447 0x1a8c2fd85210bee) (w 0x8b6255823d0a76 0x96212ac6a90fcd 0x5b412d44ed82fa 0x7a4278425784ae)))) (q (q (q (w 0xf742a3425b8b1a 0x194e1ea85468bef 0x8b439584c50911 0x1c04384872f0e5a) (w 0xb7416c83dd029a 0xccc2a382f70586 0x16a42d6855d062a 0x80410c86670052)) (q (w 0x11409c81450292 0x152400784950926 0x8b610c85488053 0xe02014c0290db5) (w 0x124e1448571076e 0x1b6c334c5b70da5 0xfa2014c00f0052 0xf7c2a543e9881a))) (q (q (w 0x110413385908d53 0x1f9e292847e8e03 0xedc2b547e983ce 0x90c053840d0eaa) (w 0xf4c2a547eb8a76 0xaf415b83de8fdf 0x1fd620683848fe7 0x15220f4c1e909e9)) (q (w 0x5b413d47f78b7e 0x11e424d47f982d6 0x1400180d48ff7 0x1f0e3e186748ffb) (w 0x9623ffc4850ad2 0x180431648018442 0xddc1e0460183a6 0x1f6c32748038196))))))) (q (q (q (q (q (q (w 0x1d043b083848c9f 0x1f6e22485aa8ec3 0x152a402c53d070d 0x17742b5480787ba) (w 0x177629c854f081a 0x5b40ea813503e1 0x10c02282109013 0x203619a84e89017)) (q (w 0x12622fcc5f905a1 0x1a64346480f88f2 0x204e34484f49023 0xe2440ac3b70add) (w 0xe2629b828f0962 0x11fa33ac6990ce9 0x12cc08a856f0f86 0x1e7c23e46998a6e))) (q (q (w 0x205e25585688f3f 0x4e426782ad093d 0xa2425587fe9033 0x192e336864a8fff) (w 0x13b2336c6910ced 0x13b60fa81f30442 0x13dc315c8110c55 0x19de027834f05aa)) (q (w 0x8320d4c0770351 0x37411746918292 0x206e14184809023 0xbaa40ec4cf092d) (w 0x6643ca481f80be 0x208e01e849a9043 0x7c2412c5290b51 0xc2c00048278a62)))) (q (q (q (w 0x13e02782d48617 0x40a414c14b0421 0x150c380407780ee 0x20b6110827a9057) (w 0x1ea23acc2670eb1 0x4c40fa47a984ea 0x20c60d1820c905f 0x20ce2ab82750b52)) (q (w 0x74c39e819f0421 0x20b639e882d106b 0x1b0a305c60b03e9 0x1d620dac1b7036a) (w 0x906120840d0a72 0x40a30ec61f0c39 0x68613982130342 0x11043808765074d))) (q (q (w 0x72230fc5430a9e 0x144441646c382ee 0x14460e981f3106a 0x1d660e988330499) (w 0x8323b2c2750d21 0x9cc34840418082 0x1ffe29c87fe8d23 0x175a416c3cb0e81)) (q (w 0x12ec35048338222 0x2076156881c8d43 0x20de2a080a70fe9 0x1d8241cc479092d) (w 0x153c3ff476186ce 0x192e32583809077 0x16aa380c54f0e01 0x9c618a817104e2))))) (q (q (q (q (w 0x1c5e38b82890e65 0x18023dfc0550f7d 0x86c2a546018432 0x20fe1eb854a907b) (w 0x1fd206cc53f01b1 0x150c38047f58a72 0xa1e1e482868e03 0x20ea070c3c901c1)) (q (w 0x10241c4483b8942 0xc9621f83248713 0x1ba0bac3c902e9 0x6e433b406f8a72) (w 0x19de25087fe8373 0x22e7c5cf0001 0x17f40b440018b8e 0x5a62ff81688b8f))) (q (q (w 0xbba2fec63305dd 0x18e417745ff8c6a 0x18d631d82ee8c67 0xcaa177c63d05dd) (w 0x190419546398c7e 0x11de33784768657 0x171a31cc6af0c71 0x1a6c2fe45c78d36)) (q (w 0x634e80008bfb 0x17fa0b4c69d02d1 0x1a5c2f245ff8d3a 0x188e34b86228bcb) (w 0x173a319c6850c65 0x198431a45cf8cc2 0x17be30a85ee8c6b 0xc92289c5130425)))) (q (q (q (w 0x14fc35143258a86 0x6e625381b88c2b 0x1fa2135c51b04d5 0x464242463b8232) (w 0x4641c581e28c7b 0x7440e785cc8717 0x7840f281170b9b 0x1e5c3a3838a8c7f)) (q (w 0x1f9c0f1438b8a7e 0x1aac35285cb0cea 0x46425184ab0ad2 0x14dc40b46418a76) (w 0x19be276820c8cc3 0x1324342c1830b05 0x1a6e0cc81ca8d2f 0x1efc0b08177026d))) (q (q (w 0x9640f9469d828e 0x157e296855f0c16 0xfb2351c7a9041d 0xe9c1d2836d0562) (w 0x1cd414487188d5f 0x74c09381f48fcf 0x1ffe0a180088fd3 0x126234bc6970afd)) (q (w 0x19b423f4817828a 0x1474421c60d1083 0x14fc251864103c6 0x190429084ab0232) (w 0x75401181f08c83 0xd2c16a48099012 0x21162cc815685ab 0x792423c1810991)))))) (q (q (q (q (q (w 0x1ef63cb87770f7a 0x114e22985210bb1 0x13c22ecc5570b55 0x20240f94849899e) (w 0x10cc3db480983aa 0xd141a482ee8867 0x212e29583c08f6f 0x12de31a867d096d)) (q (w 0x13d233ec3f70f69 0x674361484d899e 0x21462ad8582909f 0x214e21180b70731) (w 0x22242ac3130b05 0x19402c82f706a6 0x9a6134859080b3 0x6360c6818f0b1d))) (q (q (w 0x17620c7c2730351 0x68c12641a984ee 0x7dc296858290af 0x216e15c849690b3) (w 0x2242ec34105a5 0x52410a485f804e 0x218e008815290c3 0xf461b783d10efd)) (q (w 0x10aa26ac68309a9 0xcf2341c39b061a 0x1e41ab84db057a 0x52424c4079889e) (w 0xda41c0433d89ba 0x165428a859286af 0x164e14682d086d3 0x16322cac7c308f9)))) (q (q (q (w 0x180409a47c3899e 0x1272432c2190af6 0xc3417b486789ba 0x1272434c3990736) (w 0xe62435c4db057a 0x1e1a436c36f07a6 0x16c42ec47878b62 0x3d607a808090df)) (q (w 0xb92438c2c10781 0xb92439c2eb003a 0x21543c348758556 0x21de1bb800890ab) (w 0x219243cc54f0b19 0x7ca43dc2190eb2 0x18b243ec0b70496 0x1d6443d85810302))) (q (q (w 0x1d6610c85b10aae 0x151a43dc3c70a95 0xf6c2a3487f8b6a 0x220e19884e89103) (w 0x1262442c13d0419 0x221e2c484970052 0x10c19983bb0585 0x222604b80e28777)) (q (w 0x1c2445c29b0269 0x1c60428087002e 0x15fa043c2b91005 0x1adc1b4488d8972) (w 0x22462f384f4911f 0x1ac201dc03b1045 0x222a061c54f0186 0x18841494823853a))))) (q (q (q (q (w 0x182c09a42938b86 0x15543c6462183ea 0xda42c8832309a6 0x222e1d587570746) (w 0x224e25e812d0915 0x192a44ac7a90ccd 0x3c24c464b8512 0x22662678897892e)) (q (w 0x223a40ec81d06d1 0x14f41d7489b871a 0x22762dc8548875f 0x122244fc4790915) (w 0x228e25488a188f2 0x20c2452c5430e7d 0xdbc1e04831834a 0xf6c411839e914f))) (q (q (w 0x22a60a587fa9047 0x10431748ab9016 0x334414404183a6 0x22be23c8896915b) (w 0x13442c648b1899e 0xabc19286389167 0xc963ab83ab09a2 0xb9231cc8b10b19)) (q (w 0x1d8245ac3d70572 0x20c418a48b78a86 0x16b63d485ad0b56 0xe1a45cc00f0789) (w 0x34c45348bb8f3e 0xf3c1448328914f 0x22f623c85348653 0xe62320c23d0c81)))) (q (q (q (w 0x217a45fc397004a 0xe740fc81f303ae 0x2d414e839e83af 0x230e15b84969183) (w 0x4ca462c0a703c9 0x121c1ce48c78302 0x232e15c82e89193 0x21d2466c4230b09)) (q (w 0x1394333487390e6 0x172c33d487584f2 0xefc19983c0919f 0x21b6211886c91a3) (w 0x234e1cc830d0735 0xf12341c6830731 0x151a46ac44f057a 0x16fc2a348d78b6e))) (q (q (w 0x122a46dc3d511b3 0xfac1cc48dd83d6 0x61426548df87e6 0x238e23c848c91c3) (w 0xc241cb852b0afd 0xd3c27a48e5860a 0x16ec2a341bb8376 0x239e0db84f4869f)) (q (w 0x1242474c5b90a8d 0x51c0b048eb8222 0x23be1ba83be91db 0x1222478c1450421) (w 0x14bc463c48d118e 0x23d60a2816091e7 0x23de23c812b0919 0x4ca47cc4410745))))))))) (q (q (q (q (q (q (q (q (w 0x85c0f948fb82fe 0x85c09480d691fb 0x23fe02d816081af 0xf0c1df82c110ed) (w 0x24060ce84e890ef 0x240e09481d503e1 0x24160a081bf02c5 0x4ca483c3d90a8d)) (q (w 0x12240be8909804e 0x15fc294890b8916 0x24362dc84b90f16 0x7d2487c4790ef5) (w 0x7d60e98219016e 0x244605180a90615 0x15fc0c1822102e1 0x640ae49138b06))) (q (q (w 0x17340f249158046 0x153c12187c68b9b 0x245e0a2820c8f8f 0x245248cc03902c5) (w 0xa24240491582f2 0x49c00c81609237 0x203e0a4880e923b 0x17da3c1c783074d)) (q (w 0x4b431b491f8b76 0x248e18782a69243 0x1632492c5b70a91 0x232493c54f086e) (w 0x504433408d8802 0x24a619a82c290cf 0xc24244492b8932 0x24be26c8886925b)))) (q (q (q (w 0x1ed2498c2ad121d 0x61426447b58462 0x86c2a44933862e 0x24de20e8582926b) (w 0x228249cc5bb120d 0x14ac1ce493b8722 0xcbe1978472927b 0xa9a453c2c1114d)) (q (w 0xc5c470493f804e 0x10610c804091c3 0x23923f4c2170fd1 0x14fc31e48e5860e) (w 0x157e2ab855e8c7b 0x1f1a42ac55710a9 0xc34e47c78a76 0x1ef62a087bc8d3b))) (q (q (w 0x18ea2eac5390ba9 0x10fc192463b8a7e 0x1e0e2a18782864b 0x249a42ac5b110a9) (w 0x15434e49278a86 0xc961a183248d3b 0x25061fc83ff05dd 0x161c42c852b1191)) (q (w 0x2dc12784230b06 0x142427082f69193 0x1324154815b05c2 0x5c4013830f026a) (w 0x6041cc839d03e6 0x14ac296855b0ab2 0x93c30288590b0e 0x1b320adc423016e))))) (q (q (q (q (w 0x24cc07944e18fc6 0x16cc3ef45098b0e 0x1f8e3cc81e08c0b 0x24fa42cc4db112d) (w 0x1202499c48b061a 0x233e29f81e7119e 0x149c2b583b70fe9 0x14d23fac5390a42)) (q (w 0x64c26b493f8aae 0x10ec21c87289287 0x1bcc21b86fc8877 0x165c29a443b8876) (w 0xcbe197846e928b 0x13d2237c5b10fbd 0x22ca0c5c18b0326 0x18ea28cc51f0a32))) (q (q (w 0x74c47e47df8e8e 0x7a60f483689167 0x11fc18084af0f19 0x10f42c643018902) (w 0x189415a48fd8aa6 0x10f421f878c928f 0x252e30e82809293 0x16cc0d4494d8d56)) (q (w 0x253e297839c8353 0x12e423c89331141 0x146c3234951921a 0x254e1e986d08c8f) (w 0x1b624aac5b91269 0x254c3674957913a 0x256e1f2821092b3 0xbba40bc479102d)))) (q (q (q (w 0x170c2f0495d9222 0x257e1eb883c8bc3 0x13d24b0c34b03d1 0xabc16649638696) (w 0x32c1df49658682 0x161436c43bf86ee 0x224b3c3f70802 0x25a63df816300b6)) (q (w 0x25ae0b1801b02bd 0x1fae3f5852107d1 0x1272249c5370925 0x17e423e496d8b3e) (w 0x25be09784908bf3 0x94a000c0010f11 0x15ea3c4c16b02de 0x10c42ef4217842e))) (q (q (w 0x4f43c8457b886a 0x1e4610d8213041e 0x23124b8c7a90b5d 0x1972462c5410476) (w 0xf41614973850a 0x177c31182b4807b 0xb3e16786928bbf 0x251a311c67303c9)) (q (w 0xab432d46738616 0x251e24f865b842a 0x12224bac025054d 0xb0a484c48b1212) (w 0xa024bbc3d507ba 0x1784028477d8efa 0x3443dc83c480a3 0x5660ac84908bc3)))))) (q (q (q (q (q (w 0xd2c1e6843708c5 0xede1db83ae8f73 0x14fc0f149798ace 0x73c0f1497b8232) (w 0xa241fe835692fb 0x76c06387d686af 0x134427a47d786e6 0x26060b485ea92ff)) (q (w 0x180a17dc2fb09ed 0x12424c1c26504c2 0xa243b942db85b6 0xc9c18f84f48ee7) (w 0x6a622481a8863f 0x10fc1d1832310f1 0x18cc32f840e864f 0xbbc1ab82b4881f))) (q (q (w 0x15a215ac30b0c4a 0xdc0a943578966 0x189609c849a8893 0x15a2319c54d0b19) (w 0x8ec0f045518aa2 0x8e408e81e08cbf 0x261613e8646823b 0x19721abc23f06ad)) (q (w 0x126a32ec28b055e 0x3443149878296 0x34008815690c7 0xc7419184ee8023) (w 0x44c11c81e0863b 0x9a62aa826889df 0xc8c2aac55305dd 0x11da4c4c3690b22)))) (q (q (q (w 0x11a185c30b056a 0x6a437b404780ea 0x25f203ac72b0e6a 0x98c2ed41a9846e) (w 0x17bc09d423784be 0xa4a12fc2af05de 0x98e1c2838705fe 0x1972149c57d091d)) (q (w 0x112223bc2850562 0xb40a940318062 0xc601883a90066 0xbee207830305f5) (w 0xbea224c01f11f5 0xb4217dc31f07c2 0x122218fc2b10096 0x139430243e18a52))) (q (q (w 0x17be26181328afb 0x84a045c08b0001 0x6dc27b465d819a 0x25f6418897091f7) (w 0x5240e084dd031d 0x49425e848a831f 0xb4e01682d29317 0x78a4c6c23d0ae1)) (q (w 0x8e4301498f8a42 0x263c2b549918466 0x244c20d82f6931f 0x18142ec84e509c6) (w 0x25f220dc5b30aae 0x29c36546058aae 0x1a4264497d8d8a 0x264e079858500ce))))) (q (q (q (q (w 0xd4e1a982b705cd 0x127419f81ab1099 0x21360a282e712d6 0x22cc30586050499) (w 0x12ac242460583a6 0x16cc1248766932b 0x6fc0e281708ecf 0x19c06e8170932f)) (q (w 0x266612480f301da 0x5c24cdc129042d 0x22a136c27304da 0x48410b499d8152) (w 0x3cc0de8248842f 0xd661ac80690112 0x11fa4cfc17d0b0d 0x174436249a18222))) (q (q (w 0x5600a82629347 0x98e26182510b09 0x23c20aec03902b9 0x14c43bd49a583a6) (w 0x50c32e49a791e2 0x93413687a68cbb 0x265e4cb81628f4f 0x22124b9c28b12e5)) (q (w 0x22442c24b04da 0x1e9c06389a9819a 0x1e9e3f488b30c16 0x31c00447e983a6) (w 0x74c3d386d89357 0x1ccc1fa86e48f4f 0x1e9e3d386c6935b 0xb424d7c4d30b1d)))) (q (q (q (w 0x203440b42d1805a 0x7644cb49b1921e 0x5144d388f105be 0x16f41aa8470932f) (w 0x9b407f817086ab 0x6360c6828081ff 0x21322dec4d309e1 0xea400482ad00b6)) (q (w 0x7824d9c0c1018e 0x90c40a49b584fa 0x19ba40ac837081a 0x182c442466f83a6) (w 0x57a442c1d303e6 0x1d0c03680e902f2 0x24106826d01ee 0x23c40a280cd018e))) (q (q (w 0x24ac24d406d813e 0x26de1d082c51257 0x203424c49b9819a 0x26e40d0849b0fee) (w 0x201c3828589085e 0x22140368531028a 0x1fdc37c406d813e 0x1bdc11886ef1076)) (q (w 0x35c0f988070222 0x68637685d703a6 0x25f4337c1450cdd 0x11042b281a100da) (w 0x1b621b86d3013e 0x1c344dcc5bb1269 0xfd437d49bb910a 0x1fa439746fb8dda))))))) (q (q (q (q (q (q (w 0x1bee37d89bb0e12 0x1bec04f87a712f9 0x27c21b844100da 0x12425585f880db) (w 0x58c39c8475055a 0x1c643fb849912da 0x9d40cc87e70e6a 0x91409e8831041a)) (q (w 0x7cc30588070496 0x1c3a122c1d301ae 0x16b2122c245124a 0xfd4305873b0b6e) (w 0x9d448945ad83a6 0x21bc2d98557083a 0x9142d6870f0e1a 0x9d421d8730848b))) (q (q (w 0x7cc125813d041a 0x245a21dc1d3110a 0x16b638786ed04ee 0x25ac0b0819d0f29) (w 0x8244db870500b6 0x76c00481d90a62 0x16b429685af0ee2 0x10e437682770cba)) (q (w 0x91421d870f0e12 0x19ba122c42f0742 0x10bc04f86db0c0a 0x27c036824512fa) (w 0x97445286d880db 0xfd4125813d041a 0x91604f81d303e6 0x13b40d080411355)))) (q (q (q (w 0x49c1b385650c3e 0x144406081d30bae 0x1c5c24041278b12 0x16ec11641a18e66) (w 0x68628e81a10873 0x49c0d0882b0f4d 0x175c08880d7100e 0x1d1c1c686b7048a)) (q (w 0x144406087410ca2 0x49e2a1809f0b12 0x3c420684010dc5 0x1ba4086872e8343) (w 0x9cc3e586d28877 0x10ec126813d041a 0x1adc12281270342 0x1d04328838d0e96))) (q (q (w 0x7cc28882310182 0x1624036809f03a6 0x2032036c6cb0a86 0x23c41f28213034a) (w 0x1b6a093c145134e 0x92c09e820d04ea 0x245a0d0c1d303e6 0x74c30586db0f52)) (q (w 0x1b603686cb013e 0x9741c686b70b21 0xbfc20742458e82 0x9b4125821684eb) (w 0x187c363421784e6 0xfd444286d906ce 0x6640ae80d485ff 0x92c09e820d042e))))) (q (q (q (q (w 0x7be0f7815d83a6 0x1b1a207c0ad0742 0xd9c30f89a3019a 0x1344180443b8182) (w 0xda428e855309a6 0x1d1c35b882b04d2 0x1b5c3a08651071a 0x1b5436389550882)) (q (w 0xd4a134c5430db2 0x1a6c48082f10556 0x58c24e85bb07be 0x97413445538a96) (w 0x10ec4d480d50082 0x103c316899b0222 0x30417f80ad0166 0x1442134c0e50742))) (q (q (w 0x9a410881430ba2 0x7ba134c1d30b12 0x201c3f341ef815a 0x11d42e087a105ff) (w 0x58c24e849b0a02 0x1522207c7350a92 0x1ea420789550aa6 0x1040a1880b0072)) (q (w 0x44409089a901aa 0xdf40f7862d1336 0x2b40e983670742 0x1ffc10841ef8166) (w 0x68405680b303de 0x1b60e9806d04d2 0x16ec3f982df0585 0x8b42a58163093a)))) (q (q (q (w 0x20c448c83a106fa 0x13b4110824d1042 0x175c0e981f30416 0x6860e9891700da) (w 0x245c105891504d9 0x24405e86010ffa 0x74c1d0837d0342 0x13b2036c9a500da)) (q (w 0xf7a0d0c1f3049a 0x12442a5816505c6 0x1b436541ef924a 0x82e28185c080db) (w 0x58a134c5bb126d 0x5c40e28997007a 0x152c0d2880d066a 0x14c410983e50ef6))) (q (q (w 0x1b2207c21103b2 0x35c4d6406d90f6 0x4a40ae899a8877 0x13b62dd854882bb) (w 0x13b437b810b0e55 0x5743998009019a 0x10ec05980ad0742 0x50c2e844ed81ca)) (q (w 0x10ec27681438422 0x1cca276c1d301ca 0x51448e45038872 0x35c0488553817a) (w 0x1caa281c37d0a06 0x14f42d6c6e5021a 0xe8428186a88b67 0x26941be85390a7a)))))) (q (q (q (q (q (w 0x13b629c853d09da 0x174421b82450081 0xe84060815d0e56 0x50c072843b015a) (w 0x2b60e980e50876 0x5940ac824d0415 0x247402d8025027a 0x4a44cd8091017a)) (q (w 0x16241be85b301ae 0x201c11680ad134a 0x143c29c853d09da 0x17a411640ad8a1a) (w 0x2440ae8552817b 0x7ba06bc0bd01ae 0x96439d81790306 0x266c110824d0496))) (q (q (w 0x18bc41a80bd0252 0xe841be80ad01ae 0x2b643d853d0a72 0xe8a05ec1250c6d) (w 0x18e435987511262 0x16c4384870f086e 0x152c49a83c70b76 0x14f4056870d0e16)) (q (w 0x1b4286850f0a72 0x1262036c21b06ce 0x4fc0b140ad89ba 0x111c1aa40d7837e) (w 0x4fe2618170827b 0x240c413863702e1 0x5840b28197049a 0x5661db856a8287)))) (q (q (q (w 0xebc0aec7790f71 0x1ee43b4836482c3 0x50e094814282cb 0x5060a081bd02bd) (w 0x248a0cbc53d1175 0x6f6246848b004a 0x25a20f7c05511d9 0xaac173420b833a)) (q (w 0x674480888305e2 0x51c3df82bb093a 0x16c43d9405580aa 0x7540908170828f) (w 0xe020cec1f303f2 0x147412a42458f3e 0x14e41c082450f5a 0xa9c3f642558956))) (q (q (w 0x11bc0d2891284b3 0x1fea173c55710de 0x9221aac139055a 0xa2412243b789ca) (w 0x636132818c848b 0xc7415880a30615 0x179c1d4838708fa 0x1a9c1d587810cea)) (q (w 0x198408f869f0d4a 0x102414485410cee 0x47e1b384ab0926 0xea418e82b10569) (w 0x1d1c1d587ad0d16 0x28c05486710cf2 0x47c28e819708fa 0xd9c14484930812))))) (q (q (q (q (w 0x16f208fc4ab0a82 0xacc1d141978362 0x65c2e689490f1a 0x1b5a0d8c1e5039e) (w 0xac416841cf8b7e 0x1f34144811f133a 0x1a7c3ab87010d4a 0x20f2159c23d0cc2)) (q (w 0x1b436d82b30ebe 0xa440d886da8567 0xe241c3811d07fa 0x1e042f382b300de) (w 0x1a9435385cb0756 0xd9c33086ab0d3e 0x1b4255823d0a82 0x4742a786da823b))) (q (q (w 0x4762db8459039e 0x1a9433a82ff08f9 0x150c39c84ab0cc2 0x150408e85150a2e) (w 0x1b411e85bf0b6e 0x103a08ec6d90436 0x47436a41cf828a 0x47410d887a823b)) (q (w 0xace3b7868c823b 0x11e415ac1451255 0xb461d0890f0086 0xb4616883dd1079) (w 0xbfe10d83a1039d 0xbfa185c21b039d 0x47608e82d10b6e 0x10dc078808f0e81)))) (q (q (q (w 0x268447a408f8802 0x15ac35286750956 0x1a944ce83f085a3 0x38408580f1006a) (w 0x100411e854106ce 0x16741f24389811e 0xfc60a288f10426 0x26ca21dc11d0da5)) (q (w 0x1a7c35383ab0bce 0x47c4c682830d9a 0x33436b84ab04aa 0x42c36d86c70b6a) (w 0x8f42a080c1011e 0x86c1b3840100da 0x8f42a08388811f 0x47c1f886da823f))) (q (q (w 0x23e036821b011e 0x1b5c168805d08b9 0x1b6c36685b50436 0x145428b854302b2) (w 0x10ec20086d5011e 0x1b42a08367047a 0x47e4058008811f 0x1b620acc7991189)) (q (w 0xfc417f408f811e 0x4ac02d88f484ab 0x1b1c06380cd0012 0x86c1d0837d07be) (w 0x10ec12a810b107a 0x23e047811d0436 0x23c12ac3c90da5 0x13443c6408f823a)))))))) (q (q (q (q (q (q (q (w 0xb4602187fa823b 0xe841be82c50d51 0x10ee10d83f08713 0x20da1adc35b054d) (w 0x9cc10a415982b2 0x23e047893484e7 0x5143bd82df02c5 0xe1c13a8384888f)) (q (w 0xd66212835884eb 0x222a23ec41d0ecd 0xd2621984630692 0x14c40ec80ad02e1) (w 0x782219c26d042a 0x1e5c3bb87bd002a 0xa5c1f0857e802b 0x150400a43e18982))) (q (q (w 0x124e2dd86d2802b 0x16c436d44ed811e 0x23c27684370a07 0xe841be86a88a1b) (w 0xf9228ac08f0b76 0x213410682b71202 0x23fc091802704da 0x31c4b4800900b6)) (q (w 0x14540e781450d3a 0x1b40ee83a108f6 0x179c04785b90b62 0x150c28687410caa) (w 0x26c4063820a80b7 0xf7c0e78145102e 0xdf402d86d5107a 0x16e42d885bb0742)))) (q (q (q (w 0x16e436b405b811e 0x86c02d406d811e 0x13b4036810b0d8e 0x23c2d882fe80b7) (w 0x16c436d805b0182 0x4dc0a0405b811e 0x94412480651142 0x37c07680eb0af2)) (q (w 0xd4c3a4835905ee 0x1d7c2a3406d80ba 0xdf41628456811f 0x73e22c81418742) (w 0x25f2105c2490b05 0x244a17fc6d308fa 0x176420d857d0822 0x114413843598aae))) (q (q (w 0x160c2c087490986 0xf82138c5570492 0x113422882f70e92 0x9e6138827910de) (w 0x1912208c7c3112d 0xa243ce441b8222 0xe12226c5410232 0x12a431e44ed8f36)) (q (w 0x14361fb837f0b0e 0x11c228ac4e705ed 0x1fea2a9c333065a 0x13a2bec1a701f6) (w 0x5741c2404f869a 0x1494226415d86ce 0xce42ec434d8f42 0x582226c5570b52))))) (q (q (q (q (w 0x18cc2c1416186ce 0x22dc1c683f70d6e 0x54a2d9c5430e82 0xeac2e283a306aa) (w 0xd320a9c6070c1a 0xd362a081190512 0x19242e5866d0c75 0x21840b843558c9a)) (q (w 0x10422dec4c304da 0x15fa208c5290a9a 0x1ed431d45cd8982 0x14a444b45d183c2) (w 0x136c24e45d9899e 0x17e640881708bd3 0x15f2302c33901fd 0x1814274457d8292))) (q (q (w 0x98c2bec26d0afa 0x181621b872c84c7 0x19ca317c17d0265 0x69c07d42918522) (w 0x18e618e85de8c67 0xd263ab86650691 0x17be24485ef0919 0x191614f81310919)) (q (w 0x23da32ec4e50931 0x19f431d4661853e 0x1e5c3bb8747070a 0x5242fc463b8a82) (w 0x18cc24d45f9842a 0x7640fe83e502e2 0x199626485848c67 0x17a2337c4a50699)))) (q (q (q (w 0x167c32e45e9856e 0x1d24428459f82e2 0x197626e84db02e2 0x16043a4852910b1) (w 0x17e43e546778b0e 0x1d242f482050402 0x225c29485310b06 0x43436285490cba)) (q (w 0x19da2f4c5f70da6 0x43436285e9097e 0x17e22f4c5f70da6 0x12fc0b845f984da) (w 0x156c19e8587097f 0x17a4366465d8a52 0x1f940e0845c8bd3 0x13740a4849d05ba))) (q (q (w 0x1d7c08686c50492 0xb0a0e0c5e90a8e 0x4f424e8433019a 0x1b3209ec2490292) (w 0x230a0e0c5b90382 0x191c0f342dd89b6 0x94426f889483cf 0x5dc28544df8492)) (q (w 0x242424582e10a17 0x24cc23c82e19142 0x17a623c88a10a8e 0x142c2454677921a) (w 0x5dc245450b9212 0x105c2c2467d9212 0x12e433b469d8ab2 0x150408c864a8cef)))))) (q (q (q (q (q (w 0x1974134464b894a 0xdf422b897d083a 0xd342dc82c50742 0x197636a8367094a) (w 0x16e436d84df12f9 0xab447c86c689bf 0x52426e849d027a 0x92420e85430742)) (q (w 0xdf422b897d04a2 0x16e416283670742 0xa241c5865109be 0x8c41b384a5069a) (w 0x192a09ec65d0daa 0x1e1c2c184a907ee 0x4f40e0434d8aae 0x16e41be86770d96))) (q (q (w 0xdf422c8456827b 0x4f436441c18742 0x137e277863e827b 0x1ce439a84a306a9) (w 0x11bc27182f68c97 0xadc312465d8c96 0x1c6417b85290bf6 0x1e1c2c087390e6a)) (q (w 0x19342cc865d0952 0x197421b86d28cbb 0xeac1b383a3085e 0xc6c14846a98c86) (w 0x14940e882f70906 0x1924336811909da 0x1b54148c541070a 0xd436d87870952)))) (q (q (q (w 0x1aa432e842f0ec2 0x120e2a08367070a 0xd425186050ec1 0xd9c1c2829106aa) (w 0x10dc4c242918a82 0xd9c1c286430eae 0x1cb431285fa8c0b 0x12a42c085290c0a)) (q (w 0x4640f084ed0522 0xe1432685cb0b32 0x1b54156854106ce 0xd9c1c286a90906) (w 0x1d7c3b642918a82 0x11bc22887cb0907 0x18962b286db09c6 0x17ec0ab802f00a1))) (q (q (w 0xe8c32c810f0b32 0x128c0db84370232 0x1dd432783a68cbb 0x19743398037006a) (w 0x1b4c01bc437036e 0xc6c31286d50dae 0xd9c05480a305ee 0x78408c86d48cbb)) (q (w 0xa4432682310b96 0x15041b3865d070a 0x78430284ec8523 0xd9c1c2864d0b96) (w 0x109414844ed8a82 0x105e09e83f7082e 0x161c42a84a90c95 0x18161db8894884b))))) (q (q (q (q (w 0x9440f081190e6a 0x1564148464b8462 0x172c3258583084a 0x15041b383850c9a) (w 0x13b4251872c8523 0xd9c1c2811906aa 0x1ed40f044258a82 0xa4436a8119084a)) (q (w 0xd9c1c2864d0b96 0x1a2c42442918a82 0x6dc251863b112e 0x14a42ab87390e62) (w 0x10962c385830952 0x1b5c251845f11f5 0x1b6c2ab857f0952 0x192c30685e70906))) (q (q (w 0x1b542b28367084a 0xc431c8364884b 0x18ec2f986510d16 0xffc1fc86d70946) (w 0x18e6254811906ce 0x4e4267825d128d 0x17ec27882fb0b22 0x17cc328868b0d62)) (q (w 0x1cb40db84a30c76 0x14a4296854d0c72 0xd9c2c385830952 0x117c4bf42fb8aca) (w 0xd40db84a30bbe 0xfe41b287410dae 0xa3c3698367086e 0xeac2f387ad070e)))) (q (q (q (w 0x784303860d0c1e 0xd9c08c82fb0462 0x109436a82fb8a82 0x105c072813d0522) (w 0x109634584f08523 0x160c254854d04b5 0x172c31f425b8b0e 0x22dc3268113006a)) (q (w 0xd9c1c284ed050e 0x3aa31cc4370a82 0x199c237845501f2 0x1a5c1798317076e) (w 0x1b6c2ab85830afe 0x3e604f83a10c4a 0x24442cc83ab0061 0x96c2688036876f))) (q (q (w 0x28c0548367086e 0x13d212dc4a3036e 0xdc1a284d1059e 0xde21b84a3036e) (w 0x1944018899d0e81 0xdc1bf838b0be6 0x10dc12d82310216 0x46425180f90da6)) (q (w 0x2a41b386d50dae 0x4f420b82910146 0x96e272889481f3 0x1f2a148c2510c09) (w 0xb3e271846f08a2 0x8c4254884303c5 0xb3c3a485830afe 0x1b6c08c84a30aae))))))) (q (q (q (q (q (w 0x1b5c24185410daa 0x3e428d85170a86 0xd5207cc13d0aca 0x1bac25187870952) (w 0x784118823b0dce 0x16b432685cb0232 0x120c03e86c4859f 0x1f61b382cf0aca)) (q (w 0x193437185cb0cbd 0x15041b3838509da 0xbec20186d2859f 0x150c08c82cf07ee) (w 0x3e409e807d0daa 0x1b3203ec0f912fa 0x1f6364807d0bee 0x224040819b0391))) (q (q (w 0x3e613685128103 0x3e413685310c65 0x37c02c80be8337 0x5ec0c280ef0126) (w 0x66c2fc4059898e 0x24e4c9858500b2 0xc2400c80f501dd 0x31c2648009062e)) (q (w 0x264c0498059019a 0x1661fb837d12ce 0x9f402c85d903d1 0x43c35d845f0462) (w 0x13d426885de80b3 0x17142f383650062 0x784303860d0756 0xd9c1d0845f00b2)))) (q (q (q (w 0x10dc36b84a3036e 0x13b41fc83ff0a86 0x1b3408586c70232 0x1b4c36a85b10b76) (w 0x1b4a02cc5bb0a06 0x16ec09e80590faa 0x224432a405980fa 0x25043db83a709a2)) (q (w 0x150c1b38911133a 0xc2049c3f9086e 0xc206fc5f30ca2 0x1ae435985990ea2) (w 0x1634269811c81df 0x8e4119851d01de 0x37c3a3838b0902 0xffc1fc810b0126))) (q (q (w 0x4640db836706fe 0x10dc2a085430946 0x2a41b380370127 0x1b5c36985430146) (w 0x16428186d50b76 0xde364807d027a 0x5c418d81890f19 0x1f62ad813e80b3)) (q (w 0x4343e582790d89 0xdc04781c10db6 0x3d625484f281df 0x1132077c50301dd) (w 0x16043a484c30f52 0x25f414885570b06 0x45c01a8000823b 0x62a084ed050e))))) (q (q (q (q (w 0x156c261805905ed 0xf842c185870ab2 0x1661fb83ff07f2 0x190c3bb827d0691) (w 0x8e41198059070a 0x150c2a083670462 0x156c2de4059886e 0xfdc2c185870a5a)) (q (w 0x42c36380c10002 0x621b85410b66 0x5422f868b09e5 0x179c22f84f2802b) (w 0xd41b281178caa 0x242200ac367002a 0xe9a09fc57f0a52 0x4fc2548015022e))) (q (q (w 0x9440c4863907ee 0x11ec1b380010492 0x1b140db84370a86 0x15fa000c059021a) (w 0x15341fb845f01ea 0x179c3d6858d070a 0x181c306860f0eae 0x22c400081d103ca)) (q (w 0x150c2a0836700b2 0x1b2436b81b7086e 0xe841be845908ae 0x4f401b80ef011e) (w 0xe9c4c1889a8003 0x150c1b3899d0b9e 0x5621b80a30152 0xb41b2864f029d)))) (w 0x16c0350066 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,42540427760456224079718614847107538964),(7,13356032097),(8,10920940892388331790341),(10,172881721248390417331045747799369420283910),(20,13356032126),(22,21103462044720837770664829945005662215),(24,56830500705233119050761780671291883527),(27,5132014184789647135695689516384309),(29,15167725703),(30,963883583378350217),(32,12752167047),(35,59847953106111429574983815),(39,812120101421584147895967621137),(40,2656412220204165152772),(42,5152326319462975313060360728141956),(45,9482387619404246081621),(54,349852314107341096851444594954533264851089),(55,309521886043754414385807376404),(56,62871669684270893469147278),(58,9335079391288017813534),(59,8191210148874180280465),(60,1085485721589112977),(61,1139534965237235890),(62,1139548710340698286),(64,72543223797123918272233608),(67,118761685852307),(69,135120634614169604),(70,841837009926003066741935742996),(71,17180655688),(73,172882219790040759823311468299069096796181),(86,132506319184038),(94,1139536614974136489),(97,14130777986341454708796),(98,76171182104325592368906373),(107,8892159402078049992839),(108,107598124629397786098835497),(111,8437774580403684574902514461474823),(112,4686035998007800537158),(119,5131895338917548753843220074004533),(120,14020097521899197399100),(124,101166613782678),(125,628941247698974383220349649038),(127,8191138089630874968214),(130,8191210137328704143457),(142,77380661434350470938927125),(143,896317492863058052),(147,1144046259096854678),(158,76473450232009121113759829),(159,633901773380099974107588034728),(160,1153044655748325449),(161,9335083926778918805640),(163,140204712566953),(166,1153054011731607725),(169,420627057059241137229665135144729500221448),(170,279803768576577355116026576904),(172,37782178872765186451062813),(173,9445872501803636400285),(174,21103847472403331800335986012015108116),(176,2576145824641596667782664498618441),(178,2576145823432486362712349627457606),(180,216057927548972),(186,38388006895679902000398389),(195,107598678076773038304157764),(197,13577312602188096593959),(198,115464222261428491102158895),(199,132502896500881),(203,13577375657532561621039),(206,6936804533563708219540),(208,57732997103667068974366868),(212,11363757363134139375652),(216,10160523286905959757475907874759029368089800925858552560345576885155168260),(218,131951059410985),(220,34156139297190099395354641),(221,13577312605488242302993),(222,8449626715836416032917),(224,1153031462279897173),(231,1152974836759961673),(235,544758000333941088814342766726),(240,1387141674136010772),(243,7748643078046812736959218155028500),(244,314470926191642825358326612016),(247,905324691513966727),(250,117110136406173),(261,9445872513898734010525),(267,860287045972779165),(273,1135011022027194523),(277,124258908332187),(278,2097333),(283,217707530518559),(288,4686035992510107738141),(290,19275996696640531701791573239889805385),(292,139100905914525),(293,103915996954781),(294,139100905971886),(298,123151275712597),(299,138551150149788),(300,623994323798635252136325742724),(301,1153061709319364780),(303,222855504012178968678792224774),(305,2832539047511956367088116631591744355108626582),(308,1139548159779242141),(309,7748667831708851914846762539794462),(310,12819202207),(312,77380661434350470536880285),(313,801736952080752790),(314,462804624399408202221433988444483743875092),(328,1153061709319479453),(329,76473007717346079250292900),(345,3023157),(346,1017931176953061510),(360,125905222688903),(361,812120101089506725772310798343),(362,812122821762973238486863740936),(365,8707894637619850805385),(366,132506319446217),(368,5192893616968836165804704277102760),(371,1153061709319749852),(375,224306412503116),(380,17181630677),(383,77078355863677503802089493),(384,484581366593525060521805575663115454234660),(389,139652339409046),(394,140204578291884),(396,3514697),(398,13577312604388730724423),(399,812120101089538250969568321543),(402,124826276857160326758129737),(403,7748727257969816292311925057536079),(404,102762421346446116274118676),(405,126941269766614630185615374),(407,1153045214430691535),(414,16175087791),(419,2695465),(422,348491518001321756487212282179606475612201),(423,16980386008),(424,846777897163399315),(425,932355636938809480),(427,14020088513050675290157),(428,1153061709319774430),(429,72846082621492610465308804),(433,7748447747163028619411),(434,103367843486943064869191750),(436,1720444884026638398),(449,224854020571180),(452,1008907477439914057),(453,126034354072493372836585513),(454,3514711),(466,12617996333166656798742),(469,3383639),(471,102762421323925919114084425),(475,39556493720872617302747604170374743472522395942933),(477,122608969900183),(479,122060287959187),(488,118211795820694),(497,1769524),(498,15973376166),(500,4612082381927397867549),(502,218254266122244),(504,1157565304316174486),(506,1139511872942481556),(519,9371909860931122020502),(520,14094442945647475433566),(525,6896586310088149497523120179027988),(530,15348200036564627947568),(537,1085462079337652374),(540,16980385973),(541,141304358314134),(547,8338905712949124792489),(548,98967322140813),(553,37782326460230224746815508),(557,1017933926738911410),(558,1179745),(571,27204041057644087159070738),(574,1148557008301310109),(585,17249050720),(603,37480722248671019093557292),(607,1139543212782207150),(618,1783487032539594798),(623,762606125262411078500842897414),(624,109960826789897),(631,1387137825308483604),(641,17249050750),(642,4132570614954423861292),(644,633901773527669423098173825172),(645,633898146602641133520477913256),(646,484604630923196615894220254215529568739349),(648,1144015472569794708),(649,104465954078870),(650,131406270922927),(652,14093884491595489370191),(680,14020088509751603200059),(681,1153045214430617799),(682,1837538475210555468),(687,9408969982265559056532),(701,1783478785128718412),(702,42207857236280513412287540337050886294),(713,812120101569158100485777981445),(714,115154464449364470646194244),(716,3547433),(719,1148542162277073065),(737,213856219611140),(738,3481897),(739,213858904293420),(740,812122821504678280811744927752),(741,3547445),(742,9445872513899338367181),(743,222652312633348),(744,484613270966177413922415724968892382347284),(745,8993611837),(746,126035128795223068785541180),(747,12148048020),(749,217707194990636),(750,314474552157359355011298205716),(752,8191322751510926114975),(754,3252501),(755,3481969),(756,633898146602641130771967279272),(759,76473007717332334281031812),(762,137454121795771),(763,17181712585),(765,10920981453922841731110),(766,213861052039244),(767,216060075294796),(768,12617949317),(769,222105241501740),(772,900812295524917382),(773,828761849185280148),(776,3481929),(778,34155880916661281571020838),(782,3547457),(783,38388006855147505152417814),(784,68915560935102388437680260),(785,63476884095360095215952657007514132500),(789,3023177),(790,12617949348),(791,851279296895164548),(794,222657145061452),(795,1139536614974136484),(796,172879561151485218824493958523306476118036),(798,107598382910851808959569961),(800,563012082606710825),(802,1031448572972146821),(803,1720444882952634419),(809,17181712599),(811,89464348029142593159110694),(813,846811137941290415841518223447),(816,125907571646597),(818,626473226597592430477972045996),(820,17249067104),(821,3514721),(822,3481957),(823,250090487439994165207266304020),(825,2878016373705731522564),(826,3449189),(827,77380587593330982720536744),(830,8707894651362471190696),(833,623989487689483388551901184148),(834,9445872513899875238061),(839,945824577910340334819348168748),(840,101167016566943),(844,2535603289261842429467074712936489),(845,1080968925809049744),(846,1139540462795194525),(848,1085493419445952713),(849,1148519071996018838),(854,1139511872942620820),(855,8052963399303364421297108674592772),(865,1080961229026295973),(896,1720444885033213983),(926,104465954152598),(927,14093884498194169839678),(928,103367511432038939215175702),(929,779213455781740692),(930,1720444882952806462),(931,3416421),(932,139103053660317),(933,3416445),(934,7564052382712138514580),(935,66498963570875804693971084),(936,3449175),(937,1153061709319864540),(938,102762974726247580644745236),(939,3383679),(940,1148557008502694056),(941,7969952822025367224453),(942,14563311688),(943,14563409992),(945,3121473),(946,140200082030767),(949,17114833112),(953,881448370657337257603008897060),(955,3416405),(957,15168225449),(958,169878707732528),(959,972895731106521238),(960,3449173),(961,945889557857576023181557948438),(962,9335025395925070807187),(963,140204713017532),(964,103915929854108),(965,9445872508951536042172),(966,3320765255823988736044),(967,14295834808),(968,104465148747926),(969,121510330744989),(971,3416373),(976,19275915559573569796066474858350149652),(977,15973531817),(978,3121461),(980,17114325164),(981,1139511872942481541),(982,3514709),(983,217903139613466041255649902612),(984,17114833080),(988,106390158108042179981795401),(989,1031448573777313925),(990,126033763704625420093005844),(991,905324691983769735),(992,999903580948381793),(994,14020088513050675347509),(995,14020097521897922011165),(996,1017935026519163058),(997,1294433),(998,3449161),(999,14020088509750529458227),(1000,137454121820307),(1001,1515572),(1002,1278049),(1003,117108659953811),(1004,116561655111769),(1005,9445881521098324426911),(1006,2097241),(1007,1032535084037082625523725967380),(1008,1031448573777617060),(1009,1535760461839237140),(1013,37782178881774036315447325),(1014,9298240002969432588484),(1015,14430150840),(1016,7748786679091591310113872567451711),(1018,309512818362206001125778497556),(1019,16175079608),(1020,139650795937950),(1021,15369552038),(1022,117658348609669),(1024,1135012122142802076),(1025,118761685827731),(1026,102762421305909871135719444),(1027,15101141176),(1028,8412562077158187901096),(1029,109413756452999),(1030,1144046262788087982),(1031,15973785775),(1033,15200626083974682902576),(1034,2535603292888878097688151082835997),(1035,15973785769),(1036,124252263604263),(1037,107601666485341776270606372),(1038,14094330355655180345406),(1039,534852968530387162199607001220),(1041,66498779297098099254927508),(1042,1153061708313157822),(1044,101167016362119),(1046,103367511432038389325045782),(1047,8449437547608159715461),(1048,131403989008559),(1049,12147916837),(1052,15973785798),(1053,314474553079768617940953825316),(1054,1769641),(1055,14430052536),(1056,128452648465125391567962148),(1058,15975348768584749056008),(1059,1080994217999302821),(1061,1130522268155822230),(1063,1080995314088083621),(1065,9335025395928627847325),(1066,140204712763580),(1067,1139542110049312935),(1069,130857052070089),(1070,812120101421584151194838286344),(1071,108312969494662),(1073,10920940888539839766533),(1074,1026924081281597608),(1075,132504440135849),(1076,8043753310768959438996),(1077,132505581248678),(1078,1139528917520195732),(1080,972895731106103431),(1081,68916741666351189388239046),(1082,1153061709319364767),(1083,999917878961684612),(1084,14093884498194169970782),(1086,7859141737249454276765),(1087,17114734808),(1088,17181614281),(1089,1144046262788169902),(1091,17114710242),(1092,981886983952621719),(1094,9445872513900143747292),(1095,1927610466885681214),(1097,1085493419445756077),(1099,15973761121),(1100,15167512673),(1102,16980517048),(1103,15839568036),(1104,15839568068),(1105,15369535597),(1106,14093884498192559169598),(1107,118761685950599),(1108,15369552007),(1109,125906430869639),(1110,101167016435847),(1111,15973785697),(1112,15368839265),(1113,103366241099924),(1114,118211460276420),(1115,2576153250166027710283027342082068),(1116,8191322758106854899809),(1118,137454323122354),(1119,990910679573217413),(1120,8117540287063193264261),(1123,8449626707038980866180),(1124,9445872502353392214173),(1125,972895730502500488),(1126,9335178530960543547549),(1127,257522057164172478927826354196),(1128,972895731106570390),(1129,972894631594926228),(1130,968389382498410646),(1131,17114603736),(1132,16175079640),(1133,16175079639),(1134,8707894651363075236021),(1135,986407079945396372),(1136,138554573168781),(1137,15369535652),(1138,9445872495206566863053),(1139,13577312605488242360361),(1140,16980517080),(1141,129757741613093),(1143,999919528296767638),(1144,101167016517782),(1145,8449559153044570308740),(1146,101166412497032),(1149,13577312604388730732585),(1150,14093884494345342246999),(1151,7416419872882549883013),(1152,1144046262788145329),(1154,1085468677011480712),(1155,17181712597),(1156,8707894651362471149736),(1157,8707894651363075195048),(1158,9335137994716076212392),(1159,15369552041),(1160,1842018980395655174),(1163,104465954128041),(1165,881448370657337264749968695332),(1167,16980385993),(1168,1139536614974202029),(1170,17114603704),(1171,14093884498193632993367),(1172,1076477972109123718),(1174,1031448573509214404),(1175,17114734818),(1178,2097321),(1180,16980386005),(1181,1062975420973654229),(1182,1130524467044843668),(1183,1148557008368713906),(1185,1648386740299874343),(1186,9482775003198496850098),(1188,38386900045993434027507756),(1189,238048428654640),(1190,209461126332464),(1191,1022438075987951764),(1192,76473450452709699627679912),(1193,14564368470),(1194,16980517033),(1195,16174743676),(1196,14563328084),(1197,130854233096342),(1198,27203967239144242988359686),(1199,14430052521),(1200,2576145827361938038853907807453232),(1201,111225344864159682557190192),(1202,812120101421584155593287475268),(1205,828759099802173573),(1206,1071965575448985769),(1207,1062975419295572101),(1208,1148555359906676908),(1209,27203967239142594794635270),(1210,954875284611965077),(1211,1013429226996031622),(1212,20771662175345689855908208085115224137),(1213,11363649245956354228265),(1214,98966516178965),(1216,162181857787948),(1217,222109872152620),(1219,15168225415),(1220,1010274529158647972564272996414),(1221,1085493419445690537),(1222,14020088509751603462197),(1223,940927521757207821935511511076),(1224,222105442885678),(1225,5132068672287477190466748827205777),(1226,881451091183207301929778053156),(1228,76472675441731484377055377),(1229,125906699329705),(1230,3136185199805092503558),(1231,9445872506202152607909),(1233,99515802632220),(1237,87421308944516),(1239,115457101795695841719599151),(1240,1144046262116794537),(1242,1387143323403452436),(1244,16980385961)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1465863,get4 s1465863 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1465863 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe9c1c6827d111d 0x22c40858015005a 0x6dc21b854306ce 0x78a02cc23903be) (w 0x172c35b828104d6 0x44c32c838d0c3a 0x541d3861302ce 0x15041b3899d0b9e)) (q (w 0x10dc05180a90a86 0x18dc2be40158216 0xe84060802d0222 0x22bc23c84590b12) (w 0xa7c4d5857c805b 0x78c088848d0c6e 0x172c35b858d0a42 0xb41d38659071a))) (q (q (w 0x540158479115e 0xe844be88b10d8e 0x150c2c4854106ce 0x42c0db843708b2) (w 0x70436b801580b2 0x4f4000808f0d92 0x13ca000c0ef006e 0xe1c22f82831146)) (q (w 0x1ddc2f383850057 0xd9c1b486b10d6a 0xaa02cc8b1086e 0x183430785e70f5a) (w 0x18e4458836709be 0x15040db805904ca 0x172c35b86228057 0xb41d38659071a)))) (q (q (q (w 0x1b1c02c827d0056 0xd9c36288b10216 0x43421b85430a82 0xae36486d7036e) (w 0x239c27882fd096d 0x16ec01586d2805b 0x1b2400a86cc8057 0x16ec369802b0dae)) (q (w 0x4f401b80ef0002 0x21d412440018d96 0x5ac12d40158b06 0x41c03a402b88fa) (w 0xac37283670cde 0xae1b3866f0e56 0x111423285cd05ed 0x221c271814106b2))) (q (q (w 0x155c015854708f2 0x1cac148834c8057 0x96c17f403786ce 0x155c01b826904a2) (w 0x73c015811d12fa 0x1f42c3402b8db6 0x1b2201bc2490b06 0x13bc3c6402b8056)) (q (w 0xb202cc5cb064a 0x19242e585e709de 0x9ca016c1b70c9a 0x19bc36a40758292) (w 0xa9c2f7407d86ce 0x13041618003011f 0x203c09f87fb09ce 0x11e401b816b0292))))) (q (q (q (q (w 0xe841be807d006f 0x1f60a0841d058a 0x137c2468283063d 0xa040f082650222) (w 0x172c30886c50476 0x1d5432686490c3a 0x1b5423c854107ee 0x6dc25383670cde)) (q (w 0x52c16140ef8dae 0x3d62748499092e 0xbd41bd8005011d 0x1e2412985f501ea) (w 0x15fc2c184c30982 0x267c31b40f588f2 0x145440741078986 0x41c09f81710982))) (q (q (w 0x3bc07a85590ab6 0xdf403e86d508f2 0xac2c482c50742 0xa0203ec3670cde) (w 0x1934016861d0b16 0x24c0b040ef836e 0x42c4ce882c8127 0x59433182b10756)) (q (w 0x10dc2a183670f72 0x12b411b898881eb 0x24441f6899d095e 0x37c1d1882d0c7a) (w 0x1ddc1d587570cda 0x150c1b386430c92 0x2a41448119094e 0x8c428641078146)))) (q (q (q (w 0x4ea08bc7470716 0x173c16385ed0316 0x37c2fd81570746 0x45c2f986510d16) (w 0x150c1b38107075e 0x6dc25380a30152 0x13d2083c2890232 0x186434582810b16)) (q (w 0x142419f82310716 0xa24083842f08e2 0x6dc253809f0daa 0xdc4be841d0dae) (w 0xe841be897d083a 0x50403e802b058a 0x25944ae402b8d92 0xdfc1ff83f9063e))) (q (q (w 0x11dc02585c8806f 0x118c21a843112e6 0x1f3433580370702 0x1a2c34686930eee) (w 0xd2c253854106ce 0x99402c407d8146 0x7a434a868904c2 0x129c36a88b112c6)) (q (w 0xfe421b834b036e 0x19bc2a0815d07fe 0x23f413a405986ce 0x1a243bb8757064a) (w 0x41e2a183670d16 0xe1c02488450c99 0x19c14181110112 0x228424589090cfa)))))) (q (q (q (q (q (w 0x6ec19f84a90d82 0x39408388e709e2 0x6dc253856506ce 0x23f43c6406788f2) (w 0x1d5c19284ef050a 0x98413285cb0f7a 0x7a434a868b0d12 0x6dc253854309ea)) (q (w 0x4440a981e081cb 0x11e414182c9091a 0xb435888fc820f 0xd0c08383870f7a) (w 0x150c2a0856501ca 0x3961b3866f094e 0x44427882b303c1 0xa0c450848d0952))) (q (q (w 0x10fc21e802d070e 0x19c371823b01ca 0x6dc25385410aca 0x19bc02c872b08f2) (w 0x106c0a8402d86ce 0x196432885990eee 0x3fc097863680cf 0x3ec06d819f0012)) (q (w 0xcdc199804501fa 0x12dc0d840db8dea 0x179c205828b09de 0x186c3aa83870f2e) (w 0x8ec14080ef0c32 0x162c06080db0dc6 0xe8c1d48441087a 0x114161813900ce)))) (q (q (q (w 0x134424b8499055a 0xe8423c802d099e 0x16c42a082c50aca 0x1cac0db84a70a86) (w 0x19bc2dd850300b2 0x44c1db402d86ce 0x12dc17786310c4e 0xffc1fc803709a2)) (q (w 0x1f407a88e709ee 0x129c2a1856506ce 0xde049834b036e 0xd0c19284d11025) (w 0xb401b86d280b3 0xac2dd85030dae 0x4f400086cb0d92 0xae1a382d48003))) (q (q (w 0x203a006c00d0022 0x1df40f0402d89ca 0x26c1f9837a806f 0x1e5c32381e480cf) (w 0xa0430b86190eae 0x17d4033822e80fb 0x150c47e409383b2 0x17602e835281b7)) (q (w 0x1f12072c5371329 0x14ec4c640ef8a76 0x3ee20687f481eb 0x205207ec3cb0fd5) (w 0x14f43d041078a76 0x45e158825e8227 0x132208ec24f06a1 0xc3c15482e301ae))))) (q (q (q (q (w 0x4d40ea81710732 0x121c0eb80030302 0x14b42c28533073a 0x2dc0fc842303e6) (w 0x23240ad40d7849e 0x844066827a826b 0x240b5814b0082 0x74c404875910ca)) (q (w 0x864127811d0f56 0x4f44558008827b 0x74c10c87ab023a 0x1bac0868730827b) (w 0x86411687b10b76 0x201209ec001027a 0x3343fc413f8512 0x268c0a580410422))) (q (q (w 0x1b1412783f510ca 0x74c10c8589021a 0x17d404a80088283 0x215c0b886010ab6) (w 0x203445487fb0d5a 0x11e445789211062 0x22740e985890282 0x1d7c2a541418432)) (q (w 0x410c813d0282 0x7743e98388827b 0x6000813d0872 0x410d87b10db5) (w 0x161c2ad84be827b 0x1aea0a0c2490b06 0x9c011810f00da 0x31c066800911fe)))) (q (q (q (w 0x25542c48145024e 0x43436287cb126a 0x26e4369821b0d9a 0x352036c13d0002) (w 0x1eac08e821700aa 0xb8c2484055824e 0x266c0a181290af2 0x51402a820c824f)) (q (w 0x20f4093810d0d8a 0x15944ab81d3126a 0x8740a383a106fa 0x1b44dc86d30d9a) (w 0x86c1c440558002 0x600080551372 0x412a85bb0fb9 0x9b403b80fe8003))) (q (q (w 0x1d5c3cb81e680ab 0x1b608c85f30be2 0x1de1e483cb0e29 0x221a015c02b02ad) (w 0x1ff2093c47909c6 0x9340ce41298d22 0x50e298820e827b 0xe8a0a3c4791215)) (q (w 0x53e1338441103a 0x133c10a825d06d1 0x30424d849d0a62 0x1d5c1b283a7055a) (w 0x25b20a9c4370756 0x5bc26e8905007a 0x14c40ec859e807b 0x56e0a287a9041a))))))) (q (q (q (q (q (q (w 0x5020aec1a51361 0x17420b0c423031e 0x59608c87970e8e 0x43c36281610d75) (w 0x241c36987cb021a 0x58600086cf0b72 0x26d20b3c7970fbd 0x55c2f9806d0f2e)) (q (w 0x128c0b38424830b 0x62e2d8888082cf 0xbda0cdc02f0275 0xbb434e82b7052a) (w 0x59c19f84a905d6 0x66a0b3c4a303d2 0x64c0b4c1690bd6 0x9f403685fb02ce))) (q (q (w 0x14fc11882330472 0xc02024c049036e 0x54c291836b0a32 0x171433685fb0272) (w 0x183413082650eae 0x128c0f080370c0e 0x150c0db81190a7e 0x1b40ab4037886e)) (q (w 0x1b1401b827d0092 0x62c36d8437021a 0x128c00086cf07b6 0x59e0db81190a7e) (w 0x134c2fd816902ad 0x8e413e896100da 0x128c21b80370466 0xde0db81190a7e)))) (q (q (q (w 0x1b6c2ab85b10029 0x4343628423006e 0x1b3c0b386cd0f96 0x24e436940158002) (w 0x5600086cf002a 0x23ec0cd84af1301 0x9942e285e70bf6 0x1b5a01bc60d04c2)) (q (w 0x1b2c36486d5002a 0xdc03e401582c2 0x46429f804903c2 0x1b140c284a3036e) (w 0x1b6c21b8461021a 0x1b3c1e686cd0ed6 0x6dc08c853f0002 0xf1c47486d70946))) (q (q (w 0xbdc2ac857e806f 0x11cc19784a911ca 0x1a2c0ab82cb11f6 0x106436681650be6) (w 0xdc369891f0b76 0x46436b81b70946 0x1b2436a86cf11d2 0x400a83c70d96)) (q (w 0x16e425c82e0802b 0x208a01bc47911d2 0x17bc0c085770046 0xa6c3f088810912) (w 0x243449d83de8093 0x17a2036c8e90972 0x12e4486806d120e 0x304131406d8b72))))) (q (q (q (q (w 0x150c21b87830822 0x22bc26783a10db6 0x1b3c21189390da6 0x16c4138407d8002) (w 0x434362807d005a 0xeac3ab810b0d8e 0xd2c26784f50d12 0x1b5c45781b7094e)) (q (w 0x1b3403686d3079a 0x1b2436780491272 0x41d0801508f2 0x1f60578784802b) (w 0xaec0668053008d 0x8c1cf40478296 0x1d4a029c2a50f76 0x3ca057c5570d0a))) (q (q (w 0x1f82032c065016a 0xa84247416588f2 0x10ec20741678982 0x24d40b4c1450436) (w 0xad4021877a830b 0x66e0cc81708317 0x133c24e83e50cb5 0x147c3a2858d04ba)) (q (w 0x1d5c1d5843702a6 0x9b409188f482a7 0x33406380090406 0x5760ae8816833f) (w 0x31c35d80570011 0x1b1c087819f019a 0x62c298810b041a 0x26e43c781690da6)))) (q (q (q (w 0x1b3c0a2821b126a 0x5600083a1002a 0xbda0b4c4230415 0x5240a041b18542) (w 0x150c0a281528377 0x726154893c8383 0x1e0c357832309a9 0x1d120e7c543074a)) (q (w 0x73c3c183a7032a 0xdcc00441cf8a86 0xbb41cc82bb053a 0x220eac3db05d6) (w 0x7429783730076 0xf6c0ea8399073e 0xeac3ab81ce8077 0xb5c4c38008839f))) (q (q (w 0xec14e852f06e6 0x7220eac39f0732 0x3cc032899300d2 0x96c0b440658846) (w 0x1a62ab8423015e 0x752057c6911331 0x178c055416987b6 0x59436a41c98b86)) (q (w 0x2ba0b2c1110232 0x1b1c35d86c507ee 0x14c4087810d0f72 0x7040c586630216) (w 0xb141d0821b030a 0x436789390da6 0xe940198154815f 0xe9a019c2b10096)))))) (q (q (q (q (q (w 0x5560e4808b06da 0x3625380130019 0xeac019810d02a9 0x3408584370a86) (w 0x7442e74013836e 0x55c0f189830096 0x14fc08c84af0502 0x22c403286d50462)) (q (w 0x239c47d86bb0d8a 0x181c344810f021a 0x3400986170be2 0x4367809f036e) (w 0x1b5c253834b058a 0x24e436980af0d92 0x1b5c04f80010d9e 0x3600a86db0d96))) (q (q (w 0x1b4c0b484230fa9 0x34009c6cd1272 0x5404f80010d9e 0x253c338881a801b) (w 0x6ec19e815308ea 0x1f542a184230282 0x1b5429f84a50232 0xe844aa86c900da)) (q (w 0x27c49c86d30d96 0x1d742dc86db002a 0x436788e907b6 0xf34009400d801a) (w 0x27c49c86d3001a 0x3600086cf002a 0x1b4c2d880690fa9 0x4367800d1272)))) (q (q (q (w 0x4e3fc869a801b 0x122200ac77d12f5 0x156444640338722 0x228426d83910362) (w 0x19647484b9115e 0x129408d828d0901 0x243429488dc80d3 0x12e4446889d0f16)) (q (w 0x6d4270815680db 0x46e0a687a8815f 0x5360d781b30f19 0xd8418483050911) (w 0x5a6066821482a7 0x6be2c2884703ed 0x26620b4c14b02d1 0x43c35e418f831e))) (q (q (w 0x4d400641b3821a 0x6ba09ac6d30faa 0x14ac29988cd061e 0x93c2a28853073e) (w 0x1f5421180b701ae 0x20644b140d7801a 0x18a43458657059a 0x1b4a0d7c34b0be6)) (q (w 0x24e40b0813501ae 0x11a41f5842681af 0x22407980e9060e 0x86c21d8548826b) (w 0x6ee0db84f082c3 0xa2446785270225 0xd3a0e0c119094a 0x136c41c41d587aa))))) (q (q (q (q (w 0x1962dc806483af 0x13c20efc4a712c5 0xb0a0f3c4ab0946 0x84426d83b51016) (w 0x15ba0f4c4990936 0x29c20681e50f4a 0x12120f2c2430a76 0x81424c41f98946)) (q (w 0x25ac03081628407 0x122c0bf89088417 0x15b4287857082ff 0x34c0658008842f) (w 0x8ce29988d2845f 0x52428981a512b5 0x226443c423782d6 0x93621788788473))) (q (q (w 0x9b2127c21b11e9 0x141a0e2c96b038a 0x148c09f4251899a 0x8f414042538382) (w 0x96e28e884084ab 0x1fec24c88d71019 0x98e2a982c284bf 0xef202ac0d100a9)) (q (w 0x16c417c426587aa 0x125c0d184e884cf 0xf4c1cd41a38936 0x1bc12d864884d3) (w 0x14e44bc406f870a 0xb9449687ec84b7 0x1474287824484d7 0x14bc44b42458a3e)))) (q (q (q (w 0xf6c01d839909fe 0x9c612285668077 0x25ea139c2b710e5 0x9d63cb874b0f9e) (w 0x9e63cb874b131d 0x1ddc3a387730701 0x4f42e042818a7a 0x4cc0c088a0850b)) (q (w 0xa2e25d8488850f 0x9a2148c44b11dd 0xc4c450426986de 0x125c19c83bc852b) (w 0xcd419c83c28543 0x24404b80e88567 0x3ac11180f2812f 0xad622188ee8447))) (q (q (w 0x41e2908527020d 0xb1e17882f50855 0x68c178833104e5 0x91412d4273892e) (w 0x2f623c80bc848b 0xeba164c3e71179 0x20344ad42cb8a4e 0x2211bc3b5046e)) (q (w 0x32643b80cf0192 0x22da05dc0030175 0x33e21b85390792 0x8aa167c825112d) (w 0xae413942d580ce 0xb86291859484e7 0x84c1f280cd1251 0x98a171c00f041a)))))))) (q (q (q (q (q (q (q (w 0x11e441c8499008a 0x5dc0ad40458bee 0x14cc10483c485d7 0xbfe3f8859085f7) (w 0xc060ed80cb0421 0x13a205dc0070175 0x8bc1e84307834a 0xc441534323853a)) (q (w 0x61c09f40218042 0x1d1c3bb82890956 0x260c1818634830f 0x163c2b4856b087e) (w 0x1d5c35580db10f2 0x153c2a186070b96 0x8840bc819a81b7 0xbc4196825082f3))) (q (q (w 0x21f40df8867007a 0x1e3c3f788970a62 0x344478403d843a 0x6fe15d89868337) (w 0x18b210ec3790f91 0x946096848b0306 0x8043d483070931 0xc0e0e9809303e6)) (q (w 0x74c0f9820506c5 0x203c0d28214865f 0x1a84181433f8292 0xcd411082f70586) (w 0x74c23c849b042a 0xdcc295816d000e 0xde404c809506ee 0x88410081f28607)))) (q (q (q (w 0xb7417b434383a6 0xc3c15383458996 0x91c0f5848d0916 0x1423c80930e7a) (w 0xddc1b9852b02da 0x12620f5c3790132 0x2540f583430606 0x1a8416141eb88f2)) (q (w 0xcd440680cb05ee 0x1c24d8499042a 0x14d418a82290ac2 0x5bc23c81d303d6) (w 0xc3c1a240cb82da 0x7b40de848d0916 0xcbc05880910e7a 0x8942b082290196))) (q (q (w 0x7ac29a822b0ab6 0x32e0e9847902da 0x11e40a4825102e1 0x12f418341eb8196) (w 0x5c40f685a30916 0xcfc10a82110a6a 0x32c0e98091012a 0x7ac24c849b066a)) (q (w 0x60c0fb41ed88f2 0x20c20c1c12d0916 0x7b40c181710432 0x11e406581eb0932) (w 0x6f441740cb83a6 0x1b7a0f5c1310c8a 0x7b638c86ef0482 0x940de81bf0011))))) (q (q (q (q (w 0x11e40968183091a 0x202a108c0cb03a6 0x11e40a5849b0432 0x13e4116422b83a6) (w 0x8ac00442418912 0x8640f5422b8196 0x7ae0e984790456 0xdc40d8828b05ed)) (q (w 0x10c10a82290a6a 0x5c40e984950586 0x7ac23c833d1126 0x1eec004422989b6) (w 0x8ac42f82408457 0x11e4114849b0296 0x8aa114c1eb0196 0x52c115c0090262))) (q (q (w 0x7ac06584790932 0xc0e098800884a3 0x4b40c1838f0919 0x20342d187a90a6a) (w 0x126c021833f042a 0x74c23c822b0296 0x4b612881eb0196 0x4b4114829b0481)) (q (w 0x4b623c81eb04a2 0x60e23c80cb0455 0x132a0f5c2c1130d 0x122c17b824709b6) (w 0x9442f82a303ee 0x1232012c4790012 0x5c422d80250606 0x126c24b81490422)))) (q (q (q (w 0x7ac0c180cb03a6 0x132a012c479025a 0x14d40a480ad0aea 0xbdc22d837502e2) (w 0x122c0de82a303ee 0x8440048131091a 0x7ac0c180cb03a6 0x9415e82b908f2)) (q (w 0xdd403d4025825a 0x158c17a84e880f7 0x32e20f8584815b 0x4b636481bb0dad) (w 0x1442069c0d31051 0x4c60e9860b0d46 0x636780010da1 0x1604186862f0525))) (q (q (w 0x155c2d2859d05ce 0x18bc06541838982 0x127c160837b02ce 0x8543d480bd0306) (w 0x52c0128479127e 0x227a05ec4c10aae 0x5f42cf40cb8982 0x11e406588550c5e)) (q (w 0xbdc05e81d9004a 0x85205ec14b05a2 0x3ea065c5350b46 0x22053c3e9014e) (w 0x6c424440fb9152 0x1c9c1f486e082cf 0x1b2a0c1c71b0e0e 0x1b3c4be83670f5e)))))) (q (q (q (q (q (w 0x1c0c1f486dc8377 0x6ec0c141bd8dfe 0x1c941b381588307 0x56638f87370dce) (w 0x1d3c14181110305 0x1194244848b02fe 0x1f6c0b885ab098a 0x73429681d903f6)) (q (w 0x2fc2a4802d0196 0x16dc49a888706f6 0x52c012847907b2 0xb0405e83c705ee) (w 0x2f600480fb0086 0x6c40c1c28711c5 0x2f41ef818503ef 0x10c15d82c1004a))) (q (q (w 0x60a05ec00901f6 0x1dc0dd40fb804a 0x38c3a686d10d9e 0x44431781030506) (w 0x122c2ce85f5039a 0x235c2cb859b128a 0xdec23c8547110e 0x3ec1878025017e)) (q (w 0xaec16080bd05ee 0xfe004803f0086 0x8cc1cb84210175 0x131445040778a66) (w 0x6c403b82150f52 0xbdc0a58025007e 0x6140048043017a 0xfe00482c10086)))) (q (q (q (w 0xe6c1cb84150175 0xc44450407786e2 0x18ac0ef40bb862e 0x1b5c27081b50b92) (w 0x213c04140bf8d9a 0x2fe26786c9017e 0x38e406816f0ac5 0x7841fb809f0075)) (q (w 0x1ae435885cb04f2 0x16fc36984370e7e 0xe6a01dc53b0a86 0x17c00c88970a5e) (w 0xb94174835f09fe 0xa34166405f87b6 0x18d41928321096a 0xc8416983ec81f7))) (q (q (w 0xdac1b6878d01f6 0x19fc43c83a50746 0x180c1c185db1292 0x21e207dc7570756) (w 0xe1a0b7c8a5032a 0x37408041838fc6 0x40629e891a81bb 0x29a0cac2bd0541)) (q (w 0x11e412f40a78486 0x6ee29d8278836b 0x9d20fdc2890501 0x15040c142118a6e) (w 0x8a629e82708307 0x53a037c53900dd 0x128c0d7414f8a86 0x6ec25488ea835f))))) (q (q (q (q (w 0x1d2c141837f01ea 0x5f407940f5847a 0x22079c4490446 0xbfa115c1db0cc2) (w 0x155434382ef087a 0x90614f848c8467 0x14c40ec898b02e1 0x67c10d89168487)) (q (w 0xf2c09f42478ffa 0x128402d413f86ce 0x94616181a280b7 0x44e3d785250225) (w 0x1fb400282f306f5 0x7a212fc52f11e6 0xb3a0f4c145088e 0x9c613b85b509b2))) (q (q (w 0x19b40d784750201 0xa2408c86490eee 0x9e629183ae84eb 0x15420b7c43702dd) (w 0x8d611a8261129a 0x96e258840904b5 0x243a140c2af10b9 0x23fa0b0c161076a)) (q (w 0x744b741238246 0x70c0bd82db00c2 0x56c092815f11ea 0x4960a2890f0086) (w 0x17d2026c04d0b25 0x159a143c171062a 0xa4e202846305fa 0xaa214dc55d0b55)))) (q (q (q (w 0xa861cc839d07b6 0x834478812502b9 0x21c40044125828a 0x2d605a875a82bb) (w 0x1b62160c4fd0cf9 0x125440f42cf801a 0x1e940f042d18296 0xc4c11142d381de)) (q (w 0xb6e48488e10996 0x95612a876301dd 0x19da172c02706b5 0xf5c043406580ca) (w 0x140412181e8810f 0x11e419e821b126a 0x122c1ca80f283d3 0x15ac25483f70912))) (q (q (w 0x4343a586c501de 0x1b6c2a789270d62 0x3ce365823d0a76 0x249a121c9590d9e) (w 0x225c26786db0186 0x8f429d8479125e 0x30e20080250d96 0x51c0bf86090269)) (q (w 0xbda09ac4790916 0x12f425d80550896 0x1b1c08786bb026a 0x1b4408583d703d6) (w 0xdf416084db0d8a 0x1004229809f014e 0x90c06186cb047a 0x7a401284cf125e))))))) (q (q (q (q (q (q (w 0x1b641e38479112e 0x32428d824c80ab 0x249c2e586d103c6 0x6ec07886b10d56) (w 0x42c363823d0a76 0x1b4406d81e08187 0x217c1cc81eb013e 0x1b140b387d706e2)) (q (w 0xfdc20084070d9e 0x1b6c08586c70186 0x94365823d0a76 0x11e424580270222) (w 0x13e4244890902e6 0x1b6402a883d0a8e 0x133c012892f09b6 0xa5202ac479112e))) (q (q (w 0x11e402980c5054a 0x11e43e880090187 0xae414f826a8193 0x3d42ea40db88f2) (w 0x1f640ef84530d16 0x10040db823d0d9a 0x4bc14340f18d9e 0xa7c12080db04be)) (q (w 0xb441e802508f2 0x97c14b82f681b7 0x76c1df894506f2 0x32407880db0012) (w 0x166c01286cb099e 0x49c23c88970b2e 0x1b5c22c85470b82 0x20f436486d900aa)))) (q (q (q (w 0xa0c3e682cc81b7 0xf3403b80f58d1a 0xfc1a584a703be 0x1b3407886d1055a) (w 0xc0df81eb1152 0x1b240db80db000e 0x170409386d70db2 0x94365883d0a8e)) (q (w 0x11e444b84cf08b2 0x3d43f6407780aa 0xd2c25382f311ce 0x1d7412186c9017a) (w 0x133c012837d0dae 0xf1c02a8479112e 0xab415f800700ee 0x1dc22c83df1152))) (q (q (w 0x157409381f6817b 0xf7c36887d101e6 0x116401280bd0012 0x1dc23c8897099e) (w 0x36e0c58184817b 0x11e406d80bd0db1 0x15741bc88bc817b 0x4cc04c879081e7)) (q (w 0x238c26287a9050e 0x3cc17b82971142 0x9423c8127005a 0x132c48440f383b6) (w 0xcec100810481eb 0xb64274849b0672 0x26404d825f067e 0xf6c0ed8479112e))))) (q (q (q (q (w 0x170449a854900ee 0x266012845900aa 0x5b40d182f101e9 0x26429a856301c6) (w 0x76c23c8897004a 0x116402a85c1126a 0x68c16c87ec8133 0x3cc04c82f505e6)) (q (w 0x11e405e81bf0012 0x22e204cc07700aa 0xbc427480cb0b42 0xddc19f853504b2) (w 0x7ac117800903b6 0x225c04c83d707a6 0x26603b805508f2 0xeb410785450b55))) (q (q (w 0xc543d485330762 0x26e23c802d050e 0x68c0d382ad017d 0xf1c44b809b09d2) (w 0xbc40a980bb00ee 0x131402a847908b2 0x238c095801b1142 0x117205ec0990546)) (q (w 0x126c0a486c30112 0x4ac00d80bd0586 0x2ec151815311c6 0x15422c847905e2) (w 0x1b2205ec0990006 0x133c36b86d901e2 0x7412780c5112e 0x11e405e87ed10be)))) (q (q (q (w 0x264001800500aa 0x1b1205ec0250d96 0x2fe36580a705b6 0x1b3a062c02d050d) (w 0x1b640978023017e 0x2f41ed86610482 0x15403b83c70132 0x232a02ac02508f2)) (q (w 0x6c000807787ae 0x11e402a829f0482 0x2404380008133 0x11e40df80550132) (w 0x36c0b08236810f 0x86c0a2883d121e 0x125411b409988f2 0xec407c87ca817b))) (q (q (w 0x18dc05fc573117a 0x7ac2a4885f0916 0x1422c854b07be 0x15404c8025011e) (w 0x130c05f408f88f2 0xce417d808f1142 0x2f424d81a305e2 0x11642a5854907be)) (q (w 0x23e02a8479112e 0x2f63ea80ff0f95 0x2fe02a88a10986 0x2fc42f86370179) (w 0x81419c83c506ee 0x225c24d81a30292 0x11e40f5808f00aa 0x2fe1d987c0817b)))))) (q (q (q (q (q (w 0x7fc05f82910f95 0x242426082f700f6 0x2034183816b034e 0x11e444b80bd057a) (w 0x23c012809900aa 0x130c0be8786811f 0x23c3b5809b0c6e 0x15423c80870002)) (q (w 0x23e10282b2810f 0x1261ed883d0091 0x15dc3e880530011 0x13a40b589090ae6) (w 0xbe40f5836f032a 0x94024809907a6 0x34368404988f2 0x2f6012805500a7))) (q (q (w 0x21c05e82670091 0x12602a8479112e 0x1242dc895500c9 0x2542024c02500aa) (w 0x22f202ac02512aa 0x7ac42f81db06ee 0x7a441e406588f2 0x2f610283c0810f)) (q (w 0x1c7c35f81b90e21 0xc12840bf8dfe 0x1fb40c0813305e2 0x32e23c88a111c6) (w 0x2ba071c3d50da5 0x15a435585990102 0x1b342e9854f094e 0xc2422481eb0db6)))) (q (q (q (w 0x1b5c29d84790fda 0x4cc00d80770db2 0x12a447181110302 0x1b2401286cb1142) (w 0x2060ea86d280ef 0xa429983b90429 0x162401682870f52 0x60423c808100ee)) (q (w 0xf0a014c8a111c6 0x151c2a5859b040a 0x11e424b849b0136 0x38c047854a80ef) (w 0x126c24b80770346 0x228447181810052 0x5ac07a402988f2 0xbdc4a2807b101a))) (q (q (w 0x8143fd82bd0772 0x11e42a3854b03fe 0x38c2a58203004a 0xa423c822f0546) (w 0x1ec15a85c080ef 0x20615182f680f7 0x24240b684930ac5 0xa9c1bb830f0a6a)) (q (w 0x1ec0d880810012 0x7ac2a3854b03fa 0x216c03b8029004a 0x125c15e88870932) (w 0x203203dc0e308f2 0x1940b5884b0b2e 0x9423c848b1212 0x5ac40640658a8e))))) (q (q (q (q (w 0x16ec46b80f50346 0xacc032830f0da6 0x1dc03d80e30a8e 0x12401284790052) (w 0x96404282d08053 0x14d41bd800500cb 0x7f417a833b0192 0x13a444180ad1152)) (q (w 0x5b40bd880d036a 0x16ec47080f502d6 0x151c012854b08f2 0x1c8400685c080ef) (w 0x1de187807680f7 0xbc419d80c900c9 0x13a444180ad1152 0x5ac0b6880d036a))) (q (q (w 0x122c484817f004e 0x1ec2dd80770cfa 0x19a4012854708f2 0x31406540658a8e) (w 0xbcc184837b05da 0x1423c87ed0186 0x22840c081330036 0x1c8200dc8e3004a)) (q (w 0x11b2006c00d0b76 0xde410e88bd07de 0x1aec08486c680ef 0x2403b82f68103) (w 0xa5c14f82b705ae 0x1412c407788f2 0x158c29a80c906f6 0xbc417a80f502da)))) (q (q (q (w 0x7f403d80770586 0x126424b88870296 0x152c006801b00ca 0x3601284790a8e) (w 0x82410381030101 0x158c0bd85350106 0x740b6837b0916 0x8407a8005004e)) (q (w 0xcb419b8333054e 0x25dc06582f105ea 0x125c01283d907ba 0x1b4c23c84990296) (w 0xcd44bb401b801a 0x6f40dc815880cb 0x1d3c05381ed0d7a 0x152423580bf0206))) (q (q (w 0x7f410482070106 0x22f4254817b039a 0x74056837b0916 0x25d40b68005004e) (w 0xcc419d80f504b2 0x52417882f50672 0x1b2c23c849b0346 0x32c0108283078e)) (q (w 0x761ee83d9004a 0x5ac484830f01e9 0xf74065801d101a 0x6c369802508f2) (w 0xfa00dc6d9001a 0x1c001825905e6 0x11e4443812700ca 0xa6a003c3dd07b2))))))))) (q (q (q (q (q (q (q (q (w 0xc14238401d888a 0xc542628489061a 0x1b12013c5b70b56 0x3ac3af86cf01fa) (w 0x14d4033837b012a 0x2ec01384650b42 0x7f4100801d05ee 0x24942db80070936)) (q (w 0x221c01686d307b2 0x3423c801b024e 0x1b2c02486d90052 0x14c01486d1004a) (w 0x152003c0250052 0x23a403680370066 0x9423c85b90972 0x6e1ec86d2801b))) (q (q (w 0xeac3ab814f0db5 0x148429380ef0d3e 0x7611e853b03c6 0x181c3ab87010db5) (w 0xb4a00ec6d1003a 0x7436340278a9e 0xcdc0eb401d8d96 0xa620980dd05ee)) (q (w 0x10b4016c5610125 0x11e4232802904ae 0x25f40134029804a 0x9e365823d0dd6) (w 0x1b2c013810703c9 0x95c049854d0d9e 0x7413680290446 0x8c0b886d307aa)))) (q (q (q (w 0x12a425e81110892 0x228447188c70516 0x11e419e892f004a 0x6c1e3800d0db2) (w 0x122c172850a803b 0x11a427d8044804f 0xb2014c5bf07aa 0xce424d82f70402)) (q (w 0x11c4022826304ae 0xc01284790446 0x25d401087f7001a 0x5c401484bb054e) (w 0x942df8027097a 0x11e41ea83dd067a 0xb62b082c88053 0x10b42fa822501d1))) (q (q (w 0xb54014802d06f6 0x25d415381d9000a 0x9c25e84bb02e2 0xf741ea85bf0042) (w 0x3423c833d004a 0x3600e801b0da6 0x1c00688d90da5 0x6fc11540078092)) (q (w 0x205c0438099024a 0x1e23c80070436 0xb7c48082eb049d 0x1dec24c8447066a) (w 0x26aa006c1450436 0x48c0bb87f903de 0x6e2988917028a 0x72c3fe82ab00b9))))) (q (q (q (q (w 0x13a4178801b04da 0x14c441889170b3a 0x7614281368037 0x2406380910ff2) (w 0x6c4b5815f0f7e 0x1e3c0a288310b3a 0x257c0c28935100e 0x20f40068531122e)) (q (w 0x56c00e401b8436 0x58c04881770332 0xb7c1238009049e 0x245c00d87a30576) (w 0x257c0c2800d0a62 0x86c41e8935100e 0xed406d400d828a 0x83400dc5310ef6))) (q (q (w 0x51410d83f10b3a 0x84a00ec935107a 0x51410d820d0036 0x8c074401b907a) (w 0x16141278429003e 0x170402b82270992 0x5e4009827b0ff2 0x9942f0822f12d6)) (q (w 0x24d441e814507a6 0xc1c19c82f505e2 0x14c4478852f0a52 0x6c0d2880d0ef6) (w 0x86c003800d003a 0x8602985c0803f 0x7c41c981770cc9 0xf7c2e08021027a)))) (q (q (q (w 0x1b5c02d86d08043 0xf1c367875f0daa 0x5e401083d908b2 0x1dec2948531003e) (w 0x69418382f1101a 0x86c41e801b003a 0x7e003800d126a 0x7b409f894b0c99)) (q (w 0x1fc004809712fa 0x1fe409b824f0072 0x6ac12e87fd0026 0x1b2c11e801b02f2) (w 0x3449a85bb0db2 0x1b6c2ee86c48027 0x2400c80ed12fa 0x33406380f7033e))) (q (q (w 0x23c41e383670026 0x6c0bc821b0a62 0x1b2c11e883d08d6 0x3449a85bb0db2) (w 0x4e41e83d90d9e 0x1ca4255854f04a9 0x6c12e80130e4a 0x24d42dd86d90356)) (q (w 0x4e36a86cb001a 0x5c409b82210339 0x2406380910ff2 0x25ac0af81630072) (w 0x14c44788145003e 0x6c0d2880d0ef6 0x86c003800d003a 0x4c3e5807a803b)))))) (q (q (q (q (q (w 0x35404888b3126a 0x7e006801b02f2 0x3a400981b300f5 0x6402b80170c16) (w 0x3dc0cf826d023e 0x24d40bc801f018e 0x20f400d8043076a 0x1c6a009c21b001a)) (q (w 0x1c8c39287291076 0x1bbc41d86f0802f 0x7e37c86f70dfa 0xd9c30f805b0e71) (w 0x187a00bc0170d9e 0x1c44389871906ce 0x8400b86d48043 0x39c36c82a1003e))) (q (q (w 0x86c0388085023a 0x4dc0f98231078e 0x44406380910ff2 0x25ac0af820b0012) (w 0x24d40a2821b0026 0xbc4060852f0036 0xed41618337065a 0x4e021800d107a)) (q (w 0x93c0af81c300c1 0xb1c3a181450436 0x20f415483df073a 0x24400682c305e2) (w 0x9dc44487fd0012 0x25c43d8892504de 0x14bc16182f50026 0xeec02183b50a52)))) (q (q (q (w 0x1e8c24c895b07ca 0x3441e801b003a 0x36003821b028a 0x4e25584a10489) (w 0x190436540178802 0x3432086c8803b 0x1b3441d86da803f 0x1b5400f83e28043)) (q (w 0x1034009401f800e 0x1d7c00386d5078e 0xf54368836708b2 0x8e00f83d90d9e) (w 0x624088824b0c59 0x1a044a184d702a2 0x4b427b83210bfe 0x1b240db85f30d16))) (q (q (w 0x39404f8832804b 0xa2429e8747030e 0x8fc08a8020804f 0x162402c82350f1a) (w 0x9c3458025032e 0x6dc009840907fa 0x12ac36484a30a7a 0x1b14364801d06ce)) (q (w 0x1b3c36a86d10046 0xf641ee875f07aa 0x34003801f078e 0x2004432401388b2) (w 0x10441480cd0ff2 0x200ec1d30432 0x4c36c85bb0ca6 0x4e00986d91272))))) (q (q (q (q (w 0x18041a888ad0011 0x74c10c86910496 0x4e00986d6803f 0x1ac2010c5c10459) (w 0x9e408040238422 0x18343368401079e 0x572012c60f0f5a 0x108c03e88bf045e)) (q (w 0xa632082ce804f 0x1b5c00386d50da2 0x3436482190d96 0x1b1443686ce805b) (w 0x27c05080a30067 0x2940548032806f 0xf5c1394033813e 0x1f64025802a8073))) (q (q (w 0x1b5425180390d9a 0x8ec362878710da 0x1b640db81190462 0x4ea01fc6d50c82) (w 0x6dc30a80150322 0xfdc0fd86b0802b 0x26644d786cd0fb2 0x1e1c0c486db0072)) (q (w 0x54118827d1322 0x173c0e485ed06fa 0xdc04f84a30232 0x1b5432086d90066) (w 0x3436486d7000e 0x43410c86cb005a 0x43c35d87cb0faa 0x5628e85170a4a)))) (q (q (q (w 0xe61eb876b0071 0x9a436782890d9a 0x55a020c6d50506 0xe2c2f985fb005e) (w 0x1b542518119007e 0x77c028403f836e 0x17ec0ab813b0326 0x19ec3a385990d16)) (q (w 0x173c00a85ed0902 0x46429f8041007e 0xdc04f81b70946 0x1b5432086d90066) (w 0x3436486d7000e 0x43c10c86cb005a 0x1d242a288d0802b 0x1d412489990b02))) (q (q (w 0x5429485310a5e 0x1c36a86410db2 0x27c36586c90dae 0x34408786bb0faa) (w 0x3410c802d0f96 0x266446a8748802b 0xfe298852f00ea 0x23ec017834b00a1)) (q (w 0x166434585fb02ae 0x1040fc867b0e8e 0x34400a84a9007e 0x1f5408787cb0d76) (w 0xb404f80370066 0x6dc25181190a7e 0x1c36a86410db2 0x1b2c00686c90dae))))))) (q (q (q (q (q (q (w 0x9d412940158432 0xbe25186cd0fb2 0xce36a86cf0072 0xe844a9836f004d) (w 0x1dfc06887ca804f 0xcc017852f07ae 0x543ea80270d9e 0x1b5432081b70db2)) (q (w 0x1b5c00680070d92 0x5601682190d96 0xb82013c00d0d91 0x1b3411480170512) (w 0xdf4200883f0fb2 0x5e36a85370956 0x1b1c00fc01f0fa9 0xfdc0fd81ae805b))) (q (q (w 0x152a019c999007e 0xcc2704037802a 0xbc015809f12fa 0x1b2c08c84a3036e) (w 0x1b64366828901a2 0xf1c1e98959002e 0x3e441f816b006e 0x1b5436384a301a2)) (q (w 0x1b5c003810b005a 0x5e01383a1002a 0x44a013c0010db1 0xa2015c1c10a46) (w 0x1c36b86d503ba 0xa400b86d08053 0x22014c00d0d92 0x188405b80b1003a)))) (q (q (q (w 0x7c06a401d83a6 0x1400180b90262 0xe36880d7003a 0x1b2c00180010041) (w 0x44404f806e8007 0x160e9862d03e6 0x16bc267814d03cd 0x1d0418e842f0862)) (q (w 0x11fc10f85170752 0x157c08881710182 0x175c30581310342 0x2341c0809f051e) (w 0xeac3c086750bce 0x85c34f86a50d4e 0x12ac00282310496 0xf241b381d30946))) (q (q (w 0x1d9436a84010a72 0x1f52002c6d903a6 0x74c3b286cf10fa 0x1b443648759000a) (w 0x5c01486cb0006 0x4c0068007002a 0xe00986d30dae 0xd74044801900c5)) (q (w 0x14dc38e400580d6 0x1fdc369400d8a72 0x236c00040138006 0xc9c48882328003) (w 0xf2c18f825b0306 0x236c36883670a86 0x18a408c84eb0a9e 0x8f41c586b10ca2))))) (q (q (q (q (w 0xa2425280010db2 0x1c36a86cb0d9e 0x16fc11689070d92 0x4c10d80030da6) (w 0x16a4233811a8003 0x24bc26c85290b4e 0x2362009c5bf10fe 0x4c36d80010ebe)) (q (w 0x362000c0030da6 0xf2009c6a50cea 0x8f4011401589ba 0x1b2436a86d1124e) (w 0x400780bc802f 0x660c787ca801f 0x643a480790f95 0x19e418c804f0d76))) (q (q (w 0x70406c809f12fa 0xa2425286cb08ea 0x129408c802a8033 0x1d240a0401d8512) (w 0xcf426d801d12fa 0x1b2436a8019112e 0x24d42a383c70002 0x1c001822d0d96)) (q (w 0x151c1e986d90d9e 0x8b402940198d9a 0x9a00cc0190db2 0x151c00c888107ae) (w 0x1494009856a8033 0xa24012897b0a42 0xf5c11e86cd094a 0x256436881190802)))) (q (q (q (w 0x400386c90daa 0x6429d8547126a 0x722009c22d0d96 0x1a9433a8069021a) (w 0x14ec0dd856b01be 0x146c08c81e1094a 0x74429385250a42 0xcaa00ec23d12f6)) (q (w 0xa0403984cf0f9a 0x171c2bd88970682 0x178c2f2894f0bfa 0xa0c259804b0562) (w 0x36423f81c90156 0x14ec0d484a500d2 0x149408c81e1013e 0xfdc11e897b03a2))) (q (q (w 0x741fd8407080a 0x116416283df06fa 0x1b2400386d50742 0x151c1e38013126a) (w 0x400c822d0d96 0x1340d68116803f 0x37c0e4801110c6 0x19e43a385990632)) (q (w 0x101c1fd801f0cf6 0x149c0e8801d080a 0xf1c0f0897b0a36 0x8b4365823d0232) (w 0x1c36a84a50032 0xf7c1be89350d92 0xe840008459058a 0xa008c5470026)))))) (q (q (q (q (q (w 0x3ea00ec00104e2 0x6341ab868f055e 0x22942b4829304c2 0x1b6c2a784370a86) (w 0x1aac08586c7003a 0x1d5c308866b0c32 0x183430787970b96 0x13ac25280110c0e)) (q (w 0x4c29d8547078e 0x1c36a89350d92 0x8b4365823d0002 0x19ca008c0190006) (w 0x5d419383a7006a 0x7436d84370a86 0x28c05486510d62 0x42c22981bb0d8e))) (q (q (w 0x443ae840106ce 0x1b2436a8119047a 0x8b43658001000e 0x642a383c7126a) (w 0x1e4c45f40118026 0x4c409486208027 0x660e980b710fa 0x7ac280896b0011)) (q (w 0x440008003112e 0x22d200ec21b0602 0xb743c9401f8532 0x8605a88c10a5e) (w 0x1a940f187810595 0x8f408c856b004a 0x129429c84010d96 0x27c41984808047)))) (q (q (q (w 0x19d41d783290a46 0x174c2b586a50f02 0x8c10c81d301a6 0x14e40008401094a) (w 0x8e2a786c90512 0x760cd85310039 0x86c0a2810b0d8e 0x1f6401140258002)) (q (w 0x1b4401286d506fa 0x8e36680070002 0x21a435d81c70009 0xa44219810f05ee) (w 0x21ac08586c701a2 0x229c3f7836f001e 0xc00089590d9e 0x22002c6d10046))) (q (q (w 0x33400d800f838a 0x16d418586f3018e 0x51410d80030022 0x1fbc00e86f0804b) (w 0x86c0a2810b004a 0x1600280230002 0xc00885b90db1 0x3a002c005003b)) (q (w 0x6c36380c7019a 0x16d410d81450616 0x42c00183a10022 0x552007c001000a) (w 0x78414685270062 0x172c1c5875112f6 0x1ae435886b30b32 0x195a00dc119094a))))) (q (q (q (q (w 0x2c0e785f104fe 0x4e40a580c10012 0x13ac171849d0286 0x1b1c3eb84a50742) (w 0x225c452825d0d8a 0x1b5400d8927099e 0x3c364837d000e 0x42c11e83cd021a)) (q (w 0x1400e84370a86 0x1412005c0030002 0x4c1fb831b0d32 0x5a42a28009117e) (w 0x14c429784750016 0x97413084cf112e 0x6c452892702de 0x1b1c36284a50fae))) (q (q (w 0x13ac003837d0daa 0x42c2a180110006 0x10dc1e6810d047a 0x742a78001000a) (w 0x73a005c00f0d92 0xac434f80a90116 0x1004070856b08a6 0x13ac1e6800b0d9e)) (q (w 0x153c00284370006 0x8f429d80010216 0x52005c6cd003a 0x640fa887d0242) (w 0x422c800707be 0x152c0e980110b72 0x1b2c3ea80030432 0x400283a10016)))) (q (q (q (w 0x2e0868000800b 0x74c09888291345 0x1b82007c2190016 0x24406780090166) (w 0x4e20080c1013e 0x1f5200ac6910f95 0x74c0f980150496 0x4c06687ca802b)) (q (w 0x2c00786cf002a 0x86441f878f0db2 0xc00885b90002 0xd44ce400b800a) (w 0x3841e48385074e 0x1004085854306ce 0xeac3c086d1086e 0x10042b5869f0d4a))) (q (q (w 0x153c006823d0d9e 0x146c11c400d8db2 0xf0c0f1852f085e 0x4642e587570efe) (w 0x1b24355869f01a2 0x100436a856b0d8e 0x1c2a7810b047a 0x1415c83d70002)) (q (w 0x442dc86d90a82 0x1b2c002895f0006 0x7c004400f8016 0x225c0f582f709fe) (w 0xa441e1852f089e 0x42c37880d10efe 0xf5c15c8803001e 0x16e40008007001a)))))))) (q (q (q (w 0x1b2c00280030022 0xc8c02f400d8016 0x4400082b9114e 0xc3c7821b07b6) (w 0x1400686d1001f 0x1f5c01080088027 0x1f1c35d86c5008e 0xf6c2e586ab021e)) (q (w 0x1b6408586c7000a 0x2c36580110b72 0x56001800d0002 0xfdc2978899002d) (w 0x4003839f0736 0x78404f800f07b6 0x16e436c823d002a 0x86c36481650022))) (q (q (w 0xc00680050f1e 0x1a0a007c00b0d96 0x31c3eb809d11be 0x3c14e800906e6) (w 0x25ec04f81cd02d2 0x1b1c12e801503c2 0x594085823d0076 0x4c36c86d50d92)) (q (w 0x343c783db0436 0x1164003800b0d96 0xc00885b90002 0x442da86db000a) (w 0x6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h27 h28 h32 h64 h76 h115 h116 h122 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u91 := (R (R (R Z3924 u12 12) u27 27) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have good : Claims4 f s1465863 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u91 Z1372 91),Z2341,Z3521⟩,⟨(R Z401 u80 80),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2565,Z3820⟩,⟨(R Z774 u80 80),(R u37 Z1911 37),Z2894,Z4025⟩,⟨(R u85 Z1109 85),Z2138,(R Z3206 u122 122),(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1475 85),Z2373,Z3632⟩,⟨Z465,Z1755,Z2659,Z3874⟩,⟨Z920,(R u37 Z1961 37),(R u57 Z2925 57),Z4124⟩,⟨(R u85 Z1167 85),Z2170,Z3251,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1516 32),Z2401,Z3683⟩,⟨Z512,(R u115 Z1811 115),Z2796,Z3909⟩,⟨(R u115 Z969 115),Z2016,(R u57 Z2956 57),(R u115 Z969 115)⟩,⟨Z1218,(R Z2220 u123 123),(R Z3314 u96 96),Z1218⟩⟩,⟨⟨(R Z189 u76 76),(R u32 Z1557 32),(R u16 Z2453 16),Z3756⟩,⟨Z651,Z1855,Z2842,Z3951⟩,⟨(R Z1039 u116 116),Z2058,(R u121 Z3150 121),(R Z1039 u116 116)⟩,⟨(R Z1309 u28 28),(R u37 Z2278 37),Z3351,(R Z1309 u28 28)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u91 Z1381 91),Z2346,Z3564⟩,⟨(R Z405 u80 80),Z1726,(R (R Z2588 u116 116) u122 122),Z3826⟩,⟨(R u32 (R u16 Z785 16) 32),(R u101 Z1934 101),(R Z2910 u116 116),Z4041⟩,⟨Z1129,Z2142,Z3211,Z1129⟩⟩,⟨⟨Z87,(R u85 Z1488 85),Z2377,Z3653⟩,⟨Z479,(R Z1761 u97 97),Z2753,Z3878⟩,⟨Z924,(R u37 Z1974 37),(R u121 Z2939 121),Z4132⟩,⟨Z1180,Z2194,(R Z3259 u123 123),Z1180⟩⟩,⟨⟨Z141,Z1536,Z2418,Z3712⟩,⟨Z551,Z1831,(R Z2802 u117 117),(R (R Z3922 u12 12) u76 76)⟩,⟨(R u115 (R u91 Z980 91) 115),Z2025,(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124),(R u115 (R u91 Z980 91) 115)⟩,⟨(R Z1230 u96 96),Z2224,Z3320,(R Z1230 u96 96)⟩⟩,⟨⟨Z288,Z1569,Z2472,Z3761⟩,⟨(R Z718 u80 80),(R Z1868 u116 116),(R Z2856 u117 117),Z3959⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 Z2070 57),(R Z3180 u64 64),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1314 u28 28),(R u101 Z2310 101),Z3443,(R Z1314 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R u91 Z1391 91) u123 123),Z2358,Z3570⟩,⟨(R u65 Z434 65),Z1732,(R (R Z2593 u116 116) u122 122),Z3830⟩,⟨Z883,(R u101 Z1938 101),(R u57 Z2917 57),Z4103⟩,⟨(R u21 Z1140 21),Z2154,(R Z3234 u64 64),(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z92 1),Z1500,Z2383,Z3660⟩,⟨Z495,Z1774,Z2770,Z3882⟩,⟨Z929,(R u101 Z1987 101),(R u121 Z2943 121),Z4140⟩,⟨(R u32 Z1191 32),Z2200,(R u124 Z3291 124),(R u32 Z1191 32)⟩⟩,⟨⟨(R Z163 u12 12),Z1546,Z2428,Z3718⟩,⟨(R u91 Z557 91),Z1842,Z2814,(R (R Z3930 u12 12) u76 76)⟩,⟨(R Z1011 u28 28),Z2031,(R u57 Z3112 57),(R Z1011 u28 28)⟩,⟨(R u57 Z1245 57),Z2251,Z3327,(R u57 Z1245 57)⟩⟩,⟨⟨(R Z298 u69 69),Z1595,(R Z2485 u80 80),Z3775⟩,⟨Z722,(R u101 Z1889 101),(R Z2881 u64 64),Z3970⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z2096 121),(R Z3184 u64 64),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1336 u122 122),(R u101 Z2317 101),Z3508,(R Z1336 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 (R u91 Z1424 91) 124),Z2367,Z3615⟩,⟨(R u65 Z447 65),Z1751,(R (R (R u115 Z2642 115) u116 116) u123 123),Z3861⟩,⟨Z898,Z1957,(R u57 Z2921 57),Z4113⟩,⟨(R u85 Z1157 85),(R Z2166 u122 122),Z3241,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1511 32),Z2389,Z3666⟩,⟨Z505,(R u115 Z1799 115),Z2790,Z3886⟩,⟨Z936,(R u101 Z1998 101),(R u57 Z2952 57),Z4164⟩,⟨Z1201,Z2211,(R u124 Z3301 124),Z1201⟩⟩,⟨⟨Z180,(R Z1550 u96 96),Z2435,Z3724⟩,⟨(R Z639 u5 5),Z1846,(R u115 Z2837 115),(R (R Z3938 u12 12) u76 76)⟩,⟨Z1016,Z2050,(R u121 Z3137 121),Z1016⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u124 Z2261 124),Z3335,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨Z335,Z1599,(R u121 (R u115 Z2516 115) 121),Z3782⟩,⟨Z766,Z1905,Z2887,Z3977⟩,⟨(R u85 Z1104 85),(R u121 Z2109 121),Z3199,(R u85 Z1104 85)⟩,⟨(R Z1340 u122 122),Z2330,Z3514,(R Z1340 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u91 Z1373 91),Z2342,Z3524⟩,⟨Z402,Z1712,Z2566,Z3821⟩,⟨(R Z775 u80 80),(R u37 Z1913 37),Z2900,Z4032⟩,⟨(R u85 Z1111 85),Z2139,(R Z3207 u122 122),(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1481 85),Z2374,Z3645⟩,⟨Z469,Z1757,Z2660,Z3875⟩,⟨Z921,(R u37 Z1970 37),(R u57 Z2926 57),Z4125⟩,⟨(R u85 Z1168 85),Z2191,Z3252,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1519,Z2409,Z3707⟩,⟨Z530,(R Z1813 u97 97),Z2797,Z3914⟩,⟨(R u91 Z970 91),Z2017,(R u57 Z3011 57),(R u91 Z970 91)⟩,⟨Z1220,(R Z2221 u123 123),Z3317,Z1220⟩⟩,⟨⟨(R Z191 u76 76),(R u32 Z1561 32),(R Z2456 u64 64),Z3758⟩,⟨(R Z670 u69 69),Z1859,(R u115 Z2849 115),Z3952⟩,⟨(R Z1040 u116 116),Z2062,(R Z3155 u117 117),(R Z1040 u116 116)⟩,⟨(R Z1310 u28 28),Z2299,Z3412,(R Z1310 u28 28)⟩⟩⟩,⟨⟨⟨Z35,(R u91 Z1384 91),Z2347,Z3566⟩,⟨(R u1 Z408 1),Z1727,(R (R Z2589 u116 116) u122 122),Z3827⟩,⟨(R u32 (R u16 Z787 16) 32),(R u101 Z1935 101),(R Z2911 u116 116),Z4042⟩,⟨(R u21 Z1130 21),Z2143,Z3231,(R u21 Z1130 21)⟩⟩,⟨⟨Z88,(R u85 Z1490 85),Z2379,Z3654⟩,⟨(R Z481 u12 12),(R Z1763 u97 97),Z2764,Z3879⟩,⟨Z925,Z1983,(R u121 Z2940 121),Z4133⟩,⟨Z1182,Z2195,(R Z3260 u123 123),Z1182⟩⟩,⟨⟨Z151,Z1543,Z2421,Z3713⟩,⟨(R u91 Z554 91),Z1836,(R Z2803 u117 117),(R (R Z3923 u12 12) u76 76)⟩,⟨(R u115 (R u91 Z982 91) 115),Z2028,(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),(R u115 (R u91 Z982 91) 115)⟩,⟨(R Z1232 u96 96),Z2225,Z3321,(R Z1232 u96 96)⟩⟩,⟨⟨Z289,(R Z1579 u27 27),Z2473,Z3762⟩,⟨(R Z719 u80 80),(R Z1869 u116 116),Z2859,Z3960⟩,⟨(R u85 Z1060 85),(R u57 Z2076 57),(R Z3181 u64 64),(R u85 Z1060 85)⟩,⟨Z1325,(R u101 Z2311 101),Z3500,Z1325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R u91 Z1392 91) u123 123),Z2359,Z3611⟩,⟨(R u65 Z437 65),(R Z1735 u33 33),(R u115 Z2636 115),Z3831⟩,⟨Z894,(R u101 Z1939 101),(R u57 Z2918 57),Z4104⟩,⟨(R u21 Z1142 21),Z2156,(R Z3235 u64 64),(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1501 32),Z2385,Z3661⟩,⟨Z502,Z1783,Z2771,Z3883⟩,⟨(R Z930 u81 81),(R u101 Z1995 101),(R u121 Z2944 121),Z4146⟩,⟨Z1195,Z2201,Z3293,Z1195⟩⟩,⟨⟨Z174,(R Z1547 u96 96),Z2429,Z3719⟩,⟨(R u91 Z558 91),Z1843,Z2815,(R (R Z3931 u12 12) u76 76)⟩,⟨(R Z1013 u28 28),Z2044,(R u57 Z3117 57),(R Z1013 u28 28)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u124 Z2252 124),Z3328,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨Z319,(R u91 Z1596 91),(R Z2487 u80 80),Z3776⟩,⟨(R Z723 u80 80),(R u101 Z1891 101),(R Z2883 u64 64),Z3971⟩,⟨Z1076,(R u121 Z2100 121),Z3186,Z1076⟩,⟨(R Z1337 u122 122),(R u101 Z2320 101),Z3509,(R Z1337 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u124 (R u91 Z1429 91) 124),Z2369,Z3617⟩,⟨(R u65 Z450 65),Z1752,(R (R (R u115 Z2644 115) u116 116) u123 123),Z3866⟩,⟨Z899,Z1958,(R u57 Z2922 57),Z4114⟩,⟨(R u85 Z1158 85),(R Z2167 u122 122),Z3245,(R u85 Z1158 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1512 32),Z2392,Z3668⟩,⟨(R Z506 u76 76),(R u115 Z1801 115),Z2791,(R (R Z3895 u12 12) u76 76)⟩,⟨(R (R (R Z962 u17 17) u27 27) u51 51),(R u101 Z2000 101),(R u57 Z2953 57),Z4167⟩,⟨(R u32 Z1202 32),Z2214,(R u124 Z3302 124),(R u32 Z1202 32)⟩⟩,⟨⟨Z183,(R Z1552 u96 96),(R u16 Z2444 16),Z3733⟩,⟨Z645,Z1848,(R u115 Z2838 115),(R (R Z3939 u12 12) u76 76)⟩,⟨Z1026,Z2051,(R u121 Z3138 121),Z1026⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u124 Z2263 124),Z3337,(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨(R Z349 u69 69),(R Z1603 u96 96),Z2541,Z3783⟩,⟨(R Z771 u80 80),(R u37 Z1907 37),Z2888,Z3979⟩,⟨(R u85 Z1106 85),(R Z2112 u97 97),Z3200,(R u85 Z1106 85)⟩,⟨(R u91 Z1368 91),Z2332,Z3515,(R u91 Z1368 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u91 Z1375 91),Z2343,Z3525⟩,⟨(R Z403 u80 80),Z1723,Z2567,Z3823⟩,⟨Z776,(R u101 Z1932 101),(R Z2906 u116 116),Z4038⟩,⟨(R u85 Z1112 85),Z2140,(R Z3209 u122 122),(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1482 85),Z2375,Z3651⟩,⟨Z476,Z1758,Z2663,Z3876⟩,⟨Z922,(R u37 Z1971 37),(R u57 Z2927 57),Z4129⟩,⟨(R u85 Z1170 85),Z2192,Z3257,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1532,Z2411,Z3708⟩,⟨(R (R Z533 u12 12) u27 27),Z1818,Z2798,(R (R Z3918 u12 12) u76 76)⟩,⟨(R u115 (R u91 Z971 91) 115),Z2019,(R u124 Z3097 124),(R u115 (R u91 Z971 91) 115)⟩,⟨Z1221,(R Z2222 u123 123),Z3318,Z1221⟩⟩,⟨⟨Z284,(R u32 Z1562 32),Z2462,Z3759⟩,⟨Z671,(R Z1865 u116 116),(R u115 Z2850 115),Z3953⟩,⟨(R Z1041 u116 116),Z2064,Z3158,(R Z1041 u116 116)⟩,⟨(R Z1311 u28 28),(R u101 Z2304 101),Z3415,(R Z1311 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R u91 Z1389 91) u123 123),Z2348,Z3568⟩,⟨(R u1 Z411 1),Z1728,(R (R Z2591 u116 116) u122 122),Z3828⟩,⟨(R u32 (R u16 Z793 16) 32),(R u101 Z1936 101),(R u57 Z2914 57),Z4048⟩,⟨(R u21 Z1131 21),Z2145,(R Z3232 u64 64),(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1493 85),Z2380,Z3656⟩,⟨Z491,Z1765,Z2765,Z3880⟩,⟨Z927,(R u101 Z1985 101),(R u121 Z2941 121),Z4137⟩,⟨(R u32 Z1187 32),Z2197,(R Z3262 u123 123),(R u32 Z1187 32)⟩⟩,⟨⟨Z157,Z1544,Z2424,Z3715⟩,⟨(R u91 Z555 91),Z1839,(R Z2804 u117 117),(R (R Z3928 u12 12) u76 76)⟩,⟨Z1005,Z2029,Z3105,Z1005⟩,⟨Z1235,Z2228,Z3322,Z1235⟩⟩,⟨⟨Z290,(R u91 Z1591 91),(R Z2483 u80 80),Z3763⟩,⟨(R Z720 u80 80),(R Z1870 u116 116),Z2862,Z3964⟩,⟨(R u85 Z1062 85),(R u57 Z2080 57),(R Z3182 u64 64),(R u85 Z1062 85)⟩,⟨Z1328,(R u101 Z2313 101),Z3505,Z1328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R u91 Z1393 91) u123 123),Z2362,Z3613⟩,⟨(R u65 Z441 65),Z1749,(R u115 Z2639 115),Z3832⟩,⟨Z896,(R u101 Z1940 101),(R u57 Z2919 57),Z4105⟩,⟨(R u21 Z1144 21),Z2158,(R Z3236 u64 64),(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u32 Z1504 32),Z2387,Z3663⟩,⟨Z503,(R (R Z1788 u33 33) u51 51),(R Z2776 u53 53),Z3884⟩,⟨(R Z932 u81 81),(R u101 Z1996 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4147⟩,⟨(R u32 Z1199 32),Z2205,(R u124 Z3295 124),(R u32 Z1199 32)⟩⟩,⟨⟨Z177,(R Z1548 u96 96),Z2430,Z3721⟩,⟨(R Z560 u76 76),Z1844,(R (R Z2829 u51 51) u53 53),(R (R Z3932 u12 12) u76 76)⟩,⟨(R Z1014 u28 28),Z2045,(R u57 Z3118 57),(R Z1014 u28 28)⟩,⟨(R u121 Z1268 121),(R u124 Z2255 124),Z3331,(R u121 Z1268 121)⟩⟩,⟨⟨Z331,(R u91 Z1597 91),Z2488,Z3778⟩,⟨Z761,(R u101 Z1895 101),(R Z2884 u64 64),Z3972⟩,⟨(R u21 Z1085 21),(R u121 Z2102 121),Z3193,(R u21 Z1085 21)⟩,⟨(R Z1338 u122 122),Z2325,Z3510,(R Z1338 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u124 Z1435 124),Z2371,Z3619⟩,⟨Z455,Z1753,(R (R (R u115 Z2645 115) u116 116) u123 123),Z3868⟩,⟨Z901,(R u37 Z1959 37),(R u57 Z2923 57),Z4116⟩,⟨(R u85 Z1159 85),(R Z2168 u122 122),Z3246,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1513 32),Z2394,Z3670⟩,⟨(R Z507 u76 76),(R u115 Z1808 115),Z2792,Z3896⟩,⟨(R u91 Z967 91),Z2009,(R u57 Z2954 57),(R u91 Z967 91)⟩,⟨Z1214,(R Z2217 u123 123),Z3304,Z1214⟩⟩,⟨⟨Z186,Z1553,(R u16 Z2448 16),Z3737⟩,⟨Z647,Z1849,(R u115 Z2839 115),Z3943⟩,⟨Z1036,Z2053,(R u121 Z3143 121),Z1036⟩,⟨Z1288,(R u124 Z2266 124),Z3339,Z1288⟩⟩,⟨⟨(R Z352 u69 69),(R u32 (R u16 Z1609 16) 32),Z2562,Z3816⟩,⟨(R Z772 u80 80),(R u37 Z1908 37),Z2889,Z3980⟩,⟨(R u85 Z1107 85),Z2117,Z3204,(R u85 Z1107 85)⟩,⟨(R u91 Z1369 91),Z2335,Z3517,(R u91 Z1369 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u91 Z1378 91),Z2345,Z3563⟩,⟨(R Z404 u80 80),Z1725,Z2586,Z3825⟩,⟨(R u32 (R u16 Z780 16) 32),(R u101 Z1933 101),(R Z2908 u116 116),Z4040⟩,⟨Z1128,Z2141,(R Z3210 u122 122),Z1128⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1487 85),Z2376,Z3652⟩,⟨Z478,(R Z1760 u97 97),Z2666,Z3877⟩,⟨Z923,(R u37 Z1972 37),(R u57 Z2928 57),Z4131⟩,⟨(R u85 Z1171 85),Z2193,(R Z3258 u123 123),(R u85 Z1171 85)⟩⟩,⟨⟨Z139,Z1533,Z2417,Z3710⟩,⟨(R u91 Z550 91),Z1825,Z2799,(R (R Z3919 u12 12) u76 76)⟩,⟨(R u115 Z972 115),Z2022,(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),(R u115 Z972 115)⟩,⟨Z1224,Z2223,Z3319,Z1224⟩⟩,⟨⟨Z287,(R u32 Z1563 32),Z2466,Z3760⟩,⟨Z717,(R Z1867 u116 116),(R u115 Z2851 115),Z3957⟩,⟨(R u21 Z1044 21),(R u57 Z2067 57),(R Z3179 u64 64),(R u21 Z1044 21)⟩,⟨(R Z1312 u28 28),(R u101 Z2307 101),Z3424,(R Z1312 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u91 Z1390 91) u123 123),Z2353,Z3569⟩,⟨(R u1 Z421 1),Z1729,(R Z2592 u122 122),Z3829⟩,⟨(R u32 (R u16 Z797 16) 32),(R u101 Z1937 101),(R u57 Z2915 57),Z4049⟩,⟨(R u21 Z1133 21),Z2152,(R Z3233 u64 64),(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z91 1),Z1496,Z2382,Z3658⟩,⟨Z492,Z1770,Z2766,Z3881⟩,⟨Z928,(R u101 Z1986 101),(R u121 Z2942 121),Z4139⟩,⟨Z1189,Z2198,(R Z3263 u123 123),Z1189⟩⟩,⟨⟨Z160,Z1545,Z2426,Z3716⟩,⟨Z556,Z1840,Z2806,(R (R Z3929 u12 12) u76 76)⟩,⟨(R Z1010 u28 28),Z2030,(R u57 Z3106 57),(R Z1010 u28 28)⟩,⟨(R u57 Z1242 57),Z2234,Z3325,(R u57 Z1242 57)⟩⟩,⟨⟨Z292,(R u91 Z1592 91),(R Z2484 u80 80),Z3774⟩,⟨(R Z721 u80 80),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2880 u64 64),Z3969⟩,⟨(R u85 Z1066 85),(R u121 Z2093 121),Z3183,(R u85 Z1066 85)⟩,⟨Z1331,(R u101 Z2316 101),Z3506,Z1331⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u91 Z1422 91),Z2365,Z3614⟩,⟨(R u65 Z443 65),Z1750,(R (R (R u115 Z2641 115) u116 116) u123 123),Z3854⟩,⟨Z897,(R u101 Z1941 101),(R u57 Z2920 57),Z4112⟩,⟨(R u85 Z1156 85),(R Z2164 u122 122),Z3239,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1507,Z2388,Z3665⟩,⟨Z504,(R u115 Z1797 115),(R Z2778 u53 53),Z3885⟩,⟨(R Z934 u81 81),(R u101 Z1997 101),(R u57 Z2951 57),Z4163⟩,⟨(R u32 Z1200 32),Z2207,(R u124 Z3296 124),(R u32 Z1200 32)⟩⟩,⟨⟨Z179,(R Z1549 u96 96),Z2432,Z3722⟩,⟨Z618,Z1845,(R (R Z2832 u51 51) u53 53),(R (R Z3936 u12 12) u76 76)⟩,⟨(R Z1015 u28 28),Z2047,(R u121 Z3132 121),(R Z1015 u28 28)⟩,⟨(R u121 Z1271 121),(R u124 Z2257 124),Z3333,(R u121 Z1271 121)⟩⟩,⟨⟨Z334,(R u91 Z1598 91),(R (R (R (R Z2511 u17 17) u33 33) u51 51) u53 53),Z3780⟩,⟨Z762,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2885 u64 64),Z3973⟩,⟨(R u85 Z1103 85),(R u121 Z2106 121),Z3198,(R u85 Z1103 85)⟩,⟨(R Z1339 u122 122),Z2329,Z3512,(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1447,Z2372,Z3620⟩,⟨Z459,Z1754,(R (R u115 Z2646 115) u123 123),Z3873⟩,⟨Z903,(R u37 Z1960 37),(R u57 Z2924 57),Z4120⟩,⟨(R u85 Z1166 85),(R Z2169 u122 122),Z3247,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1515 32),Z2399,Z3680⟩,⟨(R Z509 u76 76),(R u115 Z1810 115),Z2794,Z3907⟩,⟨Z968,Z2011,(R u57 Z2955 57),Z968⟩,⟨Z1215,(R Z2219 u123 123),(R u124 Z3307 124),Z1215⟩⟩,⟨⟨(R Z188 u76 76),(R u32 Z1556 32),(R u16 Z2450 16),Z3746⟩,⟨Z648,Z1853,Z2841,Z3949⟩,⟨(R Z1037 u116 116),Z2056,(R u121 Z3144 121),(R Z1037 u116 116)⟩,⟨Z1305,(R Z2271 u76 76),Z3341,Z1305⟩⟩,⟨⟨Z391,(R u32 (R u16 Z1614 16) 32),Z2563,Z3817⟩,⟨(R Z773 u80 80),(R u37 Z1910 37),Z2893,Z4023⟩,⟨(R u85 Z1108 85),Z2135,(R Z3205 u122 122),(R u85 Z1108 85)⟩,⟨(R u91 Z1370 91),Z2340,Z3519,(R u91 Z1370 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
