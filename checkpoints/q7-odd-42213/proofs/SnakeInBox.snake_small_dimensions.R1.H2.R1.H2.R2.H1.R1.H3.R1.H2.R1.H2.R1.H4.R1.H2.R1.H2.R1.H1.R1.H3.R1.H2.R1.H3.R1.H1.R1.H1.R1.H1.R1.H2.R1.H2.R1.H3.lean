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
private def s1465659 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 117659824472116) (lf 286727) (lf 286727)) (lf 12819243183) (lf 102762974726248130400632900) (lf 114852565098911132447113276)) (node (node (lf 113810124972175) (lf 15301697636) (lf 113810124972175) (lf 113810124972175)) (lf 101717107974313) (lf 53332555767885) (lf 3408169)) (node (lf 14563860617) (lf 1614019) (lf 107598678076773038304280612) (lf 3539301)) (node (lf 125905424130181) (lf 1695939) (lf 141303419363565) (lf 92369580261406))) (node (node (node (lf 9463472261) (lf 1925302) (lf 9463472261) (lf 9463472261)) (lf 62125695639569) (lf 103366625961301253300994070) (lf 14093884496544902398014)) (node (lf 14161191059) (lf 12819325083) (lf 123709890863261) (lf 3375425)) (node (lf 120407060603027) (lf 117111747289221) (lf 62129454227529) (lf 3252619)) (node (lf 12282355879) (lf 1695823) (lf 974931) (lf 11275624488))) (node (node (node (lf 10134560903) (lf 16107044931) (lf 10134560903) (lf 10134560903)) (lf 12550824083) (lf 53332287332425) (lf 141304359002337)) (node (lf 117108525670547) (lf 139100906021045) (lf 69825498701903) (lf 3260747)) (node (lf 999886538786652302) (lf 13490512007) (lf 68726792429645) (lf 3539327)) (node (lf 828755251310133384) (lf 8781650092566125265038) (lf 8389566565) (lf 15033720928))) (node (node (node (lf 13490004103) (lf 15772319828) (lf 13490004103) (lf 13490004103)) (lf 846777897163571364) (lf 1794139) (lf 3449251)) (node (lf 10671546503) (lf 105015911309471) (lf 9371954918370892693662) (lf 3440987)) (node (lf 811043) (lf 99135754527527676485877768) (lf 69826572574767) (lf 10469269532)) (node (lf 12685025453) (lf 8855446076609906966728) (lf 8389615675) (lf 13087604776)))) (node (node (node (node (lf 1204357) (lf 15772057652) (lf 1204357) (lf 1204357)) (lf 11745419407) (lf 102762974726246480931749908) (lf 139105067180221)) (node (node (lf 927837191354310790) (lf 139653278580836) (lf 927837191354310790) (lf 927837191354310790)) (lf 12416639145) (lf 68725718556749) (lf 3522857)) (node (lf 14564139145) (lf 1613893) (lf 130307497435301) (lf 3285391)) (node (lf 125906229436549) (lf 1053962173398220994) (lf 141303419363505) (lf 13087522846))) (node (node (node (lf 10000375941) (lf 13422362691) (lf 10000375941) (lf 10000375941)) (lf 132503030833321) (lf 122610110881991) (lf 141304358985951)) (node (lf 14161240211) (lf 9224227824150620029082) (lf 139103053652125) (lf 3522881)) (node (lf 86322065875085) (lf 7822338331541218279556) (lf 893035) (lf 3391869)) (node (lf 1384489) (lf 5302181903) (lf 1007667) (lf 1491107))) (node (node (node (lf 11208417415) (lf 17046683715) (lf 11208417415) (lf 11208417415)) (lf 33538661834773) (lf 15101272279) (lf 17249050849)) (node (lf 14295474325) (lf 139100905971869) (lf 69825364418591) (lf 3375445)) (node (lf 253981) (lf 7896134315035445444742) (lf 132507057823949) (lf 92368640737296)) (node (lf 1433773) (lf 62128917192783) (lf 7852564533) (lf 1925155))) (node (node (node (lf 110512261111941) (lf 123159664394326) (lf 110512261111941) (lf 110512261111941)) (lf 846777897163456660) (lf 14832853203) (lf 3383707)) (node (lf 14429642887) (lf 140200551833775) (lf 6510321745) (lf 3408225)) (node (lf 1859747) (lf 119311039013063) (lf 16175194287) (lf 12215091228)) (node (lf 11611185293) (lf 5839167571) (lf 16980599003) (lf 123156577386536)))) (node (node (node (node (lf 1335431) (lf 1491011) (lf 1335431) (lf 1335431)) (lf 16040452239) (lf 119311307415701) (lf 1153060609606910140)) (node (node (lf 7674638247921714299016) (lf 16913358972) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1515701) (lf 123709890978005) (lf 3326251)) (node (lf 972878684649324680) (lf 55531042086981) (lf 129757741613220) (lf 3441009)) (node (lf 1368103) (lf 14027432133) (lf 1153054011731607728) (lf 123155906297886))) (node (node (node (lf 13221666949) (lf 14362001475) (lf 13221666949) (lf 13221666949)) (lf 1466419) (lf 999917878962176198) (lf 141304358756543)) (node (lf 46732801187861) (lf 68723570860085) (lf 9298154428528259072156) (lf 3375433)) (node (lf 990895282651873428) (lf 1630279) (lf 1941739) (lf 3506557)) (node (lf 10920940888539839889416) (lf 14966989007) (lf 111830139851395718072385586) (lf 1597603))) (node (node (node (lf 1122313) (lf 123158724870216) (lf 1122313) (lf 1122313)) (lf 11363716799950764785684) (lf 1777879) (lf 3187075)) (node (lf 99516339626117) (lf 1135011022429847708) (lf 122610245099679) (lf 3490133)) (node (lf 237585) (lf 57729796874311) (lf 139104127590605) (lf 116557896908816)) (node (lf 1433763) (lf 62128917192777) (lf 2097368) (lf 16107462768))) (node (node (node (lf 7379454313395251101828) (lf 138552827412566) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 105015642841239) (lf 16846151899) (lf 3211543)) (node (lf 118209782145171) (lf 1144019321196232862) (lf 1013431976714764496) (lf 3514795)) (node (lf 55528894308389) (lf 972891882211819716) (lf 9372026984762365821102) (lf 117658213859356)) (node (lf 15906218125) (lf 14698586323) (lf 16846119099) (lf 131952670539816)))) (node (node (node (node (lf 873787397950718084) (lf 14362787926) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288703017) (lf 990909030104334484) (lf 2089087)) (node (node (lf 1543675923) (lf 139654083887216) (lf 1543675923) (lf 1543675923)) (lf 12819341499) (lf 139103053766813) (lf 3473717)) (node (lf 87421711769747) (lf 125908377215173) (lf 15973761190) (lf 3539313)) (node (lf 11745435815) (lf 15906480325) (lf 958547) (lf 131951999451166))) (node (node (node (lf 4764803079) (lf 15301640259) (lf 4764803079) (lf 4764803079)) (lf 12550840499) (lf 1777753) (lf 1153061709118423230)) (node (lf 10537312403) (lf 8389107757) (lf 69825498701915) (lf 3490121)) (node (lf 87421577519247) (lf 12027628456416746422278) (lf 1941613) (lf 3408255)) (node (lf 101716705222823) (lf 16040714439) (lf 1859795) (lf 14228414548))) (node (node (node (lf 9740205138888510980100) (lf 139651399532616) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 103915996995749) (lf 1777877) (lf 3293443)) (node (lf 1252017190627065862) (lf 8523341883) (lf 140202699514015) (lf 3424599)) (node (lf 1335331) (lf 48933703852041) (lf 9298240007368015970476) (lf 131951059927056)) (node (lf 1053944579064430754) (lf 132505178595529) (lf 17181638840) (lf 17046986878))) (node (node (node (lf 112710479126669) (lf 15772418144) (lf 112710479126669) (lf 112710479126669)) (lf 855785096552530070) (lf 9224371956933029675162) (lf 3211559)) (node (lf 10134659209) (lf 565315) (lf 1876195) (lf 3391845)) (node (lf 95119098552453) (lf 12175328519692063703106) (lf 13577312605488510992432) (lf 138548935098396)) (node (lf 7449485359) (lf 14698569875) (lf 14020088513050675347548) (lf 12080144436))))) (node (node (node (node (node (lf 286739) (lf 123157382692916) (lf 286739) (lf 286739)) (lf 11879702671) (lf 102762089264516544363790356) (lf 14020088509751603462204)) (node (node (lf 96217938911367) (lf 15772450916) (lf 96217938911367) (lf 96217938911367)) (lf 12416639157) (lf 68725987057749) (lf 3424553)) (node (lf 14564139159) (lf 1630403) (lf 107598678058756990325784612) (lf 3309933)) (node (lf 99517413499013) (lf 1794255) (lf 132507192107217) (lf 98966650126366))) (node (node (node (lf 10000343173) (lf 16107618416) (lf 10000343173) (lf 10000343173)) (lf 7583703057) (lf 103367511432038939215151126) (lf 14093884496544365527102)) (node (lf 12013723795) (lf 16845889723) (lf 139103322218653) (lf 3408193)) (node (lf 981886983818403986) (lf 125907840311429) (lf 62129454227497) (lf 3449251)) (node (lf 11745419399) (lf 5436465223) (lf 974899) (lf 12080021539))) (node (node (node (lf 11208302727) (lf 16107724912) (lf 11208302727) (lf 11208302727)) (lf 6863008549520194945170) (lf 119311441764553) (lf 17249067249)) (node (lf 117110136283283) (lf 139100906021021) (lf 69825498701855) (lf 3293515)) (node (lf 999903581552459926) (lf 14430101703) (lf 68726792429613) (lf 85771570872336)) (node (lf 828759099802173576) (lf 1712209) (lf 8389566549) (lf 15301640227))) (node (node (node (lf 9731907717) (lf 131955623329876) (lf 9731907717) (lf 9731907717)) (lf 846777897163571348) (lf 8255152219) (lf 3482023)) (node (lf 12282224791) (lf 140200551866551) (lf 9371950412022486253726) (lf 3277149)) (node (lf 1351843) (lf 99135754527527676485861384) (lf 13503521126143666798638) (lf 10940022812)) (node (lf 11879686285) (lf 8855378520966094717072) (lf 8523833435) (lf 109962437656616)))) (node (node (node (node (lf 1335429) (lf 131953475846196) (lf 1335429) (lf 1335429)) (lf 16040452263) (lf 102762974726248130400518164) (lf 141304224653533)) (node (node (lf 97316510998665) (lf 16107044971) (lf 97316510998665) (lf 97316510998665)) (lf 1515703) (lf 51132995575837) (lf 3195179)) (node (lf 101165137297544) (lf 46734412161093) (lf 129757741859012) (lf 3342703)) (node (lf 6641602578041397330052) (lf 7315529805) (lf 141303419347121) (lf 109961766567966))) (node (node (node (lf 11074117765) (lf 13423370312) (lf 11074117765) (lf 11074117765)) (lf 132503030800529) (lf 119311441649815) (lf 141304358985919)) (node (lf 7748434236364146507923) (lf 1548349) (lf 9298167940976811344076) (lf 3547567)) (node (lf 121508719730829) (lf 8412634141899923931268) (lf 909419) (lf 3416479)) (node (lf 10920688686960707141640) (lf 7449731087) (lf 811091) (lf 548899))) (node (node (node (lf 13355901063) (lf 17047249022) (lf 13355901063) (lf 13355901063)) (lf 33538661720085) (lf 15101272279) (lf 17248952545)) (node (lf 12147925125) (lf 139100905906333) (lf 123710025195679) (lf 3391829)) (node (lf 6509813789) (lf 1646665) (lf 132507057823917) (lf 98965710602256)) (node (lf 1417379) (lf 53331750395977) (lf 7852433461) (lf 1335403))) (node (node (node (lf 11342585993) (lf 125358687682646) (lf 11342585993) (lf 11342585993)) (lf 105015777091751) (lf 16846135515) (lf 3178761)) (node (lf 14429905047) (lf 140200551833759) (lf 12986944728738600517712) (lf 3440993)) (node (lf 1351717) (lf 119310502125705) (lf 17114718415) (lf 13087506460)) (node (lf 15906218149) (lf 6107603027) (lf 16980598971) (lf 125355600674856)))) (node (node (node (node (lf 1597575) (lf 1597622) (lf 1597575) (lf 1597575)) (lf 3288719401) (lf 990910679573217476) (lf 1153060609606779068)) (node (node (lf 936845489248256140) (lf 17046683755) (lf 936845489248256140) (lf 936845489248256140)) (lf 1515689) (lf 123709890977949) (lf 3375413)) (node (lf 118759605059720) (lf 55531042021381) (lf 15235342503) (lf 3457393)) (node (lf 1324083581831888902) (lf 14832771277) (lf 1153054011597390000) (lf 125354929586206))) (node (node (node (lf 13221798021) (lf 14362894422) (lf 13221798021) (lf 13221798021)) (lf 3959857203) (lf 999917878962176150) (lf 140204578824383)) (node (lf 46732801122309) (lf 4094074925) (lf 9298167940976408625308) (lf 3408201)) (node (lf 990895282651873420) (lf 47834058006599) (lf 1958123) (lf 3539325)) (node (lf 10920940892388331929608) (lf 16040730831) (lf 2056419) (lf 13422362659))) (node (node (node (lf 40134925950983) (lf 125357748158536) (lf 40134925950983) (lf 40134925950983)) (lf 11363716796102272647188) (lf 15101272277) (lf 3195139)) (node (lf 117108525670533) (lf 1135011022027194524) (lf 140202699612319) (lf 3539285)) (node (lf 794653) (lf 44535120453641) (lf 139104127590573) (lf 117657408552976)) (node (lf 1532079) (lf 53331750363153) (lf 2097336) (lf 16912449571))) (node (node (node (lf 86321394720901) (lf 139652339056726) (lf 86321394720901) (lf 86321394720901)) (lf 100617327796375) (lf 14967070875) (lf 3326231)) (node (lf 100615985488007) (lf 516157) (lf 1153045214564942032) (lf 3539297)) (node (lf 55528894341157) (lf 972888033719779464) (lf 1974385) (lf 123155772080156)) (node (lf 1433647) (lf 14295916691) (lf 9372081034554964132026) (lf 138549740404776)))) (node (node (node (node (lf 1409359877) (lf 15033876576) (lf 1409359877) (lf 1409359877)) (lf 62125695672361) (lf 990910679573102740) (lf 69826438225983)) (node (node (lf 10134659219) (lf 139654889193596) (lf 10134659219) (lf 10134659219)) (lf 12685107355) (lf 123709890928845) (lf 3506485)) (node (lf 102815008792731) (lf 117111478853765) (lf 15168225446) (lf 3359091)) (node (lf 100616656707719) (lf 13758931085) (lf 958515) (lf 138549069316126))) (node (node (node (lf 2617434119) (lf 15302418532) (lf 2617434119) (lf 2617434119)) (lf 12148170899) (lf 53332287348821) (lf 1153061708313116862)) (node (lf 12147925139) (lf 8389107741) (lf 53332690001999) (lf 3539273)) (node (lf 105014032031895) (lf 12027664488512300269574) (lf 68727060930661) (lf 3441023)) (node (lf 101716168335497) (lf 13893165199) (lf 1859763) (lf 14362001443))) (node (node (node (lf 9731907719) (lf 117661971955796) (lf 9731907719) (lf 9731907719)) (lf 103916265447589) (lf 15101272265) (lf 3326211)) (node (lf 10671546515) (lf 4228243487) (lf 9371954918371161194702) (lf 3473751)) (node (lf 303139) (lf 99135754527527676485877828) (lf 9298226494919463764140) (lf 138548129792016)) (node (lf 1417261) (lf 132505178579145) (lf 2056315) (lf 98967321215016))) (node (node (node (lf 95118293049477) (lf 131956428636256) (lf 95118293049477) (lf 95118293049477)) (lf 828762948696850582) (lf 1810525) (lf 3227943)) (node (lf 12416376981) (lf 581699) (lf 1876069) (lf 3424613)) (node (lf 125905692598437) (lf 1695949) (lf 13577312605488510795824) (lf 139648446742556)) (node (lf 7449468967) (lf 8043744303020015894674) (lf 14020088513050675347516) (lf 13087703092))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 125356405981236) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040468655) (lf 102762974726248130400632852) (lf 141304224768237)) (node (node (lf 113811198828687) (lf 131956697071716) (lf 113811198828687) (lf 113811198828687)) (lf 12416639157) (lf 53332555767837) (lf 3457321)) (node (lf 12416360585) (lf 1728707) (lf 107598678076771388835266596) (lf 3211631)) (node (lf 125906229502117) (lf 1925327) (lf 132507192107185) (lf 12215107614))) (node (node (node (lf 11074084997) (lf 16912924796) (lf 11074084997) (lf 11074084997)) (lf 97318524493969) (lf 103367511405016791359471638) (lf 14093884494345342271550)) (node (lf 14161207443) (lf 12550824091) (lf 121510330736797) (lf 3440961)) (node (lf 981886983952621714) (lf 125908377182341) (lf 57731139051561) (lf 3219847)) (node (lf 12282290311) (lf 7449747535) (lf 1007715) (lf 12080930868))) (node (node (node (lf 13355786375) (lf 16912449603) (lf 13355786375) (lf 13355786375)) (lf 1482805) (lf 14564384981) (lf 17249067233)) (node (lf 10537312389) (lf 103915996946589) (lf 69825364451415) (lf 3342667)) (node (lf 999903581552459918) (lf 13893165191) (lf 110016824868412175078228012) (lf 86871082516496)) (node (lf 828759099802157192) (lf 53331750412361) (lf 8389566517) (lf 15302156388))) (node (node (node (lf 11342520453) (lf 138552693194836) (lf 11342520453) (lf 11342520453)) (lf 828761849185206420) (lf 104576584825608357357961242) (lf 3514795)) (node (lf 14429708439) (lf 140200551866527) (lf 1843297) (lf 3318163)) (node (lf 1368227) (lf 114912455614661) (lf 17114734831) (lf 92369446043676)) (node (lf 15906250925) (lf 8855446076609906966672) (lf 8523833403) (lf 116559507521576)))) (node (node (node (node (lf 1597573) (lf 138550545711156) (lf 1597573) (lf 1597573)) (lf 12819226767) (lf 117112149942421) (lf 141304224653501)) (node (node (lf 792713258540826760) (lf 16108052592) (lf 792713258540826760) (lf 792713258540826760)) (lf 12416622761) (lf 68725718556701) (lf 3244331)) (node (lf 118757323341960) (lf 55531042054213) (lf 129757741858980) (lf 3375473)) (node (lf 8412490009117514285188) (lf 6241755205) (lf 1153054011731837136) (lf 116558836432926))) (node (node (node (lf 13221601413) (lf 14227767363) (lf 13221601413) (lf 13221601413)) (lf 1080961229026328744) (lf 122609976631495) (lf 141304358887647)) (node (lf 1220629) (lf 4094124085) (lf 9298167940976811344028) (lf 3227975)) (node (lf 846763051944411276) (lf 8412670170696942895236) (lf 876643) (lf 3441021)) (node (lf 10920940892388331929636) (lf 100949364644900102929432590) (lf 811059) (lf 1597475))) (node (node (node (lf 13356032135) (lf 116561655005256) (lf 13356032135) (lf 13356032135)) (lf 11363464594523139899412) (lf 14564384969) (lf 1157564759124345056)) (node (lf 14295408773) (lf 1135011022429913260) (lf 123710025162911) (lf 3424597)) (node (lf 253969) (lf 57729259987013) (lf 139104396091597) (lf 12214992912)) (node (lf 1532077) (lf 62127843418185) (lf 8523800663) (lf 1925283))) (node (node (node (lf 13490069641) (lf 15772336214) (lf 13490069641) (lf 13490069641)) (lf 101717107859607) (lf 14832853147) (lf 3326217)) (node (lf 100615985488019) (lf 140200551768223) (lf 123709890961617) (lf 3473761)) (node (lf 29140078370853) (lf 119311039013061) (lf 17114718383) (lf 109961632350236)) (node (lf 12684992653) (lf 5839151123) (lf 17114816731) (lf 11275165736)))) (node (node (node (node (lf 1335443) (lf 13423263816) (lf 1335443) (lf 1335443)) (lf 62125695688745) (lf 990910679573217428) (lf 1139548160517701820)) (node (node (lf 936845489248256136) (lf 17047576702) (lf 936845489248256136) (lf 936845489248256136)) (lf 1531963) (lf 139103053766869) (lf 3391797)) (node (lf 118759605043336) (lf 117111747322053) (lf 16040648871) (lf 3482023)) (node (lf 100617059377319) (lf 15906513101) (lf 974965) (lf 10604077086))) (node (node (node (lf 1543577607) (lf 15033172035) (lf 1543577607) (lf 1543577607)) (lf 3557187603) (lf 972895731106496662) (lf 1153061709118554334)) (node (lf 10182836931262867980292) (lf 4094074909) (lf 1826911) (lf 3424585)) (node (lf 990895282651824268) (lf 47833655336967) (lf 1925347) (lf 3359103)) (node (lf 10920940892388331913224) (lf 14027448463) (lf 2056403) (lf 13423108168))) (node (node (node (lf 40134926016521) (lf 131954818023496) (lf 40134926016521) (lf 40134926016521)) (lf 93091568025196665124454420) (lf 14564368585) (lf 3227907)) (node (lf 117110136348821) (lf 1564735) (lf 122609976598687) (lf 3359063)) (node (lf 794641) (lf 57729796874309) (lf 130307497500845) (lf 123154966773776)) (node (lf 1925295) (lf 62127843385361) (lf 17181638840) (lf 16912769148))) (node (node (node (lf 95117487743109) (lf 125359358771296) (lf 95117487743109) (lf 95117487743109)) (lf 105015642742935) (lf 14698569883) (lf 3244315)) (node (lf 118208171532423) (lf 516145) (lf 1859683) (lf 3342691)) (node (lf 55528894275589) (lf 972891882211819656) (lf 62129856946257) (lf 125354795368476)) (node (lf 3288719399) (lf 14698602707) (lf 2072701) (lf 139649252048936)))) (node (node (node (node (lf 2483200005) (lf 15302312036) (lf 2483200005) (lf 2483200005)) (lf 3288670225) (lf 1761367) (lf 14093884496544902529118)) (node (lf 10403094675) (lf 16845873339) (lf 139103322218709) (lf 3522869)) (node (lf 120407194837147) (lf 125907571875973) (lf 15973531814) (lf 3424627)) (node (lf 12282306727) (lf 15906611405) (lf 1007735) (lf 139648580960286))) (node (node (node (lf 4764917767) (lf 1925187) (lf 4764917767) (lf 4764917767)) (lf 12550856883) (lf 48934106603593) (lf 1148555359906676926)) (node (lf 14295408787) (lf 68723570810909) (lf 69825498701911) (lf 3195211)) (node (lf 122608365592731) (lf 13893181639) (lf 62129722662989) (lf 3473791)) (node (lf 6789194545579406164104) (lf 16040845519) (lf 1728691) (lf 14362632278))) (node (node (node (lf 110510650499207) (lf 123159530176596) (lf 110510650499207) (lf 110510650499207)) (lf 101716973625493) (lf 1843417) (lf 3350935)) (node (lf 12282159251) (lf 8523341871) (lf 8265145767599913156766) (lf 3490135)) (node (lf 319523) (lf 99135164195684672269221896) (lf 1957999) (lf 139647641436176)) (node (lf 7315365933) (lf 114912724066449) (lf 8523849851) (lf 12215189544))) (node (node (node (lf 87420906365063) (lf 138553498501216) (lf 87420906365063) (lf 87420906365063)) (lf 855785096552431766) (lf 53332555817045) (lf 3309863)) (node (lf 14563860629) (lf 680003) (lf 59930162274341) (lf 3457381)) (node (lf 99517145063557) (lf 1679555) (lf 13577312605488242360368) (lf 10603487262)) (node (lf 7449600047) (lf 1744981) (lf 14020088513050675216444) (lf 109963242962996))))) (node (node (node (node (node (lf 1106053) (lf 12080472116) (lf 1106053) (lf 1106053)) (lf 12819226791) (lf 102762974708232082422267924) (lf 141304224768221)) (node (node (lf 927837190414786694) (lf 138553766936676) (lf 927837190414786694) (lf 927837190414786694)) (lf 12416639145) (lf 68725987057693) (lf 3506473)) (node (lf 14563844233) (lf 1859779) (lf 107598678076773038304034852) (lf 3244399)) (node (lf 125905692565637) (lf 1794243) (lf 141303419363537) (lf 10603749406))) (node (node (node (lf 13221568645) (lf 17047142526) (lf 13221568645) (lf 13221568645)) (lf 132503030849705) (lf 103367511432038939215052822) (lf 141304358985967)) (node (lf 12013756563) (lf 16845856923) (lf 139103053717661) (lf 3473729)) (node (lf 1286173) (lf 8412670172896167502018) (lf 62129453998121) (lf 3375485)) (node (lf 6715398561535624495238) (lf 7449731143) (lf 1007699) (lf 1490979))) (node (node (node (lf 11208351879) (lf 16913031292) (lf 11208351879) (lf 11208351879)) (lf 33538661834789) (lf 14564384981) (lf 17249050865)) (node (lf 12147990677) (lf 139100905971885) (lf 69825364418639) (lf 3359055)) (node (lf 999903581552427150) (lf 14430036103) (lf 139104396091621) (lf 9663963152)) (node (lf 10994736881380318609442) (lf 62127843434569) (lf 7852564565) (lf 876579))) (node (node (node (lf 13490004101) (lf 139652204838996) (lf 13490004101) (lf 13490004101)) (lf 846776247694688404) (lf 14967087323) (lf 3547567)) (node (lf 12282159239) (lf 105015642808479) (lf 6510338141) (lf 3375457)) (node (lf 1466531) (lf 110514274869385) (lf 16175194319) (lf 98966515908636)) (node (lf 12684992677) (lf 1728595) (lf 17114833147) (lf 117659019165736)))) (node (node (node (node (lf 1204359) (lf 139650057355316) (lf 1204359) (lf 1204359)) (lf 16040583343) (lf 121510599237829) (lf 1153060609606910172)) (node (node (lf 936828446616682632) (lf 16912449643) (lf 936828446616682632) (lf 936828446616682632)) (lf 12416622761) (lf 105181121531399715726917660) (lf 3309867)) (node (lf 118759605059732) (lf 46734143692805) (lf 125909249589412) (lf 3408241)) (node (lf 8412526040113556504708) (lf 7315628109) (lf 1085498367919390896) (lf 117658348077086))) (node (node (node (lf 11074183301) (lf 14228676692) (lf 11074183301) (lf 11074183301)) (lf 1080961229026328720) (lf 122609976533143) (lf 141304358887615)) (node (lf 46732801122323) (lf 8389107771) (lf 9298167940976811278492) (lf 3342663)) (node (lf 990878240020267148) (lf 8412670172895966150788) (lf 1007723) (lf 3473789)) (node (lf 89464347790445215167578120) (lf 14027448519) (lf 679987) (lf 1335363))) (node (node (node (lf 7305658333200028598407) (lf 117661166649416) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11363716799950764785700) (lf 14564384969) (lf 3162371)) (node (lf 14295670933) (lf 1135011022429913244) (lf 123710025097375) (lf 3473749)) (node (lf 794655) (lf 40136939708425) (lf 139104396091565) (lf 109960827043856)) (node (lf 1925293) (lf 62128917192781) (lf 17248755897) (lf 16107044899))) (node (node (node (lf 13490266249) (lf 131955757547606) (lf 13490266249) (lf 13490266249)) (lf 105015642841255) (lf 14967070931) (lf 3178773)) (node (lf 118208171532435) (lf 1144019321196298414) (lf 141302345474257) (lf 3490145)) (node (lf 55528357437477) (lf 119310502109321) (lf 16040714415) (lf 116558702215196)) (node (lf 15906349229) (lf 14430150867) (lf 17114816699) (lf 15771959336)))) (node (node (node (node (lf 1597587) (lf 14228570196) (lf 1597587) (lf 1597587)) (lf 7583703087) (lf 972894631594852500) (lf 1153060608667254972)) (node (node (lf 936845489248239752) (lf 138554572243056) (lf 936845489248239752) (lf 936845489248239752)) (lf 4228358203) (lf 121510733455517) (lf 3424565)) (node (lf 10404224882845128286226) (lf 125907840344261) (lf 15973761222) (lf 3506545)) (node (lf 96218610196615) (lf 14832738501) (lf 1007733) (lf 15771877406))) (node (node (node (lf 2617319431) (lf 15033983072) (lf 2617319431) (lf 2617319431)) (lf 12282405043) (lf 999917878962077846) (lf 1153061709118554302)) (node (lf 10182981046450943836164) (lf 8389107765) (lf 53332690034775) (lf 3457353)) (node (lf 1302559) (lf 47834057990151) (lf 2056427) (lf 3383707)) (node (lf 101716168335525) (lf 14966972615) (lf 2056371) (lf 14227767331))) (node (node (node (lf 9740061023700435124228) (lf 138551887888456) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11363716799950764670996) (lf 14564368585) (lf 3252619)) (node (lf 1237015) (lf 4228341791) (lf 140202699579551) (lf 3408215)) (node (lf 1297089471254331408) (lf 44535120437257) (lf 8855504637150434525356) (lf 125353990062096)) (node (lf 1532067) (lf 62128917192721) (lf 1769656) (lf 17046683683))) (node (node (node (lf 95118293082253) (lf 15033262176) (lf 95118293082253) (lf 95118293082253)) (lf 855785096552530086) (lf 16846119067) (lf 3326241)) (node (lf 7896026205551422750854) (lf 175926021685296) (lf 13060772240729089523746) (lf 3375461)) (node (lf 99517413531813) (lf 972891882211803272) (lf 13577312605488510992464) (lf 131951865233436)) (node (lf 4228259887) (lf 14430134419) (lf 68727732019261) (lf 12215287860)))) (node (node (node (node (lf 4630683653) (lf 1491051) (lf 4630683653) (lf 4630683653)) (lf 7583703081) (lf 103367511432038939215151174) (lf 14093884496544902529086)) (node (lf 12013707411) (lf 12819325107) (lf 123709890928797) (lf 3350935)) (node (lf 102814874558611) (lf 125908377247941) (lf 130857051930790) (lf 3506547)) (node (lf 11342766215) (lf 15906480269) (lf 974947) (lf 11274616867))) (node (node (node (lf 4765048839) (lf 1597547) (lf 4765048839) (lf 4765048839)) (lf 12282388627) (lf 53332287348809) (lf 17249067261)) (node (lf 99516339626131) (lf 103916399665309) (lf 53332690001951) (lf 3244363)) (node (lf 855771350710796430) (lf 14430052551) (lf 62129722662957) (lf 3506559)) (node (lf 828759099802173604) (lf 16040714383) (lf 137454121795762) (lf 15033172003))) (node (node (node (lf 11342520455) (lf 125358553464916) (lf 11342520455) (lf 11342520455)) (lf 103915996881045) (lf 1777865) (lf 3416479)) (node (lf 14429642899) (lf 8523341855) (lf 9371954918371161129118) (lf 3539287)) (node (lf 417827) (lf 99135754527523827993837576) (lf 69826572574799) (lf 86871887822876)) (node (lf 11879686309) (lf 132506252353741) (lf 8389615707) (lf 11274838056))) (node (node (node (lf 96217938927759) (lf 139653010145376) (lf 96217938927759) (lf 96217938927759)) (lf 855784546461073558) (lf 68725718605909) (lf 3375401)) (node (lf 12416376969) (lf 811075) (lf 107598678076773038304280644) (lf 3506533)) (node (lf 125906229469349) (lf 1794253) (lf 13577312604388730732592) (lf 10940039198)) (node (lf 11879702695) (lf 51132995510293) (lf 14020088513050138345532) (lf 116560312827956))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9a244ec23704f1 0x188244fc0d102fa 0xfa421148a18bba 0x79c0f4812c9147) (w 0x17e42d38400914b 0x1984331872d0d9e 0x148428386fb0dfa 0x1882331c53b061a)) (q (w 0x62453c5a10b4e 0x1be2454c06100ce 0x22b638788ab8e56 0x108621385a10841) (w 0x1ac4213c7370da9 0x22c63958728915f 0x22d62fc88b38dd2 0x1462043c211010d))) (q (q (w 0x30400c48b78b76 0x22e620984150062 0xbba45dc5e70c1d 0x101245ec241047e) (w 0x10ca45fc3e9087a 0x32c00c48c181ca 0x1cdc39a48c38176 0x17f43108727118b)) (q (w 0x231e2ee85cd0992 0x232606d80e10031 0xc6c20b48cb80e6 0x233e458870e919b) (w 0x22ea468c5770bf2 0x117c42648bb8c7e 0x117442848d388b2 0x1cdc36448d588be)))) (q (q (q (w 0x1cac35148d78daa 0x236e39b86e691b3 0x1c6e334871b0b61 0x21f446ec63f0ba1) (w 0x1c8c34b48df90fe 0x238e175827c91c3 0xbac13c48e5833a 0x23a639586ca91cf)) (q (w 0x236c36a48eb8dd2 0x23b60ce851a91b7 0x1bba477c33f0a35 0x236434a46ef8de2) (w 0x23ce19f843491e3 0x187247ac7230d99 0x23e620f88f78b4e 0x23ee14882930fb5))) (q (q (w 0x36247ec5e70c21 0x5dc0ec48ff8ce2 0x240e22f876c9203 0x932482c45f0ff9) (w 0x1c32126c2570b36 0x151c30b42578e6e 0x1a3c37286c2920f 0x98a484c1c706f2)) (q (w 0xeac47c490b8476 0x166420543a98752 0x197434843ab8806 0x8fc13c4403838e) (w 0x23e62d685028d23 0x1052460c4d71181 0x12941c4490d894e 0xe441ba44a5892e))))) (q (q (q (q (w 0x1974339490f86e6 0x244639586948ce7 0x244e254854d0c2d 0x245636886f10d35) (w 0x2466203891784a6 0x246e22f8451109d 0x247637e87150d9d 0x147248fc503080e)) (q (w 0xb241314921833a 0x249617181d89247 0x2462493c6f10da1 0x18fc2e949298b96) (w 0x24b614785d29257 0x24be0b181650381 0x1882498c5390c2d 0x16f413d49338bc6))) (q (q (w 0x24de23d8612926b 0x71a49cc5af080d 0x95c39a468f8d1e 0x119c1cb838884af) (w 0xfe409084789277 0x3a406f80188243 0x1dfc3c4801888f3 0x39407480df0f13)) (q (w 0x20cc464878e927b 0x1ea249ec93d0f7a 0x24fe0b2816704f6 0x62491c2371245) (w 0x209c4a0c0e701ba 0xcf442749439096 0x238439649458686 0x129625288b8928f)))) (q (q (q (w 0x17f245cc7230e59 0x121c2fe4947928e 0xddc1c9841a9293 0xfcc1c488a9062a) (w 0x163c326494b87e2 0x11ac31e894d8ab6 0xd941c48467092a 0x105c20a83150632)) (q (w 0x621b2c3031296 0xd9424ac0cd017a 0xa2c40c43658606 0x253e036810c9297) (w 0x5540a78753127a 0x21bc321887292a3 0x10e44a585d692a7 0x254a4aac33f1297))) (q (q (w 0x17f430185dd0a76 0x255e028811492a7 0x1294190846b095d 0x90c2df8417082a) (w 0xc8607d80df08f2 0x125420b893b0829 0x11c431485f288f3 0x1ffa24ac1d503a6)) (q (w 0x217a252c7fd0882 0x11e421944af8a1a 0x16d431e493b87de 0x1fda26bc4d71182) (w 0xc82460c28b0522 0x20840d3893b03a6 0x13941f781650516 0x256646082450352)))))) (q (q (q (q (q (w 0x20524adc28b102d 0x256c220895d8516 0x10e4026830312b2 0x257e30385be92b3) (w 0x3ec06f84150486 0x205a4b0c3ef1276 0x25844b1c8150882 0xa440d381d303aa)) (q (w 0x6a421c81650516 0x175c026830312b2 0x2e400c49598872 0xd0c4ac4965818a) (w 0x252e28989551296 0x175c14582930fb9 0x1ca24a5c94b0872 0x252c2e848d991b2))) (q (q (w 0x10e42e8494b8872 0x1a54395868092ab 0x148c12781ad12b3 0x4524b3c171043e) (w 0x25044548969818a 0x2e4454496b81ba 0x22a64b58113021e 0x1a9634187230d49)) (q (w 0x10ec21c895b0bad 0x11cc26d496b9296 0x51c09f83b712db 0x59419e836492df) (w 0x20541b2c515009a 0x7240ea820703fe 0x5941458293034e 0x175c27285d1009a)))) (q (q (q (w 0x252c21f843912d6 0x25ae18c850e9297 0x93a4b8c5f10b7d 0x171415e8487128e) (w 0x25ce39186d8928f 0x1c8c35a49758e76 0x25e62f3863492ef 0x1434687210ca9)) (q (w 0x143c0f5855892f7 0x7ac0e2497d8a16 0x16fa4bfc55903ca 0xb1c0ec49818be6) (w 0x107c2d78252858f 0x19a432f86d50d2a 0x5c40d6867f0d02 0x1c8c34146958b92))) (q (q (w 0x15fc0d686838e22 0x142c287853902d6 0xb1e16082c69307 0x22d4275498584c6) (w 0x261e2db863c916b 0x8fc2df862b04f1 0x197c39485fc9313 0x22ce45985fc9317)) (q (w 0x25f2480c90104c9 0x1694280498d864a 0x264611b8264931f 0x17344c9c4bd083d) (w 0x1b2c39586b2932b 0x14324ccc35b132f 0xb2c0ec499b8aa2 0xa8417742c38586))))) (q (q (q (q (w 0x196a150c1470282 0x8ec055465b8cba 0x26762d584fe8cbb 0x197c36586f90802) (w 0xb840f381d88df3 0x8dc44e826504c6 0x268605f8018933f 0x13aa4d1c23d0b7d)) (q (w 0xc2428549a58dde 0x109c39349a78802 0x26ae37886dc9353 0x6b2485c0bf1215) (w 0x26be29189ad82e2 0x7624d8c4750b7d 0x34449149b3847a 0x17f417988a0936b))) (q (q (w 0x19844dbc7270e76 0x107c36a86d90cd2 0x170c2ee83e90b9a 0x5c433146698906) (w 0x26ee46085d69373 0x172c24280b10809 0x26fe46085d2937b 0x140a4e0c5dd0bf9)) (q (w 0x20624e1c1710a4a 0x10a42e849c587d2 0x198439685f88853 0x208a4e3c4050d9a) (w 0x10124e4c81d0a76 0x7942c649cb87d2 0x10a431d458d8b22 0x7fc0dc81a68853)))) (q (q (q (w 0x273e2f781d8939b 0x6ca0dcc1b90459 0x1ae43328687043e 0x8b629383d106c2) (w 0x1a1c4e8c6f10d71 0x5ac0b884ae93a7 0xc3420044af849e 0x275e47a872c93ab)) (q (w 0x1b442fe85a70809 0x1a6c33086650e5a 0x195400246658d2e 0x199232bc6570d2f) (w 0x1b3420246658b86 0x1cb42d786618cc2 0x170c33285fd04a2 0x101446b899293b3))) (q (q (w 0x50a4c9c3e90b9a 0x12f433449db8236 0x25c61fa89708cd3 0x20124eec0330315) (w 0x1c2a4efc7fd061a 0xc3440a49e18806 0x26cc13c49e3903a 0xcb24d9c1650342)) (q (w 0x8dc13049e58066 0x27a615185be93cf 0x5940ec89b3047a 0x199c34449eb8342) (w 0x27b611d80188d13 0xd824f7c19903b1 0x1a721b0c3d10a4e 0x25ec0e349f18cce))))))) (q (q (q (q (q (q (w 0x27ce142899092f7 0x170c4fac66504a1 0xc344cc840a93ef 0x2264444852107a2) (w 0xf441ad440b90b2 0x1a3634681c69333 0x271a4fcc9d70809 0x27ee2e1859d0b42)) (q (w 0x22124fec5a509fd 0x1afc1bc49ff8a4a 0xb1415f81d89403 0x98c0be89ec858b) (w 0xa7448049ed84d2 0x17f2480c5370b6e 0x1b2c39484010b4e 0x1c54389465f8cbe))) (q (q (w 0xc34290835a8e27 0x221c31f88889407 0x18fc3218896940b 0x226c3238898940f) (w 0x6744124a07940e 0x282e45586b29413 0x1c62506c21f135d 0x199e354857f0cce)) (q (w 0x98a507c02f04c5 0x1c5435b4a1183ce 0x29e05382429427 0x4d250ac997080d) (w 0xa144f34a1780e6 0x286e142889c9433 0x101a50ec5530a19 0x188250fc50f0612)))) (q (q (q (w 0x12042004a218b52 0x194432780049447 0x98c01789a08c9f 0x8dc14282c51432) (w 0x268605285be8ca3 0x221a512c7150d09 0x289e0b581710a1e 0x2622514c0d70841)) (q (w 0xbc00c80a10136 0x8dc1428a1904c6 0x273e29b89ce9313 0x19460b281a10ca1) (w 0x21ac29c85a7134d 0x170c4a986030bfa 0x18da394c7290d96 0x5944e649538bce))) (q (q (w 0x28ae1f48994939b 0x7f42b182d913c1 0x142a516c61d0c42 0x18144d14317862e) (w 0xf444374a2f83b2 0x28ce31f88269463 0x66414782c713d9 0x8dc4c24a3582ca)) (q (w 0x175a4c2c165034e 0xc942874a3788aa 0x640c4894c9473 0x9a42db823b0c7a) (w 0x17ea4a6c5d304c6 0xbac31e4a3b856e 0x5c429281b0947b 0x290603b8092947f))))) (q (q (q (q (w 0x944521c5a90bf9 0xd0c5188944948b 0x18a423884da928b 0x18ac2f94629876e) (w 0x14dc4f58279039a 0x156a315c5b70b6a 0x190c2c785f3039a 0x274c51f49eb8a6e)) (q (w 0x764172863c9463 0x1a6c5224a47939e 0x26ea522c5c50e62 0xc244c14a4988b2) (w 0x87c293880506b6 0x67435887db1406 0xf4436a87f70e6e 0xfa4405880f132a))) (q (q (w 0x203440086470c7e 0xcc40c889050ffe 0x1144524894b0a26 0x1d32482c8c10bae) (w 0x8b40288055012a 0x205441187dd1307 0x7fc0d0864708be 0xcc40c88a35130a)) (q (w 0xeec1d783851296 0x175c22f84510692 0xc0c02681651186 0x16fc06e83fa946b) (w 0x76414c829d113a 0x6844f9826303ce 0x230c51a8825046e 0xd241c28383120a)))) (q (q (q (w 0x23042eb845108be 0x144c026830302ca 0x264a482c9bf1492 0x1de40588a35890a) (w 0x12ac44d81310b96 0x17bc153886510e2 0x292e27285eb053a 0x280a51ac5cb1469)) (q (w 0x11442eb4a4d8d62 0x1bc437f8506949f 0x294e1458a4e94a3 0xd6c51583d1140d) (w 0x281a52ac6b30dae 0x1a1c36d8a2b141a 0x1ae435b86f10e2a 0x1ae6186852506b6))) (q (q (w 0x8b439080530d2d 0x28ac1bc8a070d7e 0x11f424080af0166 0x1c5420084070db6) (w 0xd6c39586b70d96 0x1a5e1f485cb14aa 0x53c08580e30f35 0xd742038051015a)) (q (w 0x1b5439b86b10d92 0x1a5c2938a071456 0x21143e985cb0516 0x16fa1aec3e9111e) (w 0x2401783fb1496 0x152c0ec818b047a 0xc244be850b0a1e 0x64435c888706ba)))))) (q (q (q (q (q (w 0x144c181833102ca 0x68448282451296 0xd760ce87f310e2 0xd541ab8a270361) (w 0x18c0c543558612 0x143c2c5854b012a 0x18c04746978a16 0x1a5c194802d0d6f)) (q (w 0x140298a3f110e 0xde435f87210caa 0x101c23e80af0166 0x19fc36483550802) (w 0x281c51586d50e6e 0xf2c1e8875b112e 0x1fcc1f4835d07a6 0x2114447887110ae))) (q (q (w 0xdec12281650fa6 0xe841dd83af0706 0x294c02683030692 0xcc44a5819d0a26) (w 0xd5648285cb0322 0x143450e83fb145d 0xc9c19480330012 0xd761fd85be864f)) (q (w 0x7640c5823d0012 0x142c28786050aa6 0x1dd40588a348797 0x1ae2302ca0510d6) (w 0x1d94481877707a2 0x121451a840a8cab 0x102e2e586550162 0x1d4c32ac0550459)))) (q (q (q (w 0x1a5e3f3891b10de 0x1ec03a86050816 0x9cc2df8a4b03b2 0x64401080290216) (w 0x492010c28b02ca 0x8f4137827312de 0x4b409a86070b7e 0xc0c0b282c312ca)) (q (w 0x102c3024029809a 0x1adc34b802900eb 0x139400483fb0042 0x191c2eb83bb075e) (w 0xdec19383cb0c7e 0x644198828b06aa 0x294c02683490706 0x9140ce81a11296))) (q (q (w 0x5941818513120a 0x46408f82f08043 0x280c4e98a0c8053 0x21bc4a2886b023f) (w 0x496198891b0fce 0x102e116814f0f01 0x1e62302c14f0f15 0x18142058607829e)) (q (w 0xa40a0810b00a2 0x9e4092807512ca 0x844a08019047e 0x191c31f83270796) (w 0x684122816506aa 0xeec1db838306f6 0x13418183490bae 0x24140ce851314a6))))) (q (q (q (q (w 0xa2c0c883311296 0xa606b810a8043 0x2b438a86db0842 0x1444d786950d0a) (w 0x87c25e85cd10be 0x219c1e5822d0a4e 0x191c31f832710c6 0x234c432885b0fca)) (q (w 0xdec1c185d70042 0x5940c88a530692 0x91402683030662 0x24140ce81a10516) (w 0xa2c2e985131296 0x1d622c85d68043 0x175a092c14f0f35 0xd56145832788be))) (q (q (w 0x841c28a4f0691 0xc0c145807506aa 0xf4408f4021809a 0x142a08fc8151046) (w 0xf2e2a8899b13ba 0x240c583290a1d 0xe242f485bf0486 0xfd41c4440b8796)) (q (w 0x20721e5c3cb0816 0x191c1988191023e 0x7542e889610796 0x1340d381c903a6) (w 0x91422885d70526 0x19fa08fc1650606 0x47c4ad43cb8e6e 0x74c0ea85d112c2)))) (q (q (q (w 0x175c149804d034e 0x594181824508a2 0xd0c2eb82930fba 0x24144a5851308a2) (w 0x232c047411f8042 0x1da43a682a100d6 0x53c0a981550f0a 0xedc30c830302ca)) (q (w 0xc0c1a483bb075e 0x47c0108199009a 0x208c4c188148817 0x1a561dd83af0662) (w 0x1a5435cc6470b21 0x102c0d387dd03fe 0x252c28a81650322 0x47c1a483af0042))) (q (q (w 0x2432205c04d0606 0x84519469587e6 0x226432a875c8d7f 0x4243fa86b9012a) (w 0x174414989cd10b2 0x102c35f85d312f2 0xd241db83af0776 0xc0c1988191023e)) (q (w 0x844a58515009a 0x8419f8818823f 0x1b4465808c8817 0x5543c2874d12de) (w 0x1da42728303029e 0x1b5439b86c9137a 0x102c40b83e91456 0x7241b288270662)))))))) (q (q (q (q (q (q (q (w 0x81c27281d5139a 0x1340b281a70412 0x17442eb82930c7e 0x8408f833f08be) (w 0x16fa08fc94b120a 0x2092091c1230152 0x27d2010c021023e 0x47e2e282bd0162)) (q (w 0x17e2205c66504a9 0x9bc1ae46558a76 0xc0c0a0896f0232 0xaf405889d884df) (w 0xeec315826f0ee2 0x117c3c783490706 0xc0c14585d708a2 0x252c2728513009a))) (q (q (w 0x8424183fd0bea 0x1afe22888188d73 0x1b2e1048207028d 0x1afc2eb8293034e) (w 0x1e143aec04d02ca 0x177425a84bd0d72 0x29c09f48cb8042 0x1d7421684950b7e)) (q (w 0x74c10482070f0a 0x11442eb8293034e 0x9142fa804d02ca 0x5844f0442d9032) (w 0xe940fe85b10ac6 0x7742ba82b10492 0x13ac30e88a10a52 0x1cec38f85f90bfa)))) (q (q (q (w 0x1c8c37887270dce 0x1b5436c86dd0e6e 0x17341f48a2b1326 0x77624185dd0b8a) (w 0x1144124c45f0691 0x1ae42eb83a5876e 0x232c0ee842d0516 0x144c02683030662)) (q (w 0x10b601085dd1296 0x9bc24ac1530edd 0xe0c1db83bb0c56 0x1e34228845f0692) (w 0xc0c14580750bae 0x17d42728513009a 0x1d440b45758042 0x48e2f981228d73))) (q (q (w 0x48e09184771361 0xa4c0d386cb0f09 0x11de02681650d72 0x594228893b102d) (w 0x117c23c88168d97 0x1b2c26d834908de 0x1394026830302ca 0xa4c03a4479876e)) (q (w 0x75443081a70d97 0x5942ba847708f2 0x2602216c42d009a 0x38c40b44778486) (w 0x11ec2fc44798f1a 0x1cdc19287270836 0x10843c286d51192 0xc0c1988165097a))))) (q (q (q (q (w 0x206406b85dd0b8a 0xebc2c785390ab6 0x17d4181834906f6 0x15d607d804d139a) (w 0x15d41a183ef0641 0x7240e9820706ca 0xa4c4e681a70c9a 0x59422c80750516)) (q (w 0x1454289804d0606 0x842fa894b09ca 0xd72190c42d048a 0x90c091811d0be6) (w 0x1e1407280db028a 0x69c0e98209040e 0x17d40b2828b0526 0xa942df4123848a))) (q (q (w 0xa7c4f442a7854e 0xfec23b82a7028a 0x12f40ee429f81b6 0x1e3c071829e83bb) (w 0xd241c183bb03ba 0x48c2eb845108be 0xcc40b2832108f2 0x252c289804d0606)) (q (w 0x10b412280210bea 0xa4c0e981a68247 0x36c2df85d70486 0x1384237845f01c6) (w 0xedc31484db0692 0x1341818165085e 0xa7e149832683bb 0x38c07281a70692)))) (q (q (q (w 0x48c0ea83850f2e 0xc0c0b2842d03ba 0x9142728513009a 0xa2c4134123829e) (w 0x2912190c12303bb 0x2c41aec6d10de2 0x9bc3bd82bd137a 0x139428980e30c56)) (q (w 0x21cc1f484830bea 0x53c3ce426f90ce 0xedc1dd882704de 0x114422f83490706) (w 0x48c19080750bae 0x844a5804d0606 0x9be14588a88247 0x27340d382090119))) (q (q (w 0x1cc08a828b0526 0x246c427895100da 0x1d4c0a9877102ca 0x1cc35b432182aa) (w 0x21ac4be8329085b 0x280c1bd83af0776 0xc841a583d10692 0x5543b8875312ca)) (q (w 0x1ca439586b302a6 0x594436886f056e 0x17d402683030662 0xb32190c48307fa) (w 0x4bc0f0829b8536 0x2682237c093026a 0x7644e7810b0482 0x5940ff808b0372)))))) (q (q (q (q (q (w 0xb8c31e408b8c86 0x5940e985ef034e 0x1e4c4dc87808373 0x6e416681310232) (w 0x142c045809500d6 0xca423780770ab2 0x5944b2842d0032 0x190c2e282450bea)) (q (w 0x1d92045c34b07fa 0xb8e028806b045a 0x23c0ff81e3148d 0x22c3af82e3012a) (w 0x54c24181650322 0x78e03280188117 0x1d32171c2eb0e99 0x1d14171814701c6))) (q (q (w 0xebc1dd84ab0116 0xe141bd8383076e 0xc0c198834b0692 0xff42fa84e5009a) (w 0xa2c3a6408b82aa 0x1bc08a42e38bae 0x9ba237c45f0526 0x117c171426f88be)) (q (w 0x4c2171c1550e9e 0x119c239875f12ca 0xe242f6863d09a6 0x81c166809507ba) (w 0x74c0ea81ff0412 0xf7603681650392 0x2594137846f034d 0x9be026830302ca)))) (q (q (q (w 0x11bc08a828b034d 0x1012239c45f02ca 0xf7423980ad06ba 0x134181833d00da) (w 0x9142fa894b0a2a 0xd7601084830b8a 0x6446481190281 0xedc1d783bb085a)) (q (w 0xd243c5876d085b 0x59404582e306ba 0xfa428a804d0606 0x48c321814f0642) (w 0x8415b85131296 0xc0c216408b82a6 0xd241ee826e85c7 0x1ddc3cc875905c6))) (q (q (w 0x5940a981550116 0x17d428a804d0606 0x48c32182450042 0x261c473408b829e) (w 0x53c3c680e305d6 0xc8628a8075102e 0xd2440a83af1305 0x724104820706ca)) (q (w 0x208c41081a70fba 0xa4c4e685cf12b6 0x5940c883210516 0x139402683030662) (w 0x22c09186431296 0x7541b288168643 0xa4c4e681a70392 0x22c27281650516))))) (q (q (q (q (w 0xd2422f81230c62 0x1341818321076e 0x17ec38a872e8117 0x259c50685a90d0a) (w 0xd7629d82b70b8a 0xd2422f808b0bad 0x1341818321076e 0xc8614985d68117)) (q (w 0x135c1b2c14f0f09 0xa2c14981a7040e 0xf7622881650bae 0xf72216c28b0bad) (w 0x1454091808b009a 0x48e14885d68117 0xf7604584511375 0x1fda239c08b1181))) (q (q (w 0xd2223bc08b0342 0x1d9c3a5826f05c6 0x53c0a981550f06 0x9be026830302ca) (w 0x9ba171c7310ca9 0x22e04583dd08ee 0x6e4137c1e705a1 0x19440ce89f31312)) (q (w 0x144c026830302ca 0x8ec0f144778a2a 0x205a0f1c265038a 0xb1424a44798342) (w 0xd241c2816508f2 0x1d41ee804d0606 0x22c091845f08e6 0x7fc103894c88f3)))) (q (q (q (w 0x8dc00c81a70306 0x27b413482630476 0x2714200418382ca 0x1cb418487230d9a) (w 0x14e42ad86030a1e 0x96431e864d0b1e 0x170c15585f50b6e 0x21bc331886a84b3)) (q (w 0x100224ac5c31236 0x1b3424a83e913c6 0x27ac2fe872d0e46 0xfec2df81890bb6) (w 0x117c03a85f50032 0x5ac2e184830246 0x209a24ac8c304ca 0x190c40c84d38cd2))) (q (q (w 0x24194818d12fa 0x68412c8265092a 0x7240ff82070332 0x1d44a585130662) (w 0x11e424182ab0706 0xdec1db83af0306 0x48c22f8349070a 0x22c0b288c307ba)) (q (w 0x145427285f508e6 0x9660108303009a 0xfea24ac1530ee1 0xa642df89b3014a) (w 0x27cc0f381d9053a 0x144c1818165046e 0x190c269849489af 0x79c0f081e289a7))))))) (q (q (q (q (q (q (w 0x193431e829903b2 0x135c0d3890109a6 0x60c23c8259058a 0xdec1c183b7075e) (w 0x48c22f8349070a 0x11cc03a808b1186 0xc0c198816507ba 0x252c2728515009a)) (q (w 0xb4a045c0210bea 0x174a0c1c2cf039a 0x5940d381e38526 0x15e212cc08b009a) (w 0x174a167c61d04ae 0xf7604582d38516 0x205c239c4590ba1 0xedc12485d088f3))) (q (q (w 0x92618184290c76 0x42404a86690d2d 0xebc2c885d308a2 0xcc4228845f0692) (w 0x8240c885d10606 0x7fc0cc804d08f2 0x252c04583dd04b2 0x92441380210a2a)) (q (w 0x22c1ee8259040e 0x1742010c515009a 0x42643f808b88ba 0x174c1458293034d) (w 0x5940848249040e 0x116c2e84109809a 0x96614285d28493 0x42601085150211)))) (q (q (q (w 0xf7628783990a19 0x21fc22e81dd0bad 0x117409144298042 0x134e184841a88f3) (w 0x135e30189d70801 0xe9423b44e1861a 0xc0c0b288c30246 0x191443c863f009a)) (q (w 0xe9601081090852 0x1542bf86830365 0x794048875507aa 0x764019850d0a72) (w 0x6e41948027005a 0xedc1d783bb12fa 0x23541a4852706f6 0x21d42eb845108be))) (q (q (w 0x1d41d2880306ba 0x5940c8828b0342 0x1454289804d0606 0x6a431f887d10f2) (w 0x84321887b043e 0x206c08484290c8a 0x42421486450042 0x1fa40ce881a8373)) (q (w 0x10a432280210372 0x123408f41098212 0x6e639b86f6823f 0xd7626482df0c41) (w 0xe9614580e304f1 0x94c214c5ad0a01 0x1c8c34e86fb08ef 0x144e399872d0d56))))) (q (q (q (q (w 0x123445f89d70bf9 0x15d62e282bd0162 0x1cd22c8c48d0809 0x95c2be41b98372) (w 0x18ae32585d28c53 0x19460e481cd05e1 0xd8a342c4f90a35 0x22e437d4697932e)) (q (w 0x1b3628385fb0d3b 0x1b6611b8a0f1431 0x10121e5c3cb0da9 0x101a36ac8a311ae) (w 0x116c2eb46dd8b8e 0x1ca64fc85fc8de3 0x634130472b891a 0x9ea39ac1cd0472))) (q (q (w 0x9a23aec04b009a 0xee42b8479782d6 0x22e6505835e9153 0x1c42461c4f90a31) (w 0x1c342be48c98e46 0x235e02181129197 0x32c08a802504c9 0x240e45685789203)) (q (w 0x13fa37dc7230df5 0x10f42034905923a 0x24761a583e913be 0x17ea49dc06712d1) (w 0xcc428f49418a76 0x1b324a2c1910aba 0x1e6a366c30d0a76 0x252e438889b0992)))) (q (q (q (w 0x1802368ca510da1 0x1bf2300c5070d3a 0x8c087469d8e2a 0xa6413746fd8226) (w 0x9a2137c26504c6 0x232435a4715818e 0x1541ea83630afe 0x23260d082768d6b)) (q (w 0x140a4a6c11b0551 0x11428d49518612 0x2596067841692c3 0x233e2fc88cf0afd) (w 0x9824c0c5b30c6d 0x16ec13249838b76 0x196e32d8004930f 0xd724c4c1a504f5))) (q (q (w 0xa6417849938b9a 0x231e16f88c6932f 0x992492c2e91249 0x82c13b499b8312) (w 0x179c17486371343 0x2274103827a8c6f 0x22744cb89b1846e 0x26e65088264932f)) (q (w 0x16fa3cbc2ab0f2d 0x170c46349c5853a 0x1aa24eec2bb091a 0x8240a346a98d56) (w 0x2272355c2e704fa 0xac09a49df924a 0xd744ba842293c3 0x25d62e685dd0992)))))) (q (q (q (q (q (w 0x98c4d8899f132d 0x18dc1634997846e 0xba44644637846e 0x27ae024827693d3) (w 0x1b32464c2e71191 0x10f445146cd8b86 0xc5e2a4831693db 0x1b524fac4f90a2d)) (q (w 0x177436646d587d2 0x1b46368840093f3 0xd722ecc45b0bb1 0x38c473435d8bba) (w 0xb9431c4a0f846e 0x221a508c9cf03b2 0x3da513c857061a 0x63207bc2370476))) (q (q (w 0x21a517c02b03d2 0x58c5174087877e 0x90e0b38242945f 0xd2229bc5370be5) (w 0xc141fd43498606 0xcbe180832e87f7 0xcaa194c3010651 0xc04196432b8602)) (q (w 0x69e0b281a6865b 0x155a2b8c5330ae1 0x14c42ac45578a62 0x156e298855a8ab3) (w 0x62a0c6c1630319 0x58c0c7418b82c6 0x17ce18089e4831f 0x283a053c2a5014d)))) (q (q (q (w 0x14cc45442a58506 0x151629485449153 0xcea0c9c15d0325 0xbec19c433b85f6) (w 0x158e29585628673 0x250a27bc52d09ed 0xa1436c49438fb2 0x279621d8a2a8db3)) (q (w 0x175a507c2890bad 0x17244e14a2b889a 0x16462e185909387 0x19a21aec5cd06b9) (w 0x14c44bf46698876 0x144e2e4851292ff 0x27e239ac1d70e69 0x170433149f98a42))) (q (q (w 0xea626383a88cc7 0x18024e3c5c3138d 0x88435a46018b82 0x1b3629086cc8d6b) (w 0x124cfc9b1133d 0x194c00246598cb2 0x71e34581c6800b 0xde2329c6bd06f1)) (q (w 0x1b0c1bc468b8d82 0xde636283788d7b 0x11921d6c6c70759 0x1bd427b44658dc2) (w 0x1b0638e85b089ef 0xeb22d8c71f0b61 0x1c8c36043ad8e6e 0x1639280048d83))))) (q (q (q (q (w 0x194a0e3c725038d 0x1c8433d46538e4a 0x1ab639086ac8cf7 0x1962345c7090d15) (w 0x1b9435e46598dca 0x19b634f866c8d7b 0x6233bc69f0ced 0xc1400c43818702)) (q (w 0xc061808018860b 0x6234fc7ad0031 0xc0c00c46c3907e 0xc1e18380188607) (w 0x621bec37d0031 0x1f8400c4387870e 0x1b1e41d80188d8b 0x62370c82b0031))) (q (q (w 0x211c00c46e5905e 0x1c2642580188deb 0x6238ec8430031 0x204c00c471f9066) (w 0x1c8e41b80188e43 0x62392c7fb0031 0x5c1c440198ed6 0x1cde3d88388802f)) (q (w 0xe22006c00d0711 0x1f3439b40138026 0x29e0b380a68713 0x1b0a34fc1590d3d) (w 0x5a418346c38f96 0x13de0b084f6860f 0x1b1a362c7a10d89 0x1ed437046c78f8a)))) (q (q (q (w 0x1b963dc86e48dc3 0x1c2237ac7d50de9 0x1f4438e47098fb2 0x1c7e3de871e8e3b) (w 0x1c8a390c7a90e41 0x1e9439247238f82 0x663b180188e4b 0xea239bc9b304f9)) (q (w 0x17244b343a98b9a 0x1ad629386b48ed7 0x141a23bc17108ed 0x23e412747ad82e2) (w 0xadc3bc47b182e2 0x8cc4bd47cd856a 0x22ac3d847e1846a 0xc023d8c5c91222))) (q (q (w 0x93a3fdc0e701ba 0x1cb44f886fb0852 0x148c29d85fb0e66 0x2502214c5c502e2) (w 0x9bc13b48138b82 0x155c0f786129057 0x8be100822e905f 0x17bc4dc82d104c5)) (q (w 0x8ec13245ef8b6e 0x249413c483382fe 0xfb419a8656906f 0x216241dc4230842) (w 0x209a41fc889061a 0x5f4132484385be 0x20bc3074847846e 0x39c06e8724905f))))))))) (q (q (q (q (q (q (q (q (w 0x23e60ce85189097 0x1a644a0c69d0a01 0x10a412785a512cf 0x14ec0b885c90a46) (w 0x982214c4290b52 0x1cd639a8239005e 0x25ee1348a2f0269 0x22c428085a50bf1)) (q (w 0xd8a4d9c5c11156 0x1a240da4a3387a2 0x9a40b58502946b 0xeac20080ad0b56) (w 0x7ac2ab4a478b8e 0x23a44558a469497 0x23a449c8250948f 0x16a44fb49399222))) (q (q (w 0x179c31c49d993b2 0x29462ae857893ef 0x1cd611c873504c5 0xde2499c4b91265) (w 0x25321e7c3c9079e 0x14ac2bc4a558472 0x56c0d64a578a52 0x3bc0554a5982ba)) (q (w 0x1c0c2a240ab87ee 0x11f420045458d7a 0x296e23d89308e07 0x105252ec07d0601) (w 0x184a52fc4a701aa 0x13f42bf4a61873a 0x120448444fd836a 0x1884275855f0bca)))) (q (q (q (w 0x1c22531c9330c4a 0x299644a800d0026 0x10c2533c5390aed 0x29a61f78443067e) (w 0x20e4422853b09fd 0x187a535c2f905fe 0x1002536c1f703f2 0x1892537c2fd05f2)) (q (w 0x27da0fbc1f703f2 0x19cc1bc41f985d6 0x29c629685008ce7 0x29ce0ae815b0361) (w 0x29d61c6838f0a0d 0x14be297852b0c39 0xc02538c52914e1 0x4c3634a778066))) (q (q (w 0x23ca53cc00d002e 0x1472221c3ef0886 0xb543104a7b8aca 0x29de0b18a7694fb) (w 0x13fa383c7070ac5 0x158a53fc5290a5a 0x8643474a818e16 0x68428c42138426)) (q (w 0x4c38f4a838ad2 0x21b64368017001a 0x6ca542c5630c45 0x179454246a58d4a) (w 0x194c484870505b2 0x2a161f584008e0b 0x188e312859d0c45 0x1cd2312c33f06e9))))) (q (q (q (q (w 0xe5c1954a87853a 0x279a544c415082e 0x2a2e4da82c9031a 0xa144f386d90319) (w 0x2a362b4851c93cf 0x1802547c5d70856 0x5be0b782b90a86 0x105c1cb800d0655)) (q (w 0x16cc28c4601882a 0x2a4632185650c6a 0x8431a85b30a2d 0x18d63218a910aca) (w 0x12e626084b91401 0x2992381c3eb0e05 0x188a44ac895002e 0x18fc47e4a658aba))) (q (q (w 0x27fe29389fe9523 0x18f24fbc63f13ed 0x58c1304a938772 0xd1c21a4a9582ce) (w 0x291c155865e952f 0x120c29d86f8948f 0x4c38e46f98b8e 0xdd254cc88d002e)) (q (w 0xcbc1b9405d80ba 0x82c0d34a9b921e 0xeaa54ec51b0a2e 0x243c1f24a9f91d6) (w 0xec41ba4aa186ea 0x9c1b84aa19542 0xcbc1b84aa386ea 0x2a960618416865f)))) (q (q (q (w 0xc12530ca611521 0x177430e4aa787ee 0xa1431b89e69553 0x18440f58a189557) (w 0x18fc2f386371556 0x10e42eb4637850a 0x2ab632185d09557 0x15c2557c4550ba1)) (q (w 0x120c3314ab18766 0xcee19d835a9567 0x2ad637f89270801 0x9da523c5c1148d) (w 0x42428c4ab7832a 0x2ae630c85170213 0x12c1db842f0691 0x12cc1bf84ac885f))) (q (q (w 0x12ce18c818c895b 0x175255dc0c704c5 0x19142ea4abd8c92 0x2b061fd85be957f) (w 0x183a561c45d1579 0x1c4c2be4ac58a8e 0x1bec4ce8408958f 0x175a564c72d11ea)) (q (w 0x10c4b04acb88ba 0x2afe22e8abe92c3 0x442566c0270d89 0x452567c27b0086) (w 0x24d421a4ad180c6 0x184182493581d6 0x16c070811295a7 0x43c020811495ab)))))) (q (q (q (q (q (w 0x12ce18d84b295af 0x2b6613289b90319 0xe9c2b085e51211 0x231420f86230c42) (w 0x61428645e5884e 0x24944a94adb8a96 0x1b4618686d095bb 0x8628b80210a31)) (q (w 0x275256fc2e70749 0x191c2e949d58b8e 0x2b8e27c850c95c3 0x42a572c6430ba5) (w 0x142a573c0c500c6 0x17344504ae989f2 0x268610789a09143 0x12ce22a84b30835))) (q (q (w 0x1d74575c1a50d09 0x8dc4f58a1a95db 0x2bbe27c802093d7 0x157c30e4af18aba) (w 0xccc1d483ac95e7 0xea646284270abe 0x15da1d6caf10c39 0x173436a4af584ae)) (q (w 0x18e44d089ce95ef 0x101a31cc9250c76 0x13e42df463b920a 0x2bee15b842895f3) (w 0x29ba4b4c06512d1 0x29da537c4830b86 0x106413482630476 0x2bfe22f85d095fb)))) (q (q (q (w 0x280c3118af11071 0x145a580ca130e7e 0x5fc1344b03867a 0xed40a34b05851a) (w 0x2c1e0588250876b 0x442584c1eb0315 0x129c30a4b0b80de 0xcbe551832e961b)) (q (w 0xbb6176856d12a5 0x20c4364842713c9 0xbec21c84510802 0x174a587c2f905fa) (w 0x27c43804b118522 0x10cc1db84348e03 0x2c5614882629627 0x2be258bc06b0215))) (q (q (w 0x19142e84b1987f6 0x2c7632585d09637 0xbe417d84411331 0x17de2fb84fe9333) (w 0x10dc1d883f50025 0x11341ba890f086a 0x2c72487c0430092 0xca42874b1d8892)) (q (w 0x2c862aa818a963f 0x29aa591c55d0a39 0x20e4290835b1416 0x1432535c2f905f6) (w 0x3244864b2584b6 0x111e1f78447121b 0x143a593c1f10ab1 0xf542be4b2989f2))))) (q (q (q (q (w 0x13bc2e843d58446 0x2cb610f857c9657 0x1b6c4d583d11601 0x116420f8829105a) (w 0xbf417d843908be 0xadc1274b01897a 0x23ce1fb88f2965f 0xcfc54e890f0a35)) (q (w 0x1742598c4f9121f 0x67c0e04b338c8e 0x2cde0c881b2966b 0x9ea59cc3f50865) (w 0x2cf611f8b3b833a 0x2c262878b090a15 0xa2c4084b3f8b72 0x2d0e0ce81c09683))) (q (q (w 0xbda567c0e7159d 0x10b44084b4585aa 0x13e40c0850e968f 0x11740a788349693) (w 0x2d1c40880e30f0e 0x18bc0f587368f0f 0x2ba457785d30a1e 0x20c42e6884909f2)) (q (w 0xa2c22e8451106a 0x1e1c5a38811107a 0x1ebc49287369697 0x143a5a6c811107a) (w 0xa2c5748b4d03d6 0x2d3627c87871022 0x1cdc42082d51601 0x174c01081eb0b02)))) (q (q (q (w 0x2ba428788351062 0x20f4145845d08a2 0x20445a58787168e 0x1e1e5a6884909f2) (w 0x2b8442486691089 0x2122580c84115ca 0x265423d85391176 0x22ac21389d509fe)) (q (w 0x1acc3588a6b11d2 0xbec290899907a2 0x171c17f82f905fa 0x175217cc43b1072) (w 0xc9c41448bb8c7e 0x1d441642f985f2 0x212217cc78705f2 0x21142418b0f15ca))) (q (q (w 0x20b42e385d715c2 0x20e417c884100ea 0xbe6408828b0f0e 0xbe44188b41149d) (w 0x1e1e5a0807485f3 0xbe4535cacb1069 0x104a17cc8110516 0xc4088449d893a)) (q (w 0x11449a4b0f804e 0xa2c03a49358086 0x2d1e21c8b469683 0x21025a5c23104a1) (w 0x29bc4cc884515c2 0x2d362eb845d106a 0x23a4537892b1089 0x2b9442089990d66))))))) (q (q (q (q (q (q (w 0xbf417d89951092 0x20a43c3882d168e 0x2d1c5a642fd94d6 0x1b5c4748787105a) (w 0x20a417e86db1426 0xbf4527883085fb 0x2d0c3ef42fd864e 0x17cc29280271333)) (q (w 0xbe44088839065a 0xbf42eb845f1052 0x149c4cc432d8f0e 0xcc28685811082) (w 0x17ce27c8811004e 0x9f411e820f03b1 0x1ebc0ce817b04f6 0x2c0241cc811107a))) (q (q (w 0x143441c87df0a4e 0x17cc3fd83290732 0xcb457784f90ba6 0x117c41888351052) (w 0xbf42eb845108ba 0xbe440887af05f6 0x99217cc787105a 0x44a17ec17f0176)) (q (w 0x19ec0c9432d80de 0x19ee0f4818a8be7 0xbe6408828b05f1 0x26423c3c28104c5) (w 0x21923d7c28102fe 0x20a642b8871087a 0x4c00680170dc9 0xb9452a482d90c2)))) (q (q (q (w 0x2ec06586e485cb 0x10cc1a38aa69063 0x3143724839886e 0x8142b8483d8172) (w 0x5fc11c826090c3 0x266622985d09323 0x79c52ac0330315 0x16cc535c50d0a16)) (q (w 0x191c2a389070c1e 0x2c0627c88ec954f 0x2d1e05780b30cb5 0x76232fc4830cbd) (w 0x183c0f78b4d8532 0x3454c4b4f8c26 0x8c0de4a99911a 0x1f841284b51805e))) (q (q (w 0x2d4e070810c8fc3 0x25262ee82bd1291 0xb325aac0cb1371 0x2cba5abc1c903a6) (w 0x228a597c15b02be 0x173425e85b11356 0x5840af83e90876 0x1f240ac89968b63)) (q (w 0x1e9c145810e96b3 0x1c6c36089b696b7 0x12f42e1848307d2 0x11643dd87b70b9a) (w 0x57c2ee8b5b08a2 0x157c33949b782c2 0x1874240847d01b2 0x16c4373873b09d6))))) (q (q (q (q (w 0x40af871b0d82 0x1f1c3d581610006 0x17340a783e9097a 0x1e8c4cb87a68ce7) (w 0x2b43e481590b96 0x29cc3cf46c18c32 0x1f0c1a7834d1602 0xd3e19889d50802)) (q (w 0x1f0c16f8a6515dd 0x14e4338850501b2 0x12041ff86150ca6 0x93c155834f08f6) (w 0x228c3d38b590f46 0x109c46283a913ca 0x1a244f888e91156 0x57c37986e90dce))) (q (q (w 0x5840ad80030002 0x186405687c70f56 0x176c1f484bd0b9a 0x61e886730bc6) (w 0x149c53989d306c5 0x1d1c0288b170f3e 0x13ac1ff81550216 0xf4425e86c10002)) (q (w 0x11643d987bb0f6e 0x10e42e7845f08a2 0x26dc3e986470f9e 0xa2c3d34001815a) (w 0x1d1c035879e8007 0x175a06cc223043e 0x6000834f8006 0x17140d58959165d)))) (q (q (q (w 0xa4414987a30f3e 0x1d1a1b1c15b02ba 0x6ac3cf815500d6 0x56c0ae8699144a) (w 0x20cc34f465380a2 0x15f2338c05f00ca 0x149c344871915e2 0x1e8c338879f0356)) (q (w 0x198c3e18653165e 0x1edc1e885c30906 0x10e422f84590f66 0x14406c83630bae) (w 0x1f3c056815b02ba 0x1f5c31f87d30c86 0x173c08540018002 0x60568001021a))) (q (q (w 0x43df845d069d 0x36607187a68003 0xd3c22e814f0f7d 0x600080d90efa) (w 0x211a06cc19d04ed 0x1040e1415d96a2 0x6ac06e869e8357 0x1d820aec28502ba)) (q (w 0x5744618a8b0292 0xb9c10382010efa 0x8dc0e489b11342 0x39c34f415d850a) (w 0xa1411b82630136 0x1f240ae82c70db2 0x2ec34f41ab82b2 0x57416386d904c6)))))) (q (q (q (q (q (w 0xa1411b81590f92 0x8dc0d5827b034a 0x53c3be415d850a 0x19243df80e30357) (w 0x57612c815d1436 0x1efa0d5c2a50355 0x6ae14281ab157e 0x22fa1b1c45912c9)) (q (w 0x1c6c4cb86c9015a 0x16c42e683e901ae 0x1eec3d985c30906 0x1d4228845f0f6e) (w 0x1f240ac815f0bae 0x1f5c2ee828502c2 0x1efc0ae87d30356 0xc34281415988f2))) (q (q (w 0x5f401181c082bb 0x6ae0d088c282c3 0x2af22d8c8f70845 0x922329c45d0522) (w 0x61450e46638c92 0x14e415586148ce3 0x1a7e22f81228ce7 0xca2360c291149d)) (q (w 0x12f430e47478732 0x1e9a3bec5dd0ec3 0x120c4e5415982b2 0x1f1e0cc8a8c8f57) (w 0x1434287839912fd 0x20ce1dc83488f93 0xc03a48478a32 0x159455c40038f6e)))) (q (q (q (w 0x56c0af840a8f6f 0x102e0ac87a30b8a 0x102a461c2d30f4d 0xcc4580440b8002) (w 0x1efc241840a91ef 0x1e8c15b843908ba 0x175c461800302b2 0x24c2205c7a70516)) (q (w 0x7c42ab49318556 0x2c043e14959873e 0x259614485d28f87 0x56c0af800104a5) (w 0x56e0ac87a30b96 0x1e9c29383550f65 0x56c34c8a2514b2 0x1f0a0afc7cf043e))) (q (q (w 0xcc414f87b3061a 0x249c4f284070f4e 0x4349869b084e 0x1e8c2e583e902b6) (w 0x1f5c0af879f02b2 0x192431f86470f7e 0x620587d31186 0x1e9c0acc28b1585)) (q (w 0x102c3e9843b0f7e 0x19244cc40018002 0x57e05684d282b7 0x2ba2000c0010005) (w 0xcc41b940038612 0x1eec228834e8817 0x37c47940018002 0x134e0198328869f))))) (q (q (q (q (w 0x29c08e85370b7d 0xbfc27b479f854e 0x13de1cf8b2685ff 0x20c23d1c28513d5) (w 0x113c1a740cf819e 0xbf614682fc869f 0x17ba3d3c5c90f59 0x179c53045ef8bce)) (q (w 0x1ece2e289488f5b 0x24e23ddc4411565 0x14a42a247bf8b96 0x11de2e484768a8b) (w 0x16c21d4c4c70751 0x8ec17e45b18b9a 0x1eb631f87ac85fb 0xea23bec5cd0ef9))) (q (q (w 0xc454d43a9878e 0x12041bc47c386e6 0x256409a47cf88fa 0x94a3ebc6170fa7) (w 0x1a5c200483182ea 0x230e48a824c8d2f 0x134a479c2850ba9 0x1f3a269c50d072e)) (q (w 0x172c4ea8407168e 0x1c0428149158002 0x1642380c5c904a6 0x16a42d785fd13ae) (w 0x220c53c45918b86 0x25262f385be9273 0x209444d82a50f35 0xa3455d4959901a)))) (q (q (q (w 0x17c0cd81c0851b 0x193c33780b49333 0x32c56840b58002 0x37c05d810e936f) (w 0x130c25f88729397 0x1e3c25e879c8987 0x189c2df44c38986 0x263e4c7881293d7)) (q (w 0x15f24bcc63f12f1 0x2bca0fac1f503f6 0x1e1a50dc5a70b42 0x7b45a64787846e) (w 0x5040978131041a 0x3bc41c41ed8286 0x83600a8009099a 0x1872314c6290c45))) (q (q (w 0xce252cc5e3098a 0x131c4844a618d5e 0xbda532c001098a 0x1f72539c7330d52) (w 0x45164a798516 0x298e0008a62945b 0x12327c0010c9d 0x432d40058002)) (q (w 0x195e00086568cb7 0x1a3a32cc0010cb1 0x4201468f8002 0x1a36000868c8807) (w 0x20ea0e3c001038d 0x4382483b8002 0x242600089088e0b 0x1792109c0010425)))))))) (q (q (q (q (q (q (q (w 0x43f045e58002 0x60008b468fc3 0x151c27c84d315d1 0x168c5104a8b954e) (w 0x216e228885a9443 0x2a36432864710c5 0x216a54dc64712c9 0x22dc13d485b88b2)) (q (w 0x293e1498a4e9567 0x2aee40e835510a5 0xde2568c4f911f1 0x193c3354af38002) (w 0x2af62248abc8cd7 0x15f2593c3d10c51 0x12f43114b2f87a2 0x340098722968f))) (q (q (w 0xde25a6c879002e 0xccc1ad4b598cb6 0x5c41294b5b878a 0x2d7e2a0890896bb) (w 0x2d860e18025037d 0x2d8e2ba85a9023d 0x4d2270c5c109c1 0x27ba5b2c1f103de)) (q (w 0x2d9e28e89ef82ca 0x23fa45cc8b909fd 0x26405a4005800a 0x12ec25b8a00816b) (w 0x2da6492863c91ff 0x2dae1ce839509e1 0x2c1e2e582b5160d 0x106a5b6c30b16b1)))) (q (q (q (w 0xc6e18d80cd08ae 0x825b7c1710f75 0x6d25b8c5350a66 0x16b44e146838d06) (w 0x2dd625e88a096e7 0x145a5bbc0450691 0x14d42998519009a 0x2804356833896f3)) (q (w 0x2dee47484009403 0x29825bec9a50e2d 0xcc45144a618cb6 0xc41944a2984fe) (w 0x143452a850a96ff 0x14d429881cf14ab 0x2e06062810a839f 0xc0a46bc04911ad))) (q (q (w 0x2e0e08680c50172 0x23e629a853311f1 0x2e16224845b0691 0x2e1e14380e304f9) (w 0x9da4a8c9510831 0x23c417b4b89846e 0x2e2e07182f091e3 0x98413280c705a1)) (q (w 0x113c036837484c3 0x1663358058971b 0x19ae05c80db162d 0x4a409f86310281) (w 0x1f4070808f0216 0x14d4298850c8253 0x21e45c285d08a63 0xe1401081a50a2e))))) (q (q (q (q (w 0x14d428c85330a6a 0x2de40d346318a66 0x8443c4b8f8a32 0x7542998b8e9723) (w 0x18c441041d58a6a 0x269e47489a68c63 0x14d429986491721 0x23e44104b8f8c62)) (q (w 0x19f632c867c9043 0x14cc5bc8b850a2d 0x2dc443c8535070a 0x20843f743858bae) (w 0xa1414781d48fdf 0x10a43f741d5870a 0x22440ea8809056e 0x21e4325888d171e))) (q (q (w 0x1462318c63116e2 0x14c40ea81cf036e 0x14cc1c286311106 0x12f427541b78a6a) (w 0x7561e8843f039f 0xe1627f8a0b06b5 0x14c629f853d1211 0x17e4299c9d713a9)) (q (w 0x39437e88388a6b 0x5c42e4824e8c63 0x2026119824e8fdf 0x2086186847f1509) (w 0x15f2109c6590425 0x71c33c48798abe 0xb7416c868e838f 0x220e0328b808cf3)))) (q (q (q (w 0x223658385af1379 0x2fe06880bf0d8d 0x131c20f83a71551 0x1a2c371848e81a3) (w 0xde44108338891f 0x17ea19cc65b0d5e 0xfc0d8468b8a86 0x1b8e0c8851a8d5f)) (q (w 0x932410c5e10bf5 0x5cc1264891856a 0xbcc51048f98566 0xae615c868a93af) (w 0x8dc13d816513bd 0x1c8a345c1b70506 0x2a160d28a0b8176 0x1a2c13d8b551372))) (q (q (w 0x1a2e43f8283046e 0xa0e06382831245 0x2dc6187833316b1 0x146a2f9c5f30d19) (w 0x29f413c4b79834a 0x740da4a7d8bb6 0xe9c2bb401d8036 0xacc12645778746)) (q (w 0x178c1bc4b8182da 0x188c31083a7170b 0x196c19c82fe971f 0x13e03e804e85ff) (w 0x1a32158c2b11011 0x17e216bc2d705b6 0x12a454c42db8b52 0x17e63bb87d70932)))))) (q (q (q (q (q (w 0x1a36185833516e1 0x1e6201cc0390d5d 0xd40d841f983f2 0xe601c84250076) (w 0x19e417b821d02ad 0x2d120abc16d0496 0xac33d421d8556 0x40ab80388cf7)) (q (w 0x55e1bc86bd0cee 0x9da123c2470e35 0xd7a33bc16702ca 0x1bd21afc33500a6) (w 0x154c0c546af81ce 0x7660db81d88e37 0x1cda404c1b71319 0x6dc4cf4737836e))) (q (q (w 0xb0e0db82c2931b 0x25f2162c1b70589 0x6dc4c2497d836e 0x24960db8924930b) (w 0x2842163c1b7058d 0x6dc4cb499f836e 0x277e0db89de932f 0x3241bc1b7106d)) (q (w 0x6dc009400d836e 0x5e0db80168027 0x18da300c1b70c01 0x6dc31c4637836e) (w 0x28460db8b4e8c73 0x2b72487c1b7121d 0x6dc5984add836e 0x7b60db81ec9663)))) (q (q (q (w 0x2d9a5a2c1b716d1 0x6dc4f74b4f836e 0xbe404c8004836f 0x26606d86f4800b) (w 0x9f24f7c00d0e49 0x87c2bf4b6781e6 0x2dc64d08b4496d3 0x2e4600680170e41)) (q (w 0x27ba5c9c0170de9 0x14324f7c0170026 0x1b125cac17b0a96 0x180a5cbc00d002e) (w 0x16a41274b99856e 0x340098b929737 0xab4159868e9727 0x2e6e5cd85fc8d1f))) (q (q (w 0x2e760b3816304c9 0x10925b8c5e716e1 0x2c390440b8816 0x1ec3904b9f802a) (w 0x4c408d811903b2 0xb1a098cb9f026a 0x1e1c5ce89b916e2 0x8ac0e14b71846e)) (q (w 0x2e7e29d85068457 0x2325d0c17f1651 0x4d409c82c3044a 0x1c8a046c073025e) (w 0x762112c0b9018a 0x4c25d1c2270452 0x762098c7a90586 0xb12170c2e705c2))))) (q (q (q (q (w 0x5f444f81bd0402 0x2cec13b894300ca 0x209c11b87d9033a 0x2e960598004913f) (w 0x1f743b282830fb5 0x5c0098018974f 0x5ac2804ba9801a 0x7b608c81ec9757)) (q (w 0x2eb63c589d50f25 0x93a357c6af1049 0x2e5a0b9c2b302e6 0x4c5c84b978026) (w 0x2d661898b589723 0x23b25d7c2371675 0x2d9a5d8cb3b0b76 0xaa40ec419b8336))) (q (q (w 0x2ece5d181c296cf 0x2ed602f80e10215 0x2e1a0f6c0db03d9 0xc3c5b64b87833a) (w 0xb141708ab696db 0x3b40798722956f 0x2ee618388ec976f 0x2b420f6c01503d9)) (q (w 0x4c25ddcb011152 0x42a098c199033e 0x8f45d94bbd815a 0x6745d88b3b06d6) (w 0xb844ed81d89767 0x29b653682f693b7 0x2cea5dfc5610af1 0xbcc1264bc182ce)))) (q (q (q (w 0x2f1622e810e9787 0x43a5e3c4790f05 0x8dc4154bc981c6 0x11745e48bc69057) (w 0x58c4f987a4978f 0x1e44071898c9793 0x2f2e5e48bc71006 0x8dc13189b9156d)) (q (w 0x2f360f081be956f 0x4ec452807b025a 0x3b4392827705c2 0x2f240ce8bcf81e6) (w 0x211e423851a97a3 0x14625e9c41d0696 0x18ac3cc4bd59152 0x1e4c155878b13f2))) (q (q (w 0x1ebc13186f102d6 0x2f5e3c189f3046e 0x2f2a415c19d1055 0x2f2e26484bd015a) (w 0x2f66406864912c9 0x22e25edc1591019 0x13d419880510a76 0x14645a781c31132)) (q (w 0x20fc44488590c56 0x268413b82e90402 0x1bc416282bf032a 0x8dc3d782631372) (w 0x11744b4884a857f 0x2d3e55f880e9173 0x18e215fcbc9057e 0x248c4dc889b0c8a))))))) (q (q (q (q (q (q (w 0xba45084639846e 0x27dc32085e70946 0xafc31c880f101a 0x130c43f42bf9792) (w 0xb140ca827705d2 0x128e11b8ab704c6 0x203c3c182eb01b1 0x8140ef81d88c73)) (q (w 0x1ff40348b610382 0x8f42dd827317a6 0x18f4472823f0e4a 0xbac0cd86390b6e) (w 0x203c40184bf0f06 0x2f2420e82bf0946 0x7844924069896a 0x265a0cdc277037a))) (q (q (w 0x20aa0dec0ad1286 0x27cc0be81bd16e2 0x2e1a15fc4b5015a 0x200c25f878305d6) (w 0x1a415f880f157e 0x1a60568bc91796 0x1694281829f144d 0xb544508621110e)) (q (w 0x248c162819504ee 0x98c3d785cd1792 0x2b44f9816b046e 0x1e8c0768018857f) (w 0x27041378bd7091a 0x5f41f485f512ea 0x8dc13182ab13e6 0x2f2430c899701ae)))) (q (q (q (w 0x3740ac86f48947 0x5f4251863981ce 0x1cfc15f88b113e6 0x228c36b88ab1356) (w 0x2f2430c899701ae 0x21f2251c5cd015a 0x54c3c8464182a6 0x54c00c482b8ebe)) (q (w 0x39c06e872311cb 0x22ac39f82bf0946 0x35c45186d71356 0x2f244f9899702fa) (w 0x173430c8069015a 0x9cc378884680d3 0x2f5c0798bd10b76 0xfa420e80d712ea))) (q (q (w 0x2f6403480ad178a 0x38c3c142bf80d2 0xcc45d880d712ea 0x1e0a251c3e90cd2) (w 0x1d2a378c0e3029e 0x22a2491cb1702aa 0x2cec45b827d041e 0x2a6c378819d1762)) (q (w 0xafc40184a3101a 0x2f1a15fc0690c32 0x1d9c0568bdb13ba 0x27760a988028947) (w 0x1a415f87670946 0x6f449280d880d3 0x8dc4f989b902fa 0x18fc4b240d9815a))))) (q (q (q (q (w 0x2b43788922837b 0x1a406c8b4f1006 0x123a034c0ad1792 0xaec39540d9871a) (w 0x25d438442bf8bba 0x39c17486af0f12 0x26c413b80d701ba 0xb1455b817d032a)) (q (w 0xa0c1468bc913e6 0xfa4174c237018e 0x640a587228947 0x37407384790f12) (w 0x128c4f9817d01c6 0x2d343248b928297 0xe042ea8153057e 0x3f400c838706fa))) (q (q (w 0x26c1f480e70196 0x52e25180690296 0x7440eb8b8b0ced 0x52e5d786190296) (w 0x17bc18383050b7d 0x8dc4a180dd01ce 0x17565e489f302fa 0x32c07c819b0e11)) (q (w 0x97e12f809b046e 0x286438481771249 0x8dc13b825f0db2 0x52c2ea819d0136) (w 0x3f445d425f8946 0x75c3ec8a9505a2 0x1754073825f0396 0x9ba0a5c14b0946)))) (q (q (q (w 0x2eba12fc263058e 0x79c5e6414b8296 0x1e945e786508947 0x175630c827104ea) (w 0x1e0c45c814f1005 0x17563d285d505c2 0x175440784a31249 0x9d60a587a504ea)) (q (w 0x107414f80e7108d 0x9d42eac2770b76 0x25d45e887828d5f 0x65413982c3101a) (w 0x52c3d283e90d5e 0x6f4166419581ae 0x6f613b823d0946 0x9d40ca880f033a))) (q (q (w 0x2d4442541958296 0xa6407182f10402 0x52c0ca85d50c32 0x3e40cd4273833a) (w 0x6f4138892503ce 0x9cc407819d0f4a 0x1e0a07cc14b032a 0x1e941f48975179e)) (q (w 0x123a0cac27101ae 0xe342af8463029e 0x1cfc20386230c42 0x228c36b89ab11d2) (w 0x1fe41f484c915ee 0x203454d880b0b9a 0x1c9403d812c8337 0x3cc07682e10276)))))) (q (q (q (q (q (w 0xb540ca819b0f06 0x49c0a587a500d2 0x3e62ea80f901ae 0x203c55f86f11005) (w 0x3e60ce814b01f2 0x3e409dc0fd0bad 0x6565bb81c281f3 0xee40ec82291766)) (q (w 0x23b42eb820f1152 0x8f42dd827d116e 0x107430c819b84f6 0x6f607c814b0f4a) (w 0x203c45b862f12c9 0x52c13d827d037a 0x117c19640f981f2 0x3e60ce80f8837b))) (q (q (w 0x54c15f8bd91005 0x2afc4ee422987d2 0x3e43b38229101e 0x1a6555814b00d2) (w 0x3e63ba815310e9 0x4ec3d7414b8b8e 0xba45d784790296 0x107a0a5caab07d2)) (q (w 0xeb439d897311ee 0x18fc401880f097a 0x175c4b284390c92 0x171c0a5880d100a) (w 0x1a42ca85970b86 0x2702034c28907d2 0xaec246814b8a66 0x9c62b485188453)))) (q (q (q (w 0x9ce0ec89cf05c9 0x65e11381970385 0x762113c2c90e29 0xe5c1944275943a) (w 0x26444c182748577 0x7040e281ff058e 0xafe06d872084eb 0xb360638bc5176a)) (q (w 0xb32172c5330bf9 0x3da166c45d12d2 0xb345e2826515ae 0x2d7a07bc45d018e) (w 0x7cc2ef85e10a86 0xaac16282e509c2 0x8a20f9c0c704d2 0x27f432a422987d2))) (q (q (w 0xb3627d88231392 0x2b9444f84bd1459 0x141c2cf85a50a86 0x20440f9816b0a06) (w 0x1acc5ad87390f52 0x1cc41668573148e 0x2754367869d124e 0x7ce034848307d2)) (q (w 0x8a4174cae5104d 0x1cc416681f30ed2 0x275436789270d3a 0x20544f1881b0906) (w 0x13ec03483e9104a 0x17c59a41f388f2 0x19402f86f48453 0xcb632685d2859b))))) (q (q (q (q (w 0xb140ec82390519 0xc2429c84d6871b 0x206c287850d0906 0x2c1407b89870556) (w 0xfa420e881d02fe 0x36c3c940f7818e 0xe642ac44638d8e 0x3da251c50f0a1a)) (q (w 0xb4207bc1f300d2 0x994286823903de 0xb460bf8b05130e 0xb4406582290e41) (w 0x8a640e817f05fa 0x8a226bc7470a19 0x3de0f9806901ee 0x8a606382c504d1))) (q (q (w 0xb440658b350de9 0x7140e081ff0452 0x221c0bf82fd059a 0x7cc07b82cd8faa) (w 0x170c2e382cc81ef 0x206a07bc29f01ee 0xb363b481f382a6 0x6640e0805f108d)) (q (w 0x2e741348987058e 0x218428b42d1883a 0x67c1818381060e 0x41c49781c50382) (w 0x32c05d8ae10246 0x67c38442fd8c32 0x174c083863f0382 0xbf406580bb0246)))) (q (q (w 0x17c0e142d185a2 0x16ec28c8847040a 0xb241c6828d0332 0x17e561841d059a) (w 0x6662e38ab50a05 0x1dda146c8eb13a9 0x23ac0ea42fd82a6 0x17a299c9d5071b)) (q (w 0x3dc168817702c6 0x236c4ca405f80d2 0x183428640f783aa 0x9d2168c269130e) (w 0x17a13ac17f125e 0x11e4428405f853e 0x17c14f843d0876 0xbf)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089819494550180372486),(1,15839567941),(2,135120634614169604),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,10920940892388331790341),(16,15973761121),(20,101165002981399),(28,56830500705233119050761780671291883527),(39,59847953106111429574983815),(44,21763099804354644795244548),(46,7969930299079226695815),(47,455616644585834438787806699572),(52,55314591724304939516338228),(58,1745080),(67,131401304367238),(69,2097377),(70,344402312522002173861895009716831742132357),(76,9297875168512487489660),(83,100067639189659),(85,7932901679850289528979),(90,19949194611138482535448580),(95,8412530535465772695652),(103,99515802632276),(104,7748727257969816292311925057536079),(108,2515281263158786803703399991230492),(123,2576145823432486362712349627457606),(124,125359359230052),(132,130857051938942),(143,4612082381927397867549),(144,9224371956933029240979),(145,1769653),(146,138549069316193),(148,5213210680429446580833146480164999),(152,626464157513857266690760614036),(157,12349268117),(165,21104030021518613826901696716133179452),(171,633686690534463256280996763399837040991244681803150620515625663897531793470095381),(172,16980385975),(173,16980386005),(174,881448370657337264749968695332),(175,990910679572062229),(176,6789217063577542893701),(183,309521885896220996390659399721),(185,11363716822490753155117),(193,138551150149788),(197,810742502202318980),(198,1026915284316102788),(199,1026919682631049348),(201,161631296610310),(202,529900603873446858035872211110),(203,8892159402078049992839),(204,2109620692289786548737523050905636),(205,628938224277548633086399627414),(211,819750800968704134),(213,130857253134511),(219,102266125492391),(220,3137893),(222,110513268007062),(227,1328620168083259436),(231,106390158035981836896362576),(234,106390158108042179981795401),(236,102266259734690),(238,17047167102),(241,2097321),(246,8191345248066774139027),(249,15033876509),(250,13577312602188096593959),(251,14093884494344268161071),(252,633902378470248620623913680926),(262,1013428677843869843),(265,262463237744567271133242507268),(270,175934679785520),(274,1008892638194090080),(275,1139511872942538909),(276,6789217066326187851933),(277,8892159398779313856648),(278,279803768576577355116026576904),(279,1080968925809049744),(289,837769598330101906),(291,8376937259345317282531798990364709),(292,17181712585),(294,1387141674136010772),(299,3137905),(300,17181368501),(303,472948712273240629038416101524),(304,76169189653278907144962212),(311,76169374120719644240347284),(312,132506319184038),(313,631406246227570903356657623197),(314,9335083926778918805640),(321,139100503318685),(326,106691430237673463931879497),(333,1135011022027194523),(335,1646761),(336,76774980719648479999344782),(338,140200014946463),(339,124258908332187),(344,11363757363134139375652),(348,14020088513050675290157),(349,995412079304810628),(351,819742553490374788),(353,1139514621251829917),(354,851279847053607069),(355,1139514621721690274),(358,15033876636),(359,2576168112700828914875934930878512),(360,77682818994166703393636500),(361,2097335),(363,1783483730783207455),(365,14020088509751603462195),(368,860288145685758111),(369,129359674934286682879205468),(370,20771662175343573903664473109309235260),(372,132503500669054),(374,1153061709319364767),(380,67),(382,131951865233505),(383,254429624301692745369278052441425085073894629449973764),(384,887298196832829572),(385,896305396087570564),(386,950348591616016516),(387,124804368744580),(395,1085493419445952713),(397,120960574890117),(400,1769641),(403,1646776),(404,954875284611965060),(405,1026932878649892996),(406,1144052859925168312),(407,68916741666351189388239046),(412,254429624301692745701585051387654053299846394520059908),(413,54504960150230468946205226830360248326),(420,963883583378350214),(423,14430052499),(426,1646775),(430,1720444885033213983),(431,812120101089538250969568321543),(432,812122821504678280811744927752),(433,117112082825397),(434,12215107681),(444,15053020595190753755202),(446,923326993851793540),(448,932334193106534532),(450,19275996696640531701773554442528407620),(451,986377388634980484),(452,119860593524899),(454,103065612104101949751353417),(466,104465887019167),(468,124826276857160326758129737),(469,12544200349672429617172),(470,115460864954007075964067934),(474,8191295734861366812822),(485,2810153),(487,123314603042287727034376258),(490,13577312605488242302993),(494,125909249663140),(509,981902380739747986),(513,1842030525603495980),(517,56828878317990680503379172961649573910),(528,12617996333166656798742),(531,3383639),(532,4612194980714644938793),(534,1769655),(535,122608969900183),(545,118211795820694),(547,139102651064477),(561,8412395414831426732062),(562,126941712488478997090025498),(567,13490266260),(569,2097365),(571,881506399244266231986032812052),(572,1843381),(583,2515281263158786803703400460992540),(586,117658213949526),(590,9335065929974743187652),(593,9298240002969432326308),(594,7822320306140880773172),(598,1135030266232471708),(599,51180065045998698006471043430981451817),(601,66498779297098099254927508),(604,119688342092277903713206338),(609,1144031963700273247),(617,71335072983983906331623621),(619,69219342056131922356371588),(624,2535568626033715987675235796721724),(635,138554573168781),(638,61150491679154695724429164440912732168),(649,115154169283443240294711316),(663,1720444884563615838),(664,2292182188181463838263381710028846),(665,21103786595463959902475587572682342473),(666,20771662175345689855908208085115224137),(667,1144052860663316666),(674,307042076661112988414421516332),(683,1080994217999302828),(684,1135039063399170220),(685,1135037413527748780),(689,1648379043718479918),(696,1144046262788145326),(698,37783433260371048564957213),(699,13577312604388730724423),(710,1153054011731607725),(712,309512818362206001125778497556),(728,945889557857576023181557948438),(748,140752589496504),(754,309054892208587513470924364779992073607717573655773228),(759,9408969982265559056532),(761,3910970977696532979718),(763,7220847341088565082198787138027581),(764,5192923328738667850969844588347420),(768,564566552341255224669725327508),(770,109961766772808),(771,131951999451233),(785,1720444884026638398),(786,972895730972303496),(788,314470926191642825358326612016),(789,16175079608),(792,8191327264456402288799),(794,140203907596385),(795,77078356079855239423131810),(796,1013410531606823036),(797,19275996696640531701773557191911440404),(800,138553498501149),(807,1751936540138848260),(808,139650795937950),(809,16980385973),(810,114852565098911132782731356),(811,1787965337157812228),(812,1823994134176776196),(813,1842008532686258180),(814,7748447747163028619411),(815,1032479775975951629076266516540),(816,127243722573444371188432916),(817,16980385993),(818,93394131665628081068408852),(819,11843318661460032880688),(820,4686035998007800537158),(821,6789163014883852312721),(822,3350793),(824,1139536614974202029),(825,1139548159443050557),(827,104465954168995),(828,1819524075560099884),(829,98967322140813),(830,1328598175166021636),(833,13614165527149926449160),(834,15369552038),(836,3547433),(837,8264965603269557600352),(838,2150158273491421285300415744196626),(839,1819512527668027438),(840,855785096552300691),(842,9335025395925070807187),(843,19275915537287626663686616996913905672),(846,3481957),(847,1646773),(850,11843278096073809510408),(852,3547457),(853,8191183131675536384150),(854,3252551),(858,34156139297190099395354641),(859,936828446616682629),(860,12349522004),(862,14942340130748496445506),(863,14564114518),(864,1761461),(865,80273342496875),(866,756685010740740136),(867,1026900988382969956),(869,1745065),(870,309521886228262385869476298788),(872,19275996696640531480412628307396861988),(874,2393611563733162676467502080507924),(876,103366375415941),(878,102762421305909871135719444),(880,900800198816596040),(881,15168225319),(882,954843394345042004),(887,3514721),(890,1134987379439861884),(892,8458074323888559693652228924153924),(893,3449189),(894,118759605059717),(896,257522057164172478927826354196),(897,102762974748767778006278212),(898,519972560421519405021911862392804667146284),(899,1783487032539594798),(900,1143994578694602878),(905,3481969),(909,76473302878739515617616004),(910,1080944183911415920),(911,963850593599782998),(912,100065357119620),(913,1008886589873487968),(914,810728206269186100),(916,2535603292888287801877792377241620),(922,8412562077158187901096),(923,855785096552480918),(931,1067469673342738564),(942,896317493198864519),(944,115457101795695841518559319),(949,34155880916661281571020838),(958,14093884498193632993367),(963,846777347407683732),(964,711649014467035166),(971,828761847171096613),(975,5152356029419381379832756267360411),(977,104465887043719),(979,107598382910851808959569961),(981,841837009926003066741935742996),(982,140204712763580),(984,126034354072493372836585513),(985,14020097521897922011165),(987,17114734818),(989,37783101282034714451451940),(991,126033763704625420093005844),(993,68916741666347340694462600),(995,132504440135849),(996,623994323798635236740813848712),(998,138548934582325),(999,123314344747336099095494722),(1001,72544293960510362747117716),(1003,633901773527669423098173825172),(1008,419247152002633912475140212974032112369668),(1015,11363649245956354228265),(1021,887309742778802308),(1028,76171182104325592368906373),(1033,14020088513050473963580),(1040,14020088509751603200059),(1044,9298122900031526633561),(1045,123155906789406),(1046,981901280825409620),(1047,77380587633869427754893516),(1048,93091568209844249846513669),(1049,1076477972109123718),(1051,77075810226508334890238102),(1052,8191327264454925795460),(1053,65969876167093161339265914265216925700),(1054,954849442665644116),(1055,9371972920119111884869),(1057,139650191056927),(1059,1017931176953036934),(1061,824257697989820468),(1069,14563328084),(1072,1144046262788145329),(1078,981902380337037398),(1084,111225861386504544165945392),(1089,828755250706038917),(1094,102770058298490433005068317),(1096,1387137824704405524),(1098,1144034165945630846),(1102,855785096552554646),(1104,14093884498192559169598),(1105,103367511432038939215175702),(1106,779213455781740692),(1107,1720444882952806462),(1108,1144046262788087982),(1109,3416421),(1110,3023205),(1111,2810185),(1112,3416445),(1113,13023964333070359429180),(1114,2535603292888878138225496202870864),(1115,15973376166),(1117,140204712853688),(1118,1144019320726470803),(1119,102762974726247580644745236),(1120,1515572),(1121,1535760461839237140),(1122,3383679),(1123,38388006981251043833643039),(1124,828762948696924319),(1125,15200626083974682902576),(1126,7969952822025367224453),(1127,2535603292889062655211326757535792),(1128,2535603292889062664220725840937040),(1129,14563311688),(1130,14563409992),(1131,118759605198983),(1132,3121473),(1134,17114833112),(1135,1008925072243523680),(1136,3449141),(1137,9408668240539762811030),(1138,702641815212294241),(1139,9408668240540568117398),(1140,3416405),(1142,124258102993065),(1143,124259243991206),(1144,169878707732528),(1145,140751985369269),(1146,3449173),(1148,1387164214124453908),(1149,12415565864),(1150,1153061709319864508),(1151,119687567288493311217205314),(1152,972878686729945221),(1153,13171484235866900856880),(1154,103065206253218178899132484),(1155,9445872508951536042172),(1156,262470492037476332793191841836),(1157,846777897163399315),(1158,1139529467276443805),(1159,1017931726776090792),(1160,3416373),(1161,9445872508949925167261),(1162,31058091870267404045425355146334599523536998932486),(1163,12581201904967103053844),(1164,2352977417163207235219136799080468),(1165,14563328072),(1166,6896583820305423996690734640431124),(1167,19275915559573569796066474858350149652),(1168,130855172759721),(1170,1148522920622260386),(1171,3514709),(1172,217903139613466041255649902612),(1173,17114833080),(1174,17181352105),(1175,101166412488840),(1176,1153060607592603709),(1177,14093884494344469831742),(1178,7969961814929762754695),(1179,1153060609606516829),(1180,1026940575633997924),(1181,972888032779935877),(1182,83021986971678),(1183,12349366422),(1184,128452648465125391567962148),(1186,124252263604263),(1187,37783433305389451108974621),(1188,1148557008368713906),(1189,9372081014208897974367),(1190,75564874335441879278280861),(1191,972888030498160785),(1192,59155108469967490513573168272642949156),(1193,1153061709319880894),(1194,2097241),(1195,118759605043209),(1196,1134976383651840030),(1197,14228594772),(1198,13423288392),(1199,9482765988852080984242),(1200,15167725703),(1201,954873084379930713),(1202,17181368489),(1203,93393799696301145501483044),(1205,1031448573777617060),(1206,9371954918370892693659),(1207,628941247698974383220349649038),(1208,1017933926738911410),(1209,3449175),(1210,38388006855147505152417814),(1211,3449161),(1212,140204713033950),(1213,564567155771016743521914953876),(1214,9298240002969432588484),(1215,76171182140342292813521032),(1216,1153061708313157822),(1218,626453277144609765429198618758),(1220,828762948696719495),(1221,15385147574505182036028),(1222,55617340025844523399823508),(1223,63145550647122476797166260155119534116),(1225,1720444884831887391),(1226,103367843486943064869191750),(1227,76773578771606326192816276),(1228,828762948092854407),(1229,8449437547608159715461),(1230,107598678076773038304157764),(1231,77380661294708645384437919),(1232,1076461478293684399),(1233,1126024165750956215),(1234,15827743316089871466576),(1235,8458349181640630890002733358293074),(1236,3121495),(1237,3514711),(1238,89464348029142593159110694),(1239,89464680070535919931039782),(1241,126035128867289459990429732),(1242,9334881264245931221125),(1243,972878686729674885),(1244,828761849185280148),(1245,1769524),(1246,102762273731957281459183645),(1247,2097204),(1248,14020097521899197399100),(1249,107598124629397786098835497),(1250,1017928977191755954),(1251,309521886043754414385807376404),(1252,1080989267109322861),(1253,972895729361526931),(1254,833265998501306502),(1255,1148555905367113890),(1256,3514697),(1257,2695465),(1258,102762421323925919114084425),(1259,1720444882952626227),(1260,37782326460230224746815508),(1261,549700692219197857197899096214),(1263,77075810226509984157679766),(1264,8117414159882394960005),(1265,1026930678417760325),(1266,12618144956902162473030),(1267,8412562074958963245224),(1268,1148519072331612335),(1269,9482775003198496850098),(1270,103367511432038389325045782),(1271,981897982156111924),(1272,3547445),(1273,100617461989524),(1274,15973785798),(1275,140204712902846),(1276,314474553079768617940953825316),(1277,37783322674486047780020244),(1279,1080989261941514281),(1280,262470492037476336092599304198),(1281,812122821652252239999162458182),(1282,1157550457016516708),(1283,141295700902000),(1284,138549807865980),(1285,8264956578477043122272),(1286,10920981453922841731110),(1287,14497013929),(1288,77380587633858430155210914),(1289,3481929),(1290,99438428704291852191825940),(1291,8117414155483744444549),(1292,103366375415972),(1293,14093884491595489370191),(1294,1139536614974136484),(1295,6896586310089920511056635331493908),(1296,1720444882952634419),(1297,841834289141892124979080306756),(1298,3481897),(1299,9298185943824139460677),(1300,6937076842015235608097232731701335),(1301,14430052536),(1302,7748194942241508022846698342170668),(1303,125355601207437),(1304,99437875234398051556966408),(1305,812122821762973238486863740936),(1306,15975348768584749056008),(1307,14295834808),(1308,1031448573777313925),(1309,14020088513050675347509),(1310,9408965508355497320607),(1311,89464237222577360865640456),(1312,7674638263315883761806),(1313,14020088509750529458227),(1314,15790975927630359339028),(1316,1744948),(1317,1080994217999302821),(1318,1020096748252196126182215327814),(1319,1761449),(1320,13577880060690827116592),(1321,1761463),(1322,8707894651362471149736),(1323,1657386792460812336),(1324,14093884494345342246999),(1325,1153060605445120093),(1326,59545574077252983581696132),(1327,9335025395928627847325),(1328,23576710133423741717233668),(1329,2341916595716149644325083905222889360887269527234044870700),(1330,2576128491667288936085707345477676),(1331,13577871053491706593360),(1332,122060220833993),(1333,8707894651363075195048),(1334,945882908765622199109019992111),(1335,12544348973408136634435),(1336,13134604256868827963428),(1337,209461126332464),(1338,107598678058756989990314020),(1339,108312969494662),(1340,12416516136),(1341,140203907399846),(1342,7748501970111999375172974651818078),(1343,13134604256868827963460),(1344,1837530228068040750),(1345,132506319249583),(1346,67706598221993563254718560),(1347,9261292448533922095272),(1348,68916741670855888258367620),(1349,76473450452709699627679912),(1350,1157541660789178452),(1351,8892299018614703702167),(1352,140204713017532),(1353,9408965499558397796542),(1354,103366442524835),(1355,972895731106103431),(1356,1080983771162443888),(1357,139104395649193),(1358,1017922379652071558),(1359,13023815695588877959188),(1360,594278926931101696093542547592),(1361,972891882211819653),(1362,7969952822025031950483),(1363,9335137994716076212392),(1364,14093884498194169970782),(1365,1507417),(1366,17114734808),(1367,17181614281),(1368,1144046262788169902),(1369,1071957878666215574),(1372,17114710242),(1373,15301640264),(1374,139103322169528),(1375,17114603704),(1376,75566202636138020875944082),(1377,16980385976),(1378,9445872513900143747292),(1379,15680241429891131244592),(1380,7727885293725235147024144244703252),(1381,1843384),(1382,7268773850052505419816),(1383,7969822202791223001223),(1384,130857253134505),(1385,7785431311700773118084),(1386,972878685253279879),(1387,118759605043335),(1388,68915560935102388437680260),(1389,1085493419445756077),(1390,77380661434355418943291554),(1391,100617260753055),(1392,16980517048),(1393,15839568036),(1394,17114734776),(1395,828748653166469253),(1396,15839568068),(1397,125907370434695),(1398,1031425482019979399),(1399,15973785697),(1400,15368839265),(1401,2150158272886700134584118252052486),(1402,14130714927699797540944),(1404,137454323122354),(1405,563012082606710825),(1406,544758000333941088814342766726),(1407,2097353),(1408,125907370434729),(1409,130857052004553),(1411,1387155418031472669),(1412,8449626707038980866180),(1413,7969898764534040150164),(1414,9335178530960543547549),(1415,972885833756622981),(1416,2097333),(1417,972895731106570390),(1418,103366241173652),(1419,828755250236260497),(1420,75566313316602463133253778),(1421,17114603736),(1422,16175079639),(1423,69219342056134121580953732),(1424,71637304344289428509073540),(1425,13288915055),(1426,8707894651363075236021),(1427,2576145827361938038853907807453232),(1428,15369535652),(1429,123709890953425),(1430,13577312605488242360361),(1431,111225344864159682557190192),(1432,1031442525658202280),(1433,16980517080),(1435,10921224649951651635208),(1436,999919528296767638),(1437,828762948696875158),(1438,828762948092739731),(1439,8449559153044570308740),(1440,1745079),(1441,828762948092854408),(1442,77078245444448234050519202),(1443,14093884489946423287870),(1444,125907236102277),(1445,11364000557514084491284),(1446,1008926177124515936),(1449,972864940619661447),(1450,828761849185280133),(1451,138551150149807),(1452,17614319690375003757757909580850020358),(1453,812120101421584155593287475268),(1454,93091568209844249846685716),(1457,37782178881774036315447325),(1458,1067474069576982676),(1459,619027450555899340452879679642),(1460,13577312604388730732585),(1461,1067476821644869837),(1462,2150158272886700121074969509773318),(1463,309519165702428380786294431785),(1465,107598124516805045628854313),(1466,14093884498192760496190),(1468,124258102993031),(1469,126034796753829742013726788),(1470,13614134027244725272656),(1471,954875284611965077),(1472,1387137825308483604),(1473,65289336793000773199921286),(1474,123315119627687931564097602),(1476,855785096552554662),(1478,968388282584449169),(1479,67798375979971741657494453086925111358),(1480,119860593524918),(1482,1085493419445690537),(1483,981897982156013608),(1484,14020088509751603462197),(1485,940927521757207821935511511076),(1486,101167217795220),(1487,881451091183207301929778053156),(1488,125907236200617),(1489,1085469776657326242),(1490,3136185199805092503558),(1491,1139503068191457308),(1492,981897982155915292),(1493,107600485893723258083909730),(1494,6896583826351602643785720326144030),(1495,828762948898201750),(1496,891813893571420310),(1498,828755250840240263),(1499,8264965591174996852832),(1500,7305734904839322779780),(1501,9372026979261384868009),(1502,101165137199125),(1503,111225861386506744799559727),(1504,828762948092846230),(1505,1387143323403452436),(1514,9372026977613191168166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1465659,get4 s1465659 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1465659 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d1a2cac5c70c75 0x1756287850d0062 0x7622efc63f1259 0x98c134823902ee) (w 0x36c3924177858a 0x124c25080168bc3 0x128648284008927 0x128449385a505c5)) (q (w 0xb8e29d85c30802 0x17e034805f0fed 0x18ee1d486b116b5 0x2bbc574855d14cd) (w 0x17e147805e8d5f 0x1a12378c32912f9 0xb0a38ac1910662 0x17c3fb472b8ada))) (q (q (w 0x249c4ea405f80d2 0x128618684a080d3 0x6523a3cae51135 0x8f445b83b91746) (w 0x6560ce8b3b1762 0x5d43f082dd14d9 0x1b4c4f8824d11f2 0x101c3df86a30e72)) (q (w 0x2bc17f47af8b96 0x101c27f8577066a 0x23d437d8713084a 0x1c9c396872f084e) (w 0x172c366881302ea 0x14ec2708489061a 0xcd419c417587d2 0x249c38784250aee)))) (q (q (q (w 0x1bdc37f88ab084e 0x165427f80af0166 0x138424481750b4a 0x14ec2e583e9061a) (w 0xbfe06d871c82eb 0x107a10bc217177d 0x1f845328909066e 0x8ce1288233042e)) (q (w 0x66a04cc0e10131 0x91c3644337833a 0x91e2e58407123e 0x211a19cc8e10e21) (w 0x1b3627c84ff833a 0x2b2a3f0cb010096 0x1dfc19b489f8526 0x22e63ec83368eff))) (q (q (w 0xafa46dc289066d 0x25d43c842bf81c2 0x228a475c87f11c3 0x173447bc9c11352) (w 0x120c261814f0f3a 0x23ae1f4841d11d6 0xfa440e814b104d 0x52e24182b70b96)) (q (w 0x23de24184bd11ed 0x23e615b85cb104e 0x23e4482c5cd104d 0x190c47580e31036) (w 0x35c02f82b70b96 0x248e14f885091f3 0x17c17c82b702ea 0x2d0c37d8baa9287))))) (q (q (q (q (w 0x16742cf88130e5a 0x21ec032853b1286 0xadc2e588750e46 0x102a391c29300be) (w 0x1e2c393845f084e 0x5d40328b990612 0x1e643c4853b05c6 0x172c1f4814f0f26)) (q (w 0x120c17c805f056e 0x14ec5d58b4285c7 0x1e4c2fe872d0df6 0x53c3cc878900ca) (w 0x120c171859d0b3e 0x38c07380dd0e46 0xa4c02f82b70b96 0x2052171c8f901ae))) (q (q (w 0x11be056840b88de 0x2e6439688f5080a 0xbe4411853b02ea 0x17c2e582b70906) (w 0x5d606b881d07d2 0x2724172846f13f5 0x120c0ba859d103a 0xfa447c82e31036)) (q (w 0x17c15b889f0b96 0x10743e0833682eb 0x23dc45c42e38526 0xadc149841d05c6) (w 0x173445c42e58b96 0x2e94330446f883a 0x53c4e0803d0e5a 0xadc2e583e90cd2)))) (q (q (q (w 0x107445c46618906 0xb9417186610526 0xb96149805f08de 0x1bc08880ad13b1) (w 0xa4c15b885908be 0x198633088f68223 0xadc2e5814b0222 0x206c482848300be)) (q (w 0x4460ba889f05ca 0x2cec13e862f116d 0xb96149814b833a 0x1382391c6b31405) (w 0x17c15b83e91392 0x2c5c3a744e18906 0x1e2422f8b0a8f13 0x23d420280ad02aa))) (q (q (w 0x208c29d8b990e5a 0xa4c02f85cb07d2 0x206c40e84e10906 0x5d4088864305ca) (w 0x172c3304111913e 0x38c0924175856e 0x19863ae830289c3 0x21f420e84e1066d)) (q (w 0xa4c08887d5113e 0x1e24270814a8f13 0xa4c088889f10fa 0x2d6c45788a28f13) (w 0x432b87cf11fe 0x204e24080af0166 0x44608887891049 0x10743c4c29f0fc1)))))) (q (q (q (q (q (w 0xb8a47cc1111173 0x227c14488f90296 0x19343ec819485c7 0xa7c0a58289083a) (w 0x227c08888b90512 0xb8e02f82e302ea 0x22e4171814b08dd 0x206a171c1110512)) (q (w 0x2bba237c2e3113e 0x1940c081c50b12 0x23ac07080db0e12 0x23ae14980d70c9a) (w 0x36c53b837d12f9 0x1f240c0878501c2 0x175c080892f09f2 0x227c14988eb0c86))) (q (q (w 0x23dc0a782e30222 0x172c06b846f056e 0x6043e448eb80be 0xa4c27c818180ca) (w 0x209c3c282bf0c86 0x4440a788eb0b9a 0x209a3e4c46f05c6 0x46458c417582ea)) (q (w 0xd940a180a7023a 0x18b4313862f11d7 0xff40a9876915de 0x17c0ba8245083a) (w 0x18bc475876882eb 0x2bbc2ba862d0c4e 0x173414f8827102a 0x10741fe81750b3a)))) (q (q (q (w 0x11bc3e4805f048a 0xcda0bac11105c6 0x44420e88b90296 0x44614481750faa) (w 0xb8e1848b7b0e71 0x4460ba81111049 0x44421d843d1245 0x157c4844111913e)) (q (w 0x122423f890882eb 0x11fe5e0833688df 0xf7c1944575883a 0x1f2608e812e87bf) (w 0x78a45cc2eb0749 0x5940df41118222 0xdac0e141bf82c6 0x20521b5c19d11da))) (q (q (w 0x264a2ecc81b0bb2 0x22ac39f85030b4a 0x2d0c36b89ab02d6 0xc3406b810113da) (w 0xcc459148eb8992 0x280c19a891491ef 0x285451948f996b6 0x199e33382f691ff)) (q (w 0x1eba482c31116b1 0x24142d685a9048e 0x3642024247846a 0x196433c40d9880e) (w 0x147e1a4851e8f5f 0xcda482c0010f9d 0x1f0420e894381c6 0x1b3443a49698512))))) (q (q (q (q (w 0xcdc2eb88eb01ce 0x25a414f879110a2 0x17343e085cb083a 0x18fc02f828910fe) (w 0x192440d81110c92 0x250c26143378222 0x209c14487d9083a 0x44419b84bd0c7e)) (q (w 0x208c4a1879891d7 0x11fa4a1c41d0fa2 0x25a620e847f81c6 0x2324c1c1110c7e) (w 0x261e15f81d508f6 0x18fc149814f1285 0x250e19b81110c8e 0xc3450183351025))) (q (q (w 0xfa43c58bad07a2 0x1e24085481389f6 0x1d14409806b0f26 0xbe420e8983053e) (w 0x1b5c474805f015a 0x53c0aa86db1426 0x23ac2e688a31286 0x2c5a3a2c293066e)) (q (w 0x1d34205806b130e 0x1d143d487690f0a 0x2c405681110526 0x109c373815500be) (w 0x17344518943029e 0xd6a205c33711d6 0xa4c4b44745866a 0x1dfe20e877e9027)))) (q (q (q (w 0x204e14980d71026 0xa4c4098b170e99 0x53c0aa80d7015a 0x102c19b81110c7e) (w 0xc343c487928817 0x1e26071841d0f16 0xa7c3c4847f0efd 0x23223fc289083a)) (q (w 0x1ac3d482bf018a 0x278c1e886ae811b 0xa4c04681bd102a 0x11fc3b487850e9a) (w 0x18fc4a18155029e 0x1b54242847b0222 0xc2436d8713066e 0x228c36b88e9080e))) (q (q (w 0x172c1f485cd11d6 0x15d2046c40b00be 0x102e08882890c7e 0x35c58b81550e99) (w 0x218223fc3370526 0x63c5778685068a 0x67c0e181c103be 0x11fc05c81070e42)) (q (w 0x1da414988830bae 0x17c12281530816 0xcdc08886470c7e 0x236a046c08d01ae) (w 0x38c205418f81c6 0xcdc413814f0f3a 0x236088863f011a 0x123a088c3091651))))))) (q (q (q (q (q (q (w 0x1ac41ad8401079a 0x2340f1419f8d92 0xcde46a85d0811b 0x23a450987451229) (w 0xc341f486d70db6 0x11fe0b58a1e8817 0x172c0b8830d1231 0x15d648b8404890b)) (q (w 0x1e9a357c3270ed9 0x11ec1ff86170a72 0xedc1d784f28e8b 0xef41df82a08eff) (w 0x25bc34247898ade 0x15c4105820f0422 0x218657f88149027 0x752146c28d09d5))) (q (q (w 0x447487cf0dd2 0x102c4ca8335122a 0xc341f483d10c76 0xfa41c684049107) (w 0x247c2d68484871b 0x14ce1f48532890b 0x2a723c4c7891025 0x29dc28548139066)) (q (w 0x276c08c8553143a 0x15bc1df83bd0282 0x1a12419c0e309f2 0x20cc2b883490416) (w 0x9f417388a89067 0x38c41981a515d6 0x107c38a81b085cf 0x1a4c34c8427144a)))) (q (q (q (w 0x5c418684848363 0x1a7423b44858b96 0x1c5636986cf13e2 0x11ec30580030801) (w 0x165618685948007 0x1f8a419c5670a39 0x12f443d48eb88be 0xc4e1898a60922f)) (q (w 0x142c015860b0269 0x15dc50049198a1e 0xc7406289189287 0x142c38d850e9233) (w 0xc740c4850e8e37 0x126024851a92d3 0x1462497c06f125d 0xc745a449838ada))) (q (q (w 0x261e37484ea863b 0x22ac2028a5b08ed 0x11de2e5891111d2 0x23a4c8cbd50a35) (w 0x4c37049a98102 0x12124d8c017001a 0xcf441944858a4a 0x7640db89829067)) (q (w 0x260e24c8612836f 0x15a42b3838903b1 0x16cc2f485eb0042 0x22522a6c54d0a9e) (w 0x174a2a7c5650ace 0x29ea2b4caff12ba 0xda62c6826b06d2 0x2c0a2c6c6470ad1))))) (q (q (q (q (w 0x288412949c98ace 0x164e0ef859293bb 0x2ba452a850d06da 0x174426984f906db) (w 0x134e55384f915d2 0x164e52a85930a19 0x27ee52a81df0a19 0x157436488c50c39)) (q (w 0x23ae47585d093fb 0x1b42269c54709a5 0xb4a368c5cb02e2 0x121440e4a158c8e) (w 0x14943684a1f87d2 0x14e42a689370da3 0x153c010454d8c8e 0x1dec2d985e91226))) (q (q (w 0x20742a688fd0c22 0x287c058864707d2 0xd7c40f89148a9f 0x1bfc359892716b6) (w 0x5c418685070f62 0x172c40883e90a4a 0x6642d6824e8a0f 0x196c36987cf13e2)) (q (w 0x1acc5ad835f122a 0xc3428387b10a52 0x20441f4852502e2 0x207405780b30b96) (w 0x153c283ca1f0556 0x27544fe80208a9f 0x184423d85b30bb6 0xfa4323854d0c2e)))) (q (q (q (w 0x153c40e84bd0b9a 0x163450a87f70a0e 0x17ac54181d88a0f 0x11ec368454d8b66) (w 0x179c54886130a72 0x206c323808a8a9f 0xff42698507142a 0x28543ee45078c8e)) (q (w 0xd7c48a45078a0e 0xfa44e8892716b6 0x1c522c6c30d0a4a 0x2264444865b8a46) (w 0x2a6432d893891fb 0x196e47e89790ad6 0x16cc506833d0dc5 0x22644448859112a))) (q (q (w 0x196c29c8a910c22 0x214232dc6d30d12 0x196c25e889595fe 0x109c1f4841f096a) (w 0x2bfc42c49138d92 0x14141d08312922b 0x148c2d682351532 0x1a740b887150aea)) (q (w 0xbec2e584050d9e 0xc4e57f8852846b 0x24545488539046a 0x196c25a86d5007a) (w 0x172c1f484051226 0x148c48b86d48a0b 0x101411a8715007a 0x275a11ac5cb07d2)))))) (q (q (q (q (q (w 0x101436488c5097a 0x1b8c506465b87d2 0x18442d9865b10f6 0x9342ba82350a72) (w 0x1b4c4f8868902e2 0xcc42e583e9080a 0x101448985050626 0x1b8211ac5cb07d2)) (q (w 0x3400b801315fe 0x184657f86048a0b 0x184436ac8d511bd 0x24542b5897909b2) (w 0xdc02c49138bea 0x5543448a0d036a 0x5c417c841f0dbe 0x166291821f097a))) (q (q (w 0xf44d783cb0845 0x87c02c8a61007e 0x215201fc4bd05f2 0xfc44a405995fe) (w 0xe84489831300b2 0xfa405980af0a0a 0x9340b883128797 0x8d436982ab13e2)) (q (w 0x172c1f483cb080a 0x93432d8574846b 0xfa420286d313e2 0x7c409643cb8b96) (w 0x1264254823483e3 0x23f22bac50708f6 0x196e30b87ad0a72 0x1f14444872b15b9)))) (q (q (q (w 0xb2c1268171103a 0x17a411a472b8556 0x27c439586130cb6 0x172c1f484050da6) (w 0xf2c291887a846b 0xfa420281710e2a 0x24c4126465b8b96 0x8d418981710cb6)) (q (w 0xfa420286d313e2 0x1c3c52842358b96 0x87c29184770042 0x16cc2f3889910fe) (w 0x196e30b86130a72 0x16429184e916d1 0x24542f3860f0a72 0x1cac34c87130daa))) (q (q (w 0xc4c2fa83e90cb6 0x265452b89428cb7 0x1a0436b870f0072 0x16410f852308ee) (w 0xfa4240847d05f2 0x185c19b853902e2 0x28042748878866f 0x16401e821f0a46)) (q (w 0x11f44ca88a30a5e 0xc4444a83e9097a 0x1c4c49382f9080e 0x1a6434d8427118a) (w 0xcdc155824d0d26 0xcde2e583e902e2 0x141c11a865b0626 0x176c16742358aea))))) (q (q (q (q (w 0xb3e30b86130a72 0x25e426e813d025d 0x5a4560413d92a6 0x15b4161801502ce) (w 0x20bc1bf839f027a 0x24542f386130c1e 0x2b420e83fd1226 0x1a242138038827b)) (q (w 0x157c01f44778002 0x2cc1f484bd059e 0xb3e291821f015e 0xf242af8b7d0af9) (w 0x12f4291821f007e 0xe45d288a2807f 0xffc3d886810dae 0xb3c155814f007e))) (q (q (w 0x148c09e8895097a 0xfa4189805902e2 0x15d411a80af0166 0x1364308413d8a0e) (w 0x141211ac56b12f2 0x93a167c4990952 0x183c155853912ce 0x179c11a82cf0c26)) (q (w 0xc4c48a81710a46 0x173402c86d50b96 0x17d409e85a30b3e 0x14e438a40598a0e) (w 0x1ddc3bd85231522 0x5c412682ab056a 0x4f607c86d313e2 0x26f411acaff0ed9)))) (q (q (q (w 0xfa409e85f50daa 0x1dcc4f88890827b 0xfa420283cb0da6 0x11ec19b42cf8b96) (w 0xc4c2e68171059e 0x4f602c8507027a 0x16409e80b10469 0x9240ac881480b3)) (q (w 0x26a202cc8eb00b2 0x2ac40ec857100ee 0x21640ee8326827b 0xb8439b41598c7e) (w 0x14bc0dc8a70846b 0x21541aa88228373 0x15f42af8a00859f 0x289438989950072))) (q (q (w 0xc4e3498699084e 0x2e43e183410e41 0x1cc15f4337818a 0x1b419b810d026a) (w 0xcde15581550e9a 0x173412684e90625 0xc4e2918171043e 0xd543c2845f066d)) (q (w 0xc4c0a7847b07fa 0x148c0dc848108fa 0xf2c2e585cd097a 0xfa417c82cf02e2) (w 0x9ec09e88b6866f 0x2e437081a500b6 0x73403b8135018a 0xa2c07182350392)))))))) (q (q (q (q (q (q (q (w 0x1ed440a878b0e9e 0xc4c1558155066e 0x11f40a7847b0c7e 0x148c0dc83cb0902) (w 0x172c2e684bd02e2 0x4f61f482f9059e 0xc4e14580e30225 0x283209ec13d1575)) (q (w 0x9ec3a081910d12 0x206a19bc5b714fa 0x4f41e4c85106aa 0x1da209ec64902b2) (w 0xf2e0a9876d06aa 0x1e443aa806d0625 0x206c0a4815111aa 0x4f41e588510ee6))) (q (q (w 0x4f602c86490a0e 0x108c2af8ac70db5 0x45d287cf079e 0x12f42e682f907d2) (w 0x1b5c01c43cb88fa 0x25cc01c43cf8d02 0xe63a0873b0d12 0xe430e856102e9)) (q (w 0x140c15982ad0b4a 0xf2c1e788ab0f62 0xffc240847d029e 0x5c40dc821f07d2) (w 0x12f42e585cd0a46 0xfa401f817585f2 0xfe2e680af0166 0xb3c01f86490791)))) (q (q (q (w 0x141c09e81591576 0xd543f1403f80b2 0x7e201fc03f0fba 0x15a202cc4b5097e) (w 0x12a4307413d82b2 0x73417741598aa2 0xb2c27c8a548373 0x1e2457741f98c1a)) (q (w 0xd94177c2bf059f 0x186420e84f91232 0xd543b481f90c92 0xb9c30241f982a6) (w 0x1ed430c841d15de 0x20540a9876d0516 0xe2c2a241f983f2 0xf221c5cb2d0af2))) (q (q (w 0x4f42b4864903f2 0xc9a01fc507007e 0x44a09ec7fd1182 0x4f20fcc93b1096) (w 0xb4c411403f807e 0x1cac49b88be827b 0x1c6438789f111d2 0x269434d43cb8b96)) (q (w 0x2a44307872b08f6 0x179c1e5857f0a72 0xfa424288890eea 0xf440a9821f0a4e) (w 0x1c6c00388128797 0x1c3c47484070612 0x2bbc169855d165a 0xfa420e83cb09f2))))) (q (q (q (q (w 0xf4429385cb0696 0x19f40c943cb827a 0x28340da81f500a6 0x5c42c686870e2e) (w 0x2cc444889303eb 0xf4429382f9015e 0x295c48244dd843e 0x1c3c1af8b5b09d6)) (q (w 0xaac3d886b30dd2 0xbe41f4830d0a9e 0x13a610f83d10a4e 0x1f5c176c2ed0585) (w 0x13ac0a7847b0f26 0x8744a945058f8a 0x15f429c855d1522 0x1bb435487130afe))) (q (q (w 0x13a43ba85050de6 0x149c05880ad09ba 0x1f3a10ec21f07a2 0xd7c5ad8001103e) (w 0x25dc37784eb07fe 0x157459687110e2e 0xbe410e8aef05a6 0xf2c09e83d10a4e)) (q (w 0x226402c8822827b 0x174c081878880b3 0x130c2e88aef05a6 0x22fa10ec4e51112) (w 0x2cb438788e909ce 0x121410e89790aba 0x12d42e583e9083a 0xf2e02c83d10a4e)))) (q (q (q (w 0x107426e84fb0439 0x267a10ec3cb00b2 0x1f2c44087950aa6 0x2a440da805316da) (w 0xaac12589d50802 0x1a2447482f709ce 0x2cb438c870f0d52 0x27dc2ae856d05aa)) (q (w 0x2bc17c821d12f2 0x12d42e583e90796 0x149c25f84b70976 0x4f402c821f07a2) (w 0x1e04176861280b3 0x1e84275814f08f6 0xc3447c413d8bce 0x23a41e883e90a42))) (q (q (w 0x87637589770dd2 0x15b45cb82c31305 0x1fac57781590ad6 0x1e843f6813d043a) (w 0x54c3b285e70fbe 0x15ac5cb413d87a2 0xb0c50887ad0932 0x12d44bc89f7041e)) (q (w 0x179c0a98765027a 0x1643d087f10fea 0x4f6169881a80b3 0x16602c85d108ba) (w 0x20741d289f11695 0x199c5b482d50e32 0x183c30985390556 0x53c3c9847b07a2)))))) (q (q (q (q (q (w 0x12142e5838d043e 0x14e45b4415987d2 0xb0c39e86170e26 0xa2c07188c914fa) (w 0x1e4c0ac881d0b6e 0xe341e8847b029e 0x172c4ff87c5110a 0x12f41f484850b9a)) (q (w 0x40c167836482b3 0x10742e885d305a6 0x5643ba41038c32 0x54c1f484850206) (w 0xea45c0890882b3 0x2e041c5421d93e2 0x1b4c36789f10e26 0x56409e424b843e))) (q (q (w 0xd220acc08b00b2 0x15c428c8517034a 0x1aa430d82f685db 0xe2e10f86d30496) (w 0xaac51683a10bf1 0x16b42d2824f02e6 0x1cfc34d86ff0a06 0x22140b8830d0b1a)) (q (w 0x21ec25e810313fe 0x2b42e685cb1116 0x14ca0b9c2f90162 0x2e944f6417582ea) (w 0x1b9c19a8427029e 0x17341f481d501ee 0x22bc4ca40f7897a 0xde4000833506be)))) (q (q (q (w 0xffc240847d0c76 0xfa40ba888101ee 0x11920eac52705f2 0xde433a8117098a) (w 0x264c0008657055a 0x27c446283cf049e 0x14f42d685a50742 0x1b4c36488e911ea)) (q (w 0x27543688199169a 0xfa423d84a90932 0x2cc05885cd0b96 0x21dc29382f9015e) (w 0x75443a830d02e2 0x14f416b8b8e822f 0x432b8ba50a7e 0xf3c20f89ed0f4e))) (q (q (w 0x23a421388c50d3a 0x17341f486c90d9e 0x2cc18681710a4e 0x29320ccc0af05f2) (w 0xb5e19983c70752 0x22ac3d882ab0e89 0x27b402880288743 0xe8434086d7036a)) (q (w 0x206c145819913aa 0x149c05685cd07d2 0xc340b88877043e 0x8d2014c1d510ea) (w 0xb2c14583a181c6 0x13243c887d71036 0x7543e081170052 0x4f2014c173015a))))) (q (q (q (q (w 0x5d43ba41038206 0x40c01487730eee 0x22c02c81590162 0x27c441880568053) (w 0xd4369866d048e 0x101c0aa87cf13da 0xc3416b840b11fe 0x12f42e683e90a42)) (q (w 0x172c1c6847d07a2 0xa416987dc80af 0x16629088828053 0x143c30680c513c1) (w 0xc1848ae90e36 0x2cb438788e9080e 0xfa427c8aef0aba 0x192443f85f5140e))) (q (q (w 0xfa424288890c7e 0x54c3bd85270b96 0x21fc2fa8a0707a2 0x2bca081c63f0c92) (w 0x120423e835f16b6 0x14c1b0413d87fe 0x12ec25b8b6d0d1a 0x1bbc09e840109d6)) (q (w 0x1c4438b88e912ee 0x149c2e583e90e1e 0x13720acc0af07a2 0x564597855d15de) (w 0x224c293821f0206 0x17d4503887f1092 0xb9a081c63f0c92 0x107441181738516)))) (q (q (q (w 0x75643d8aef0fa2 0x169412782f30c41 0x1a6c37f85030b5a 0x5c4186858d0e7e) (w 0x1e640ea89ff110a 0x12f40a98777029e 0xd2c445884110f6 0x173431f86490b96)) (q (w 0x8720eac0290206 0x1c6438682d905ba 0x87c2938b2f0c52 0x199a10ec3d1097a) (w 0x8d40ed85450cf2 0x1a3c40e828b01c6 0x8742b0855f0d7a 0x22043e2814f0f26))) (q (q (w 0xf4410f85270bea 0x172c1c6848108fa 0x91e1f4848505f2 0x87438688c50a5d) (w 0x87c29385cd165e 0x2bbc123421d897a 0x120423e821d0aba 0x87617c85cb071a)) (q (w 0x23141d48a5901b1 0xfa4387870d11d2 0x28d436940d98b9a 0x5ac04b840700a2) (w 0x29544fd80770612 0x14e43aa8ae90a1a 0x2cb42bc83d50786 0x17d41f4812701b2))))))) (q (q (q (q (q (q (w 0x21dc41a821f0a4e 0x296448440d989f2 0x23141d48b810616 0xb6416e89f10f7e) (w 0x18a438c870f0e1a 0x87c29385cd0afa 0x5ac0d8824c848f 0x13e418483570a1e)) (q (w 0x92c39c8a588363 0xf1c0d884070f7e 0x17342e585f5048e 0x6c61f484850a4e) (w 0x5ac2bc83390499 0xc24574850f0a72 0x131c262824b080e 0x3643b982b50362))) (q (q (w 0x87c29385cb0bea 0x21d427c8877106a 0x3661f48485043a 0x1a24474847f0359) (w 0x28720d6c6df0dae 0xe0415089db030e 0x5044b78119040e 0xeec1db804d0f82)) (q (w 0x151411941b18f22 0x1c4c245830f1702 0x1a9c45f84071222 0xad417b838b0d46) (w 0x186c06b81b10ee6 0x107c21284c9098a 0x1341a48191035a 0x157c28b85190662)))) (q (q (q (w 0x107427c80d90aba 0x18fc2e5834b0bea 0x20d410f85270b9a 0x40c10e887510ee) (w 0x3661f484850c92 0xb840ec823d0749 0x1ac40b68476835b 0x157c2a283790d76)) (q (w 0x15fc240847d027a 0xfa40ac80f7165a 0x87c29385cd0bea 0x3de0ba83d105f2) (w 0x3dc297825714ad 0x87c29385cd097a 0x14f44818a7481ef 0x107c1a98b2c827b))) (q (q (w 0x1a244b98713036a 0x29643a0873b0e7a 0x149c2e6813d091e 0x22b45b4413d843e) (w 0x149c29e83cd14ea 0x38c4c9879082b3 0x185432c83370072 0x21dc2e682ab0d1e)) (q (w 0x1ebc17b403982e2 0xe43d886a3079e 0x87c2e685390a7e 0x2e9201cc17110ee) (w 0x23141e789ed1326 0x1e9c37b88ab084e 0x56424785e30072 0x2754145813d0ac2))))) (q (q (q (q (w 0x17d41f481991036 0x2cc29385cd0b96 0x5c443b82f9015e 0x13ec08b82d7061a) (w 0xe605880f70ee6 0x1dc03d896100e1 0x2d9430a81350b66 0x2ef435582350586)) (q (w 0x1e4440d828b01c6 0x45c01c84b50992 0x1f04056834b09f6 0x192405880f70ee6) (w 0xea42af88ca8073 0x76c52a4071878e 0x15e41e685390a8a 0x1ee10f8527165a))) (q (q (w 0x188c19a82df1749 0x109c462841f13da 0x17d41f4807b0e1a 0x87c03882f90b9a) (w 0x14c5b641178a4e 0x109c344819f0366 0xcc40c8841f0dbe 0x45c2ae85170a32)) (q (w 0x17342e585f507d2 0x3dc17c80af0162 0x13e4293821f00e2 0xd4c59b8684822f) (w 0x1c4c20f8b2d0662 0x1cec39e868912e6 0x149c2e68a590e82 0x38c0d8413d843e)))) (q (q (q (w 0x1cfc4c9881b0f22 0x13420f83491356 0x157428b85190662 0x13e408b85e3027a) (w 0x17341a583e9083a 0x21d4058877310ee 0xfa40ab411781ee 0x1aa417c80b10b9a)) (q (w 0x1c3421387190d12 0x145c0b9881a827b 0x1e443e0841d0662 0xd6a0abc4f90992) (w 0x4f41858157079a 0x13e403d871112ee 0x21dc17c834b0bea 0x1c443a80b10ee6))) (q (q (w 0x13142648527043e 0x36407b8039022e 0x40c324863f03aa 0x38c40d407b8052) (w 0x146402683490362 0x13e403d855d0a2e 0x21d408b84c90f22 0x2c407b87730072)) (q (w 0x107408181d501b2 0xa431f86490696 0x1e040b987dc8073 0x2bbc3b287a1083a) (w 0x1ee3f5814f0fd2 0x1f7c3f6834b00ae 0x1fa431f87f502a6 0xe43f880290c92)))))) (q (q (q (q (q (w 0x15c02c807a80af 0x1fc43fa87e902a6 0x18fc01c87ed0fbe 0xa61a580290c92) (w 0xe627d85c71239 0xa4407863f137d 0x298a02bc507007e 0x2da42b0853f0cf2)) (q (w 0x231438986e9165e 0x1b2436788e90d7a 0x14cc01c848108fa 0x1c42e687f9100e) (w 0xf4425e821f0a4e 0x54c17387668073 0x53c3c187f71182 0x107401c880515de))) (q (q (w 0x202c30c87a50696 0x1fdc46083a08073 0x179435840598f4a 0x76c02886791466) (w 0x230402c80e30216 0x17343fc88070fee 0x274c5194059897a 0x6e00d801d00f7)) (q (w 0x120423e86bd00b1 0x201c1f4830d0a66 0x2b429380710ff2 0x16610f814f0f06) (w 0x26544f683350009 0x1c343448427003a 0x2bbc2ae8b2f0e32 0xe40a78059100a)))) (q (q (q (w 0x149c25e85cd043e 0x22a00ec3e91016 0x1f6c00e88030c92 0x141c01f80570052) (w 0xa60b6824e803b 0x93201cc0c5142d 0x11d41fd403f91e2 0x288412840578152)) (q (w 0x1a8435188c51222 0x15c154405985ee 0x147a038c23d1346 0x20e04280830422) (w 0x2eba042c0c91079 0x38c15f40a98502 0x3de143899881b3 0x6f2081c5cd14b1))) (q (q (w 0x10fc5ad41178526 0x2d617c80b4827b 0x9ca0abc5c1173d 0x171451d4159858a) (w 0x5ce2e28b9882db 0x5da0bac5c10ca9 0x2e744c64177973a 0x67e2e1865e8333)) (q (w 0x2d8a0d8c48d0b21 0x133431841bd887a 0x81e17d8a0083ab 0x20a10ec5290a61) (w 0x2e744cb40838412 0x91e2e3891e8467 0x97a125c5b714f9 0x6740984251973a))))) (q (q (q (q (w 0x95e2978a2c8263 0x155a12fc2c91215 0xe64195836f032e 0x2a5411c81d9082a) (w 0x2bf400381eb031a 0x18542de84190a12 0x9a425382630b6e 0x7520cbc2c901aa)) (q (w 0x2e40f641d58896 0x4a602d812883db 0x1e8c13d80f305e1 0x279c38481c9034a) (w 0x26d411b87350c6e 0xa141648a9504be 0x24ac57687088473 0xa144da825f0472))) (q (q (w 0x54c43f4239846e 0x96449586490ef6 0x8e600e8239050a 0x97e413863f1621) (w 0x97a134c30d0db9 0x1aba11cc01d0472 0x97e142828302a6 0xa1412f88d50bad)) (q (w 0x54c3b6425f803a 0xa8634f881484e7 0xa82154c29115c1 0x21ea12fc01d04be) (w 0x2d5454242a185fa 0x38c11a823304f6 0x185215ac7c1046e 0x2b7c29c824b058e)))) (q (q (q (w 0x1d7c23d8b6901ae 0x53c1e884230ec6 0xfa425e81530a66 0x92e14182370b9a) (w 0x1dcc15a81490f21 0x1c4c150824b056b 0x1b243678427118a 0x27fc30c83e904d2)) (q (w 0x3e614180f90506 0xb544c280fd04f1 0x22a45938aeb0a36 0x12f4577855d1342) (w 0x175c27c82370c32 0xa84293821f056a 0x2b8407c86190506 0x14ca07cc2451182))) (q (q (w 0x92e40e897b08f6 0x89c125818905dd 0x206c20e82c9018e 0xb343c286191046) (w 0x3e440d8227829e 0x2b0c12288c115c2 0xe9207cc2451182 0x54c5d3424b846e)) (q (w 0xa141228ac30fd2 0x8e412f80f90fba 0x117c42c40f9803a 0x3e4149892b0bae) (w 0x19244b285d88473 0x1ed40c7425f89ca 0x107414f818f8c0a 0xc9c40a42a18c32))))))))) (q (q (q (q (q (q (q (q (w 0x248c14982a1056b 0x8e407c829304be 0x1e440a487728473 0xa86324892c84bf) (w 0x23215fca7f0119 0xb2e44988990a42 0x1f8446d42cd9256 0x1f64413888905af)) (q (w 0x24ac173c34b083a 0x8e41498ae1059a 0x35c4f642cd81f2 0x208c43d88db097a) (w 0x109c32386490fa2 0x9a429086c90ba6 0x173430c83e9083a 0x38c0a7879285df))) (q (q (w 0x207443a88db05f7 0xbf630c841d0f8a 0xb5e366801105ad 0xa4c177841d05fa) (w 0x1e12187c6190696 0x27b40a780d7059e 0x173420e86c9084e 0xb3e40d84bd0c32)) (q (w 0x1cfc2bd82f50c45 0x14e436d89ab0e26 0xc241a68ae913ca 0x12f41e882cf080e) (w 0x208c40d85cb15e2 0xbf4570830f0fee 0x117414982ef07d2 0x220217ac2930bae)))) (q (q (q (w 0x14b440f859505ae 0x107417a808d0a52 0xb3430c834b07d2 0xb2a166c0f90472) (w 0x41c2eb42cb95c2 0x9d40bf892d05a2 0xb2c4444275851e 0xa3c13a82ef05a3)) (q (w 0x1b3c34e82bf0bbe 0xfa418685c704d2 0xa3c13a82d105fa 0x8e416682a10bbe) (w 0x10b440d40f981f2 0x255211cc43b0872 0x3e411c82a18c92 0x8e6030837481f3))) (q (q (w 0x19fc462891113b9 0x7215fc1710d02 0x10ec40d42cd8d3e 0x20aa166c355059a) (w 0x8cc0718283029e 0x97c177c28b015a 0x74141823301c6 0x97e14580f9015a)) (q (w 0xa0e21d843d10a1 0xa0c14882271029 0x54c3b442278552 0x206c11388268553) (w 0xb34141801d04be 0x97e588801c844f 0xb36113863f0876 0x2ae203dc07b0369))))) (q (q (q (q (w 0x97a17ac4f90ad6 0x237a12fc2270c7e 0x1864166825f0872 0x194c113c5f5044e) (w 0x2c43b4401d803a 0xa84113425f8fee 0x464096401d803a 0xa7e14f801c844f)) (q (w 0x18fc42c82cb05cd 0xa7c00e829303c6 0xb2e0f1801c8543 0x1074428818f1029) (w 0xa8430c829f003a 0xb360718606831f 0x208c43d87d111b6 0x211a173c619083a))) (q (q (w 0x1e140018131176a 0xb5c27c825f059e 0xa4c05683e9083a 0x172c07c829f003a) (w 0xb2c32382a10c32 0xb5c40d4003831e 0x148417e8003029e 0xa7c00e841d05ce)) (q (w 0xb2c32382a10c32 0x2bd42974003831e 0x21dc44584bd07a2 0x173404685290a56) (w 0x740c780030263 0xe16586470542 0x202c29082d71009 0xa4c49587fd1536)))) (q (q (q (w 0xc403805f0fee 0x2b0c00e841d053e 0xa4c555801d0526 0xbbc40a4003803a) (w 0x742ef869f10a2 0x21ea0c7c00301f2 0x4c4290882305de 0x3e417e85d30c8e)) (q (w 0x177c0c7827505a2 0x2b0c00e8003051e 0x2aac00e8003051e 0xe00e8003051e) (w 0x9e200ec56f0691 0x13e453540f98b76 0x9fc16a86228263 0x146c28e85bb0aba))) (q (q (w 0x2654211833101ae 0x63e25e8427118a 0x9dc2dd823d036d 0x2eea0dbc19d124a) (w 0x3842f04275841e 0xafc4888bc2851f 0x64a0dac1b50d02 0x17cc5064037806e)) (q (w 0xbcc59382bf0ac2 0x172429182ad0566 0x14fc0e34193843e 0x1c4c5068b69006e) (w 0x1a6416c82dd144a 0x14c0c9824d007e 0xf4410f81710a46 0x172429184bd036a)))))) (q (q (q (q (q (w 0xdb201bc21f02e2 0x13e459986470a8e 0x182c01784b2807f 0x2abc285871b03d6) (w 0x1a520c9c31912d6 0xbc20d41b58182 0x9ea0e3c3251472 0x8d414fc16702ca)) (q (w 0x133c0408146846b 0x51c1d880948543 0x2f040cd40958102 0x66e0ce828905ca) (w 0x12c47642ad92ca 0x8040ec42b389fe 0x147445b8a288403 0x229c30e82d50aba))) (q (q (w 0x109c25e818f0b4e 0xc0c476418f918a 0x5e45a142bf860e 0x9d613a8ad08597) (w 0xc02167c5c916b9 0xc7c1c48013002e 0xe9c38342d1864a 0x173421085b11076)) (q (w 0xb9e025827c85af 0x229a00ec01d0a35 0xb5c2d8842303fa 0x148c42942d78b9a) (w 0xb5a177c9ff10aa 0x211a16bc427118a 0xbf6008816502d2 0xbe4327866f016d)))) (q (q (q (w 0x108401d822c816f 0x108a116c33500a6 0x2de05b800507da 0x6e293801f0035) (w 0x109c1168153016d 0x6c0a784bd0b9a 0x88c3a4401b843e 0x37459e40b7843e)) (q (w 0x19441174223850e 0x1ec40af824c845b 0x8be2018a8082bf 0x2542187c0bd0e39) (w 0x51a19bc3e70b56 0x1fc04a813f12da 0xce61f885be812b 0x2b121a6c40f0a15))) (q (q (w 0x159c20782d10bd2 0x2ccc2a38aef15d2 0xd860b487b686af 0x2c9219bc599066d) (w 0x2b844838aa70b66 0xca21b6c547158a 0x10821c4c71b06f6 0xfcc569438b896a)) (q (w 0x115c18d8415021a 0x38406d8300871b 0xc6c22b838d0836 0x42a06dc0c9094e) (w 0x1f4c586431b80b6 0x86c484438d894e 0x3241c64215842a 0x18740fe85628437))))) (q (q (q (q (w 0x108c01e8206871b 0x3341874207883e 0xe541c8850a861f 0x33459f43a187c2) (w 0x1ec433987a6874f 0x185452582668753 0x6741408b88878f 0xf363068a6a8797)) (q (w 0xda1e7c287036d 0x191c239401b8036 0x87c27e8a32806f 0x1c4c5098a2507a2) (w 0x1d4145881a87ab 0x2c341cc83c687db 0x297c20d85b50b7a 0x3540cb82c90b9e))) (q (q (w 0x255c1ea40d5894e 0x173421f84230db6 0x35c0874197897a 0x207c00d4197832e) (w 0x1574596870d1182 0x10fc0cb828b0042 0xa2c40e401b87a2 0xc1417d8b0e832f)) (q (w 0x20743e285bd159e 0x16e41f3801b032e 0x1e6456f88228037 0x1f4410d82c3029e) (w 0x16d40da80030036 0x129c20d890d0b7a 0x2cba00dc4590192 0x1c3c4d6835b128a)))) (q (q (q (w 0x65e1e886810d66 0x87c0cb88ab0751 0x6c5038a05101e 0x106c2da85b90612) (w 0x129c06480d5121a 0x10fc22c863f0bea 0x43c05e80188037 0x2b5418980e300c6)) (q (w 0x1da40a7828b0ebe 0x11640aa81530e86 0x43c03182fe8033 0x35656a830f022a) (w 0x6210dc1530ecd 0x2b3200cc2ef0036 0x106c53c811515ae 0x1d9425380c9036a))) (q (q (w 0xfb422c801902a6 0x1b8200cc473006e 0x257408a8ad7004e 0x129c06481b50836) (w 0xfb400c827308b2 0xc3437c401982b6 0x11b4255401b8a42 0x4d4096839309da)) (q (w 0xb942e94037812e 0x18bc2e941b58512 0x91a139c8b704fa 0x149418687010b5e) (w 0x114445d42c982e2 0xbee323835685cb 0xbfe43e864b112d 0xc3e20d83a70825))))))) (q (q (q (q (q (q (w 0xc4e26783b509e1 0x10541f1809d14b9 0xfc42788143028e 0xc6418982d10996) (w 0x6e204ec325063e 0x5b429c8a550392 0xbdc35188b109f2 0x87c41385dd05aa)) (q (w 0x50e3ee8afb103a 0x102204ec09d061d 0x9342d7816b0222 0x1ccc49389f1160e) (w 0x123412f89c1148a 0x2bec40e85c50ed2 0x27419280d88223 0x13dc288409d861e))) (q (q (w 0x36404783250056 0x1d34150808101fe 0x126c2778b9102a2 0x44440b809d0922) (w 0x20743b487a90f9a 0x1f74412882315f6 0x2740a48784813b 0x192c41388230286)) (q (w 0x1da4412881b0c8a 0xa4414585cf0526 0x2cba04ec8c10f9a 0x148c2bc41118a4e) (w 0x17740b641438a76 0xd220a4c64310ce 0x9ec2b3842b0eba 0x69a0a8c5190a36)))) (q (q (q (w 0x6e628c8517009a 0x97e3ff80031001 0x7a628681e914a9 0x20b2150c967059d) (w 0xb6a187c86d0006 0x165c30142db8b36 0x23dc20f43138bfe 0x1b43fe43259552)) (q (w 0xc1421843578e96 0xc40b435b8606 0x53c3c643a79032 0x6640d280ce8753) (w 0x66611b80e304f6 0x1e3423c814f10b9 0x21720ccc28b0332 0xa2c2eb845d02a6))) (q (q (w 0x694042876f076b 0xb3a1e3c28b04f6 0x17340c787e50d26 0x117442d819b10ba) (w 0x175c2e9843908a2 0x8c405681990ffe 0x1dbc04281a5078e 0x94a0cdc28b076a)) (q (w 0x15cc3498a8d0b8a 0x21742e682ed031e 0x216c1dc816b041e 0x2acc21c845108ba) (w 0xd542eb8aeb0baa 0x9f40cd885f0ba6 0xed43b78085034a 0x6643ff828b0c32))))) (q (q (q (q (w 0xf1c2dd8231015a 0x217c01785d4810b 0x21940d28afb0dca 0x6643ff892b04e6) (w 0x218c1e3823f0b76 0x10b422f828b15ca 0x21443381b50fca 0x1b92042c28b0276)) (q (w 0xf3c07381010596 0xa2c3dc82ad0446 0x4ee216845110ce 0x42c11f80630dc9) (w 0x1d4407183a50252 0x54c0aa878d0ede 0x2bbc1d0862f029e 0x2bec42f84f905ea))) (q (q (w 0x2140cc87ff0ba6 0x219409d87e508be 0x10b422e885d1256 0xa2c4338ae510c6) (w 0x63e11386e48277 0xcb20cdc0e30751 0x13942b982278516 0x94e2fa813b0c32)) (q (w 0x68439b820f1565 0x18c0c742cb8392 0x1d4411a807700b6 0x53c0aa810b0f1a) (w 0x54c3b782c300b7 0x2143dc825310ca 0x63e145819b0596 0xa2c0c78acb10b9)))) (q (q (q (w 0x79c571885e831f 0x14402d8539147e 0x1a24458810b0292 0x22843b787410e72) (w 0x9ec16a819102a6 0x12f4469808504f2 0x117c0ca87e510b6 0x8d421684510f72)) (q (w 0x2b84432814f0f1a 0x63c431862b10ba 0x174c09d81990ffe 0x27c4257405b8516) (w 0x15742c0877d0e82 0x16c11885bb0042 0x171409d82b70ba6 0x6643ff8ae110ca))) (q (q (w 0x1f9442d862b10ba 0x63c431845f032a 0x10b4228828b0f72 0x218c315885d0336) (w 0x96202dc28b031e 0xa245a140858c8a 0x3dc03282be8277 0x88c143819d0382)) (q (w 0x3de0da88da80cb 0x52616485ab04d1 0x63e0b281690a35 0x58c0b381cb04c1) (w 0x128c3e2419583ae 0x58c0e585f515f6 0x24fa0ccc7d102d2 0x2c00a87210516)))))) (q (q (q (q (q (w 0x5439080eb0022 0xbc20cdc0110016 0xa2c33b829f01b2 0x4400580150e42) (w 0x33a06cc1d703a2 0xa4413281950006 0x1ef40b1801102ce 0xd8406c40cf8336)) (q (w 0x59e15b82f681b3 0x444238293125d 0x26420cac16902ca 0x5a40b28aff0c7e) (w 0x23745ea41c183a2 0x11640e080190d0a 0x6643ea80030dca 0x1c9406c81950d8a))) (q (q (w 0x5940cd87bd019e 0x2c00a81d102d2 0x58c4b540118022 0x58c1ee40cf82d2) (w 0x6c4c340d982d2 0x13aa0b4c3d10906 0x16944a04195953e 0x146458d88a88333)) (q (w 0x1dfc1a4419b8d0a 0x10d407587208383 0xc14181844b0397 0x114421a41d18022) (w 0x24f400883050606 0xe1c0e88b4d029e 0x1074008837d0702 0x75e4be893883a3)))) (q (q (q (w 0x75a0b4c44102d1 0xc0c0e5425395f6 0x82c2b841cb860a 0x105a105c51b0a2e) (w 0x15cc1294261888a 0xe041808387060e 0x94e2fa801106fa 0xc04183857312f9)) (q (w 0xa1e57d86c684cb 0x1bd418784530939 0x744182830104a6 0x441c3837d0702) (w 0x271c0cc86ce84a7 0x25f41434199880a 0xc1c2b9830f0dea 0xdf41c081d10602))) (q (q (w 0xa82143c011070e 0x144c0ba82db0b4a 0x1b1c29d852302e2 0x15cc2fa85c512fa) (w 0x105c056837d060e 0xc04182841308f6 0xa7e22f82870022 0xa7c37a84a711c9)) (q (w 0xc0422f82870826 0xe041298b4d060a 0x26c4008838706fa 0x441be8381070e) (w 0xa1e22a841284a7 0x26c2037c06f06e5 0xe041be838708be 0x94c362806f0022))))) (q (q (q (q (w 0xe1c4d883030602 0x1be008837d0702 0x441818bb90e41 0xa7e18386e284a7) (w 0x14dc28b89eb0ba5 0xa1411b85bf150e 0xc1c2b9897d0e42 0xe1c18283030602)) (q (w 0x1bc392801106fa 0x23ca150c5f504a6 0xa1c390823712be 0xa8437a830f08aa) (w 0x7441828301060e 0xdf41c083871362 0x1be03787250022 0x149c49c8ba10d89))) (q (q (w 0xe0418083870a42 0xa1e037801106fa 0x44180830506c5 0x14ec57489388543) (w 0x2bbc0c642c98a72 0x2b42ae89f31372 0x120c1e889c711a2 0x63611b82850b86)) (q (w 0x6345a680850415 0x8dc2df85db0592 0xc0c18083070ae6 0xfa41298287060a) (w 0x1bc43686e5087a 0x744150830f0dea 0x441c0837d070e 0x6362e18534810b)))) (q (q (q (w 0x1c8a042c0850e41 0x1b12143c3d10036 0x10f43618afb011a 0x74443680030dea) (w 0x441c3837d0702 0x992150c06f0a42 0xe040e8886d0006 0x996008838706fa)) (q (w 0x1c9413282a10d8d 0x3243724265810a 0x116420b42a184ca 0x10a415e8ba90542) (w 0x99437283050602 0x441c3837d0702 0x94c36280850e4a 0xc1c2b985f503ae))) (q (q (w 0xe1c1c0837d0602 0x1c6c00c41d78022 0x1b9412981d70dea 0xc04183808504ca) (w 0xdf41c081d110da 0x1bc1a58011070e 0x16742d3842480df 0x16942cb84a0810b)) (q (w 0x32c38f41d78b4e 0x39c38f42538176 0xcf4197426581ba 0x16a42d787288543) (w 0x9562e1866504aa 0x24444588a430fdd 0x24444588b9a8593 0xc241889a859f)))))))) (q (q (q (q (q (q (w 0xbb609a877a85b7 0xbc60c581eb15d1 0x982182c5490a15 0xbc130430f87de) (w 0xb42130c3ef0066 0x20e421a8467076e 0xef4218436187de 0xef421b43638a2e)) (q (w 0x12454e437d8772 0xe1e1f98aa48093 0xa6e097829b0269 0x17da0eec1dd1555) (w 0x7fc02743a98b4a 0x13e03e896f012a 0x2561458459021d 0x42627c810913e9))) (q (q (w 0x1620ffc8a50315 0x172c3bc87cd0162 0x37e06f843480b3 0x27ba1dac15506ad) (w 0xf1e23383b10726 0x1fda1e7c45d1375 0x75c0c643d5885a 0xf7622885d083af)) (q (w 0x27521f1c46915f1 0x1d412f43ed8b5e 0x97e460880d083a 0x10ac16588a91565) (w 0x3d4077835a87ff 0x11441ea40f59072 0x200a12fc25f1002 0x1684200435b879e)))) (q (q (q (w 0x23a44628309075a 0x14e437486e715d2 0x5a445a84eb100a 0x97c2ee84830b86) (w 0x22cc27543ad87a2 0x821eac5c30906 0x15c15344039302 0x102e29c8a548813)) (q (w 0xd2c3ff84a50759 0x146402681c0875b 0x13612484f913ea 0x16fa124c0570f3d) (w 0x26c04f843308e2 0xd8405185be813f 0x27c20a841708d6 0x2d204fc4f907de))) (q (q (w 0x107c451801f007a 0x23a421384050802 0x12f427586e90dce 0x13b459540a387d2) (w 0x39459c43619006 0xfbc218440f88a2 0x2d042554413888a 0x97c2fa83930706)) (q (w 0x106e3fb836109ca 0x12b20fcc06d03f1 0xf9422f81f91682 0x13942fa839307c2) (w 0x28a0fcc25f06c2 0x12b42e1843b024e 0x203c5a085cd0ffe 0x230420d81f90c86))))) (q (q (q (q (w 0x17d423d83c30fee 0x26fc12f836109ca 0xebc20984aa8147 0x1e0a093c3930706) (w 0x49c4f7814f081e 0xd8427280a31002 0xf1c1c9825f0bea 0x18542c086128147)) (q (w 0x7e6072894e824f 0x288a1b0c06715a5 0xe34310430b8616 0xf1e24b87c8871b) (w 0xca21f2c20f0ae1 0x9a2209c02d0736 0x23a4186853b133a 0xa4c3f9441b9156))) (q (q (w 0x19e41c786bc883f 0x187c2fd85fd098e 0x231439981031552 0x17742e6869313e2) (w 0xa640f082008207 0xa040b089f283c3 0x8aa0b0c17d033a 0x2a4a0bec06b0526)) (q (w 0x2de2100c349076e 0x7bc50c422b8682 0x14621c7c1850a1a 0x98c135892507ca) (w 0x19721dbc23700e2 0x9b611b826304da 0x6840d5820f04fd 0xd2418b83b68853)))) (q (q (q (w 0x9fc1dc8299002e 0x3c11b84f90a36 0xfcc2da81cd002a 0xfe405280a107ee) (w 0xa641358262876f 0x272400b4299846e 0xe64194844b8ab2 0xb0412d850f0a1a)) (q (w 0x2427c8071113a 0xfdc1f985b5039a 0x1462052c3f9014a 0x2840528299076e) (w 0xc5c1a440a589f2 0xee445480f1002e 0x3c28d851904fe 0x16fc4e782a30be2))) (q (q (w 0x5427c8237014a 0x112a00bc1cd03a6 0x1754287850d0732 0x30c04d889d04ba) (w 0x17c4151801704da 0x16fc15385eb053a 0x8dc27c81cd014a 0x6841c781d8802f)) (q (w 0x29600b801509f2 0x18cc286854b07c9 0x9ec2df81d904ba 0x26c050842904fe) (w 0xee400b8015046e 0x13e405285190a36 0x14340f782668143 0xd743c840c3830a)))))) (q (q (q (w 0xa144d041d390d2 0x146405080c303b2 0x13e400a8017014a 0x17544cd4015846e) (w 0x271200bc18912d2 0xe0c13381d907f6 0x14341a485d50a96 0x286003818912d2)) (q (w 0x153409382bb0a15 0x10a42b882c70a8e 0x146c28c804b068a 0x19c411b822b034a) (w 0xc38f40a589f2 0x29600a80a50dca 0xb1c0d0801d0355 0x6244b485d504ce))) (q (w 0x8dc27c80a5000e 0x156416081d8803b 0x175419180c304ce 0x25a4050850f0a1a) (w 0x5940d283030312 0x13e428c85170356 0x50c015046e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089819494550180372486),(1,16979255381),(2,135120634614169604),(6,119860593524869),(8,163),(9,119860593524871),(10,125906363785363),(11,69219342056123125189722245),(12,9335079439123485098071),(13,1032479775865289183980522479689),(14,628950012964636477583802146978),(16,15973761121),(20,93091568025196665124528169),(27,41875083675052245073436103541651505288),(28,990895282651799685),(31,9335137994714801143976),(36,1017922379652071575),(38,9445804948359787282646),(39,42207532655818064186521871503011676295),(43,117661972979867),(44,5111553495800447974160330494746672),(45,14228578388),(46,7969930299079226695815),(47,6235476935654773530676),(50,100616656683170),(52,129661020810351418251296841),(55,80273342496881),(56,619038331847659695132846284983),(58,1745080),(61,18777455051247683161416566340153802760),(65,8338892201599882748047),(66,12618126937555850543126),(67,131401304367238),(69,2097377),(70,6235476935654840655957),(74,117110270509204),(76,1134994527406293116),(78,1157563655115735136),(79,567042734651289897722386210948),(80,8781681621062387163317),(81,121510062096436),(83,100067639189659),(84,100617462030486),(85,7932901679850289528979),(90,1918587497101152796676),(91,92368641335345),(95,8412530535465772695652),(97,8449626698792509481108),(103,125908377215139),(104,7748727257969816292311925057536079),(106,72543519129685479379837040),(108,15369609379),(109,9335011878529454563485),(111,972895731106496659),(122,8191327264454925869188),(123,963870936913952918),(124,1022421581367271574),(129,51344007512732112081928407584877281324),(132,15973785726),(136,111225344864155832655675433),(139,13490266262),(143,4612082381927397867549),(144,9224371956933029240979),(145,1769653),(146,138549069316193),(148,636378256888360178324358701191),(152,1062975418825867432),(157,100616656683144),(158,99135754568063921825587268),(161,111225787599531549271654441),(164,841829755338013659395004899348),(165,9482774972959041069206),(168,596755411251149268132520411302),(171,107599010140684363212816420),(172,77075699505508196780597405),(173,16980386005),(174,881448370657337264749968695332),(175,567642167764628043597491691458048284762148),(176,100617462030469),(179,1441220604396478512),(180,37783101282034715055530057),(182,1711436586065690677),(183,309521885896220996390659399721),(185,1711436585126035509),(186,14020088513050473963612),(187,6789217066326523355284),(190,132502493905041),(192,76171182104325590422462597),(193,138551150149788),(197,810742502202318980),(198,2535603290470768222057908778188873),(199,1622179),(201,76473007717341681539252392),(202,240188780772721990180415242260),(203,4638862635331521202964324403574570172042051625),(204,170160459457165872263167716344191502286868),(205,72543998803600734797807782),(207,126035128817741066922393660),(211,819750800968704134),(214,824254400864469151),(216,37782178872753091688767508),(218,140200014848150),(219,9408668240540165546146),(220,1071980968343355560),(222,4612077878329112698909),(223,101166882300067),(224,77379554481079015668506758),(227,8449626720235536687237),(229,7969961802832651796612),(231,106390158035981836896362576),(232,118207298977924),(233,115460680878399298263294048),(234,1013428126007705759),(235,2535568626940742411795582428004425),(236,102266259734690),(238,17046683737),(240,105016045478050),(241,2097321),(244,8707894651362471116941),(246,999920074226901139),(248,8744603462786566275220),(249,15033876509),(250,5675149824730152542771003469870262677597114412328646768476164),(251,14093884494344268161071),(252,7969961824274001068177),(255,54407860731847339786010756),(256,77078245336349749439611014),(259,465525886210949823445562470695269825085512),(261,1144046261915730118),(262,1013428677843869843),(265,262463237744567271133242507268),(266,2292174755704676234238832587186217),(267,13577375657532561621039),(269,98966516277300),(270,279807395833728110513388732462),(273,12282306707),(274,1008892638194090080),(275,1144052859925168311),(276,6789217066326187851933),(277,124258304319623),(278,9372026958370261155984),(279,33854018603818425759678508),(281,9371774752393350267028),(282,828762948294140054),(284,972891882211819655),(289,837769598330101906),(291,2109620692289638961272484285153300),(292,42208100593004782296223217138225356955),(293,104465887043743),(294,1387141674136010772),(296,57732997103667068974366868),(297,963869836059918422),(298,309512818362206001125912772628),(299,945824577910340334819348168748),(300,17181368501),(303,12080611380),(304,118211795525765),(306,963870935705747542),(308,102762421305909871135760404),(311,76169374120719644240347284),(312,132506319184038),(313,9408668240540635283606),(314,9372026979261921812649),(321,1008916273667170389),(323,309519165702428382436367343686),(326,2048763558749591434808852929445961),(327,810735354235617332),(333,76170444013856571673182348),(335,891792999561855015),(336,68916741666351189589590217),(338,140200014946463),(340,12215091297),(342,117660026478742),(344,11363757363134139375652),(345,8338892201600419700887),(346,12349521992),(348,14020088513050675290157),(351,6752269528384962347140),(353,1139514621251829917),(354,851279847053607069),(355,1139514621721690274),(356,1032479775975969645672121409577),(357,101167352111254),(358,1080964526017216609),(359,126035128903311657187844132),(360,1031444175731146949),(361,2097335),(363,68623971425742927504507816427961630724),(365,9371513496330056687701),(368,860288145685758111),(369,115761915767733925257584722),(370,140204712845496),(371,7342659926432953974919),(372,132503500669054),(374,76774906959679487998935068),(375,1080989268317118505),(376,8449491590253261398148),(378,17114636495),(380,67),(381,1139543212245557345),(382,14362935459),(383,1157563651021733984),(384,887298196832829572),(385,896305396087570564),(386,1085493419445952708),(387,124804368744580),(389,841834289141892124979080306761),(391,118211795779732),(393,1711436585126035516),(397,828744804741554311),(398,125907571646597),(400,1769641),(402,63477573793848662852178287697502855250),(403,1646776),(404,954875284611965060),(405,1026932878649892996),(406,1144052859925168312),(407,68916741666351189388239046),(411,881479806750249125659288428580),(412,1126024166355148978),(413,54504960150230468946205226830360248326),(420,963883583378350214),(422,8707894651365222981845),(423,14430052499),(426,1646775),(427,810723254305456144),(429,12080382004),(430,1720444885033213983),(431,812120101089538250969568321543),(432,950370033166598281),(433,8338901217047823900870),(434,12215107681),(436,42540468476325277137492551946145816749),(437,68312315600479230769889449),(438,9445872508951536042152),(444,15053020595190753755202),(446,1076479072627450006),(448,932334193106534532),(450,19275996696640531701773554442528407620),(451,972894630655205523),(452,5132016674573996481493445704482948),(453,12618577297518587592726),(454,945896811412547767347884834894),(464,72543998803600184572494024),(466,104465887019167),(467,139102583947446),(468,881451091441475229760593887293),(469,12544200349672429617172),(470,524940983004865849682832203828),(474,810723255983341620),(483,8080633258427125235852),(484,15033172040),(485,104465887043753),(486,77682818994189793674821800),(487,1843252),(490,309521885637935051963451965500),(494,2097367),(495,72846082621492610465308804),(497,1126025815756857522),(498,1144046262788145343),(502,102762421323925919114010675),(509,981902380739747986),(511,628946083513005368722824028326),(513,1153061708312854625),(516,1017931177758515355),(517,8449626698242350973037),(519,122060489285791),(521,116561655931021),(525,69288544868725441439903952752473612308),(527,138550881255464),(528,12617996333166656798742),(531,3383639),(532,1031424931928596630),(534,1769655),(535,122608969900183),(545,118211795820694),(547,139102651064477),(561,8412395414831426732062),(567,2535563671855448907461402672087084),(569,2097365),(585,1013431426018943123),(586,117658213949526),(604,119688342092277903713206338),(617,77380587593330982720536744),(619,69219342056131922356371588),(624,1135007721545760865),(635,138554573168781),(684,1135039063399170220),(685,1135037413527748780),(696,1144046262788145326),(699,13577312604388730724423),(713,633898146602641133520477913256),(746,8449626715836416032917),(759,9408969982265559056532),(768,564566552341255224669725327508),(771,131951999451233),(786,972895730972303496),(789,16175079608),(794,140203907596385),(795,77078356079855239423131810),(796,1013410531606823036),(800,138553498501149),(816,60150848751903525773131908),(817,16980385993),(820,4686035998007800537158),(821,6789163014883852312721),(824,1139536614974202029),(828,1819524075560099884),(829,98967322140813),(833,13614165527149926449160),(836,3547433),(837,8264965603269557600352),(839,1819512527668027438),(840,855785096552300691),(843,19275915537287626663686616996913905672),(846,3481957),(847,1646773),(850,11843278096073809510408),(852,3547457),(854,3252551),(858,34156139297190099395354641),(859,936828446616682629),(860,12349522004),(862,14942340130748496445506),(863,14564114518),(864,1761461),(867,1026900988382969956),(869,1745065),(876,103366375415941),(888,623994323798635252136325742724),(890,1134987379439861884),(892,8458074323888559693652228924153924),(893,3449189),(894,118759605059717),(897,102762974748767778006278212),(898,519972560421519405021911862392804667146284),(900,1143994578694602878),(905,3481969),(910,1080944183911415920),(912,100065357119620),(914,810728206269186100),(931,1135039609597575292),(942,896317493198864519),(944,115457101795695841518559319),(949,34155880916661281571020838),(958,14093884498193632993367),(963,846777347407683732),(971,828761847171096613),(981,841837009926003066741935742996),(984,126034354072493372836585513),(985,14020097521897922011165),(987,17114734818),(989,37783101282034714451451940),(993,68916741666347340694462600),(995,132504440135849),(998,138548934582325),(1015,11363649245956354228265),(1021,887309742778802308),(1028,76171182104325592368906373),(1040,14020088509751603200059),(1044,9298122900031526633561),(1049,132505044328614),(1051,77075810226508334890238102),(1052,8191327264454925795460),(1055,9371972920119111884869),(1057,139650191056927),(1072,17181360200),(1094,102770058298490433005068317),(1103,1843369),(1104,14093884498192559169598),(1105,103367511432038939215175702),(1106,779213455781740692),(1107,1720444882952806462),(1108,1144046262788087982),(1109,3416421),(1112,3416445),(1115,15973376166),(1116,140200014921887),(1118,1144019320726470803),(1119,102762974726247580644745236),(1120,1515572),(1121,1535760461839237140),(1122,3383679),(1123,38388006981251043833643039),(1124,828762948696924319),(1126,7969952822025367224453),(1127,2535603292889062655211326757535792),(1130,14563409992),(1131,118759605198983),(1132,3121473),(1133,9371909860381366173846),(1134,17114833112),(1136,4543650978658395246307904674480150),(1137,9408668240539762811030),(1139,9408668240540568117398),(1140,3416405),(1142,124258102993065),(1143,124259243991206),(1146,3449173),(1149,12415565864),(1152,972878686729945221),(1159,1017931726776090792),(1160,3416373),(1165,14563328072),(1168,130855172759721),(1170,1148522920622260386),(1171,3514709),(1172,217903139613466041255649902612),(1173,17114833080),(1177,14093884494344469831742),(1178,7969961814929762754695),(1180,1026940575633997924),(1181,972888032779935877),(1187,37783433305389451108974621),(1188,1148557008368713906),(1189,9372081014208897974367),(1190,75564874335441879278280861),(1196,1134976383651840030),(1197,14228594772),(1200,15167725703),(1201,954873084379930713),(1202,17181368489),(1204,1031448572972146821),(1207,628941247698974383220349649038),(1208,1017933926738911410),(1209,3449175),(1210,38388006855147505152417814),(1214,9298240002969432588484),(1215,76171182140342292813521032),(1220,828762948696719495),(1221,15385147574505182036028),(1223,63145550647122476797166260155119534116),(1233,1126024165750956215),(1235,8458349181640630890002733358293074),(1237,3514711),(1238,89464348029142593159110694),(1241,126035128867289459990429732),(1243,972878686729674885),(1244,828761849185280148),(1245,1769524),(1246,102762273731957281459183645),(1248,14020097521899197399100),(1249,107598124629397786098835497),(1253,972895729361526931),(1254,833265998501306502),(1255,1148555905367113890),(1258,102762421323925919114084425),(1260,37782326460230224746815508),(1263,77075810226509984157679766),(1265,1026930678417760325),(1268,1148519072331612335),(1269,9482775003198496850098),(1270,103367511432038389325045782),(1272,3547445),(1273,100617461989524),(1276,314474553079768617940953825316),(1277,8707894651362471190696),(1281,812122821652252239999162458182),(1283,141295700902000),(1284,138549807865980),(1285,8264956578477043122272),(1287,14497013929),(1289,3481929),(1292,103366375415972),(1293,14093884491595489370191),(1294,1139536614974136484),(1299,9298185943824139460677),(1301,14430052536),(1303,125355601207437),(1304,99437875234398051556966408),(1305,812122821762973238486863740936),(1307,14295834808),(1308,1031448573777313925),(1310,9408965508355497320607),(1312,7674638263315883761806),(1316,1744948),(1319,1761449),(1321,1761463),(1322,8707894651362471149736),(1332,122060220833993),(1335,12544348973408136634435),(1336,13134604256868827963428),(1337,209461126332464),(1339,108312969494662),(1345,132506319249583),(1348,68916741670855888258367620),(1349,76473450452709699627679912),(1351,8892299018614703702167),(1355,972895731106103431),(1357,139104395649193),(1358,1017922379652071558),(1360,594278926931101696093542547592),(1361,972891882211819653),(1363,9335137994716076212392),(1364,14093884498194169970782),(1366,17114734808),(1367,17181614281),(1368,1144046262788169902),(1369,1071957878666215574),(1372,17114710242),(1374,139103322169528),(1375,17114603704),(1380,7727885293725235147024144244703252),(1384,130857253134505),(1387,118759605043335),(1388,68915560935102388437680260),(1389,1085493419445756077),(1392,16980517048),(1393,15839568036),(1394,17114734776),(1395,828748653166469253),(1396,15839568068),(1397,125907370434695),(1399,15973785697),(1400,15368839265),(1405,563012082606710825),(1408,125907370434729),(1412,8449626707038980866180),(1415,972885833756622981),(1417,972895731106570390),(1418,103366241173652),(1421,17114603736),(1422,16175079639),(1423,69219342056134121580953732),(1424,71637304344289428509073540),(1428,15369535652),(1431,111225344864159682557190192),(1432,1031442525658202280),(1433,16980517080),(1437,828762948696875158),(1440,1745079),(1442,77078245444448234050519202),(1443,14093884489946423287870),(1449,972864940619661447),(1450,828761849185280133),(1451,138551150149807),(1458,1067474069576982676),(1459,619027450555899340452879679642),(1460,13577312604388730732585),(1461,1067476821644869837),(1463,309519165702428380786294431785),(1465,107598124516805045628854313),(1466,14093884498192760496190),(1468,124258102993031),(1471,954875284611965077),(1473,65289336793000773199921286),(1474,123315119627687931564097602),(1478,968388282584449169),(1480,119860593524918),(1482,1085493419445690537),(1486,101167217795220),(1488,125907236200617),(1490,3136185199805092503558),(1499,8264965591174996852832)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1465659 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x249402b82c716cd 0x744a485e70ada 0x28411b84f90ce2 0x29dc1158328803b) (w 0x15644be850d0312 0x273c2df83fb06fe 0x7400a823709f2 0xc0200ec0a10aca)) (q (w 0x143c01885d50456 0x8dc27c81850186 0xa143ae40a5802a 0x8dc27c81a50a36) (w 0x5962c08258824f 0xc0410581ab8a16 0x13e409383030702 0x29400e80a1002a))) (q (q (w 0x741428016803b 0xd2200bc23709f2 0x146c025830312d2 0x5c0d0856f0852) (w 0x28400a823709f2 0x33c17e40178022 0xb441828012803b 0x9fc15185bf07e2)) (q (w 0x8dc28a83490096 0x13e45418adb03b2 0x4e2b38017003a 0x2862878a390601) (w 0x6940508a770355 0x5427c80130a36 0x282009c017003a 0x145c0d283030312)))) (q (q (q (w 0x7400a84f90a32 0x1bc38e40cf802e 0x96e0508189024f 0x614061840d0a1d) (w 0x22a431989250b7e 0x146c025842904fe 0x8dc27c825b034a 0x33c00b801d002a)) (q (w 0x4c18c81aa803b 0x13e400b80cf003a 0x142c0b285168027 0x96c0c48a770606) (w 0x4427c80150142 0x761a38b78802f 0x3416085670ab1 0x29dc19182670a1a))) (q (q (w 0x28627c83010062 0x284287818903a1 0x68405281d912e2 0x8dc28d8517031e) (w 0x4c00e8017002a 0x18242ac40a189f2 0x7642df81a104e2 0x99c006897107ea)) (q (w 0x143c28685d50646 0x8dc05283030312 0x13e400e8017002a 0x4c0508343067e) (w 0x58c06c8b1e802b 0x28419f80150016 0x13e4009801d002e 0x4e07389888017))))) (q (q (q (q (w 0x8dc4dc88370465 0x1f9400187e6802b 0x47c05881b0802f 0x286168850a803b) (w 0x1d72052c2f11651 0x12c0d2828b04e6 0x2845908b288187 0x2ba2067c4f905a2)) (q (w 0x136a06cc39f0736 0xc6a08fc37b06fe 0x7f4554416581c2 0x230c203418f9142) (w 0x6c610481a68357 0x103a0fec0eb04c9 0xfdc06f420989a2 0x6e220801a81bf))) (q (q (w 0xd8a0aec5c702b9 0x165c1d4425b8686 0x996220828684bb 0x72133c4410615) (w 0x14ac117401d857a 0x66e27c819a845f 0xb3a136c37b0541 0x2e7400a42718b8a)) (q (w 0x9ce2e082c8802b 0x6620d5c5cb0355 0x148c0cb41998b86 0x23c1018088832f) (w 0x79c09a4089812e 0xa6a0f3c67b0536 0x49a101c4f716ca 0x5da13fc23f063a)))) (q (q (q (w 0x135a0bbc7c70502 0xa0627c8ba102fe 0x1c2c1bc84c50719 0x17740ba4287970a) (w 0xa86325808a8533 0x16ec11e8b9503b1 0x8be14b822e8547 0x143c44387cd0ed5)) (q (w 0x42c0628031005e 0x15940438063112e 0x16dc11f8a3d0dea 0x239c0c880470462) (w 0xbac0a380f911c6 0xa2c3f980e31136 0xfa421e82688063 0x21e44f87f2808f))) (q (q (w 0x2092134c96116a5 0x8dc48042978516 0x97c148845d0c72 0x5343ad42a7904a) (w 0x164062811500c6 0x18e43cd894b05be 0x1174071828b01d6 0xbfc10f86451136)) (q (w 0xa9c04384e50116 0x235c37a4059904a 0x9e413e823f0dfa 0x5c449442a785aa) (w 0xfa45758887144e 0x9ec43888290462 0xff40218045126a 0xa2c08780ad0226)))))) (q (q (q (q (q (w 0x64435282f68577 0x8fc05c827b0f9a 0x1bf402882bb0dea 0xa2c10f8113021e) (w 0xd5415388570a4e 0xbfc22e88250516 0x16404384e50116 0x32c0d286f4810f)) (q (w 0x8dc00a827b0176 0x21c12f829100b2 0xa5c03a4059904a 0x91a02cc05910ca) (w 0x7e2043c9290b5a 0x8fc1d2408b889e 0xb7c1d2879a83f3 0xdac0a8424785aa))) (q (q (w 0xd544124151833a 0x225c2938857052f 0x16443e8aef0aca 0xda449242a78fe6) (w 0x159420188250aca 0x281c42b8ae5155a 0x221c2918525112e 0x16443e87d5054e)) (q (w 0x215a153c6190fe6 0x91c31042bb86aa 0x1b2411885a9118a 0xaf62e584071252) (w 0x2b405881e70ef1 0xd2c1948397057a 0xc240b580330576 0x19342c08ae915c6)))) (q (q (q (w 0x10ec1f483fd0ba6 0xa9c44d84bd0b9a 0x203402c887d15de 0xa2c41288870016) (w 0x149415d40b1904a 0x2c641287f30162 0x83c1a4804b12dd 0x20e45483b90106)) (q (w 0x2a741bd80070de1 0x2a72153c4f90416 0x61411442bd8692 0x54c3bc415982b2) (w 0x16443e80c7030b 0x8a427080148453 0x21f4412825f050a 0xa2c3a3422980b2))) (q (q (w 0x138443e42c1904a 0xa2163c82500b2 0xbdc12386790462 0x2bbc4434029911e) (w 0x2d1c0fd855d135a 0x223c01482f30d1e 0x8a42e588250162 0xa602c887d0fe6)) (q (w 0xa40fb82190e09 0x1fcc422888f0d7a 0x21f425e85cd0ae6 0x3e4584402980b2) (w 0x24cc1848a2705aa 0x29451340f98e06 0x3e4014813d0612 0x1de40aa875b15ce))))) (q (q (q (q (w 0x284c39f89bd04ce 0x1aa434489f111d2 0x1b7c36b86db1356 0xb042e684bd13da) (w 0x16443e843b07d2 0x8a42e582450162 0xa2c163829710ae 0x258453b4029904a)) (q (w 0x27ec28681ed012e 0xe641cb811f0722 0x13e458484130652 0xd7a052c28b15ce) (w 0x2e9401d80351462 0x221c5138171010e 0x1de43ad879b014a 0x10740a98155029e))) (q (q (w 0x21f421d83e907fa 0x91441280b100b2 0xa5c42b87f30452 0x1d1c30c8029058e) (w 0x572014c8250516 0x23a434e819709ea 0xd618681710d9e 0xee02c814f10f9)) (q (w 0x1644128619044d 0xec4ac40878052 0x3e604382450077 0xf4410f843b03e9) (w 0x18b40188124827b 0xc644385d315de 0x2c4422888f027a 0x16443e889b0fe6)))) (q (q (q (w 0x20941458029112e 0x203405780b3010e 0xd402340f981f2 0x87c05880310876) (w 0x21f4043889b0fe6 0xa2c014889700b2 0x21c01d80f9104a 0xa6a018c8250576)) (q (w 0x2ba4286841302f6 0x49201dc4f90406 0x45c0c2893b0132 0x164320408788be) (w 0x1bd41d081288133 0x19ac17a84f90302 0x1d6c3cd864d110e 0x5540a781e30a42))) (q (q (w 0x10ec4478897011a 0x6a420f808710ae 0x21e02c887d0062 0x1d6c0be8a090061) (w 0x16443e803102aa 0xc604c8779010e 0x21e08081070029 0x21f204cc33f1719)) (q (w 0x1364027405980b2 0x2c62d589d4809f 0xabc16c8a731041 0x41e52487fe81f3) (w 0xd6a02ec34100b9 0x148c2bf870f0036 0xd6a00dc25f0a76 0x87c3fe801b07a2))))))) (q (q (q (q (q (q (w 0x21439881748037 0x1be420086d7124e 0xc2406b843b07d2 0xddc5c188010662) (w 0xd5c02e809906ea 0x120c1eb821b0e96 0xf0c1e7845f1006 0x97c2e085230f4a)) (q (w 0x176083801b0696 0x1e0c0518039051d 0x1d2c0568377021a 0x55420283b5029e) (w 0x15fc38788e90696 0x19c14f81b28073 0xd3c1b9805100c2 0xe421d8801067e))) (q (q (w 0x169c155825d0612 0x120c467821b0626 0x17041e7845f1006 0x22ac38c86890036) (w 0x87c2bf870f1162 0x17412f853b0a46 0x12240c6401b820e 0x80454e40398a82)) (q (w 0x7e4573872480bb 0x1e0c3b3812901c6 0x5540a781530e96 0x13e457783a10c5e) (w 0xf3c40185d305ea 0x2b94405801b100a 0x2d200dc7f71182 0x22fc2008423003e)))) (q (q (q (w 0x1ce439d88e912e6 0x38c11a81db04ae 0x230419a83330f06 0x54c0a783ad0fee) (w 0x17742e684bd0cd2 0x120c2e187fd0872 0xfa41e7880304be 0x114440084590ffe)) (q (w 0xacc0da401f9376 0x16fa030c80f0fee 0x18202bc057014e 0x202c290880509f2) (w 0x23ec2e9805f0c86 0x7c407801b0fb6 0x114422c88010ffe 0x6e3fe89bb100e))) (q (q (w 0x7e0da842b1601 0x6e4dd845f0035 0x19202fc2b904ad 0x268a030c1b702f6) (w 0x282033c1d9139e 0x11ec4e040858aaa 0x4dc07084628133 0x24e402786c68147)) (q (w 0x46c08e811903b2 0x28c3e2813f028e 0x2072027c07900ee 0x115419540a785c2) (w 0x24e205ac4150832 0x24e2070c4cb099e 0x13a083c4d509a2 0x1fc13e86c70086))))) (q (q (q (q (w 0xb840d6828b03f2 0x41c07080770f8a 0x207403980a300f2 0x904095894c809f) (w 0x76436385f10242 0x20403f807d1272 0x1cc03c80770f8a 0x3cc40e4079809e)) (q (w 0x5140a381190d8e 0x29c027807300f2 0x21aa027c7c500ee 0x1c9c05588c516ea) (w 0xb5430c89c1117a 0x2224175881c80e7 0x221c43a85c500e6 0xb0c23d84930036))) (q (q (w 0x4b409782ab058a 0x1f14040807f0172 0x24e2039c119009e 0x119c04983930762) (w 0x1f14096812f03c2 0x13c03981410172 0x3b440e404f8232 0x7e440e404f809e)) (q (w 0x18413a404f809e 0x81a030c19d04ee 0x2ec093407381a2 0xc4432407795b2) (w 0x34c466407990e2 0x1fe2c289fa80fb 0x2a8a040c5650211 0x7242ad4093867e)))) (q (q (q (w 0x7142c5897e8147 0xe642ea83a706de 0x13e4594850d0822 0x205a053c5d30bae) (w 0x1ce41848411033e 0x15742c087610a16 0x206c2ee85cd0042 0x10e427c864b05d2)) (q (w 0x206a055c5d30bae 0x95424180b988ba 0x175c21c80ad102e 0x209415b84590036) (w 0x5fc00d816b0bae 0x11641d340a7814e 0x29e2eb80a701a7 0xf4c41284830329))) (q (q (w 0x2c7440d8aa70882 0x1d3425a862d0ae2 0x41407d80971072 0xca41bd83970722) (w 0x7ac0dc850b0612 0x19ec0c581c903be 0x2cc440a85d5005e 0x17443d484f9015a)) (q (w 0xc7c2ac40e1902e 0x3b627c8b290a1a 0x2062079c1350ed1 0x62c07640fb8efa) (w 0x15641ce829a81db 0x7c2082ca5509ee 0x414452850d03de 0x744ec8769015a)))))) (q (q (q (q (q (w 0x205c02b84830876 0x209400d82b71032 0x2160428b9080af 0xc64121800f00b9) (w 0xdfc1f8897d13d6 0x189c27c81cd010a 0xe740e3405d8c5e 0x17452a80ed0ab2)) (q (w 0x193417a862700ae 0x13e401083210ba2 0xf1c050405d9036 0x120c243895b0ed2) (w 0x40c1268271015a 0x76c0b587850e72 0x2954286814f0efa 0x16042b3882703d2))) (q (q (w 0x157415b805d0c86 0x204427c881b0042 0xc842eb85d1103e 0x209400d85c51032) (w 0x80c0f3850c80bb 0xa9a050c49f0192 0x22a455881a70472 0x192c27c81b90336)) (q (w 0x4ca081c5d10c8a 0xe745b584e30492 0x13dc2ac837b06fe 0x40c0e48b5714aa) (w 0x192c322809d0142 0x174427c805d09ca 0x230202ec3210bae 0x175c02e80a1848a)))) (q (q (q (w 0xd1c0248a9680bb 0xb441c380ce8207 0x1ea4390809f1722 0xc841f7810304b6) (w 0x98451c409f89f2 0x206a04fc4f9013e 0x13e432585810042 0x15c412189ea819f)) (q (w 0x48c0e481cd0372 0x2e441fa80cf0ab2 0x1744594850d0732 0x1c54e83430012) (w 0x40e02e832109f2 0x120c59782710e1d 0x66c40d821f056e 0x5ac04f8817104a))) (q (q (w 0x33c41185270036 0x40c0c4818714aa 0x2cc440a87dd0ba2 0x2a7428a855d00ba) (w 0x41619084f9000e 0x88402a86830af1 0x81410880910e9a 0x940b5855d020a)) (q (w 0x208c29385390056 0x17459888150fba 0x17440678559072a 0x13e4190818714aa) (w 0x272012c1030312 0x840dc8b57026a 0x33c2ac839d004a 0x61c017802b14aa))))) (q (q (q (q (w 0x174427c81030312 0x5b2012c3210bae 0x914205816711b2 0x87c3c288431182) (w 0x192c3908823041a 0x206c0e481a30bba 0x6e428c8ab90212 0x175c2e884f90042)) (q (w 0xc8402e88250fba 0x124c101402f804a 0x1c840e4809d14aa 0xd0c1a388a909ca) (w 0x174427c82a70c9a 0x38401780251662 0x175c190805d013e 0x206c07a8364813b))) (q (q (w 0x17443d48b1b0c5a 0x3d602e802f004a 0x175c07a80a10139 0x4c4079409d8ae6) (w 0x2304122801d01c2 0x258c2098329072e 0x192c2c0881b0a16 0x94017809d1046)) (q (w 0x174598809f102e 0x175c2e884f9104a 0x12a409a40258642 0xdf45c8876901b2) (w 0x82444680e1079a 0x27c4474824501ca 0x2cbc38c870f1182 0x2cc440a89630a4e)))) (q (q (q (w 0x13e401083fd074e 0x1f7410f814f0f0a 0x191c4118af10642 0x17442eb86491036) (w 0x324134402f804a 0x54c0418769153a 0x8446082450326 0xc840a7878509f2)) (q (w 0x205c04f85d70c8e 0x1744324881b005e 0x1164012c02511ba 0xbc22883a6805f) (w 0xcc1ef402f804a 0x20e05c802480bb 0x67c527873901f5 0xc240bf801b056e))) (q (q (w 0x209c2c0850b0a1a 0x209401284390f6e 0x20c010855d005e 0xea04ec1e309f2) (w 0x27e1408329072e 0x2ba44be839d0075 0xa040a98769013e 0x20c5278327014e)) (q (w 0x940f185cf0302 0x205c04e84f9005e 0x1c3a01dc02508b2 0x44424185db1316) (w 0x11cc430881700ae 0x842ae821f056e 0x171401d87dd09f2 0x209404188230036)))))))) (q (q (q (q (q (q (q (w 0x27601285cf005e 0x1ea44e785ed0109 0x2141218338813f 0x3c00380ed039a) (w 0x9422a809f057a 0x1864040803b005e 0x20c010856d05ea 0x20404e400f89f2)) (q (w 0x942e783dd0c32 0x2762288024810b 0x189c04e800f00ad 0x186404080850ba6) (w 0x13e40418021005e 0x11ec0f3400f8076 0x160405585fd0a1a 0xec272864d056e))) (q (q (w 0x1ecc3b485dd0b8a 0x15743be87391162 0x209c00d84f90042 0x20c0178825001e) (w 0x205a02bc0250b9e 0xadc23985fd0906 0x1df439c88b100ae 0x171427c80210aba)) (q (w 0x209c2ee80830036 0x1afc0178825001e 0xb8c285400f804a 0x10e417480cf0efa) (w 0x20c010855d004a 0xbc41285c309f2 0x1c3a02bc5d307d2 0x233c0888539134e)))) (q (q (q (w 0x208c10f83d10a4e 0x10e440a829100ae 0x20c010855d004a 0x3c01d87dd09f2) (w 0xfa401788250b86 0x117c04e8819102e 0xee0128459004a 0x53c3b481590f09)) (q (w 0x15b43d4829102a6 0x3c01d85dd104e 0x209404184f90042 0x116440b400f805e) (w 0x2094012800f0906 0x134a007c083005e 0x114403c402585f6 0x542017c42d1682))) (q (q (w 0x25942c481bf0546 0xee27c8a830512 0x15e0d282e715d5 0xbb2040c45900b5) (w 0xca439c83970efa 0x7a41848033033e 0x1604285850d0262 0x157414583550ba6)) (q (w 0xff427c87b70042 0x120c4ec80ad003a 0x20e005801b056e 0x294019813903fd) (w 0x143452a8a410f1e 0x161c0a787530a16 0x174c3b881550b02 0x20c145835508a2))))) (q (q (q (q (w 0x120c00e89d9015a 0xec03f808107fa 0x1edc01084e50872 0x6c01782b709f2) (w 0xcb203fc42d0016 0x1394575828b0186 0x18bc326408180fe 0xa2c06e85d304f2)) (q (w 0x8fc27c802109ca 0x20603f8081024e 0x2952041c2b30559 0x11641fd40858ab2) (w 0x2ba42aa820b00ce 0xd2428d81a10646 0x4427c800706f6 0x24529837f00fe))) (q (q (w 0x25a033c42d0102 0x8427283bf0742 0xecc1f0409789f2 0x27404b8090813b) (w 0x24627284f90042 0x1f9c42780b70221 0x23d420083e910de 0x67c0b9870f0e5a)) (q (w 0x16c2e282b70906 0x7940488451005e 0x143409d85390ab2 0xc2453b8027005a) (w 0x6c033897d1012 0x13e4010855d0016 0x24216843900fe 0x10b422f8081000e)))) (q (q (q (w 0x20c00f83fe805b 0xa240ce8a0f1602 0x61c1c4401f89f2 0x8d41658a1d0ae2) (w 0xc0a7878f01c6 0x114402d892b003e 0x2c145842d06aa 0x3c01684f90042)) (q (w 0x92033c00f1682 0xb403386471536 0x2a2a012c00f0016 0x283a016c00b1536) (w 0x294c007403b8076 0x25f41ce820280cf 0x1fe27c800b15d2 0x443fd8691024d))) (q (q (w 0xdc35a87548103 0x14340f281ef0a72 0xc8c0198027010a 0x1fc18484130102) (w 0x1dcc3178057044a 0x21a432681bd1572 0x16c2e987e910f6 0x235422e8b4106aa)) (q (w 0x6c27c80590516 0x19c21684390016 0x21a2013c00f004a 0x11745a0805b0006) (w 0x94033842d004e 0xd340164027801e 0x151c599836d007e 0xb600584f90c8e)))))) (q (q (q (q (q (w 0x231422881ad03a5 0x21fc2ee816d0e4e 0x17c403840338036 0x58c22e8032806f) (w 0x2ba459485390a96 0x13e454187b70016 0x164a019c02d00b2 0x13201fc50d00ba)) (q (w 0x192c22484ed0b06 0x34135803680af 0x7040c183bd0a36 0x13e414d84f3009a) (w 0x18ac01680070016 0x15241948b7f0826 0xfc2a581d900ae 0xbf4541800b0c96))) (q (q (w 0x1e27c844908b6 0x4b2006c5f107c5 0xfec25889a3053a 0x242048007001a) (w 0x7645bf8329047a 0xbf401f854b0a92 0x116c224864b0826 0xb427c8a830016)) (q (w 0x10041f48868800f 0x270439688f508a2 0x2615b84390b8a 0x6b409a854b0261) (w 0xd742038791015a 0x1c9c39688c511ea 0x1dcc3e085c51506 0x2423d8439003a)))) (q (q (q (w 0x23541a5841307d2 0xc2442e87b710fe 0x6c0168059000e 0xcc5a084f90016) (w 0x6ac05681e6801b 0x5b429c850d02d6 0xadc43483e9001a 0x10e400e87730bba)) (q (w 0x21fc42e800908f6 0x2d0400384f90f6e 0xb402c80330612 0x10b4529800b0036) (w 0x1e012800f004e 0x7c030822b04fd 0xa24568803b0022 0x1e27c800f000e))) (q (q (w 0x20a004c289064d 0x2e2dd88ed0856 0xa240a5862f04ee 0x364b28a0f033a) (w 0xa2413b800b04f9 0x1ada005ca0f033a 0x70c15f822d0056 0x88c071810101ce)) (q (w 0x23b42dd8b3b00ca 0xf944548ab1077e 0xa24008800d041e 0x240058a0f033a) (w 0xac047822c801b 0x38c08086610386 0x67400880650446 0x1e2c4fc878c801f))))) (q (q (q (q (w 0x763cc87930f3a 0x213c42c83e912e9 0xa24007401f909a 0xd241dd83af0016) (w 0x12c0048a0f0856 0x4411183028017 0x3c0bc8064801f 0x12c2d9800b168a)) (q (w 0x146455988b7085e 0x674004800d1242 0x75a004c0110512 0x2062005c53b0a42) (w 0x1b2c2288817011a 0x2052006c439103e 0x148440a400f88be 0x2074411845f001a))) (q (q (w 0x2619080070012 0xcc425a83e70861 0x120c13281690016 0x1e1406d82a8804b) (w 0x64331881b029e 0x208c57d88250022 0x1c40e80090fba 0x1da40ad81f2804f)) (q (w 0x1f7457d8825088e 0x9c40c8007103a 0x9e00488231182 0x14408680e506c9) (w 0xd40a480ad00f6 0x148c40a89e312c6 0x87c40e8171102e 0x22c1b2402b8fba)))) (q (q (q (w 0xac19f806d0f86 0x11442e886491036 0x23043ee8afb104a 0x2a82015c007103a) (w 0x16e4218843501fe 0xb6228890f067e 0x278c4b1805500f5 0xac3a6802d102a)) (q (w 0x20942e886491036 0x23040b88afb043e 0x243ee852308a2 0x205c003881d1046) (w 0x2302015c819004e 0xac001803115f6 0x1c40e8027102e 0x9e00487dd1046))) (q (q (w 0xad2015c4830015 0xfa4241843b0016 0x1c40e80030062 0xce57d801a805b) (w 0x1c40e80030062 0x1c8411d8ad8806f 0x1ad43a689b715ae 0xc9c40a89e3087a)) (q (w 0xc429d80ad006e 0x1174003881d0006 0x1f74013802d1036 0x11ba01bc8230012) (w 0x34439880f90572 0x1ce4493821f042e 0x173400586d70e1e 0x10f420d80470bba))))))) (q (q (q (q (q (q (w 0xc9c55f8815104e 0x171c291881f1022 0xc018853b07d2 0xb440d8007103a) (w 0x208c00487dd006e 0x5343a6402d804e 0x45456b81d100c6 0x12343b480c71396)) (q (w 0xdc5648298806f 0x2bec00d8abf104e 0x11442e387dd0a46 0x207455e88250a76) (w 0xbdc3cb81568077 0x1ccc39686a90df6 0x210c10f80370532 0x1f742918abf104e))) (q (q (w 0x2af44128451103a 0x1e14019803b015a 0x4455e81d5104a 0x278c3ee8823103a) (w 0x9c01688191456 0x87201bc0070012 0x229c50d82d905ba 0x280c1c286b1118a)) (q (w 0x10cc21a84b50662 0xfac0a7878501ca 0xf442e388110b56 0x43c07287848077) (w 0x23a420380ad029e 0x3140e8403f8d66 0x10d408a804781d2 0x280c028833101be)))) (q (q (q (w 0xfc1e885231466 0x148c01d81530ed2 0x11c089403b8b8e 0xfc5198051022a) (w 0xf9c1fb81530ed2 0x209417288270076 0xdc40d8963004a 0x28ac228881513c6)) (q (w 0xff42e3802d1032 0x208c00487dd0a46 0x960138007103a 0xfbc54480bd0395) (w 0x2c3c066830e805b 0x28dc0038a97005a 0x1ae201bc3ef08b2 0x10b4012c027004a))) (q (q (w 0x7f44c4806e804f 0xee11b80cb0176 0x35c07189750f25 0x9e22e8026807f) (w 0x11e0b8891102bd 0x11e023847b04e5 0x16a025c9df0465 0xb34025404d80ea)) (q (w 0x4c03b80cb16aa 0x8dc142887b0022 0x17d432682588097 0x15e51b801880ab) (w 0x1ce202ec00310c6 0x218c450848304e6 0x226403a82d5097a 0xadc43d88b9074a))))) (q (q (q (q (w 0x21ec4428607112e 0x9c025801b0fe2 0x1c004805d004a 0x1e6422c80d480c3) (w 0x1960aa8759029e 0x1fbc42a80690d35 0x10ec24182b7064e 0x8c4032886307d2)) (q (w 0x221402e889700c2 0x12c00d87f110f6 0x1c0048025004e 0x1104058815c8097) (w 0x249c34c869d0906 0x3ac01b405d8d36 0x1865298024806f 0xda025c04b10de))) (q (q (w 0x12a01bc0250022 0x92025c0250516 0x2bec42b40658516 0x1104146406790a6) (w 0x3ac01d801480d3 0x6402d406d883a 0x213c03380718006 0x16c032807480cf)) (q (w 0x18c037407f804a 0x25408a8ad701ba 0x1ba031c0c908b2 0x38c0b28ae7009e) (w 0x2b43ab814f0f26 0xadc24189d902aa 0xc0a988870eea 0x1e3a027c44110d6)))) (q (q (q (w 0x42c037c0e3029e 0xd40288149015a 0x1e4001821f00f6 0x13c0b88b6f061a) (w 0xbbc03f83fd0882 0x12c032806100ce 0xc9c0038009004a 0x15c00b403580ca)) (q (w 0x5543a440178fce 0x940a9876500c6 0x2401a804b00ca 0xac19387e2809f) (w 0x13c3f283e90876 0x1fac3f380170fe6 0x12c0048007006a 0x13200bc06100ca))) (q (q (w 0x1fcc4f9816b0f76 0x1dc3f180710196 0x1fac11b83270026 0x1bc00a402b8fce) (w 0x2c44440358076 0x38c00e801f118e 0x27cc00a816b01ae 0x32c2e184830556)) (q (w 0x1dc1f480310db2 0x4c02d80710506 0x1d401a8237064e 0x2b40cc400b8036) (w 0x8dc50c826302d6 0x157410a8142803b 0x15dc25a84b70c7a 0x167c53884251146)))))) (q (q (q (q (q (w 0x76406b8501052a 0x5412885ef02d6 0x2b418889f31372 0x1c4c53787ab0802) (w 0x1cbc21388f50df6 0xb1418987270e5a 0x148c29d801d0556 0x170c21d83e9046e)) (q (w 0xa943c9401d8906 0x27a4008801d029e 0x16a00ec031046e 0x18dc00e801f9682) (w 0x1c3a00ec02b0022 0x1dc45b484871366 0x213c0b582c507a2 0xec19389f304c6))) (q (q (w 0x21ac43885230a76 0x2c31b89e9003a 0x5c00d82370056 0x44003806500c2) (w 0x12c01380250012 0x22ac458898e8017 0x18f200bc53b0b82 0x15741ac83530716)) (q (w 0x1c3c0d7814316d2 0x64400b86810dae 0x273c4f9827702d6 0x2d5406582ab124a) (w 0x1a2c03b80d70db2 0x14ec29180110026 0x8dc4f4861910ea 0x214200bc7e9043e)))) (q (q (q (w 0x1544348017064e 0xc02b885c802f 0x1b4434801710fa 0x1fa443a8033002f) (w 0xc5298868803b 0x16200ec01d10fa 0xdc434801915f6 0x21d400b801b0fd2)) (q (w 0x12c00e885d146e 0x9c0038009004a 0x26012828b0016 0x206a005cb4110b9) (w 0xe4143401794a6 0x42ee85cd01a2 0x1ce4572835f10fe 0x1ec414586b30dae))) (q (q (w 0x10f418682b70356 0x15cc001802907d2 0x6a40b88877106a 0x21a41e4800b0a4a) (w 0x21d440d8009002e 0xfa44704001800e 0x35c365805b01c6 0x3dc4348a0f0872)) (q (w 0x2a6c02c87c1149e 0x1fa41448ae510fe 0x6004881b0002 0x67428c858902a1) (w 0x1e1c04d86608007 0x8dc2c481e11242 0x1082005c0a90796 0x1324198873b12e6))))) (q (q (q (q (w 0x9bc434817706ba 0x104183809b01e2 0x1e44001800b0386 0x5840548bb701ae) (w 0x8dc3e0819d0796 0x10e4570857305fe 0xa14572887f0bae 0x3f456c400384b2)) (q (w 0xa142eb8237000e 0x206c000801b0006 0x231c3c840038012 0x1144125848d10d2) (w 0x1dcc137807500b6 0x1704572887f0bae 0x2b842b9825905fe 0x2e11b82850556))) (q (q (w 0x25d403a83e900b5 0x2324547879110d2 0x32c00582c50342 0x1f0406b80030db2) (w 0x21d42eb8439046e 0xbfc572887f000e 0xa14570857304b2 0x2440d80010036)) (q (w 0x26240658a0a8007 0xc11b8285002a 0x640d80010036 0xe2e185c110bd) (w 0x600082a10011 0x2e39686fb1385 0x5e1f484bd00d1 0x14c50986ad0675)))) (q (q (q (w 0x1a5c36784c10972 0x170401c840100d2 0x5c2ee830d0a4a 0x1b0440c40198906) (w 0xadc02e824e803b 0xfa400e801b02e2 0x207429285c10b5e 0x173425e8256804b)) (q (w 0x17f415b801b003a 0x249c1e288c50e62 0x9420080190d92 0x242b985dd02de) (w 0x14942e0881f1022 0x4241834b12c6 0x1c40e8817061a 0x230434e89c28033))) (q (q (w 0x13d41f484010d9e 0xba455687b70d7e 0x120c1868019104e 0x4004881712c6) (w 0xd2c003881d0b82 0x209c22c8aac8033 0x8644d6401d8012 0x34419282570322)) (q (w 0x11c34086d70e72 0x173425e8459056e 0x15cc21f801d0bba 0x207429280010012) (w 0xb200ec019000e 0x2a5c5898601019a 0x53c3c280e50412 0x7440c844507de))))))))) (q (q (q (q (q (q (w 0xd2c3d48001000e 0x7600c8a490032 0xcda012ca490031 0x32434e87330132) (w 0x1fbc3b4869913e2 0x2ab441382b7128e 0x169c012817108b2 0x149400c801d0b5e)) (q (w 0x20742e080010012 0x1afc08a4019800e 0xeac03583e9015a 0x55447a874d13aa) (w 0x170415b85fd0e5a 0x7618684830bba 0x3400b83510cd1 0x6c36081231032))) (q (q (w 0x120c1a58963003a 0xa4c17486cb102e 0x1c40e80010012 0x2e42006c0190fba) (w 0x189200cc3d907b6 0x28dc226801901fe 0x206440a84430012 0x962688364803b)) (q (w 0x20640008a69003a 0x1c8200ec00d102a 0x1c82013c04101de 0x10d42dc83f712c2) (w 0x24c13684df004e 0x1c01280190c4a 0x2ab419f800109ca 0x3440a8819089a)))) (q (q (q (w 0x189200ec01d0012 0x12447780190376 0x10c42eb85b907ea 0x113419f801d086e) (w 0x3440a80091032 0x2e4418a8816803b 0xdd4198833d0cd2 0x34402f402586ee)) (q (w 0x249c21388c50e62 0xfa421d84010d92 0x12f42ee85c10906 0x10c0d840278b9a) (w 0x159c41983c10376 0x205c51b83151722 0x20741b88309004e 0x209c00c8025000e))) (q (q (w 0x20542b9801d0c6a 0xa60048001001a 0x1ea420b83f306c1 0xc0c06082a88057) (w 0x19a440b802b0046 0xa4198804506ce 0x18d441387a9004a 0x205400c8001003a)) (q (w 0x1ca011c009001a 0x73c3738427118a 0xcc4188832f0786 0xfa4334843b004e) (w 0x207440f88170906 0x9e2e684bd102a 0x125c03e80c90169 0xfc440a837f000e))))) (q (q (q (q (w 0xdfc01380298552 0x209c007802308c2 0x15cc00680070c6a 0x8e00e80010012) (w 0x205422a80290001 0x28c2c74029801a 0x10c0dd89cd034e 0x642b38833004a)) (q (w 0x209c08f802909b6 0x28dc55784550c86 0x17d400084e5000e 0x1074004800d102a) (w 0x136a012c023003a 0x240038aad04da 0x6422f800109ca 0x1074004800d102a))) (q (q (w 0x660128023003a 0x209a007c00d001d 0xdfc0078aad004e 0x74012801908c2) (w 0x242b98007001a 0x1074069400d8002 0x3441280091666 0x344128b330d7e)) (q (w 0xfb43f7400d8012 0x23d43be87e710d6 0x1c9c39689f1118a 0xadc24189c10e66) (w 0x26b41588212801f 0x1a04359805d06be 0x1fd40cf852502e2 0x2224449883f10e6)))) (q (q (q (w 0x276405780b3001e 0x3200cc483056e 0x2c2fe401d85a6 0x63c11785fc8017) (w 0x231439888a10efa 0x27542a186c9124e 0x5c1f483c5031a 0x17742e084bd0b9a)) (q (w 0x3200bc4410906 0x1bc13d402394a6 0x6c2ae800e804b 0x16ec11b80210106) (w 0x11042e1800d000e 0x28bc044400f8002 0x94c00a89f301c6 0x6c04381550ea6))) (q (q (w 0x15742b385870032 0x170c00e8643000e 0x644000844105f2 0xa2c2eb8023033a) (w 0x125200cc009001a 0x9e1298b15058a 0x9c00d82b70015 0x120c00c802109ea)) (q (w 0x4c00080110b86 0x1f9c0d0830d0516 0x94011800d033a 0x4006828b0bba) (w 0x21ac4278023001e 0x3400f80070046 0x191c01188708017 0x2e0058009003a)))))) (q (q (q (q (w 0x74323802f0019 0x2d04006400f8012 0x2cc00282d68033 0x17f44ec83350e4e) (w 0x6402d84830cd2 0x242b9843f05f2 0x177400584bd001a 0xadc2e28001029e)) (q (w 0x1ce412b4005801e 0x1f8c0ed82730746 0x120c21d866907aa 0x38c02d88db046a) (w 0x342b9828b00ea 0x173425e801d0c86 0x24005841d05fa 0x1c42982b70bba))) (q (q (w 0x3c0a780050f16 0x38c3c540058002 0x1db40638015029e 0x34142800102a6) (w 0x5200cc0050036 0x54c3ba803f017e 0x4c02d83e9002e 0x2c2b9800700ea)) (q (w 0x10e411b800f0002 0x6c00682850bae 0x1600c8009000a 0xf45d2400b8d3e) (w 0x19a421d84050846 0x120c0a785cd07d2 0x5e48d842c801f 0x23d400b84bd001d)))) (q (q (q (w 0x17f4393872d084e 0xc15b805b0906 0x1c01180790bba 0x74323800d0002) (w 0x6c002834b0012 0xe0068b410016 0x1fba002c42d0019 0x1c22005c2b716e6)) (q (w 0x545aa80130176 0x1fd4005801b046e 0x1e7407180f7046a 0x1b3c4f8869d029e) (w 0xb6c1f489d50da6 0x16c4398859107e 0x3403a802308be 0x7742b98a070022))) (q (w 0xc00388890002 0x142e780090c86 0x3a 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h27 h28 h32 h64 h76 h115 h116 h122 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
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
  have good : Claims4 f s1465659 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4040,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1157 85),Z2138,Z3183⟩,⟨⟨Z335,Z4142,Z335,Z335⟩,Z1422,Z2340,Z3509⟩,⟨(R u76 Z600 76),(R u101 (R u65 Z1692 65) 101),Z2563,Z3783⟩,⟨Z925,(R u101 Z1894 101),Z2887,Z3963⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4060 u27 27),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1201,Z2192,(R Z3234 u64 64)⟩,⟨(R u65 Z441 65),(R u85 Z1487 85),Z2370,Z3614⟩,⟨Z651,Z1756,Z2659,Z3854⟩,⟨(R u115 Z980 115),Z1958,(R u57 Z2921 57),Z3982⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4095,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u121 Z1280 121),Z2234,Z3293⟩,⟨Z492,Z1533,Z2390,Z3666⟩,⟨(R Z772 u80 80),(R u115 Z1801 115),Z2770,Z3886⟩,⟨(R Z1039 u116 116),Z2009,(R u57 Z2951 57),Z4000⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4119,(R u76 Z176 76),(R u76 Z176 76)⟩,(R Z1336 u122 122),Z2276,Z3333⟩,⟨(R u76 Z543 76),Z1591,Z2433,Z3737⟩,⟨(R u21 (R u1 Z849 1) 21),Z1843,Z2815,Z3941⟩,⟨(R u85 Z1104 85),Z2058,(R u57 Z3112 57),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4045,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1167 85),Z2142,Z3193⟩,⟨⟨(R Z352 u69 69),Z4147,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u124 Z1429 124),Z2346,Z3515⟩,⟨(R u76 Z611 76),Z1712,Z2586,Z3823⟩,⟨Z929,(R u101 (R Z1904 u69 69) 101),Z2894,Z3968⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4079,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1221,Z2201,Z3240⟩,⟨(R u65 Z450 65),Z1496,Z2375,Z3619⟩,⟨Z702,Z1760,(R u37 (R u21 Z2710 21) 37),Z3874⟩,⟨Z989,(R u37 Z1971 37),(R u57 Z2925 57),(R Z3986 u27 27)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4101,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1294,(R u124 Z2255 124),(R u124 Z3302 124)⟩,⟨(R u76 Z498 76),Z1545,Z2401,Z3707⟩,⟨(R u32 (R u16 Z780 16) 32),Z1813,Z2791,Z3900⟩,⟨(R u85 Z1060 85),Z2019,(R u57 Z2955 57),Z4006⟩⟩,⟨⟨⟨Z183,Z4124,Z183,Z183⟩,(R Z1340 u122 122),(R u101 Z2307 101),Z3341⟩,⟨(R u76 Z547 76),Z1597,(R u16 Z2450 16),Z3759⟩,⟨(R u85 (R u65 Z875 65) 85),Z1849,(R u115 Z2839 115),(R Z3945 u27 27)⟩,⟨(R u85 Z1108 85),(R u57 Z2067 57),(R u121 Z3137 121),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4051 u27 27),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1171 85),Z2158,(R Z3206 u122 122)⟩,⟨⟨Z402,Z4159,Z402,Z402⟩,(R u124 (R u76 Z1436 76) 124),Z2356,Z3525⟩,⟨(R u76 Z615 76),Z1729,(R (R Z2593 u116 116) u122 122),Z3828⟩,⟨Z936,(R u101 Z1932 101),(R Z2910 u116 116),Z3972⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4083,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1235,(R Z2217 u123 123),Z3247⟩,⟨Z478,Z1507,Z2380,Z3652⟩,⟨(R Z720 u80 80),Z1765,(R u101 (R u85 Z2736 85) 101),Z3878⟩,⟨(R Z1013 u28 28),(R u101 Z1986 101),(R u57 Z2929 57),Z3992⟩⟩,⟨⟨⟨Z141,Z4105,Z141,Z141⟩,(R Z1311 u28 28),(R u124 (R u76 Z2259 76) 124),Z3318⟩,⟨Z502,(R Z1550 u96 96),Z2421,Z3713⟩,⟨(R u32 (R u16 Z791 16) 32),Z1824,Z2796,Z3907⟩,⟨(R u85 Z1065 85),Z2028,(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),Z4010⟩⟩,⟨⟨⟨Z190,Z4131,Z190,Z190⟩,Z1379,(R u101 Z2316 101),Z3424⟩,⟨Z554,(R Z1603 u96 96),(R Z2483 u80 80),Z3763⟩,⟨Z898,(R Z1865 u116 116),Z2856,Z3951⟩,⟨(R u85 Z1112 85),(R u121 Z2096 121),(R u121 Z3150 121),Z4030⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4055 u27 27),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u32 Z1193 32),(R Z2168 u122 122),Z3211⟩,⟨⟨(R u1 Z408 1),Z4164,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1475 85),Z2365,Z3568⟩,⟨Z645,Z1752,(R (R (R u115 Z2642 115) u116 116) u123 123),Z3832⟩,⟨(R u115 Z969 115),(R u101 Z1937 101),(R u57 Z2917 57),Z3977⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4087,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u121 Z1268 121),Z2223,(R Z3260 u123 123)⟩,⟨(R u76 Z486 76),(R u32 Z1515 32),Z2385,Z3658⟩,⟨Z761,(R Z1788 u51 51),Z2753,Z3882⟩,⟨Z1020,(R u101 Z1996 101),(R u121 Z2942 121),Z3996⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4113,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1319,(R u124 (R u76 Z2265 76) 124),Z3325⟩,⟨(R (R Z533 u12 12) u27 27),(R u32 Z1557 32),Z2428,Z3719⟩,⟨Z830,Z1836,Z2803,Z3914⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2043,(R u124 (R (R Z3103 u116 116) u123 123) 124),Z4016⟩⟩,⟨⟨⟨Z288,Z4136,Z288,Z288⟩,(R Z1390 u123 123),Z2325,Z3500⟩,⟨(R u76 Z593 76),(R u37 (R u1 Z1666 1) 37),(R u121 (R u115 Z2516 115) 121),Z3776⟩,⟨Z921,(R u37 (R Z1888 u5 5) 37),(R Z2881 u64 64),Z3959⟩,⟨(R u21 Z1133 21),(R u121 Z2109 121),(R Z3179 u64 64),Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4041,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1158 85),Z2139,(R Z3184 u64 64)⟩,⟨⟨Z343,Z4143,Z343,Z343⟩,(R u76 Z1423 76),Z2341,Z3510⟩,⟨(R u76 Z601 76),(R u101 (R u65 Z1698 65) 101),Z2565,Z3816⟩,⟨Z926,(R u101 Z1895 101),Z2888,Z3964⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4061 u27 27),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u32 Z1202 32),Z2193,(R Z3235 u64 64)⟩,⟨(R u65 Z446 65),(R u85 Z1488 85),Z2371,Z3615⟩,⟨(R Z669 u69 69),Z1757,Z2660,Z3861⟩,⟨(R u115 Z981 115),(R u37 Z1959 37),(R u57 Z2922 57),Z3983⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4096,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1282,Z2251,(R u124 Z3295 124)⟩,⟨Z495,Z1536,Z2392,Z3668⟩,⟨(R Z773 u80 80),(R u115 Z1808 115),Z2771,Z3896⟩,⟨(R Z1040 u116 116),Z2011,(R u57 Z2952 57),Z4001⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4120,(R u76 Z178 76),(R u76 Z178 76)⟩,(R Z1337 u122 122),(R u37 Z2284 37),Z3335⟩,⟨(R u76 Z544 76),Z1592,Z2434,Z3746⟩,⟨(R u85 (R u65 Z862 65) 85),Z1844,(R Z2829 u51 51),Z3942⟩,⟨(R u85 Z1105 85),Z2060,(R u57 Z3117 57),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4046,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1168 85),Z2143,Z3198⟩,⟨⟨Z391,Z4154,Z391,Z391⟩,(R u124 (R u76 Z1430 76) 124),Z2347,Z3519⟩,⟨(R (R u76 Z612 76) u80 80),Z1723,(R (R Z2588 u116 116) u122 122),Z3825⟩,⟨Z930,(R u37 Z1908 37),Z2900,Z3969⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4080,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1227,Z2205,Z3241⟩,⟨Z455,Z1500,Z2376,Z3620⟩,⟨Z717,Z1761,(R u37 (R u21 Z2716 21) 37),Z3875⟩,⟨(R Z1010 u28 28),(R u37 Z1974 37),(R u57 Z2926 57),Z3989⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4102,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1305,(R u76 Z2256 76),(R u124 Z3307 124)⟩,⟨(R u76 Z499 76),Z1546,Z2412,Z3708⟩,⟨(R u16 Z781 16),Z1818,Z2792,Z3901⟩,⟨(R u85 Z1061 85),Z2022,(R u57 Z2956 57),Z4007⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4125,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1372,(R u101 Z2310 101),Z3351⟩,⟨(R u76 Z548 76),Z1598,(R Z2456 u64 64),Z3760⟩,⟨Z883,Z1853,(R u115 Z2849 115),Z3948⟩,⟨(R u85 Z1109 85),(R u57 Z2070 57),(R u121 Z3138 121),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4052 u27 27),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u32 Z1187 32),(R Z2164 u122 122),(R Z3207 u122 122)⟩,⟨⟨(R Z403 u80 80),Z4160,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u124 (R u76 Z1440 76) 124),Z2359,Z3563⟩,⟨(R (R u76 Z616 76) u80 80),Z1732,(R u115 Z2636 115),Z3829⟩,⟨(R (R Z962 u27 27) u51 51),(R u101 Z1933 101),(R Z2911 u116 116),Z3973⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4084,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u57 Z1242 57),(R Z2219 u123 123),Z3252⟩,⟨Z479,(R u32 Z1511 32),Z2381,Z3653⟩,⟨(R Z721 u80 80),Z1770,(R u101 (R u85 Z2742 85) 101),Z3879⟩,⟨(R Z1014 u28 28),(R u101 Z1987 101),(R u121 Z2939 121),Z3993⟩⟩,⟨⟨⟨Z151,Z4106,Z151,Z151⟩,(R Z1312 u28 28),(R u124 Z2261 124),Z3319⟩,⟨Z503,(R Z1552 u96 96),Z2424,Z3715⟩,⟨(R u32 (R u16 Z793 16) 32),Z1825,Z2797,Z3908⟩,⟨(R u85 Z1066 85),Z2029,(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124),Z4013⟩⟩,⟨⟨⟨Z284,Z4132,Z284,Z284⟩,Z1381,(R u101 Z2317 101),Z3430⟩,⟨Z555,(R u32 (R u16 Z1609 16) 32),(R Z2485 u80 80),Z3764⟩,⟨Z901,(R Z1868 u116 116),Z2859,Z3952⟩,⟨Z1129,(R u121 Z2100 121),Z3155,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4056 u27 27),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1195,(R Z2169 u122 122),Z3231⟩,⟨⟨(R u65 Z434 65),Z4167,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1481 85),Z2366,Z3569⟩,⟨Z647,Z1753,(R (R (R u115 Z2644 115) u116 116) u123 123),Z3833⟩,⟨Z970,(R u101 Z1938 101),(R u57 Z2918 57),Z3979⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4088,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u121 Z1271 121),Z2224,(R Z3262 u123 123)⟩,⟨(R u76 Z488 76),(R u32 Z1516 32),Z2387,Z3660⟩,⟨Z762,(R Z1791 u51 51),Z2764,Z3883⟩,⟨Z1023,(R u101 Z1997 101),(R u121 Z2943 121),Z3997⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4114,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1325,(R u124 Z2266 124),Z3327⟩,⟨(R u76 Z539 76),(R u32 Z1561 32),Z2429,Z3721⟩,⟨(R u21 (R u1 Z836 1) 21),Z1839,Z2804,Z3916⟩,⟨Z1076,Z2049,Z3105,Z4017⟩⟩,⟨⟨⟨Z290,Z4137,Z290,Z290⟩,(R Z1391 u123 123),Z2329,Z3501⟩,⟨(R u76 Z594 76),(R u37 (R u1 Z1672 1) 37),Z2541,Z3778⟩,⟨Z922,(R u101 Z1889 101),(R Z2883 u64 64),Z3960⟩,⟨(R u21 Z1142 21),Z2112,(R Z3180 u64 64),Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4042,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1159 85),Z2140,Z3186⟩,⟨⟨Z346,Z4144,Z346,Z346⟩,(R u124 Z1424 124),Z2342,Z3512⟩,⟨(R u76 Z605 76),(R u101 (R u65 Z1703 65) 101),Z2566,Z3820⟩,⟨Z927,(R u101 Z1896 101),Z2889,(R Z3965 u27 27)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4063 u27 27),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1214,Z2194,(R Z3236 u64 64)⟩,⟨(R u65 Z447 65),(R u85 Z1490 85),Z2373,Z3616⟩,⟨(R Z670 u69 69),Z1758,Z2663,Z3868⟩,⟨(R u115 Z982 115),(R u37 Z1961 37),(R u57 Z2923 57),Z3984⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4099,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1288,(R u124 Z2252 124),(R u124 Z3296 124)⟩,⟨(R u76 Z496 76),Z1543,Z2394,Z3670⟩,⟨(R Z774 u80 80),(R u115 Z1810 115),Z2778,Z3897⟩,⟨(R Z1041 u116 116),Z2016,(R u57 Z2953 57),Z4002⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4122,(R u76 Z181 76),(R u76 Z181 76)⟩,(R Z1338 u122 122),Z2299,Z3337⟩,⟨(R u76 Z545 76),Z1595,Z2435,Z3756⟩,⟨(R u85 (R u65 Z868 65) 85),Z1845,(R u115 Z2837 115),Z3943⟩,⟨(R u85 Z1106 85),Z2061,(R u57 Z3118 57),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4048,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1169 85),Z2152,Z3199⟩,⟨⟨(R Z400 u80 80),Z4155,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u76 Z1434 76),Z2348,Z3521⟩,⟨(R (R u76 Z613 76) u80 80),Z1726,(R (R Z2589 u116 116) u122 122),Z3826⟩,⟨Z932,(R u37 Z1910 37),(R Z2906 u116 116),Z3970⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4081,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1230 u96 96),Z2207,Z3245⟩,⟨Z459,(R u32 Z1501 32),Z2378,Z3645⟩,⟨(R Z718 u80 80),Z1762,(R u37 (R u21 Z2719 21) 37),Z3876⟩,⟨(R Z1011 u28 28),Z1983,(R u57 Z2927 57),Z3990⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4103,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1309 u28 28),(R u124 Z2257 124),(R Z3314 u96 96)⟩,⟨(R u76 Z500 76),(R Z1548 u96 96),Z2415,Z3710⟩,⟨(R u32 (R u16 Z785 16) 32),Z1821,Z2793,(R Z3902 u27 27)⟩,⟨(R u85 Z1062 85),Z2023,(R u57 Z3011 57),Z4008⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4128,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1375,(R u101 Z2311 101),Z3359⟩,⟨Z550,Z1599,Z2472,Z3761⟩,⟨Z894,Z1855,(R u115 Z2850 115),Z3949⟩,⟨(R u85 Z1110 85),(R u57 Z2080 57),(R u121 Z3143 121),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4053 u27 27),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1189,(R Z2166 u122 122),(R Z3209 u122 122)⟩,⟨⟨(R Z404 u80 80),Z4161,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1447,Z2361,Z3564⟩,⟨(R (R u76 Z617 76) u80 80),Z1749,(R u115 Z2639 115),Z3830⟩,⟨Z967,(R u101 Z1934 101),(R u57 Z2914 57),Z3975⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4085,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u57 Z1245 57),(R Z2220 u123 123),(R Z3258 u123 123)⟩,⟨(R Z480 u12 12),(R u32 Z1512 32),Z2382,Z3654⟩,⟨(R Z723 u80 80),Z1774,(R u101 (R u85 Z2745 85) 101),Z3880⟩,⟨(R Z1015 u28 28),(R u101 Z1988 101),(R u121 Z2940 121),Z3994⟩⟩,⟨⟨⟨Z160,Z4110,Z160,Z160⟩,Z1313,(R u124 Z2263 124),Z3321⟩,⟨Z504,Z1553,Z2426,Z3716⟩,⟨(R u32 (R u16 Z797 16) 32),Z1830,Z2798,Z3909⟩,⟨(R u85 Z1068 85),Z2030,(R u124 (R (R Z3101 u122 122) u123 123) 124),Z4014⟩⟩,⟨⟨⟨Z285,Z4133,Z285,Z285⟩,Z1384,(R u101 Z2320 101),Z3445⟩,⟨Z556,(R u32 (R u16 Z1614 16) 32),Z2488,Z3774⟩,⟨Z903,(R Z1869 u116 116),Z2862,Z3953⟩,⟨(R u21 Z1130 21),(R u121 Z2102 121),Z3158,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4057 u27 27),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u32 Z1199 32),Z2170,(R Z3232 u64 64)⟩,⟨(R u65 Z437 65),(R u85 Z1482 85),Z2367,Z3570⟩,⟨Z648,Z1754,(R (R (R u115 Z2645 115) u116 116) u123 123),Z3837⟩,⟨(R u115 Z971 115),(R u101 Z1939 101),(R u57 Z2919 57),Z3980⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4092,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u121 Z1274 121),Z2225,(R Z3263 u123 123)⟩,⟨(R u76 Z489 76),Z1519,Z2388,Z3663⟩,⟨Z766,(R u115 Z1797 115),Z2765,Z3884⟩,⟨Z1036,(R u101 Z1998 101),(R u121 Z2944 121),Z3998⟩⟩,⟨⟨⟨Z174,Z4115,Z174,Z174⟩,Z1328,(R u124 (R u76 Z2268 76) 124),Z3328⟩,⟨(R u76 Z541 76),(R u32 Z1562 32),Z2430,Z3722⟩,⟨(R u21 (R u1 Z842 1) 21),Z1840,Z2806,Z3917⟩,⟨(R u21 Z1085 21),Z2050,(R u57 Z3106 57),(R Z4018 u27 27)⟩⟩,⟨⟨⟨Z331,Z4139,Z331,Z331⟩,(R Z1392 u123 123),Z2330,Z3505⟩,⟨(R u76 Z595 76),(R u37 (R u1 Z1677 1) 37),Z2560,Z3780⟩,⟨Z923,(R u101 Z1890 101),(R Z2884 u64 64),Z3961⟩,⟨(R u21 Z1144 21),Z2117,(R Z3181 u64 64),Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4044,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1166 85),Z2141,Z3187⟩,⟨⟨(R Z349 u69 69),Z4146,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u76 Z1428 76),Z2345,Z3514⟩,⟨(R u76 Z606 76),(R u101 (R u65 Z1704 65) 101),Z2567,Z3821⟩,⟨Z928,(R u101 Z1898 101),Z2893,Z3967⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4064 u27 27),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1215,Z2195,Z3239⟩,⟨(R u65 Z449 65),(R u85 Z1493 85),Z2374,Z3617⟩,⟨Z671,Z1759,Z2666,Z3873⟩,⟨Z983,(R u37 Z1970 37),(R u57 Z2924 57),(R Z3985 u27 27)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4100,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1293,(R u76 Z2253 76),(R u124 Z3301 124)⟩,⟨(R u76 Z497 76),Z1544,Z2399,Z3680⟩,⟨(R Z775 u80 80),(R u115 Z1811 115),Z2790,Z3898⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2017,(R u57 Z2954 57),Z4005⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4123,(R u76 Z182 76),(R u76 Z182 76)⟩,(R Z1339 u122 122),(R u101 Z2304 101),Z3339⟩,⟨(R u76 Z546 76),Z1596,(R u16 Z2439 16),Z3758⟩,⟨(R u85 (R u65 Z873 65) 85),Z1848,(R u115 Z2838 115),Z3944⟩,⟨(R u85 Z1107 85),Z2064,(R u121 Z3132 121),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4049,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1170 85),Z2154,(R Z3205 u122 122)⟩,⟨⟨(R Z401 u80 80),Z4158,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u124 Z1435 124),Z2353,Z3524⟩,⟨(R (R u76 Z614 76) u80 80),Z1727,(R (R Z2591 u116 116) u122 122),Z3827⟩,⟨Z934,(R u37 Z1913 37),(R Z2908 u116 116),Z3971⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4082,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1232 u96 96),Z2214,Z3246⟩,⟨Z469,(R u32 Z1504 32),Z2379,Z3651⟩,⟨(R Z719 u80 80),Z1763,(R u37 (R u21 Z2720 21) 37),Z3877⟩,⟨Z1012,(R u101 Z1985 101),(R u57 Z2928 57),Z3991⟩⟩,⟨⟨⟨Z139,Z4104,Z139,Z139⟩,(R Z1310 u28 28),(R u76 Z2258 76),Z3317⟩,⟨(R u76 Z501 76),(R Z1549 u96 96),Z2417,Z3712⟩,⟨(R u32 (R u16 Z787 16) 32),Z1822,Z2794,Z3906⟩,⟨(R u85 Z1064 85),Z2025,(R u124 Z3097 124),Z4009⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4129,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1378,(R u101 Z2313 101),Z3412⟩,⟨Z551,(R Z1601 u96 96),Z2475,Z3762⟩,⟨Z896,Z1859,(R u115 Z2851 115),Z3950⟩,⟨(R u85 Z1111 85),(R u121 Z2093 121),(R u121 Z3144 121),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4054 u27 27),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1191 32),(R Z2167 u122 122),(R Z3210 u122 122)⟩,⟨⟨(R Z405 u80 80),Z4163,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u21 Z1449 21),Z2362,Z3566⟩,⟨(R Z639 u5 5),Z1750,(R (R (R u115 Z2641 115) u116 116) u123 123),Z3831⟩,⟨Z968,(R u101 Z1936 101),(R u57 Z2915 57),Z3976⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4086,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u121 Z1265 121),(R Z2221 u123 123),(R Z3259 u123 123)⟩,⟨(R Z481 u12 12),(R u32 Z1513 32),Z2383,Z3656⟩,⟨Z724,Z1783,(R u101 (R u85 Z2746 85) 101),Z3881⟩,⟨Z1017,(R u101 Z1995 101),(R u121 Z2941 121),Z3995⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4112,(R Z162 u12 12),(R Z162 u12 12)⟩,(R Z1314 u28 28),(R u76 Z2264 76),Z3322⟩,⟨Z512,(R u32 Z1556 32),Z2427,Z3718⟩,⟨(R u16 (R Z799 u12 12) 16),Z1831,Z2802,Z3910⟩,⟨(R u85 Z1069 85),Z2031,(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),Z4015⟩⟩,⟨⟨⟨Z287,Z4135,Z287,Z287⟩,(R Z1389 u123 123),(R u101 Z2322 101),Z3475⟩,⟨Z564,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z2511 u51 51),Z3775⟩,⟨Z920,(R Z1870 u116 116),(R Z2880 u64 64),Z3957⟩,⟨(R u21 Z1131 21),(R u121 Z2106 121),Z3167,(R Z4034 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4059 u27 27),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u32 Z1200 32),Z2191,(R Z3233 u64 64)⟩,⟨(R u65 Z440 65),(R u85 Z1484 85),Z2368,Z3613⟩,⟨Z650,Z1755,(R (R u115 Z2646 115) u123 123),Z3840⟩,⟨(R u115 Z972 115),(R u101 Z1941 101),(R u57 Z2920 57),Z3981⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4093,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u121 Z1277 121),Z2228,(R u124 Z3291 124)⟩,⟨Z491,Z1532,Z2389,Z3665⟩,⟨(R Z771 u80 80),(R u115 Z1799 115),Z2766,Z3885⟩,⟨(R Z1037 u116 116),(R u101 Z2000 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3999⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4116,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1331,(R u124 (R u76 Z2269 76) 124),Z3331⟩,⟨(R u76 Z542 76),(R u32 Z1563 32),Z2432,Z3724⟩,⟨(R u21 (R u1 Z847 1) 21),Z1842,Z2814,Z3940⟩,⟨(R u85 Z1103 85),Z2051,(R u57 Z3111 57),Z4020⟩⟩,⟨⟨⟨Z334,Z4140,Z334,Z334⟩,(R Z1393 u123 123),Z2335,Z3508⟩,⟨(R u76 Z599 76),(R u37 (R u1 Z1678 1) 37),Z2562,Z3782⟩,⟨Z924,(R u101 Z1891 101),(R Z2885 u64 64),Z3962⟩,⟨(R u85 Z1156 85),Z2135,(R Z3182 u64 64),Z4039⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
