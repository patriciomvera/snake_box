import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2608124 : Store4 := (node (node (node (node (node (node (lf 141838207991812) (lf 100066832859176) (lf 141838207991812) (lf 141838207991812)) (lf 16040583343) (lf 132505178595529) (lf 13577312605488242360368)) (node (lf 927837191354310790) (lf 16711606453) (lf 6376104027) (lf 1153061709118554302)) (node (lf 51129505521685) (lf 106115691372703) (lf 140202833862815) (lf 3391797)) (node (lf 56627600613383) (lf 12101532530700077006856) (lf 66528037642281) (lf 3375473))) (node (node (node (lf 10000375941) (lf 126455917625396) (lf 10000375941) (lf 10000375941)) (lf 132504104607919) (lf 14698586323) (lf 1728691)) (node (lf 10403111059) (lf 12819325083) (lf 68725987057749) (lf 141304224686305)) (node (lf 34636831121431) (lf 1441187619047702576) (lf 1585320401457348640) (lf 3522881)) (node (lf 1384489) (lf 1794255) (lf 16712016041) (lf 3416479))) (node (node (node (lf 11208351879) (lf 139650862661696) (lf 11208351879) (lf 11208351879)) (lf 12282388627) (lf 990909030104334484) (lf 17114816699)) (node (lf 117110136283283) (lf 139101174472891) (lf 139103322218709) (lf 3326211)) (node (lf 53330676293663) (lf 13490495621) (lf 15906709701) (lf 3211601)) (node (lf 1433773) (lf 1695823) (lf 15906480301) (lf 138548129792016))) (node (node (node (lf 110512261111941) (lf 126458870415456) (lf 110512261111941) (lf 110512261111941)) (lf 34638307581975) (lf 972895731106496662) (lf 1139548160517701820)) (node (lf 118208171532423) (lf 35738356244535) (lf 69825498701911) (lf 3309861)) (node (lf 1008911880453079196) (lf 127008023060679) (lf 128108608413863) (lf 3490145)) (node (lf 15906218149) (lf 16040845519) (lf 140203907735727) (lf 2080894)))) (node (node (node (node (lf 9798992004) (lf 123156577386536) (lf 9798992004) (lf 9798992004)) (lf 62125695688745) (lf 132505178595473) (lf 141303419347153)) (node (lf 7674566190327676371080) (lf 16711688373) (lf 14832853147) (lf 141304359002361)) (node (lf 103914654638235) (lf 140200686117023) (lf 140202699579599) (lf 3424567)) (node (lf 10847144912193109417990) (lf 119311039013061) (lf 16712016103) (lf 3506545))) (node (node (node (lf 13221666949) (lf 105565330604086) (lf 13221666949) (lf 13221666949)) (lf 132504104607917) (lf 14698569875) (lf 991285)) (node (lf 14161240211) (lf 9224227824150620029082) (lf 68725987057693) (lf 141303956250817)) (node (lf 122606352326807) (lf 1441187618913386528) (lf 123710025212121) (lf 3293511)) (node (lf 10920940888539839889416) (lf 7315529805) (lf 136904835670185) (lf 3441023))) (node (node (node (lf 13356032135) (lf 139651399532616) (lf 13356032135) (lf 13356032135)) (lf 1387141674136010772) (lf 188022797295638) (lf 1711436585126035516)) (node (lf 117110136283269) (lf 139101174472885) (lf 139103322218653) (lf 3482023)) (node (lf 53330676293649) (lf 14295801989) (lf 129757943185604) (lf 3359063)) (node (lf 3288703013) (lf 6375989319) (lf 69826572574823) (lf 1376296))) (node (node (node (lf 86321394720901) (lf 139653010145376) (lf 86321394720901) (lf 86321394720901)) (lf 170427993604118) (lf 119311441764553) (lf 210015244632158)) (node (lf 87421711769747) (lf 69823350956087) (lf 69825498701855) (lf 3326247)) (node (lf 1315079681447600132) (lf 118211393151111) (lf 1071984270166999206) (lf 3408231)) (node (lf 4228259887) (lf 53331750412361) (lf 131407143362735) (lf 116558702215196)))) (node (node (node (node (lf 4630585349) (lf 138549740404776) (lf 4630585349) (lf 4630585349)) (lf 62126769446957) (lf 132506252353741) (lf 9445818464107209818288)) (node (lf 7674638256168252833928) (lf 136352328237224) (lf 16846119067) (lf 141304358969585)) (node (lf 121506840682637) (lf 105015642808479) (lf 9371954918371161194702) (lf 3277117)) (node (lf 127004935774343) (lf 8560262138234951729288) (lf 132506789404873) (lf 3424633))) (node (node (node (lf 2617319431) (lf 109964048269376) (lf 2617319431) (lf 2617319431)) (lf 8855301943827497320616) (lf 121510599237843) (lf 2039929)) (node (lf 46731190509587) (lf 35738221977645) (lf 105181121517887267174711324) (lf 9482761497348356702400)) (node (lf 8191075032088930599054) (lf 1613893) (lf 123709890961569) (lf 3539273)) (node (lf 11342766245) (lf 14832771277) (lf 1639378441399271468) (lf 1179664))) (node (node (node (lf 40134925950981) (lf 131955623329876) (lf 40134925950981) (lf 40134925950981)) (lf 103915996995749) (lf 122610110882003) (lf 139105067180253)) (node (lf 47832446984211) (lf 139100905971885) (lf 139103053652125) (lf 3211529)) (node (lf 123705863954589) (lf 56630687899719) (lf 129757942939812) (lf 3539287)) (node (lf 7315234853) (lf 100949364644900102929432590) (lf 69826438291535) (lf 1638472))) (node (node (node (lf 918828892453707908) (lf 138554572243056) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819292327) (lf 136903762043081) (lf 1720444884026638398)) (node (lf 120409073901723) (lf 69823216705567) (lf 105785658223678075989245982) (lf 3506473)) (node (lf 12148121765) (lf 1035941177416278150) (lf 1908841) (lf 3195245)) (node (lf 91277957943850287122137102) (lf 62127843418185) (lf 1144046262788145326) (lf 105563719991326)))) (node (node (node (node (lf 9463472261) (lf 109963242962996) (lf 9463472261) (lf 9463472261)) (lf 62126769446929) (lf 132505178546321) (lf 2056403)) (node (lf 10134659219) (lf 12685107379) (lf 68725987057755) (lf 141304358904001)) (node (lf 8117414157133615939732) (lf 7084410014100092207262) (lf 53332690051153) (lf 3408193)) (node (lf 127005875298439) (lf 745551) (lf 16712081641) (lf 3539321))) (node (node (node (lf 4765048839) (lf 126456722931776) (lf 4765048839) (lf 4765048839)) (lf 12282405043) (lf 121510330671253) (lf 17114833147)) (node (lf 10182836931262867980292) (lf 68723839311901) (lf 139103053766869) (lf 3219847)) (node (lf 8191210140077751713934) (lf 117111747322053) (lf 9445746397716005126304) (lf 3260747)) (node (lf 8560081976655523119240) (lf 13758931085) (lf 139104396091597) (lf 105562780467216))) (node (node (node (lf 92918464454791) (lf 123159664394326) (lf 92918464454791) (lf 92918464454791)) (lf 12148056213) (lf 119311441649815) (lf 139104127525053)) (node (lf 100615985488019) (lf 9298023808194401697948) (lf 1826911) (lf 3211543)) (node (lf 106113677893777) (lf 12027736546106405347334) (lf 1612349146718330918) (lf 3375457)) (node (lf 12685025453) (lf 14027448463) (lf 140203907735783) (lf 1884262))) (node (node (node (lf 113810124972175) (lf 139654889193596) (lf 113810124972175) (lf 113810124972175)) (lf 100617327796375) (lf 136904298930377) (lf 140204578824415)) (node (lf 981886983952629915) (lf 106115691405495) (lf 123710025162959) (lf 3309867)) (node (lf 1368103) (lf 44535120437257) (lf 66527500755017) (lf 3244399)) (node (lf 16040468655) (lf 62127843385361) (lf 62129856716849) (lf 123155906297886))))) (node (node (node (node (node (lf 1106053) (lf 105564391079976) (lf 1106053) (lf 1106053)) (lf 16040452239) (lf 114912858284177) (lf 13577312604388730732592)) (node (lf 18143082831881) (lf 16711688375) (lf 14967087323) (lf 1153061709118423230)) (node (lf 51131384602653) (lf 140200686117047) (lf 140202699612375) (lf 3506485)) (node (lf 56628540203047) (lf 114912455614661) (lf 62129453998121) (lf 3441009))) (node (node (node (lf 11074117765) (lf 131953475846196) (lf 11074117765) (lf 11074117765)) (lf 132503030849681) (lf 14295916691) (lf 137454121795762)) (node (lf 12013723795) (lf 16845889723) (lf 53332555767837) (lf 141304224686273)) (node (lf 52229017165847) (lf 1441187619047702560) (lf 12986944728738600452128) (lf 3547567)) (node (lf 26940786663433) (lf 14631420108) (lf 15638012073) (lf 3359103))) (node (node (node (lf 13355835527) (lf 126457259802696) (lf 13355835527) (lf 13355835527)) (lf 837769598330101906) (lf 990910679573102740) (lf 16846119099)) (node (lf 99516339626117) (lf 103916399665309) (lf 123709890928797) (lf 3350935)) (node (lf 35736342732817) (lf 14295867589) (lf 15906709669) (lf 3375445)) (node (lf 1532077) (lf 5436465223) (lf 139104127393965) (lf 139647641436176))) (node (node (node (lf 110512261177481) (lf 131956428636256) (lf 110512261177481) (lf 110512261177481)) (lf 1396149973036613654) (lf 999917878962077846) (lf 1153060608667254972)) (node (lf 118209782210711) (lf 69823350956091) (lf 53332690001951) (lf 3211559)) (node (lf 1008911880453062800) (lf 118210990497927) (lf 127008828350631) (lf 3514795)) (node (lf 12684992653) (lf 16040714383) (lf 132507191861423) (lf 86871887822876)))) (node (node (node (node (lf 1089541) (lf 126455112319016) (lf 1089541) (lf 1089541)) (lf 62126769446959) (lf 123709085556937) (lf 9445818464107210014928)) (node (lf 7674638247921714299016) (lf 16711590057) (lf 16846151899) (lf 141304359002353)) (node (lf 121508719730843) (lf 105015911309471) (lf 122609976598687) (lf 3473719)) (node (lf 96218610196615) (lf 8560262142083443769540) (lf 15638257865) (lf 3539313))) (node (node (node (lf 13221798021) (lf 116560447045686) (lf 13221798021) (lf 13221798021)) (lf 132503030833297) (lf 981902380739747986) (lf 1024085)) (node (lf 7748434236364146507923) (lf 1548349) (lf 51132995575837) (lf 141303956119745)) (node (lf 87421577519247) (lf 12953575601) (lf 141302345490649) (lf 3375433)) (node (lf 10920940892388331929608) (lf 6241755205) (lf 9150666052579047833768) (lf 3473791))) (node (node (node (lf 7305658333200028598407) (lf 117661971955796) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12685058227) (lf 188022327394326) (lf 141304224768237)) (node (lf 810733704834072708) (lf 139101174472877) (lf 139103053717709) (lf 3514795)) (node (lf 10625756950164884652048) (lf 954875284611965060) (lf 129757943185572) (lf 3424599)) (node (lf 4094042157) (lf 7449731143) (lf 62129856897103) (lf 1474612))) (node (node (node (lf 95118293082253) (lf 131956831289446) (lf 95118293082253) (lf 95118293082253)) (lf 1396149973036613654) (lf 136903762043093) (lf 210015244632126)) (node (lf 102815008792731) (lf 69823350956079) (lf 69825364451415) (lf 3375401)) (node (lf 11611218085) (lf 127007486173319) (lf 1044962122311188646) (lf 3424615)) (node (lf 7449485359) (lf 62127843434569) (lf 140203773255855) (lf 138548935098396)))) (node (node (node (node (lf 2483200005) (lf 139649252048936) (lf 2483200005) (lf 2483200005)) (lf 35737416572945) (lf 123709085556881) (lf 9445818464106941382832)) (node (lf 1204243) (lf 136352328220840) (lf 9224371956933029675162) (lf 141304358969569)) (node (lf 103914386137229) (lf 140200551833775) (lf 8265145767599913156766) (lf 3326271)) (node (lf 100617059360903) (lf 8560262142083443769480) (lf 132506789404841) (lf 3449251))) (node (node (node (lf 4764803079) (lf 116561118134336) (lf 4764803079) (lf 4764803079)) (lf 8855234388183685070992) (lf 119311307530437) (lf 25233924200)) (node (lf 29139004465157) (lf 35738221977629) (lf 123709890978005) (lf 3162371)) (node (lf 8191210140627843104918) (lf 46734412161093) (lf 9445746397716005191888) (lf 3162443)) (node (lf 11879653543) (lf 15906513101) (lf 16980517101) (lf 85771570872336))) (node (node (node (lf 40134926016521) (lf 136353669906516) (lf 40134926016521) (lf 40134926016521)) (lf 99517816152213) (lf 119311441748167) (lf 139105067180221)) (node (lf 47832447049751) (lf 139100905971869) (lf 8265136760400524181660) (lf 3227913)) (node (lf 106113677910161) (lf 47833655336967) (lf 1892455) (lf 3277149)) (node (lf 7315365933) (lf 14027448519) (lf 69826438291503) (lf 1736788))) (node (node (node (lf 9961593097067841052678) (lf 139654083887216) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 12819292311) (lf 123709622493385) (lf 141304358985967)) (node (lf 120409073868947) (lf 69823216672815) (lf 123710025195735) (lf 3522857)) (node (lf 11611185285) (lf 1035945575865442438) (lf 66528037642343) (lf 3309933)) (node (lf 11879702695) (lf 62128917192781) (lf 1144045712428351662) (lf 109961766567966)))) (node (node (node (node (lf 10000343173) (lf 116560312827956) (lf 10000343173) (lf 10000343173)) (lf 97318524493969) (lf 8855446076609906966728) (lf 2056371)) (node (lf 10403094675) (lf 12685107355) (lf 53332555816989) (lf 141304224751857)) (node (lf 8117414157133615939724) (lf 9371810785588751548590) (lf 53332689952801) (lf 3440961)) (node (lf 819750800968704134) (lf 181425459019852) (lf 16175145161) (lf 3187075))) (node (node (node (lf 10134560903) (lf 131954281152576) (lf 10134560903) (lf 10134560903)) (lf 12550840499) (lf 990910679573217476) (lf 16980599003)) (node (lf 10182981046450943836164) (lf 33538661785629) (lf 121510733455517) (lf 3227907)) (node (lf 1318945) (lf 13758963909) (lf 9445746397715736690848) (lf 3293515)) (node (lf 385069) (lf 15906611405) (lf 139104396091565) (lf 109960827043856))) (node (node (node (lf 110510650499207) (lf 131955757547606) (lf 110510650499207) (lf 110510650499207)) (lf 103915996881045) (lf 118211661586583) (lf 1153060609606910172)) (node (lf 118208171532435) (lf 9298023808194401632412) (lf 53332690034775) (lf 3326231)) (node (lf 123705863938193) (lf 118211393167559) (lf 1612345848116068390) (lf 3408225)) (node (lf 15906250925) (lf 14966972615) (lf 132507192058063) (lf 1966192))) (node (node (lf 96217938911367) (lf 855784546461073558) (lf 1008925627905638600) (lf 140204578824383)) (node (lf 981886983818403986) (lf 106115691405471) (lf 140202833862871) (lf 3326251)) (node (lf 30239724216359) (lf 12101532530700077023300) (lf 66527500754985) (lf 3285391)) (node (lf 12819226791) (lf 62128917192721) (lf 13577312605488510992464) (lf 136350046027806))))) (node (node (node (node (node (lf 1204357) (lf 109962437656616) (lf 1204357) (lf 1204357)) (lf 1450033) (lf 132506252353743) (lf 141303419363565)) (node (lf 44532435656713) (lf 16711606441) (lf 14832853203) (lf 1153061708313116862)) (node (lf 85837127663780156267462668) (lf 106115691307167) (lf 122610245099679) (lf 3522869)) (node (lf 56628540137479) (lf 119310502125765) (lf 66527500509225) (lf 3457393))) (node (node (node (lf 13221601413) (lf 136351522422836) (lf 13221601413) (lf 13221601413)) (lf 132503030833321) (lf 14698602707) (lf 1024121)) (node (lf 14161207443) (lf 12550824091) (lf 68725987057741) (lf 141304224555201)) (node (lf 88521357615255) (lf 11806208975238779502624) (lf 1585320401457250336) (lf 3178821)) (node (lf 10920688686960707141640) (lf 1679437) (lf 136905372803273) (lf 3383707))) (node (node (node (lf 11208417415) (lf 131954818023496) (lf 11208417415) (lf 11208417415)) (lf 1482805) (lf 1761367) (lf 1144052860663316666)) (node (lf 117108525670533) (lf 139100906021045) (lf 139103322218701) (lf 3416479)) (node (lf 53328528777233) (lf 117111747289221) (lf 15637979301) (lf 3391829)) (node (lf 1532079) (lf 6376005711) (lf 1135039063399170220) (lf 1277980))) (node (node (node (lf 756683911430455428) (lf 136354475212896) (lf 756683911430455428) (lf 756683911430455428)) (lf 170428463505446) (lf 999917328870719638) (lf 2089087)) (node (lf 118209782145159) (lf 35738356211759) (lf 69825498701903) (lf 3227943)) (node (lf 1351717) (lf 127007083520135) (lf 131407143297191) (lf 3539297)) (node (lf 15906349229) (lf 8781650092566125265038) (lf 140203773452495) (lf 98966515908636)))) (node (node (node (node (lf 1409359877) (lf 131952670539816) (lf 1409359877) (lf 1409359877)) (lf 35737416605737) (lf 132505178579145) (lf 9445818464107210014896)) (node (lf 7674638256168252850316) (lf 16711688361) (lf 14967070875) (lf 141304359002337)) (node (lf 88521223348365) (lf 140200551866551) (lf 140202699579551) (lf 3506487)) (node (lf 127005338443943) (lf 7969930299079227113608) (lf 15638257833) (lf 3252619))) (node (node (node (lf 7231862348606289805445) (lf 123157516910646) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 132504104607889) (lf 1744981) (lf 1024053)) (node (lf 1220629) (lf 35738222026805) (lf 105181121531399715726983244) (lf 9482770506746634698944)) (node (lf 122606218076311) (lf 12953559201) (lf 123709890961617) (lf 3424585)) (node (lf 10920940892388331913224) (lf 7315628109) (lf 1941613) (lf 3506559))) (node (node (node (lf 1122313) (lf 123159530176596) (lf 1122313) (lf 1122313)) (lf 12148170917) (lf 1540282755446259734) (lf 141304224768221)) (node (lf 954848892909928580) (lf 139101174472861) (lf 121510330736797) (lf 3547567)) (node (lf 88521357631633) (lf 1630279) (lf 127558517031076) (lf 3473751)) (node (lf 7315267629) (lf 5302181903) (lf 69826572574799) (lf 1490998))) (node (node (node (lf 112710479126669) (lf 139653412798566) (lf 112710479126669) (lf 112710479126669)) (lf 12282388647) (lf 123709622509769) (lf 210015244501054)) (node (lf 120407194837147) (lf 69823350956063) (lf 69825364418639) (lf 3424553)) (node (lf 12148088997) (lf 127008023044231) (lf 1071984270166769830) (lf 3457383)) (node (lf 7449468967) (lf 62128917192783) (lf 1144046262788341966) (lf 139648446742556)))) (node (node (node (node (lf 4630683653) (lf 100067638165556) (lf 4630683653) (lf 4630683653)) (lf 62126769446953) (lf 132505178579089) (lf 9445818463007429755056)) (node (lf 1543675923) (lf 4228358203) (lf 1810525) (lf 141304358969537)) (node (lf 6936696433977169445004) (lf 140200551833759) (lf 9371954918371161129118) (lf 3350935)) (node (lf 127005875364007) (lf 8560262142083443753096) (lf 136904835915977) (lf 3473785))) (node (node (node (lf 2617434119) (lf 117660629778496) (lf 2617434119) (lf 2617434119)) (lf 8855301943827497320592) (lf 117112149942421) (lf 17249018073)) (node (lf 46731190509573) (lf 68723839311925) (lf 139103322218715) (lf 3187075)) (node (lf 8191210140627843104910) (lf 46734143692805) (lf 8302034753247350751392) (lf 3195211)) (node (lf 11342766217) (lf 14832738501) (lf 16175177933) (lf 86871082516496))) (node (node (node (lf 9740061023700435124228) (lf 138552693194836) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12685058213) (lf 119311441748119) (lf 141304224653533)) (node (lf 47832446984199) (lf 139100905906333) (lf 9298167940976811278492) (lf 3244303)) (node (lf 123705863954577) (lf 56630687948871) (lf 61029808136231) (lf 3211615)) (node (lf 7315234829) (lf 14966989007) (lf 13503521126143398363182) (lf 1753174))) (node (node (node (lf 87420906365063) (lf 138555109113976) (lf 87420906365063) (lf 87420906365063)) (lf 12282290327) (lf 136904298930389) (lf 141304358985951)) (node (lf 837756402579759250) (lf 69823216672799) (lf 140202833862875) (lf 3244331)) (node (lf 12148056197) (lf 1646665) (lf 62129454243913) (lf 3342701)) (node (lf 12819243183) (lf 62128917192777) (lf 1974385) (lf 116558836432926)))) (node (node (node (node (lf 11074084997) (lf 117659824472116) (lf 11074084997) (lf 11074084997)) (lf 132503030849705) (lf 8855378520966094717072) (lf 1859795)) (node (lf 12013707411) (lf 16845873339) (lf 51133398294557) (lf 141304224751841)) (node (lf 8117414157133615890572) (lf 1581121) (lf 1585320401457348688) (lf 3473729)) (node (lf 1035927981531660455) (lf 1695949) (lf 16175145129) (lf 3219847))) (node (node (node (lf 11208302727) (lf 136352327729216) (lf 11208302727) (lf 11208302727)) (lf 12148170899) (lf 990910679573217428) (lf 16980598971)) (node (lf 99516339626131) (lf 68723570810909) (lf 139103053766813) (lf 3252619)) (node (lf 35736342749213) (lf 14295834821) (lf 9445746396616225063072) (lf 3342667)) (node (lf 483373) (lf 15906480269) (lf 16980484301) (lf 116557896908816))) (node (node (node (lf 110512261111943) (lf 136353804124246) (lf 110512261111943) (lf 110512261111943)) (lf 846776247694688404) (lf 999917878962176198) (lf 1153060609606910140)) (node (lf 118209782145171) (lf 9298023808193998979228) (lf 69825498701915) (lf 3522845)) (node (lf 123708011454621) (lf 127007486189767) (lf 13208364209916567142438) (lf 3440993)) (node (lf 12684992677) (lf 16040714439) (lf 132507192058031) (lf 2031736))) (node (node (lf 113811198828687) (lf 12953510069) (lf 1117015867454570696) (lf 140203773386943)) (node (lf 1286173) (lf 140200686117051) (lf 140202833862863) (lf 3457327)) (node (lf 30239321546759) (lf 12101532526851584983048) (lf 57731273269289) (lf 3309935)) (node (lf 11745419407) (lf 101553310987325458780586000) (lf 13577312605488510992432) (lf 139648580960286))))) (node (node (node (node (node (lf 1204359) (lf 116559507521576) (lf 1204359) (lf 1204359)) (lf 35737416622121) (lf 123709085573265) (lf 132507057856721)) (node (lf 6493974569610265067656) (lf 12953493673) (lf 16846135515) (lf 1148555359906676926)) (node (lf 88521223397525) (lf 140200686117039) (lf 140202699612319) (lf 3359031)) (node (lf 10847144907794660253702) (lf 114912455614601) (lf 16175145191) (lf 3482023))) (node (node (node (lf 11074183301) (lf 139650057355316) (lf 11074183301) (lf 11074183301)) (lf 106114751766673) (lf 14430134419) (lf 991317)) (node (lf 12013756563) (lf 16845856923) (lf 53332555702301) (lf 141303956250849)) (node (lf 105014166282391) (lf 1441187619047604256) (lf 1585320401323032608) (lf 3227975)) (node (lf 10920940892388331929636) (lf 6241787981) (lf 136905372803241) (lf 3408255))) (node (node (node (lf 13355901063) (lf 138551887888456) (lf 13355901063) (lf 13355901063)) (lf 33538661720085) (lf 188022797295686) (lf 2072701)) (node (lf 117110136348821) (lf 139100906021021) (lf 123709890863261) (lf 3449251)) (node (lf 53330676293661) (lf 13758931077) (lf 15906414757) (lf 3473749)) (node (lf 12483674284) (lf 7449747535) (lf 1957999) (lf 1294366))) (node (node (node (lf 900812293645844612) (lf 138553498501216) (lf 900812293645844612) (lf 900812293645844612)) (lf 170428463505430) (lf 123709622509781) (lf 69826438225983)) (node (lf 819742003734659206) (lf 35738356211743) (lf 53332689936415) (lf 3309863)) (node (lf 29140078370853) (lf 127008023109831) (lf 1071984270166999238) (lf 3359079)) (node (lf 1433647) (lf 1712209) (lf 140203773452463) (lf 105563585773596)))) (node (node (node (node (lf 2483101701) (lf 136350717116456) (lf 2483101701) (lf 2483101701)) (lf 62125695672361) (lf 114912724066449) (lf 8892402629997261095088)) (node (lf 7674638256168252850312) (lf 105565331554472) (lf 14698569883) (lf 141304359002305)) (node (lf 103914654638229) (lf 140200551866527) (lf 140202699514015) (lf 3522871)) (node (lf 127005875314855) (lf 8560226109437932765320) (lf 136905372803303) (lf 3375481))) (node (node (node (lf 1543577607) (lf 139650191573046) (lf 1543577607) (lf 1543577607)) (lf 7084346957107568115856) (lf 1531274456545656852) (lf 696373)) (node (lf 29139004465171) (lf 35738222026781) (lf 105181121531399715726917660) (lf 9482770504547611443392)) (node (lf 7010483411371519295630) (lf 9445602264933595480224) (lf 141302345474265) (lf 3490121)) (node (lf 97318121824421) (lf 14027432133) (lf 62129722466349) (lf 3539327))) (node (node (node (lf 40134925950983) (lf 126458065109076) (lf 40134925950983) (lf 40134925950983)) (lf 12148170901) (lf 1540282755446259734) (lf 141304224768189)) (node (lf 1237015) (lf 103915996946589) (lf 139103053717661) (lf 3383707)) (node (lf 106113677910173) (lf 47834058006599) (lf 129757540286628) (lf 3490135)) (node (lf 4094009381) (lf 7449862223) (lf 69826572574767) (lf 1572928))) (node (node (node (lf 918828891648401540) (lf 136355548954736) (lf 918828891648401540) (lf 918828891648401540)) (lf 12282388631) (lf 136904298930391) (lf 1720444884026638398)) (node (lf 120407060603027) (lf 69823216705591) (lf 69825364418591) (lf 3457321)) (node (lf 11342749829) (lf 963883583378350214) (lf 1071983720075411622) (lf 3539303)) (node (lf 7449600047) (lf 53331750395977) (lf 1080995317645164718) (lf 92369580261406)))) (node (node (node (node (lf 4630814725) (lf 105565196386356) (lf 4630814725) (lf 4630814725)) (lf 62125695639569) (lf 132506252353737) (lf 2056419)) (node (lf 1812127763) (lf 12819341499) (lf 53332555817045) (lf 141304358904033)) (node (lf 8117288054694580748428) (lf 140200551768223) (lf 1843297) (lf 3375425)) (node (lf 127005338427527) (lf 647245) (lf 136904835915945) (lf 3506553))) (node (node (node (lf 4764917767) (lf 123158187999296) (lf 4764917767) (lf 4764917767)) (lf 8855301943827497287824) (lf 121510599237829) (lf 140754200363224)) (node (lf 46732801187861) (lf 35738221912093) (lf 123709890977949) (lf 3195139)) (node (lf 8191210140627843072142) (lf 1459212463857246212) (lf 9445746397716005191840) (lf 3244363)) (node (lf 11342749833) (lf 15906480325) (lf 16175177901) (lf 92368640737296))) (node (node (node (lf 9740205138888510980100) (lf 139652204838996) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12685058197) (lf 122610110881991) (lf 141304224653501)) (node (lf 10256632915856606773254) (lf 7084401006900703232156) (lf 9298154428528259072156) (lf 3178773)) (node (lf 123708011454623) (lf 56630687883271) (lf 1612349146718330950) (lf 3318163)) (node (lf 11879686309) (lf 16040730831) (lf 13503584176538181550126) (lf 1835104))) (node (node (node (lf 96217938927759) (lf 139654620758136) (lf 96217938927759) (lf 96217938927759)) (lf 105015642841255) (lf 136903762026697) (lf 141304358887647)) (node (lf 981871590655615122) (lf 96114251522628260181950494) (lf 123710025195679) (lf 3260715)) (node (lf 810742502202318980) (lf 44535120453641) (lf 62129454243881) (lf 3211631)) (node (lf 11879702671) (lf 53331750363153) (lf 62129856946257) (lf 117658348077086)))) (node (node (node (node (lf 13221568645) (lf 123157382692916) (lf 13221568645) (lf 13221568645)) (lf 106114751783057) (lf 14430150867) (lf 1859763)) (node (lf 14161191059) (lf 12819325107) (lf 53332555767885) (lf 141304224751809)) (node (lf 1302559) (lf 35738221944865) (lf 12986944728738600452128) (lf 3506497)) (node (lf 1035923583082487942) (lf 1794253) (lf 16712016073) (lf 3391869))) (node (node (node (lf 13355786375) (lf 138551351017536) (lf 13355786375) (lf 13355786375)) (lf 12550856883) (lf 972894631594852500) (lf 17114816731)) (node (lf 117108525670547) (lf 95509714816837451367415836) (lf 123709890928845) (lf 3293443)) (node (lf 53328528793629) (lf 117111478853765) (lf 1892579) (lf 3359055)) (node (lf 163831125229612) (lf 8707854109071898083468) (lf 16980484269) (lf 131951059927056))) (node (node (node (lf 110510650499205) (lf 139652339056726) (lf 110510650499205) (lf 110510650499205)) (lf 1499191) (lf 999917878962176150) (lf 1153060609606779068)) (node (lf 100615985488007) (lf 1564735) (lf 53332690001999) (lf 3326241)) (node (lf 123708011454609) (lf 113812943986823) (lf 131407277777063) (lf 3473761)) (node (lf 11611185293) (lf 13893165199) (lf 140203907735759) (lf 2064508))) (node (node (lf 927837190414786694) (lf 12282405033) (lf 1117015867454554312) (lf 1153061709118554334)) (node (lf 33537319477269) (lf 106115691372719) (lf 123710025097375) (lf 3375413)) (node (lf 56628540153895) (lf 12101532530700077023240) (lf 66528037642313) (lf 3342703)) (node (lf 16040452263) (lf 123709085573321) (lf 13577312605488510795824) (lf 98967321215016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21ee09e82e70645 0x19b243ec351088d 0xc1c0e3487f85ea 0xee403742fd85fa) (w 0x2206284845c860f 0x1cac441c7a50e91 0x1b243b6855a910b 0x15f40bf844d0e9a)) (q (w 0x1e94383488786a2 0x21fe274887e9113 0x15a2445c20300fd 0x1724335488d8c3e) (w 0x10d40b6825c911f 0x186433f48918c42 0x22562d9865a9127 0x26c07a48978c76))) (q (q (w 0x1ea43364107820e 0xe8a44cc74b0d8e 0x2244dc4ff09ee 0x10f4014889d817e) (w 0x186421e489f8876 0x34c13348a18cb6 0x229631c865a9147 0x1122453c7a50f45)) (q (w 0x34c27788a99132 0x13e41ad84629157 0x32419f843e915b 0x22c634488a4915f) (w 0x22ce42885b310a9 0x22d634f869d106d 0x22d443386ab107d 0xbec18281c6916b)))) (q (q (q (w 0x1f4423b87d285f7 0x11e43eb48b78fba 0x22ee3ee87d11173 0x22f631c868f0cbd) (w 0x10bc3a487a50e85 0x1e8438c4743888e 0x23062d988a4917f 0x20fc42088c39076)) (q (w 0x204c4608810918b 0x1e7439a48c1901a 0x232631c865e918f 0x1f84465c2c91179) (w 0x1d62466c7cf0fbe 0x23463d188cf8f4a 0xb4432f48d38a4a 0x18da46ac68d0c72))) (q (q (w 0x1e1c3a648d78d12 0x1e843a2474d8eda 0x1f442cf87dc8edb 0x236e467874891b3) (w 0x1d8c3b048dd888e 0x1494470c71f11bf 0x148a472c32511c7 0x1f72473c7ad11be)) (q (w 0x23a63e487cf051a 0x1f24475c2870f9d 0x23be19c843a91db 0x19b2478c6390cb9) (w 0x1e9438b48f385d2 0x23de34688c891eb 0x35a47cc63d0551 0x222438b46d98db2))))) (q (q (q (q (w 0xc9c47ec26511f7 0x240619c844291ff 0x1982481c70704c9 0x1e02482c4950b5a) (w 0x24263b389078f4a 0x1972485c5b30cc5 0x1d5c39d490d8c36 0x243e0df839b0df2)) (q (w 0x111a488c0c10011 0xd8c00443cd879a 0x2456164865e9227 0x1bee0df86c30df5) (w 0x4da48bc41f0879 0xb4c32f49198612 0x247631e81c69237 0x10f248fc2df064d))) (q (q (w 0x13341d14921899e 0xebc1c949238976 0x1b0c36d49258722 0x1e863d087008db7) (w 0x249e26885b90cc5 0x71a494c6390fc1 0x23d43d1430d861a 0x1102495c32711eb)) (q (w 0x5b419e825d0c42 0x128625087de925b 0x1c6c3c8c7930f21 0x24c63d28766925f) (w 0x14ca499c63b0925 0x12f41d14935898a 0x1be637c81be926f 0x1e8a49cc4c111ed)))) (q (q (q (w 0x132448d47a3920e 0x120c1da83a2920f 0x10a407784929277 0x1b3c3b3855681df) (w 0x55c28089188ecf 0x24f647a888e9233 0x1d6436787490891 0x66c0e28242927f)) (q (w 0xc8a4a0c28d0512 0x248c44f494391f6 0x24460648910928b 0xb6c1ca801d04b9) (w 0xce422184cb0762 0x108421183a30012 0x121c31142db8c42 0xce400483a3047a))) (q (q (w 0xb6c21f843d067e 0x31422142db9222 0x242668339128f 0x251421084230746) (w 0xe8c26689009293 0xcf421f49018842 0x25362d6854a9297 0x4ec194494f82ca)) (q (w 0x254e1a4843e92a3 0x24ee21f893b0879 0x71424586750c89 0x2406489528ceb) (w 0x93c311495581b6 0x98a127c6751276 0xb9c43d826391f6 0x23ec4aa87c691f7)))))) (q (q (q (q (q (w 0x1f1422f82b9019e 0x1f4c20f8945049e 0x97c18e828f0fbe 0x23ee1d98548849f) (w 0x255620d83af875e 0x1f2c4abc2810f99 0x256e31687de92b3 0x253c301495d92b2)) (q (w 0x1b3c481494f834e 0x23fe17488fe9207 0x9924afc3430875 0x1c5c191496185d2) (w 0x24ee49d845e92c7 0x250e174894304c9 0x1f844b2c68912b5 0x1f2c0a382b31286))) (q (q (w 0x63c14587c50f9a 0x107c0bc87c9128a 0x1e7a4b3c63111d2 0x1e4c38d479f917e) (w 0x123428848bf8dda 0x4dc09783db091b 0x188c326843c8a23 0x25a619e854c8c9b)) (q (w 0xe8c00483b7128d 0x133c21084230cc2 0x1f7c3e2863d128a 0x251e15582b50566) (w 0x132c221802712d1 0x190c311496b8672 0x2514063890092db 0x66c0e081c505b6)))) (q (q (q (w 0x240631687ca85b7 0x256a4b7c1471285 0x1f824b5c47712d6 0xa0416d49718d0e) (w 0xb6e23b82890516 0x256a4b5c96b0f95 0x24211843b0996 0x11dc024833912d6)) (q (w 0x18ec4ad496b8f96 0x108423b894a92e7 0x120c4a1897092eb 0xa7c4a3843b028e) (w 0x2504121833f0f9e 0x1f344ba809d0012 0x10844b9862304da 0xb6c3e5896b0746))) (q (q (w 0xd7423b89490f8a 0x15942b0804902f2 0x25bc3f042438ac6 0xb6e34f86890f9e) (w 0x1f7a4a3c63712b6 0x12a43ed89498d36 0x1d641948521042a 0x111c3a486cf0e2e)) (q (w 0x1a1c0a387e109c2 0xa1413887cf0f92 0x251c3e6496b8506 0x18dc0bc834d12d6) (w 0x1f3c34f87de928f 0x92215ec2b3057a 0x152c36281650e02 0x13841fa85250eb6))))) (q (q (q (q (w 0x1f843ed80ad028e 0x1a6c326864b0f9e 0xaf43e8869f0d12 0x193630d86190c6e) (w 0x256a380c1390f8d 0xdbc1ed89470c9a 0x18dc15e8049088a 0x1d6e04c80088c9b)) (q (w 0x10ec21e845f0052 0x122e20f84870916 0x2504051809d1275 0x188c04ec26d051e) (w 0x259c1d181a10916 0x19343ea8367083e 0x90c2b185650092 0x28e3e585610c6e))) (q (q (w 0x19d204ec41f0139 0x5e43e6819b05b6 0x132c4af448b857a 0x18dc245825f12ba) (w 0x1912245c1a1083e 0x66c16d8695038a 0x117c13a87cd051e 0x68404e86230916)) (q (w 0xe7c1b78967083e 0x5e415e80a3073a 0x18dc12185630092 0x253a04ec7cb0ac2) (w 0x28e1fa82150b06 0x256a15ec1410f8d 0x12430c889f099e 0xb6e04e87c50f96)))) (q (q (q (w 0x69a245c95b0f95 0x107c4a2464d82ca 0x256a33ac04906de 0x158431b828f0d3e) (w 0xdea44fc1a10f96 0x1b3c221872b0662 0x1d2406283f50b06 0x138422380090fb6)) (q (w 0x1f84211869b099e 0x9b434386230916 0x1241a6889f04e2 0x18dc3e885630aca) (w 0x1f541ed82db0ac2 0x2743e2867506ce 0x1d3c223489f8486 0x24ee132870d0d96))) (q (q (w 0x1ec24a0c2e909c2 0x8644a2c13b011e 0x1b3c38b83210646 0xb7c15a82650e0e) (w 0x1a4434387df0fb6 0x1f344a087e10d12 0x1f240da818f0366 0xf6c3ea889f11d2)) (q (w 0x19d41ef83d306ce 0x1f2c04e87c505b6 0x15940bc834d0c62 0x2762b086370486) (w 0x1b2437687850145 0x28e38d871d0d8e 0x8540d381650a95 0x96421f41b58b06))))))) (q (q (q (q (q (q (w 0x180c1bd894d0662 0x1b1c36587830e5e 0x18640da86ed0de2 0xe741ed85c50d0e) (w 0x160c10a83f5069a 0xae419441b58fb6 0x6d433a87c5028e 0x1f7c3ed82150146)) (q (w 0x1f440bc86890d22 0x1f2414487cf0c6e 0xa040cd81fb0382 0x23fa051c0490516) (w 0x5e433a87c5028e 0xb6e3c9874a836b 0x1d2e22386758f52 0x8543ed869b049d))) (q (q (w 0x25043ea8367036a 0x1f240cd80a30fc2 0xa2c14089590f9e 0x18dc04e82450512) (w 0x15840248179069a 0x90c21685630aca 0x1f141598328813b 0x28e09b814d0276)) (q (w 0x6d60a082ed064d 0x111a051c0a30f8e 0x1c5c127c6cf0e92 0x8140ed822f0146) (w 0x138418e86130c16 0x1bb43c2894e845f 0x1c6c38e86c70d92 0x251e3c9872c913f)))) (q (q (q (w 0x14944a6c37f0eba 0x1ec44aec14900a6 0x8542c1889f0146 0x1f2411787db07ea) (w 0x9d4142819504e2 0x250427089590f9a 0xa2c480422f82f2 0x9c40fd87df0336)) (q (w 0x1f8433f86850c72 0x18e433f422f845e 0x1ea43c9870892bf 0x19b44b5c26512cf) (w 0x134029894492df 0x1cac3ac837f0a4a 0x1b1c396837e928b 0x14943d8875d00a6))) (q (q (w 0x25c609b813b02a6 0x25c44b9c0d30f8d 0x1b3c3838269019e 0x13841fa8583128a) (w 0x1a1430987e10fb6 0x66c3e681fb03e6 0x23a43e781a10506 0x5e43188635045e)) (q (w 0x25c602987b0845f 0x25d62d683310a91 0x15242a681e10b89 0x25e616881c692ef) (w 0x1e0c376c7930dd9 0xb144bc497b834e 0x233e467870692f3 0x25f6367870704d1))))) (q (q (q (q (w 0x8ba4bfc34912ed 0xdbc1ef83d307b6 0x1f4404e846b0faa 0x1584024834d0486) (w 0x111a04ec5630aca 0x18ac3ef422f89c2 0x8da4c0c7d30487 0x85444f89450146)) (q (w 0x1d243e486cf0b06 0x9d4142819504e2 0xfd44ac87cd088e 0x1f843ed894109c2) (w 0x1a7c344869b0f9e 0xdbc1ef83d31302 0x1240bc834d088a 0xdd404e85630ac2))) (q (q (w 0x6bc0ed854a8e93 0x6be0f98237046a 0x8e43e5889f0145 0x66c051c27704f2) (w 0x7cc0d781b30f92 0x15840248179040a 0x1a243f0869f0f9e 0x188c34d87db07ea)) (q (w 0x1d243ea84250c76 0x5e405141af8ac6 0x4ec04740a3842a 0x1c5c0d58327009a) (w 0x99438386cf0dd6 0x85405187cd05d2 0x3bc03840a382f2 0x5bc0b586550012)))) (q (q (q (w 0x134045854d0a92 0xd341bd837f0662 0x240c39542358c76 0x63c3e682e9046a) (w 0x1240bc80a30f92 0x28e1fa85630ac2 0x5e40c788ff0f99 0x124c07687c4846b)) (q (w 0x1d7429384950946 0x13a439687c70d8e 0x1f24029895d06fe 0x1ec410c8149046a) (w 0x1f4c1a681af0146 0x1f8434f87cf013a 0x1a6c3ed83f50d12 0xe8c212863b0c46))) (q (q (w 0x158c3a487d506ce 0x3b425e84928147 0x5043e287c7035f 0x1f1a11ac63b028e) (w 0x13a424987c501da 0x149c29284950946 0x8dc4818758846f 0x63c3e682e9046a)) (q (w 0x18ec05185830f92 0x1f4c0bc83a3084a 0x1d243ea8367013a 0x1a243f0869f0f9e) (w 0x28e34d87db07ea 0x5e40c789610f99 0x25d4301418f8f9e 0x1f242c1821506f6)))))) (q (q (q (q (q (w 0x1c1c3968785031e 0x1d7c36786c70d92 0x15841a687590eba 0x1f6c1fa87cf0ac6) (w 0x8d62de8548831f 0x1bc44a742378662 0x1cbc36386cb0f06 0x160c10a837b0e5a)) (q (w 0x9e62de854a84ef 0xd3413b87c90362 0x8dc2b1856102f2 0x1f3c2b185610146) (w 0x1a6c3ed83f50d3e 0x158c2b0851712aa 0x1d243ea836706ea 0xb540e340a38d36))) (q (q (w 0x145c4aa41b1858e 0x134449b423786ea 0x170c01483be84ef 0x26c1d181c70012) (w 0x47408d80ed01d6 0x3ba04dc2770362 0x1a41d180090c76 0x26e13b809b00da)) (q (w 0x128c0a3818f0a4d 0x3be3ed83f50f9e 0x3bc3e2814d0135 0x7f403f8081046e) (w 0x158c2b080490146 0x1f541b3809d0fa6 0x1f8434d869f0e92 0xa8418d409b8d12)))) (q (q (q (w 0x1b02051c1370262 0x8f405540ef8d86 0x63e04e89808237 0x19aa11bc23f0c45) (w 0x1c2436387a90baa 0xa864b7826509ca 0x90a04dc09b031d 0x1d8c3a742c78d3e)) (q (w 0x1b0e1a689408d83 0x1f84361862f12b1 0xb1c3e7818f0d12 0x1f441b087d502f2) (w 0x26e04e87d30136 0x25640c7c2e912dd 0x1a7c34487cf0fc2 0x1364317862b0fbe))) (q (q (w 0x2743e981790136 0xb1e31d86228137 0x274361c62f0fa5 0x25644a087ce8d8f) (w 0xd3436387cb0512 0x18ac3e946c782f2 0x13a424487008d93 0x188c125896f0cbe)) (q (w 0x854150424b8c76 0x4ec35c83270eee 0xe6c38b81370e6a 0x13a427286cf0f8e) (w 0x9944b7870709ba 0xe941d142a185d2 0x1b243ef824b0542 0xba40f381fd03f6))))) (q (q (q (q (w 0xa2c3e787c90336 0x1f2c4ac82890502 0x158c02481790aa6 0x11642298367013a) (w 0x1b1c3ea863708ae 0x25ba125c09b0ac2 0x18bc12542a185ea 0x92e04e87d30fc2)) (q (w 0xc8a229c2df1275 0x1f3235cc52111c2 0x9c426c87d508a6 0x18dc33f868108ae) (w 0x90c0bc834d0c72 0x2743e9809b0496 0x148204dc5650ac2 0x76c305409d91ba))) (q (q (w 0x236c290424b8c26 0x1a1422b863688a7 0x1b3e23586368d8f 0x112a380c62d1035) (w 0x9ac38686cb0e9e 0x1b2c38682688e13 0x6cc0cd46cb8e9e 0x19040e341b383e6)) (q (w 0x1cbe3b1872e8e93 0x6ac1bf86f18de2 0x8542c183f50e9f 0x23761fd8524913f) (w 0x247fc3e70a4d 0xcba35dc6bd0d76 0x4ca35ec1fb03e6 0x10944b6490381d6)))) (q (q (q (w 0x1bce36686f2926f 0x994387c6cd0e1d 0x25160c681c69277 0x253e1fa858306fd) (w 0xdea366c6cd0e09 0x1bd40df470587ea 0x1cde39b839a8deb 0xb0e16782c3038d)) (q (w 0x1d7c3c2c7870f09 0x1a24348887092bb 0x21e434d887292db 0x3b4249496d92da) (w 0x25d631f850712df 0x1eee1fa83fb0f75 0x1b163628745085d 0x152a3a2c5bf0cc1))) (q (q (w 0x1acc00049838b7e 0x1b2c22546b38d6a 0x1b2e3c386ee8d6b 0x9aa377c0ed0745) (w 0x114c117426b85ce 0x18e4340445389c2 0x261e0f282d6930b 0x117a4c4c34d045d)) (q (w 0xd242a6498b883e 0x263e067844a931b 0x4624c8c3150d0d 0x18b441f499381d2) (w 0x265e1a48442932b 0x10ea4ccc33d0729 0x904311499b867a 0x3a4055499d8846)))))))) (q (q (q (q (q (q (q (w 0x149a4d0c0bf133f 0x18bc42a49a391c2 0x1c1c3d286ea934b 0x269e31788328e0f) (w 0x22aa490c4231241 0x18bc42b48ab85ea 0x26ae317884a9353 0x188a4d6c04d06fd)) (q (w 0x1472152c2a7054a 0x231c3aa42a791b6 0x1fa278c4f10736 0x1c7c194407f83fa) (w 0x1c7e29387610ec6 0xb6616c81c305b9 0xb7633487a30bf9 0xf6c31b88b906dd))) (q (q (w 0x66c0fd86c70d0a 0x18b440f47558092 0x11d431587008ec3 0x18e43ef86370ec2) (w 0x98e13183268e03 0xdbc3b0c4790c6d 0xa2c380867f07b6 0x15942b0809b0eaa)) (q (w 0x1c0604d87d70092 0x1c043eb846f0c6d 0x1522380c09b0ac2 0xe8c1b783850b82) (w 0x18fc3a483db0c6e 0x9c436386810d0a 0x15840248701032a 0x158e3f085650ac6)))) (q (q (q (w 0x4dc09983df0ddd 0x18b443346c79136 0x1c0620f843e8ddf 0x158c3f086930fad) (w 0xbb433645638136 0x1724334475589de 0x1e8e3d186008ec7 0x19c240fc7930f51)) (q (w 0x14fc2b548678cea 0x1ac08e489b8b12 0x231e27c845c9173 0x236e21284f308b9) (w 0x26be06e842708c1 0x112a4d8c0dd0011 0x14ca4d9c55d0e9a 0xf742f849b589ae))) (q (q (w 0x17442e9890e936f 0x174e442837c8ba3 0x1e0a442c53f0ad1 0x1e0430047838f26) (w 0x1e4c3d486709373 0x1e4e2ac86718ed6 0x26ee262840b0a79 0x1cb23b5c81f0ed5)) (q (w 0xe04301872d8f06 0xaa23c1c05307f2 0x19d4224481f81d6 0x262e233898a8ceb) (w 0x4624dec5c70acd 0x15ec42149bf81d6 0x189c42a49c18b0a 0x19724e2c6251387))))) (q (q (q (q (w 0x172442749c78b66 0xfc2b549c990a2 0x273626c81369397 0x24e7c3f90701) (w 0x13ec23140ef81de 0x274e029838093a3 0x275643982170f85 0x4da4ebc3510e11)) (q (w 0xc4c18649d980ee 0xc4e47a866e861b 0xe4a192c5c9064a 0xbb419248f586ca) (w 0x17242fe432589de 0x85410987be93b7 0xa7614e86228f7f 0x472390c7230e41))) (q (q (w 0x19d43aa49dd8046 0x75c118467589de 0x1ec410b87da93bf 0xf9603c83e493c3) (w 0x26ce2e483511365 0x1ec24f1c7490d01 0x130421e49e587f2 0x16d419d854893cf)) (q (w 0xb2c16081c693d3 0x26f61a689bc93d7 0x20ea4f6c53f0acd 0x196a4f7c7b9042e) (w 0x17843a449f18a82 0x21124f9c6850d06 0x153a4fac5850b02 0x27e632d89f78c2e)))) (q (q (q (w 0x1d240e3830f0d05 0x222e1f1888a93f7 0x1fa183c025060d 0x11b4456407f8082) (w 0x9ae069826a915b 0xf32363c1510d8d 0x85c3c143cd89da 0x26ce2ba89b28f07)) (q (w 0x235fc6bf0001 0x1bdc0df40018d6e 0x7c637e81f0837f 0xe6a35bc7330735) (w 0x1ce41cd46f78e6a 0x1cce39d839a8dfb 0xf421cdc73d0735 0x7c21e8c7a50e7e))) (q (q (w 0x1c8c36e41f18f0e 0x1ade3cd86b68dbb 0x2391c79d0ee1 0x1e7437b40018f3a) (w 0x1b4e3c686d28def 0x1c9a372c78d0dc9 0x1dec0df47278f1a 0x1bf63bd86fc837f)) (q (w 0x1afa394c7570e51 0x1d5c39946bf8eae 0x1c4e38a87128e67 0x1b7a374c7150dd1) (w 0x160c3c146df8e2a 0x105c2cd89988e2b 0x1ce617388a28e6b 0xc8a39dc1e50cbd)))))) (q (q (q (q (q (w 0xd44410473d925e 0x1014299473f9032 0x1dc626786628eaf 0x185c2b785c70cd5) (w 0x1e0e234843e8ef7 0x24723c3c3f50701 0x76e331865f03b6 0x17f23c6c6390d05)) (q (w 0x5e40d3479b8b8e 0x89c10f81c68f3b 0x1e9626e866c844f 0x24761f683f30735) (w 0x180a4ccc61908c1 0x207a482c527120a 0x85419449fd8476 0x141421281ae93ff))) (q (q (w 0x36c05541af8c76 0x2f4074823d084e 0x1ccc3b985b08157 0x280646885208ee7) (w 0x280e24b84dd0f4a 0x69a502c4dd0a41 0x140c1d14a078312 0x282e0fc89de9413)) (q (w 0x197a506c04d0359 0x6fc3884a0f8c7a 0x126c50241bf857e 0x1c461dc8070857f) (w 0x156a502c50d08b9 0x13a43374a1182fe 0xd7c1c64a1385ea 0x285e063843c942b)))) (q (q (q (w 0xeec32f4a19899e 0x28761ad88809437 0x242477c4cb11dd 0x1a402f83a30806) (w 0xbc6178866c943f 0x53e0ac814f0f69 0xcba0acc8a70cd9 0x3840044a2185be)) (q (w 0x3944d84a2381b6 0x7a40f5866e9363 0x289634788f083d3 0x289e12e82390521) (w 0x117a514c36108b9 0x257a515c41f08d2 0xc543c64a2d8d16 0x28c60ff8978945f))) (q (q (w 0x184a519c50d0d05 0x186c32f4a358bb2 0x19b251cc25d146f 0x1a3c41d4a3b85c6) (w 0x1a8c4394a3d8d16 0x21e251eca3d1082 0x28f4438883f0d32 0x28f61b0856690f3)) (q (w 0x19a251fc41f0881 0x29062728525078e 0x9ea521c02b0011 0x31c2204a45832a) (w 0x24bc3194a47883e 0x9ea524c329125f 0xed426a4a4b81c6 0x10240464a4d887e))))) (q (q (q (q (w 0x133c3e04a4f80f2 0x1a2c46447b38f66 0x17740ca85688f83 0x22fe45f81aa94a3) (w 0x26c422f4a53864e 0xd8c072846094ab 0x2966390832294af 0x243a4a6c94d0a4d)) (q (w 0xc4c1934a5b9476 0x297e31e866094bb 0x278a530c88904cd 0x1a64114822105fa) (w 0x8b40a9832e93c7 0x11a420f8a2894c7 0x29962e386689453 0x299e067834d08c5))) (q (q (w 0x19b2534c63d0cb9 0x16ec32e4a019402 0x1dba535c1c712f2 0x1374399476f8e1e) (w 0x11ac21e44dd89ca 0x23842904a6d883e 0x1a6c169892694df 0x29c634488f0924f)) (q (w 0x71a539c3d30835 0x1182110c2290442 0xd6c1d1422986da 0x29de530871694eb) (w 0x298253cc41f115d 0x7fc0cd4a6185d2 0xe2a53dc56b0ace 0xc9a53ec393003e)))) (q (q (q (w 0x29861748a610e2e 0x10fa131c17f04c5 0x229c3354a7f8182 0x2a0e10085ee9503) (w 0x29c2542c78d12be 0x24f41934a1b9436 0x2a1e2438644927b 0x19a2544c4270011)) (q (w 0x2292468c52111a2 0x232545c5b90996 0x2a3e1118a8d80ee 0x2a462f083170d01) (w 0x13a4549c2ed14b9 0x2a5e3488636952b 0x149221cc43904b9 0x140c22e44e789ce))) (q (q (w 0x159c2b185689533 0xf741b845638cca 0x2a761fa851c9537 0x61a54fc8df0f2d) (w 0x640384aa181aa 0x14ea00cc08d011e 0x26ba038c4ff07fe 0x1a8432d4aa386c2)) (q (w 0x110a553c5b3154b 0x17644f14aa98982 0x272e01e89ca93c7 0x149249fc93f0a41) (w 0x15940cf4aab953e 0x2612556c04903fe 0x220c43e4aaf8d1e 0x2ace1fd86029563))))))) (q (q (q (q (q (q (w 0x2ad622f83db06e1 0x149a55bc5c90cdd 0x202a4aec60112ba 0x110255cc8050af2) (w 0x24242ae4abb8842 0x16dc0b8854a9213 0x2afe2bf880c957b 0x15a2560c5470881)) (q (w 0x219a04dc5670136 0x1492433c87d0b92 0x152a561c14109c6 0x14fc2a44ac58a7e) (w 0x22564c589158f 0x1182565c0d901be 0xcf42214acd883e 0x1562568c477159f))) (q (q (w 0xf9c3084ad38ed6 0x2b5e1a8844c95ab 0x2b6616684cf1179 0x2b6e2c4853f0135) (w 0x17341a783cd07a1 0x107c21d43cd9106 0x1a5634a868287a3 0x2b3a4cdc4731335)) (q (w 0x119c48b4acf88e6 0x2b76441844a922f 0x198a56fc72b06fd 0x3945664ae18982) (w 0x4a4096811695c7 0x4a629f8622822f 0x4b621d80290879 0x226627082e91131)))) (q (q (q (w 0x2b6a572c59f0c6d 0x2ba63378ae78b8e 0x4da575c5e10d09 0x24fa576c6850406) (w 0x2bbe06984e3027e 0x2bc620b846d0a65 0x2bce062833f0885 0x159a57ac6390d0d)) (q (w 0x2be62f28af786ba 0x5da57dc5d90cfd 0xb343314afd83c2 0x2c06166865e95ff) (w 0x16cc4784b038d1e 0x2c1e1b08390960b 0x2c262ef850f0d09 0x1972585c4cf0cc1))) (q (q (w 0x2c362df86390596 0x19ba587c639120d 0x1eb419385250bf2 0x220c36087210eb2) (w 0x2c4611784e10ea2 0x14ea589c7210651 0xf6c2304b15880e 0x11ac22f4b1788be)) (q (w 0x2c6e2d28a969633 0x228a58ec4cf14d9 0x113e22787510e1e 0x10fa3a8c6890f19) (w 0x10f258fc43d076a 0x142458c4a4d949a 0x29de53b83229643 0x18da591c1410a41))))) (q (q (q (q (w 0x34c2274b258d26 0x163c31b444f85ce 0x2ca62c48636964f 0x117a595c1550a75) (w 0x118a596c45d008e 0xc9a597c0e106d2 0x2cb2598c2e70282 0x155a599c41f08d6)) (q (w 0xf842f846718ce2 0x2cd62b58567032e 0xe8a59bc4710c6d 0x118423183d5084a) (w 0x1142388393124a 0x3842324925807a 0x11bc35386369673 0x2cf62d9854a9677))) (q (q (w 0x15b259fc04508c1 0x54429b4b418b8e 0x2d1612a854a9687 0x14ca5a3c5990c6d) (w 0x18da5a4c3e709b2 0x22864508aa90a82 0x2a0e33f8a830d05 0x23ca4a0c17f1281)) (q (w 0x107c3c14aa989c2 0x11a44774783867a 0xda42324b4b883e 0x2d36200839486d3) (w 0x2d3e24784890879 0x197a5a8c29b0cbd 0x2d4407a4b538596 0x2d5630c8b2c96a3)))) (q (q (q (w 0x29a25abc4230879 0x7d43084a698b66 0x2d6e29f854c96b3 0x2452499c4f31265) (w 0xba41904b5d8d4a 0xf541eb868496bf 0x2d8e19e838a96c3 0x99a5b2c6190cb5)) (q (w 0x14045954b6785d2 0x8641fc86009657 0x2dae0f285c496d3 0x18025b6c4251659) (w 0x249453d4b6f842a 0x24962ca83611136 0xba43354b718a7e 0x234e469866e96e7))) (q (q (w 0x2dd634d85a50c6d 0x2d8a563c33d158d 0xd6e1ad84010b36 0xc8a5b1c5e30c19) (w 0xdc422e4b77828e 0x2dee5b0861096f3 0x1d164bc8745038d 0x258e159814712c5)) (q (w 0x6aa1e8c33d07a1 0x109422f4b7d82f2 0x2e0630e854896ff 0x18742a68afd0a91) (w 0x2c4e10a8b1295fb 0x180a338c5c90ce1 0x242a5c1c6610b5a 0x1a2c32d4b858d42)))))) (q (q (q (q (q (w 0x10ea5c3c6390b66 0x1a344524b898982 0xe7c28a4b8b8982 0x77e0ef81768a2b) (w 0x1d24161830f13f9 0x8ac11189fd838e 0x117c1b68a888457 0x8743064a8988c6)) (q (w 0x2e3633181b10bba 0xe541ee803f06e5 0xbcc4874b8f8716 0x11d431b4b9185de) (w 0x2e5601581769727 0x152c5cbc54903ba 0x16cc485865b0c2e 0x100c1f24b998d36))) (q (q (w 0x71c0d88a5e87cb 0xc5c3448a3294bf 0x15fc3194a338c72 0x108c060811a9737) (w 0x12d42128932973b 0xc4418587449267 0xffc20583a28e8b 0x15e42bf886a973f)) (q (w 0x2e8e18689849743 0x196c0f28297038d 0x109454c4ba58cbe 0x2e9e2e0854e9533) (w 0x2ea610183e30bdd 0x11225d5c3c306b1 0x1b042244bad89c2 0x1c3645180d30e1a)))) (q (q (q (w 0x1d525d7c7170641 0xfd44a64bb1914e 0x23c086808a929b 0x2ece274866c821b) (w 0x15625dac4e90a41 0x11a453c4bb78b92 0x22160ca888494f3 0x18da3bcc7270ef1)) (q (w 0x5c44c14bb988ee 0x2ef62ec89849777 0x12542d682ab0cc1 0x52429386031492) (w 0x28f25dfc21907f6 0x17245694bc18a7e 0x13643424bc3911e 0xedc1a54bc58b8e))) (q (q (w 0x2f2626c8762978f 0xdba0c7c4e1031d 0xcf42204bcb87ba 0x263e1a6898e979b) (w 0x271a5e7c5d90ac5 0x1a745c94bd18d16 0x2f5621b8ac897a7 0x197a44cc8991759)) (q (w 0xf5429e4bd7899e 0x2f6e176832297b3 0x207a5eec3a70961 0xf9c292481f847e) (w 0x2f3e2c78bce97bf 0x17ca5f0c5990d9d 0x2f8e306861507ae 0x279a5f2c02b0695))))) (q (q (q (q (w 0x2c625f3c41f08ce 0x1a3c5864b19883e 0x2ef63458bbc961b 0x1cd21e8c46907a1) (w 0x107c590473588e6 0xd6e234835a9643 0x286a5f4c4b9112d 0x1a7431b4a1b8c72)) (q (w 0x231643c88c497d7 0xf3254ac1411529 0x164c5c643cd89da 0x286e3448a1a89db) (w 0xf325c6c5991731 0x186456043cd87d6 0x2b0632f86631472 0x2e6606382d3099e))) (q (q (w 0x1f4255cc9c11571 0x1a344af497192e2 0x2fbe0bf826897db 0x2fc631d84bd1235) (w 0x198a5f9c3890c15 0xed45f24bf5876e 0x9925fcc54b17ef 0x7ac2ac4bfb852a)) (q (w 0x155e1a8855683d7 0x188a127c24f0f1d 0xb4433145598c72 0xe1421e4bfd8b76) (w 0x9a25ffc9110882 0x7b42eb4c0181a2 0x1acc36b80b89807 0x13a4271885e8173)))) (q (q (q (w 0x1fdc27087fc90bf 0x19cc31147f790be 0x2f665ec853690bf 0x2e22602c68912bd) (w 0xfc2314c0788ce 0x1e8c3374c098076 0x302e27586688f47 0x303620984070745)) (q (w 0x196a607c68d145d 0x18742204c118b7e 0x14941d385209827 0x305e34d8636982b) (w 0x30663ee846b0fa9 0x1d4a5d9c2ed1765 0x2f765ee8c1b8dfa 0x1f4a5e0c58b1781))) (q (q (w 0x1eba60ec6311832 0x5041768bb314b2 0x7840eb860e94b3 0x307e1fa87a29767) (w 0x19ba610c3f50c01 0x3bc1cd4c2389c2 0x120c1f083a2984b 0xeec3478aaf0f1a)) (q (w 0x309e1648a251196 0xbf2614c6270fa5 0x309e6138b0d961a 0xc243e688a30f8d) (w 0x2fd2615c2df0606 0x18ec2694bf5876a 0x196a616c65d0cc6 0x27943e84c2f8c36))))))))) (q (q (q (q (q (q (q (q (w 0x25142b649e58fb6 0x2a424780fa9863 0x30d61a784469867 0xb5a36cc0010db1) (w 0x15aa61bc1c1038a 0x136c39b4c3986da 0xccc6124c3b89be 0x30f62c385688667)) (q (w 0x1c9e39b872706b1 0x1e6259cc36d1671 0x5fc132493b9276 0x1d363a6887c987f) (w 0x31062a58b950a91 0x2982621c0d10891 0x1c5a530c0d30282 0x301a622c32702b2))) (q (q (w 0x107c0964c07883e 0xac437d4c478982 0x5fc4b04c49855a 0x112a625c7990e1e) (w 0x18ca626c35701aa 0x12459f4c4f9896 0x314637d877e967f 0x2ebe4448215175d)) (q (w 0x1472629c9310aad 0xca262ac3f509c2 0x2ac43c04a6f94de 0xd443a5876298af) (w 0x1dbe3b7855c8e97 0x5da62cc04306e1 0x3644d04c5b804e 0x149a4d0c4230482)))) (q (q (q (w 0x31761f783810756 0x111a62fc2e30cd5 0x17dc33443c38786 0x31862e786f48bef) (w 0x73630081cd0bf5 0x1d8a369c6d30de9 0x31963c78c63914e 0xe9c3014c678c66)) (q (w 0xf141e4837a98d3 0xbac17186f88793 0x31b62e4855c98d7 0x15724cbc0c5132d) (w 0x24bc1904c6f82f2 0x31c645388f2925f 0x14921e3c3c7121d 0x35435d4c73827e))) (q (q (w 0x1cf639e863298eb 0x149a63bc1d30c05 0xf143004c79892a 0x140460743cf879e) (w 0x3fe07f8320981f 0x1e3263dc0d501dd 0x1d4c2574c7d8d1a 0xe40d444af8dfa)) (q (w 0xb4c31c87ec98ff 0x9ea640c90b112a 0x1a9419781db0d7a 0x1f7c3468b0e8d7b) (w 0x1f2c3eb87e10f8a 0x1f7c61387e0961f 0x18e45814c278f96 0x320e0cc856a9607))))) (q (q (q (q (w 0x4e00680130359 0x32160b382b10491 0x19ba35eca370d79 0x16fc2a74a378b9e) (w 0x322603a804a990f 0x1f2c645c27d0f99 0x83c10486f4991b 0x32461d685b0991f)) (q (w 0x324e2d9859b0aa1 0x20ba461c8c3107d 0xcc63f482f84fa 0xd401781a88067) (w 0x20da017c0330896 0x31a2019c6a10d46 0x77a257c4af075a 0x120425740238046))) (q (q (w 0x1a9443441df879e 0x1a3c3468836879f 0x12bc1e78840895f 0x20a44c887f0879f) (w 0x922257c6390d1e 0x112a15dc1670576 0x176461e499181a2 0x13c1be4c3d8a7e)) (q (w 0x5fc2ae4c6986a6 0x3256155890498ff 0x152264bc6170a91 0x3441334c998b0e) (w 0x5c00881a89937 0x5da00bcc0101de 0x8543014c9d8b7e 0x326629f8c98993f)))) (q (q (q (w 0x5a2503c1cf140d 0x25436c416983a2 0x175c10486028db3 0x55c3e342098bf6) (w 0x9840d34ca18fae 0x329617286f89947 0x25e4575c31715d5 0x32a618b81c6994f)) (q (w 0xb2655c5bf11e1 0x16345ad402d80d2 0xab415886f896b7 0x32b61a9844a855b) (w 0x1a12576c31715d9 0xf9c4d64caf862e 0x1f1405b87ca935b 0x2bb657689fa816f))) (q (q (w 0x2322656c0d51959 0x329c3e04cb18362 0x5b45ad47c18d16 0x32c63468cb0994f) (w 0x32ce10e8225038d 0x46403580eb038d 0x71a65ac1b1023a 0x1f3a185c3110616)) (q (w 0x143c1d14cb7984e 0x1ec0254cb98a0e 0x774331418b8316 0x32f64bc865e9977) (w 0x2f605e80c30011 0xf9c1c040c38f8a 0xbe617c81c68703 0x71a65fc4a30fd9)))))) (q (q (q (q (q (w 0x13b24dfc1b1137e 0x32343e744ed8b66 0x330e15481c69983 0xcca17cc2ff05f1) (w 0x1ba40c342ff866a 0x1a842028538830f 0xc2c48181c68667 0x1ba62e785fc866b)) (q (w 0x325a2e9c5d3088d 0x240e44a859d0b66 0x15a21d3c3a706f5 0x1a244644c97936e) (w 0x1b043d687629193 0x5ae0b589828d83 0x24fa662c5dd0ad1 0x24fe06984e30282))) (q (q (w 0x1842663c4ff0665 0x141c1d14cc98bc6 0x16cc2ce854a9997 0x333e2df81c6999b) (w 0x19d2668c3b50695 0x2f1c2a5467581a6 0x1c843c54cd38a9a 0x152c0148bc699ab)) (q (w 0x6143844bc78a9a 0x131c1d1418586ae 0x33541934357896e 0x131e1848694896f) (w 0xc9a037c40700dd 0x17ac34346958416 0x33662f28bec99af 0x336e2da833b0aa1)))) (q (q (q (w 0x1ba2666c53f1999 0x1e6c2b446e98416 0xe541e983728f37 0x138c5914cdd8722) (w 0x337e55887589647 0x1c3627182e70e19 0xa9e1fa82a710f9 0x2b6a670c4e10e95)) (q (w 0xc4413d4ce394ca 0x339e569876299cb 0x2d0a3fdc8ab0ff5 0xd345a04b438a02) (w 0x33a61fd86009683 0x33ae0a48219064d 0x33b61fd814911c6 0x15ba677c3e706f5))) (q (q (w 0xb846524cf186de 0x179c18b8984994b 0x32c62648cb099e7 0x147267ac2ed156d) (w 0x6c432f48cf919e 0x16fc28789fa99ef 0x6c432f865d04ee 0x299404d4cf98c72)) (q (w 0x6ac3838c3e94cb 0x33ee10281ac8e0f 0x33f60e385e90745 0x17a41f083e30145) (w 0x80c288889a99ff 0x17c40ff82010a23 0x273e02989ce9a03 0x18e434083e10f19))))) (q (q (q (q (w 0x341614487ca9a07 0x1d3463f4d078c5e 0x1a043c685c709b2 0x1f3a3a6c3510c72) (w 0x33fc6804d099a0e 0x2f2e5e58a7a9a03 0x2b923b0c5950ec1 0x1384671447988f2)) (q (w 0x25e465589fa99c7 0x15b24fdc78d062e 0x18bc3e54cab8bb6 0x34362dd82fc9a17) (w 0x1442687c3e10669 0x343c2f84511832a 0x2e52288c30b0a22 0x15242a582cb0592))) (q (q (w 0x343e03d81c6972b 0x1f72688c62f1049 0x34266848d138c4e 0x15aa68ac1f30ad9) (w 0x153268bc365032e 0x183264ec549193a 0x278c2ec8bbd1a1a 0xd040ba854c93c7)) (q (w 0x116022856a9a1b 0xcba68cc5c70c19 0x100430a4d1b93d6 0x18ec110833b0746) (w 0x29a41104d1d8a92 0x34864fa88049a3f 0x271c53486171a39 0x16044394d1d8b66)))) (q (q (q (w 0x179c5574d239026 0x15a2557cb0d13d6 0x16043ed4d258bce 0x5b46664d278f92) (w 0x202c2c0886a999b 0x34a63d787629017 0x23c264bcc970ad5 0x166c68e4d2b8b7a)) (q (w 0xe8a696c8491a3b 0x271c306863b0bb6 0x15240ee81d717ea 0x16cc29f854b1882) (w 0x16042bd883b1072 0x32aa697c5710342 0x25146924cab86ba 0xcec11a4d25838e))) (q (q (w 0x1774200860a846b 0x29a431d81c70746 0x3452698c5b3138e 0x1774305860d0706) (w 0x152419d8d3112f2 0x20c441c853f1776 0x16cc2b885850af6 0x12f625e865e9a2b)) (q (w 0x26c698c5dd038d 0x34ce2dd86170c7a 0x71a69ac5bb038d 0x7643064d37861e) (w 0x176c57b4d398b76 0x34ee0f9860c95ef 0x207c0e34d3d998a 0x34fe2f1860a903f))))))) (q (q (q (q (q (q (w 0x185269dc1ff1a75 0x31042a5838903ae 0x166429f8ac903af 0x14fc564863717f2) (w 0x75c2a443898b32 0x5e45a041d78b32 0x2fe61878ca89683 0x15b2654c3511281)) (q (w 0xd344b085c702f2 0x220c453822f0cde 0x18f452881c69a83 0x2fd45f24d438c2e) (w 0x271c30b85490a96 0x2f962cc85b30d36 0x2b126a2c25f12b1 0x185c5324ac58b0e))) (q (q (w 0x198c2d682dc94cb 0x351e2f38ba285bb 0x333a2f7c5ef1309 0xc2c40f4ccf8c7a) (w 0x196a40fc6610b7e 0x1f626a4c5bd09a2 0x352e2e385c915b6 0x353632d86171881)) (q (w 0x30fe61f8967156d 0x1dca6a7cd0115b5 0x4ec6a74d518752 0x1cc04183269aa7) (w 0x1b2c0f88717034a 0x5ec4b0870b1112 0x1aec15686d50b9e 0x91c17482150d7e)))) (q (q (q (w 0x197c667866280e7 0x340c2f740838362 0x69614b82d682f7 0x33920f8cd5116dd) (w 0xd2c64e4247832a 0x16fc65d898285af 0x199e33386008bdf 0xfac1e685cd1371)) (q (w 0xddc5be889a8d97 0x1e142238b6f069a 0x1ea43d586f305b6 0x8542c18c0b0f5e) (w 0x1b5610582ac86ef 0x6d60da88e11585 0x4c378c6f10f0d 0x1324041400d801a))) (q (q (w 0x1c2e2f388848107 0x1344207806d077d 0xca21dfc5bd0676 0x26f452e44d191c6) (w 0x10aa471c4e11622 0xaa4054c0a9091e 0x33c2247c23f046e 0x1ee03e807b0406)) (q (w 0x311a388c0250e21 0x166c66d49b988ce 0x2c462c88caa937b 0x276a2c8c59115ed) (w 0x160c4e74af78ae6 0x278e34c89e2939f 0x33fa5bec58f1a65 0x3540c24c478bca))))) (q (q (q (q (w 0x1ee0fe807a830b 0x34ba0c1c18303d5 0xf141e141eb9a2a 0x207e0d8881e878b) (w 0x1d82655c2811a15 0x35241d147618d3a 0xa7c0e34cbb97e2 0x120c242878d0252)) (q (w 0x18e450d865f09a6 0x14fc2b185e70d12 0x2eec21689790b12 0x162429f85630bce) (w 0x286c25a83a2853f 0xa7c3c6c97911ee 0x158c2f285e71976 0x14fc3f086390d12))) (q (q (w 0xb7c133429f8b12 0xa7e14f8d0a9977 0xc5c1d189791435 0x1f12667c50f0a0e) (w 0x336e24a84a31236 0xcec50d82550aa1 0x32e43e34cf18b7a 0x1f1a67fcd090e1a)) (q (w 0x33c467f89fb0e1a 0x1f443448d0911b2 0x1c3423c87d68e1b 0x1f8434489570fa2) (w 0xc3c535470d9a16 0x345628089fa99ff 0x1a243e38ccf13f5 0x1d3416f870901a6)))) (q (q (q (w 0x5fc2be83510d12 0x1f243f089570fb2 0xa7e685829f0e1a 0x1c262d98b45138d) (w 0xe8a386c69d08f1 0x1644564863b0676 0x165434d85b30e12 0x7e40e3474d8a7e)) (q (w 0x238a667c6150c16 0x34043ed813b042a 0x1f1c29f8adb0e9a 0x1f5c44c80cf01a6) (w 0xc7422285950ec2 0x1d8668482e90cca 0x185c2008bbb199d 0x2fc432e8a690746))) (q (q (w 0x1a6c2d282d3124e 0x22ec31b48e38b66 0x1f640bf818f1177 0x1d84684869b0b4a) (w 0x342c14f8cab0f9a 0x15dc2708792831f 0x5fc45d87938b92 0x342417487d90fb6)) (q (w 0x1f343b0818f0b3e 0x22ee685829f1956 0x5fc3ed87930fad 0x63c45d869d0fb2) (w 0x34243e682e90ec2 0x1f44685829f1956 0x954562418f8f92 0xdd421685b317ca)))))) (q (q (q (q (q (w 0x32a459387d88ec3 0xdd4222847b0fae 0x342421687938d36 0x8546a587a29177) (w 0x1f6c27083f50b06 0x3092493c2e90fae 0x2b9c60f4c2580a2 0x1bcc3ce4ae789c2)) (q (w 0x23cc2e387af0ad2 0xbfc2a6837702ca 0x1b2c29f85890662 0x34406a82150b06) (w 0x10ba1bbc2e91152 0x1c843b683210206 0x19bc52e87af0f4e 0x12ac24e8c248f3b))) (q (q (w 0x159c1a687430ba6 0x3441bb879d0b8e 0x162417488a901aa 0x8542c186cb0a7e) (w 0x326c01782fe86ef 0x1e0438786f31106 0x32b417f402f8f16 0x1bac44488831936)) (q (w 0xbc64f8379035a 0x15242a685ad02ca 0xbe10a85830662 0x1e142fe8d510c01) (w 0xadc081842f0e8e 0x1c5a081c321064e 0x10ba081c1031502 0x1db43c0810303be)))) (q (q (q (w 0x3443b4893105fe 0x17244d9855d09d6 0x5fc1a8818510ce 0x255c45d8926830b) (w 0x1b143b441df9a12 0xcc444a855b092a 0x5fc1a8857d0c2e 0x9543ec854b0aa2)) (q (w 0x1d842cc85b317ca 0x1a744ab8375085a 0x7ec36342ff83be 0x16f42e385690ace) (w 0x1324041866305ba 0x22a43e280cf05a6 0x14fc34e82e906ee 0x22ac3e382150b06))) (q (q (w 0x1ec2041c5891a12 0x16f438a83a3080e 0x54433185390b5a 0xdde16984c917e2) (w 0x6ac09d801912e1 0xde639086f3064e 0x273c3d881550031 0xf4c03e83790e62)) (q (w 0xdbc0d9819b073a 0x15a42b381790092 0xddc3e281030b8e 0x20c26c84eb005e) (w 0x85436588ab0f8e 0x14fc5dd87db0b06 0xdd422286470b12 0x34244ab82e904be))))) (q (q (q (q (w 0xbe17f81df0d3a 0x160c10a86cb0309 0xbc17487db0fb2 0x255c0ef851705fe) (w 0x21aa017cd090c8e 0x1f22041c5830afa 0x342c14f818f005e 0x198c31e8d34805f)) (q (w 0x342a081c1b10cbe 0xbe01781858516 0x2c920c7c2850f99 0x33d20efc7e111b2) (w 0x2e3c305429f89de 0x228c4b3829e85ff 0x186c13d429f85d2 0x15b41ec85f086ef))) (q (q (w 0x644025818b0726 0xbc3ee404b86ca 0xc2c4ec8334805f 0xde63bc85d48317) (w 0x18e46798cff1779 0x31442eb442f8d16 0xb84172834f093b 0x111c6108c9f03a6)) (q (w 0x1e14194832710fa 0x1d643af87211106 0x8542c185250eca 0x3b4099434f87ea) (w 0x13ae0a387c48957 0xaac1cd83a51859 0x250c1aa80ef1406 0x5fc4a080b5028e)))) (q (q (q (w 0x16cc47187d90f8a 0xba404a80d50e9a 0x25643e487e11132 0x1a6c1228d09085a) (w 0x65c44d43558fae 0x15dc00945d386ca 0x353c05c86f30fb2 0x19bc09d81470f5e)) (q (w 0xc742228d4b14ba 0x13843ed8215048a 0x35404a80cf05d2 0x1f8445587c71132) (w 0x34241aa87c90f9a 0xbc6858cab0fae 0x8542c18ae68027 0xba43ec87930fb6))) (q (q (w 0x1f243f087cd1952 0x10b41408d090fa2 0x4e0098d0b0fae 0x31b205cc0ff064d) (w 0x1f7207fc35102fe 0x17845f940138026 0x18dc535855108f6 0x271c2cc82c504aa)) (q (w 0x1a2431c842d0b66 0x1f1c28789fa86ab 0x352424a83a3127e 0x342431c8bf11236) (w 0x27ec3e345d58d12 0x1b1634484d909c6 0x1f1c4fd8cf11971 0xd3c57787d111b2)))))))) (q (q (q (q (q (q (q (w 0x336c3e287db028e 0xa043e685d50d8a 0x342431c844506aa 0x4c34486651a16) (w 0x1bc40d640138f92 0x4e00987dc869f 0x5241fd89a319d5 0x143c18b8cd686ab)) (q (w 0x2ef40fd8c3c8bab 0x16242f2856283f7 0x4c3eb46c58a7e 0x47403785388027) (w 0x22ac3e3815109fe 0x5d42de87e10746 0x2fc451c866302e2 0x1be34e84c905a6))) (q (q (w 0x1f420a8c17f13ad 0xe8a363c69d08f2 0x12d4262852d1a7e 0x152c30b8637112a) (w 0x2f942cc897904aa 0x4c2296c69d0b66 0x14c40e380fb00f6 0x8ec11e84b50a52)) (q (w 0x4c634e825d1472 0x80410189cd088d 0x15a40aa834d136e 0x6b40bc89711136) (w 0x14a62c4853f034e 0x1ec2b481b30115 0xf9c4f28003003e 0x1c441a589790b8e)))) (q (q (q (w 0x9e409885fd193e 0x14a40b281690a9a 0x85412f8245088a 0x3424216852d0fb6) (w 0x162429f8bbb1652 0x3fc3ec41318d3a 0x1b8413380cf0262 0x1bb43c28cad0d7e)) (q (w 0x1c7444488831262 0x2e43e387170e36 0x1f6c10a85831156 0x2c436383750a5a) (w 0x1f2417487c5016a 0x10b44ab806f0fc2 0x3424009802f015a 0x179c3c6402f9a16))) (q (q (w 0x14fc2c486c50ac6 0xb9c06981510fb2 0x1f343e88d150f8e 0x1a7423c8d090f92) (w 0x4c685802f0502 0x5ec14b83188027 0xba461f402f986e 0x2c62e78a5c80df)) (q (w 0x1a12009c0130fb9 0x1a6c59340b583ea 0x1f740c280128173 0x3fe2f4836e8027) (w 0x4c6404857b10c1 0x5462b9857b1019 0x5a6409857b10d9 0x6164fa8abf1a41))))) (q (q (q (q (w 0xc342dd8d390cb9 0x18e43458bbd0bb2 0x24ec5a0866e8367 0x229c44184e1045e) (w 0x13dc29b43198f1e 0x189c0094529896a 0xc6617483188027 0x14b629f8b971589)) (q (w 0x14c64bc8a0f038d 0x210a2e7c6170cbd 0x1be2363c8450ae6 0x267a058cc6b0162) (w 0x2eac22346e18846 0xc40c446f18e52 0x1a6c2d981d68063 0x2b420c4c53f0172))) (q (q (w 0x152464e8655004e 0x75e19e89691772 0x16cc5c68bd508f5 0x2e4c1c4447b8172) (w 0x1a6c2d98b8d08f6 0x132c1d143898b12 0x1d443f0447b8972 0x149416f84d909c2)) (q (w 0x7042884715864e 0x112453280cf103e 0x2b6c22287e109c2 0x133c2c48bd30fae) (w 0x33e2288c0130fa6 0x1f14288870b0d12 0x1f1c38a813b028e 0x220c45388df1586)))) (q (q (q (w 0x1e2c3c087890e42 0x160c1fa85c70c02 0x1f5c3ed8adb042a 0x75c5e987d10712) (w 0x1f243e687d30b12 0x4c222853f0fba 0x144605f892083af 0x205a181c3031a05)) (q (w 0x2bfa38ac8150506 0x2abc45e4729899e 0x1d0e14187ce8e63 0x75e0eb87478f9a) (w 0x25a464e802713b9 0x14fc267858b067a 0x263401384428e9b 0x87c0ed47618692))) (q (q (w 0x75c3ee41db865e 0x87e314881483af 0x1cee31c873b1149 0x209a3b4c6291035) (w 0x2f5c3e2476d8c52 0x1e360ca81c68ef3 0x1f2a181c30308f5 0x16fc57047938c52)) (q (w 0x1a8434588688f3b 0xc8c36a83268f4f 0x31408e46d598d6 0x1e409b481580d2) (w 0x25a2435c4ff10cf 0x23a451c53f0b16 0x229603c813707aa 0x22ae2de83430a9d)))))) (q (q (q (q (q (w 0x71a0ebc79303ad 0x2df432f48bb83ea 0x13b626784ec917b 0x31aa471cba51779) (w 0x5bc4c649218422 0xadc37c49278a7e 0x2484194493f855e 0x6ec15649218646)) (q (w 0x1bc4156c6d51242 0x37c12346d589c2 0xaac18f8b829283 0x1e4c0c787dc863f) (w 0x2fc4c941d783ae 0x9240e4832892af 0x11d459441c98562 0x264e2ca8bb88563))) (q (q (w 0x11ea4cfc8a30fa1 0x30ac39889a39a06 0x9a401c844c9367 0x18a43ee403981aa) (w 0xac24e7c7cb139b 0x4c3e982b18d3a 0xaac159877893af 0xba42708ae88ef3)) (q (w 0xb6c4c4889a93b3 0x1c3c4b081790f52 0x1f3c16dc9d90f5e 0x75c4e789d70fae) (w 0x26266a985248f53 0x25865b38aa112c1 0x273c4eb8ce30fad 0x16b42f78d4c93b3)))) (q (q (q (w 0x160c62a85fb092a 0xe242e387db07ea 0x237c29f858915b6 0x27643d587ad0f0a) (w 0x1a7c3e489930fa2 0x1f4c22287a9051a 0x273c4eb87d70026 0x179423d8ba48f53)) (q (w 0x1d4460287c7062e 0x4c3e984d909c6 0x4a23a8c6890c72 0x10dc219865f0532) (w 0x14fc4c18b5b1a4a 0x1a243bc824902ca 0xa662cb88d70c72 0x1f6a219c4cf19ed))) (q (q (w 0x149424a83f511c6 0x10cc3e281470a42 0x237c39c87c719e6 0x1f4c37f87031112) (w 0xa3a381c6390026 0x97c3e787030532 0x1a244c987d10f96 0x1f843a880130fa6)) (q (w 0x75c4eb87d70f52 0x1b141d141d7939e 0x75c39884b90996 0x1f4c4e787a90fc2) (w 0xf741d141d78026 0x25141a1856b0ad2 0x186431e863b0882 0x223214cc58d0a7e))))) (q (q (q (q (w 0xe8a381cc2f0c0e 0x3fc2b547a98686 0x1eae5e6847c81ff 0x1eb65cd83f51555) (w 0x133c31d842112dd 0xcfc211800891c7 0xe4c1ca843d06ca 0x224b7c59508ee)) (q (w 0x7c30e84231396 0x11dc4b7843d0886 0x1a6c276496f8b2a 0xb3445e872889db) (w 0x2c245ec69b099e 0x248410a82b7055e 0xe0c64180088163 0x25bc19f861d0846))) (q (q (w 0xcfe2ca8443087a 0x10ca4b7c2850711 0x18e4267873b1a8e 0x276619c844093af) (w 0xa3a19fc477067d 0x3012276c8bd09da 0x179c21948bd8a1e 0x277631c868915b6)) (q (w 0x1b9637a86e512c1 0x2ee35986d70175 0x180c30085af18c1 0xfc639b8c8f07e2) (w 0x149415f83ed0e65 0xab60a382ad182a 0x63a2d7c14d1969 0xd444f418f84be)))) (q (q (q (w 0x11361a9804f089a 0x32359c6d90891 0x1aca006c583002a 0x6d42708883089a) (w 0x5610a800d07ea 0x543c08d4b16dd 0x1d0c3ed858307ea 0xac43eb818f0f92)) (q (w 0x1f8412f80130fa6 0x350200ac1d7139e 0x63e17484e11112 0x1f1c0c787591311) (w 0x1f3c44c80cf01a6 0x13842228597051a 0xac43eb83f50fc2 0x1f343ed80130fa6))) (q (q (w 0x1cc0a388e4836b 0x1b2c06a80950176 0xba444c8a61001a 0x160c1fa84e1042a) (w 0x197c2c48a64801b 0x1ce34f84cf059a 0x302c33782ef07e1 0xfc63af87851a96)) (q (w 0x160c270810118aa 0x11341f88524889b 0x160c1fa84e10d76 0x5f44be43f18166) (w 0x1cc3e283f101aa 0x220c45383cd1886 0x1f6c00687cf09c2 0x4c3e982b10fae))))))) (q (q (q (q (q (q (w 0x16b46a585fa80e7 0x149408087c50e52 0x1cc3ac878118aa 0x160c00687cf0d3e) (w 0x1f8427081b50f92 0x1f4c15887d707ea 0x543e687db0026 0x364e787cb03ae)) (q (w 0x854159814714dd 0x125426787c90f8a 0xac43eb833f050a 0x564c9869f0f9e) (w 0x12c288800b0011 0xab403187c50176 0x1c5c3ac87b10f8e 0x33c06a80d3012a))) (q (q (w 0xba444c818f19da 0x1f3c00a87cd051e 0x22dc2ca89930d3e 0x1f2c3ed800d0fa2) (w 0xac43eb84e10c62 0x2b400987d3139e 0x25ba005c7e103ae 0x1f4c05c8477088a)) (q (w 0x364e7800b0026 0x56174818f12c5 0x543e7828d0711 0x343e684ed0f8a) (w 0x2c05c858f08ee 0xac43eb87cb088a 0x1f8400987d3139e 0x1a3c18187308017)))) (q (q (q (w 0x1f4c34789b2801b 0x85426840158026 0x163c0d9404b87ea 0x1de40a3804b0fb6) (w 0x275c3e487cf0f8a 0x1f4431c8285001a 0x1122006c6891326 0x84437a86bb01aa)) (q (w 0xc8c19482e105ca 0x1d943ac87211106 0x2cc05781470a4a 0x18e43bc89dd0f8a) (w 0x1f2c3a8800d0f9a 0xac43eb87db07ea 0x1a244c987d103ae 0x4c3e989cf0016))) (q (q (w 0x5424a88ce8097 0xfd402587cf0e62 0xac43eb87510fb6 0x2c34489930fa2) (w 0x5600987d3139e 0x125432f8c371749 0x1f3c15981470d72 0x13b44f182df0f8a)) (q (w 0x18e400a858f177a 0x1f5c3a8800d0d12 0x1f4c00589cf0562 0x1eda006c7cb0026) (w 0xdda00ac2150432 0x8fc4c3404b8622 0xddc13d865f0cb6 0x1dec1b587a880c7))))) (q (q (q (q (w 0x4f462240738c76 0x222057c4ef05da 0x34c45440bb80ea 0x91c0e3410185ea) (w 0x197c2df861b0c7a 0x167c46b417d8cc6 0x6ce2cc8a96831f 0xcf42cd8b811295)) (q (w 0x108421d41b58b66 0x2c3468141d78972 0x196456a851e847f 0x2dec28942ad892a) (w 0xc0e34284b90cb2 0x14b2188c5e1170e 0x184219fc5b30b0e 0xc421c4c7c30812))) (q (q (w 0xbf64f582fd0442 0x2294097848d026d 0xb0417e431180ee 0x271c22285170596) (w 0x221c69642fd8c72 0xa1c40943f181a6 0x34c21f8c2c907e2 0x347c534860d1776)) (q (w 0x21b42d9853f0b0e 0xfc641382c907e2 0x200c2cd88871061 0xc0c5b0821d0c16) (w 0x17843f880d3088a 0x2a2c25c83a30b66 0x220c56b88308607 0xab430687590b36)))) (q (q (q (w 0x230c2d9830303ea 0x4fc27185170c8e 0x1fc40698b990fce 0x20ec40b89790bc2) (w 0xab40fd8838855b 0x271c40b883b12f2 0x2baa0fdc83b0c72 0xb041d181c70a0e)) (q (w 0x2c141848b090596 0x268c46542ad9516 0xab618482ad1046 0x5c4181c4390a9d) (w 0x113615687e08873 0x29ac1d1830f1611 0x12364448738861f 0xf542dd81d90c21))) (q (q (w 0x13b62ef88bc89a3 0x2e92277c5bd0745 0x2ee2289c639062e 0x10dc2a4451f8b4a) (w 0x240c31d87a88b4b 0x225c3d44659912a 0x2b6c56485db086e 0xe8a359c0b90b66)) (q (w 0xf8430846b98972 0x1102199c4050666 0x332235dc54f18b6 0xb0616089eb0442) (w 0x177c5d184d112bd 0x1b2e27a8afa89a3 0x1b5e2608b870ed9 0x1f8236cc50f15d5)))))) (q (q (q (q (q (w 0x2c2237ac4c1170e 0x2d8c0e347318612 0x185c31e816b1966 0x225432c859d0b66) (w 0x18a465b46598982 0x199439cc6470e6f 0x3ea3bcc31d0ea3 0x1dee09b81350142)) (q (w 0x17a40cb836b0add 0x1ede164876c832f 0x14ca363cba10d8d 0x32a411c47307fe) (w 0x185c5a2486d8132 0x16cc44a890b171a 0x18645c448978b32 0x22962cc8bd29133))) (q (q (w 0x228623a84c11141 0x22a631d89f103ad 0x2b8432f85411131 0x2d945c448998982) (w 0x22f626087a909de 0x226623a889917a5 0x20c42285771085 0x230e27e8cd89087)) (q (w 0x14ea467cbfd0a61 0xab417e48e589fa 0x2c2436c8d36855b 0x240e28387c085fb) (w 0x11343fb83f10ff9 0x621f8c5f5088a 0x1f12226c1c10446 0x149a3fec521027e)))) (q (q (q (w 0x258e1f78961894e 0x1f02103c207064d 0x17d446581fb1972 0xab24b7ca8b048a) (w 0x2bac18742ad8bea 0x25bc0fd84b91972 0xab454586390bea 0x1ff43e341fb848a)) (q (w 0x2c2436c8cfe861f 0x11ec48146d98c72 0x1fbc54586d90746 0xd623fec8130ffe) (w 0x15540f683cb06f2 0x3543378265045e 0x229c2708bad05d2 0x81a0f6c8891106))) (q (q (w 0x1edc485420785d6 0x17d432388c5170e 0x205c1568826845f 0x134441442658c52) (w 0xab40fd88f10746 0xfc441741fb848a 0x16cc12281fb1082 0x8bc25c84cb04ca)) (q (w 0x206439f8cee83f7 0x8842cd83310c22 0xb2c19f8d4d0d76 0x185c48585b30592) (w 0x1f3c44a863d0c32 0x138433485c70c52 0x1cbc3c788a703f6 0x62110c6330f2e))))) (q (q (q (q (w 0xe8a0f1c08d03c6 0x347c308422f8582 0x16cc11786690b8e 0x71a117c4cb0972) (w 0x29a430b861b0872 0x1e42268979138e 0x51409f87b90fe2 0x8bc40b87e70746)) (q (w 0x147409d83e70c52 0x133c25c84cb0a42 0x229c46f8221092a 0x16cc319878f0f2e) (w 0x2e520fdc1fb09c2 0x16cc44a890b0c2e 0xb2429688208443 0x176c306422f8b66))) (q (q (w 0x347468f8ab90746 0x12e42658629045e 0x15c42bd81eb0442 0x7ae2d987c903f6) (w 0x7ee4fc825b0881 0x292410282130711 0x1ea442485e30b0a 0x32040a381fb067a)) (q (w 0x191c4608827119e 0x18645c385b30bea 0x242c15588950c76 0x237c5ef86108443) (w 0x18cc5248797040a 0x229c33485c709d6 0x8be27086330f1e 0x2ae446785db1a79)))) (q (q (q (w 0xcf43d4822f0ae2 0x8843c98b9903f6 0x186431d82ab0c52 0x16cc44a890b0c2e) (w 0x200424687588443 0x1ff423d84d11646 0x2dea117c4951026 0x292439e820505be)) (q (w 0xcfc2ef88210af6 0xaac2d988270746 0xab62f1897884cb 0x81446f88ff0c21) (w 0xb063198a490f2e 0xf4c5b0856d02d1 0x182c4bc81f503e6 0xab416085710c1a))) (q (q (w 0x12542d982650746 0x8bc15584cb0972 0x1f8a0fac2210c52 0x1fb43f2847b0db2) (w 0x8be2678141028e 0x182c1f7859b1091 0x149c26d83e7121e 0xadc15788df0a42)) (q (w 0x99631982c10f2e 0x5a469d8b111091 0x178c13285710b0a 0xf040b881c703ce) (w 0x1fb41d188270606 0x23c430b861b1026 0x8bc0fa89c714d2 0x12e426784950b66)))))))))) (q (q (q (q (w 0x5a631482210996 0x18cc2b88d190cd1 0x1d7410288a70f22 0x13842908a6f0eb2) (w 0x102411181e283eb 0x1f8c3d9897900fa 0x51c0a487e508f6 0xaac0fa813b0282)) (q (w 0x132c26784950c8e 0xcf42b38ab880fb 0x15c42298549069a 0x1d742e387910c66) (w 0x78e270852111a2 0x1e40b8844d038d 0x1f8c3d983030812 0x51c0a487e508f6))) (q (q (w 0x186c0f1813b0282 0x1f44e38a690c2e 0x133c265862902d2 0x191c0f58221092a) (w 0x322a03ec7d70b66 0x1ec20b4c4e10202 0x78e27087db11ba 0x1f1c0f1815303b5)) (q (w 0x1eac21e416982d2 0x1f140a287b083c7 0x7ae1a8824e828b 0x243c0fac1ef0bf9) (w 0xafc39942218ee6 0x281a058cc150162 0x1b5437881bf0dce 0x2acc3e14223806e)))) (q (w 0x1e4a117c87313aa 0x1f6a127c7cf0592 0x5a4006426580fa 0x1d8c33682df0fb2) (w 0x229c46f8521092a 0x1604319878f0f2e 0x138403e87c904ca 0xb4c24f0e72))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242866692),(5,1144053409076641879),(6,139103724535895),(9,16979255381),(10,756683909819277361),(11,67963069564372894558337910142627266566),(12,515044718053547161499015979150),(17,98967322140813),(22,59243416400319521383055493),(23,348491518001450541242993035496662464970908),(24,10847144912193109417993),(25,1157564208629153856),(28,12618969113984703586311),(34,8560329705973257265287),(37,9261089779952412516502),(49,42540427859498684541034913448173207702),(55,38387564200847577683779625),(56,77379554463060768935116959),(57,63475768869875179850317964412548276286),(61,69823804974946434722029711),(62,633901773564544892997450276951),(63,113260906021007),(65,1080990361453142057),(77,9187550532977523703905),(78,3579091739247999762464),(81,5152281742740121736583994464714894),(84,117661972979867),(85,968373436358566035),(87,4685864843627156725789),(88,479170744320658576623907704186891667767325),(90,9445881514501053227183),(91,98966516178965),(92,1139547611097522392),(93,62870046294216368882516103),(94,99516339626118),(97,99515802632220),(119,224851335888900),(127,4848070369274782622717380973084806),(128,572008835561480223),(129,9445872508950931685533),(131,837758051981418645),(134,62870636581021727692275848),(139,67405731727066671241920652),(141,7748447747163028619411),(148,137454457340082),(150,990910679573217413),(152,8486511172590022500448),(162,85771571437601),(167,869283249304879120),(168,1080956277666685031),(172,227057674731582),(180,348491185106194856562555375273214483103776),(181,1139538264241578153),(189,77380661434356521609183406),(190,633901773195591983381861359766),(193,13208337187765825708079),(194,1080973873006977129),(195,15089896044747857125382),(196,76473745654668519936524456),(197,549700692145356836058130727057),(199,1148557009912266953),(203,1040455772629491847),(210,7084410015749225414812),(215,1139531116677685405),(216,139100905914525),(217,140204444623064),(218,9335137987568781041812),(223,37478951172067865758367772),(228,96725429056282854917668884),(230,13577312605488242360365),(235,1139531116745236676),(237,633901772789642017670159401105),(239,9187491977379227566152),(241,74961665948361610772496532),(244,1720444882952527919),(245,1697913690676453449),(246,1022576859977004441051356209207),(248,500916249433740749382464885348342731997225),(250,111225344855152481020543023),(253,5192923327529446914987331302170805),(259,11806488200064071442464),(260,61151911480016112704235382378603331625),(271,100067638714422),(272,500916249433725888358636523865080875843628),(273,348372942304767034527121898340749091733190875394197468242587888620850074689065275437749600279),(275,106115355779217),(276,8523368657784918950023),(277,77077913146324987896111249),(279,7464555680224634095876149718294569),(282,1139538264241840329),(283,1126024165750956215),(287,1153061709319626945),(289,2064469),(291,8523220018653901873302),(293,9445818464106941382829),(295,139100905480256),(305,255035295425001063863829135382),(306,633901772937306030153258631255),(309,11437373174605322436639),(315,139103053660317),(316,1139538264241840292),(332,626473528496969908161036492948),(334,1017928977191755954),(335,38387564200843729393082399),(336,572008833413857311),(338,124258908332187),(339,34155954870293305429254217),(344,1139547610426384597),(349,11363433064927097757716),(350,86867928686625),(351,12987079838376621506589),(353,103915996954781),(355,1139534965237235890),(363,5132024102214232180264296217116804),(364,1135012671898681500),(365,75264155238783204767309879),(366,42540427859497473290610255070610833456),(376,1720444882952609823),(380,106115691372716),(381,106115691282591),(382,9445881516149313994911),(383,42540184510209612712206304548660781252),(385,584376011005927966967250436260),(387,108313439240333),(389,105015642783903),(390,140200551833772),(391,12987219482401066172508),(392,345764107516461582118808967110381446242440),(393,1445725306757038142),(396,933476915841682148304714473527),(399,61149619874772368758393904486075047969),(402,2576145825245690521095919175467039),(409,5192923329041194539364670300881056),(410,549700692219197856098387468438),(415,9335137995813507465384),(423,2292169806059954773563903186337800),(426,4169401060404111065105),(427,123709890871453),(429,1085485721992159433),(436,8191322758109539254407),(443,1130507972356915350),(448,12102005421855090442248),(461,224306412503116),(467,99135754550044025355288644),(471,127558517137613),(479,1139523419156750481),(481,1540282755446349903),(482,188022327484495),(483,33551012273072582468943916),(484,12101532538946816909380),(486,15237582624165011775561),(487,1157564200911634496),(488,120960709206217),(498,71939277553794800009076881),(535,9408979020804250837151),(537,9445872513898264248477),(551,3468379737512246435871),(572,140754200305865),(573,139103053717710),(581,2064564),(582,1860034479222349855),(583,619038331847659695132846284983),(590,38085258954455229361668140),(592,138544975421525),(597,67103463518288104782012566),(599,636378258548810373966470758430),(603,1661864000788758560),(606,9445872513898667016349),(611,9408965514402811355295),(616,77380661434357069821485239),(622,1824027674583752780),(627,12986944721041146249247),(629,85768417058849),(630,9408979025202968649887),(631,139104127500494),(632,38084668604606074516504606),(648,1139529467276009619),(649,9445881522747256332447),(650,9371954918370355814558),(655,1153058409979486409),(660,77380587521267891392741535),(664,9445872497403442348204),(683,13208364209916567281737),(684,1148557008368713906),(689,9408961004756541432034),(712,1085494518957596873),(722,8707908162164105093333),(727,76472675441731484377055377),(743,1153060608063275196),(744,38387490413869084560539692),(745,1121523314298577031),(746,1148555357825917087),(759,9445872504003532390573),(763,14093884491596496093265),(806,10921215642752396894246),(812,9445872508951267549353),(819,911162256478245234053829091376),(824,38387564205356127059755070),(826,572004985794387999),(842,11806425149670294937632),(857,77380587629366378084606049),(858,391851654179504150),(859,213861052039244),(860,1139532216055480524),(862,42540427871886547525338012640223690902),(863,222652312633348),(864,1544804498760589406),(865,1736757),(866,140204444541135),(867,1080990367828877417),(868,1736829),(869,77380661420846272550281435),(870,3547445),(871,1153058409375523029),(873,145689183371308),(875,76473450434695849531392121),(876,77380661434357069821419679),(877,3350807),(878,3547421),(879,3350817),(880,64381867651527906635710611),(882,51510160955251218386298527751034208296),(884,111225861386506744799698991),(886,3449129),(887,138553498271797),(889,3547433),(890,1139543211977121918),(891,216060075294796),(892,222105241501740),(893,224854020571180),(894,220458121805900),(896,972895731307806868),(897,5192923329041268353362563037552806),(898,99136086640987943144570948),(899,257522660298858163390787141640),(900,77380587633869977779191989),(901,1148545463831945391),(902,139104932864201),(903,3547447),(904,108313439338637),(905,3350847),(906,1121495267557163060),(911,29319845686888028388589600),(912,3547457),(913,3219821),(915,30830929165428868883472390),(916,9445872506201683009693),(918,3023177),(919,3514697),(920,9445881516149314166943),(921,222657145061452),(922,1085491219550249096),(923,69277555040320),(924,139096677621824),(925,1153061709319733421),(926,4464580475937247166496),(929,16711606336),(930,76473782453559083740340383),(931,16710631478),(932,140204578291884),(933,4685981958111276752969),(934,5132021622404738795317990031360157),(935,257515709381291302889053274120),(936,140204712075328),(938,1720444882482896927),(939,77380144799411771899838671),(941,83023128215684),(944,8560307184677793996933),(945,1720444884228038750),(947,1860047126223708230),(948,116560313131092),(949,3137895),(950,139650057355385),(951,11474370266987869290534),(952,9445872506201682968733),(953,4575283472122610548780),(956,140204712665209),(957,549711270910478344857154977934),(961,118211795820692),(962,3481969),(963,99136086640987943144554504),(966,1040433780786299047),(968,3449209),(969,1474681),(973,7464501208145847891185961022586928),(974,9445872500154369015981),(975,3121473),(976,3416373),(977,314470926191642825358326612016),(978,1720444883154198590),(979,1157564208629399648),(980,119861063303365),(982,4464621025928227135520),(985,8154420226473410658320),(989,900799097895395409),(991,1080943079768596521),(992,77078356138423477673042079),(1019,1144031963700273247),(1021,9150296699128104280119),(1029,8855473075661977755750),(1034,66498779238544706290983045),(1039,76473782453554685089669277),(1041,77379554490089514330611913),(1057,1080990367828746281),(1071,9482775003198496850098),(1075,67103020796430335752716433),(1077,68009715161141307633746065),(1078,810733704968315012),(1084,1157494381789184064),(1085,11806208974138932191261),(1086,1540287703718486089),(1087,1720444883153903647),(1088,9408812373322977894598),(1089,3383639),(1090,1071984270166646959),(1091,31133308234815862091358230),(1092,3383607),(1093,131401304367238),(1094,1071984270166614182),(1095,1720444884228038718),(1096,7859263343236157448361),(1097,1153061708313116883),(1098,1153060609606951132),(1099,9445872513350387859624),(1100,9445872513349314060476),(1101,136904701427878),(1102,959353042293014660),(1103,279803768023161519357078847496),(1104,9445872513349314060436),(1105,127007888842916),(1106,1139547611097473237),(1107,3383679),(1108,77380587557297238369304789),(1109,1139534964834541732),(1110,1013428127551529110),(1111,7969952822025367494789),(1112,1148557009912430812),(1113,1067469668241768532),(1114,1157562001754161216),(1115,119305065365576),(1116,66497856833787026402869393),(1117,105015844151468),(1118,77380587521267341637361870),(1119,11843278096073809510408),(1121,1148557008704381135),(1123,8302007728900404797638),(1124,1148557009912299708),(1125,1148557007965921461),(1126,990891432280555584),(1127,9445872508950931742894),(1129,38387453493361538668937248),(1130,9408979012007419617453),(1131,1148557009912398040),(1132,15637348424),(1133,1013430327178879174),(1135,3514721),(1136,2892097),(1137,9335052420825128099997),(1138,77380661308242536427020448),(1139,14130642861308592652320),(1140,8053588008),(1141,12148088896),(1142,12147228712),(1143,9335025395928628043977),(1144,1153061709319864508),(1145,1720444882952658999),(1146,70126220906302428157116551),(1147,1148557008301686972),(1148,9334908288592877338778),(1149,1044959372391325892),(1150,176475777458214),(1152,1474685),(1154,500954135271504611083693451522241779335200),(1155,9445872513899069612189),(1156,13614192579538177277990),(1157,1153060609002799292),(1158,1153060608666992819),(1159,3320765255823988736044),(1160,117110136283270),(1161,968384434159108228),(1162,9445872513898734166197),(1163,1013430876867567764),(1164,9408852893621573304462),(1165,9445872513898734067869),(1166,1837530776884428881),(1167,1441256888481480736),(1168,122113314269304000203948064),(1169,121510330744989),(1170,75264155684704446714396840),(1171,1044962121438535813),(1172,16980598910),(1173,1724914395571945504),(1174,66498779297106896220397716),(1175,4464580475937247166512),(1176,3383655),(1177,1139534415481462938),(1178,77380587521269540660576461),(1179,1017933926738911410),(1180,1148557008301629628),(1181,207262103035942),(1182,38387564200831634563792928),(1183,1819489987679600669),(1184,8523220018653901873287),(1185,4685765761687045324832),(1186,1040433780048076967),(1187,3449161),(1188,141303956250748),(1189,972894631594893460),(1190,279805884528888644087987830792),(1191,99136086609449551411879944),(1192,1441240395807162416),(1193,972894631594459269),(1194,72544109484064626829803720),(1195,66498779238544706425299091),(1196,16710549556),(1197,2064437),(1198,279807698175895011507852148768),(1199,1153061709319880926),(1200,12986944721041012031517),(1201,12986944719391476154397),(1202,141304358969397),(1203,3137847),(1204,1044959372659728548),(1205,210560637919270),(1206,1157562001888608368),(1208,109960826789897),(1209,86867257516055),(1210,9408830389920510238877),(1211,9298240004618700030148),(1212,139100905971886),(1213,13614165527149926465572),(1215,76171182117836391251017861),(1216,2064596),(1217,1139538264241578148),(1218,1153061709319880894),(1221,1013431976379195542),(1222,1044959372659425413),(1223,188029844250711),(1224,1540278906014588947),(1226,138551350526005),(1227,990910679572783237),(1228,1130522268155822230),(1229,1013430876733325513),(1230,1126024165952250003),(1231,127007888539720),(1232,959367336615452819),(1234,138552693194805),(1235,116561117970485),(1236,139652204838965),(1237,117661971955765),(1238,12102005439999112716358),(1239,972895730301067411),(1240,118209782145156),(1242,42540407589477549259031706479166587036),(1243,1144046262788087982),(1244,1139534415213011077),(1245,77380587521266241387438240),(1246,132504910110884),(1247,626464157218722868461999202452),(1248,1035937873579024425),(1249,138552693194873),(1250,16913170553),(1251,1153060609606951100),(1252,8855473099851636269140),(1253,1044962122310688903),(1254,2031669),(1256,9408852906269715513494),(1257,99135754491495030840434705),(1260,8117526774615312507028),(1261,111225861386506744800010288),(1263,8855301943827497287845),(1264,131951059410985),(1266,131954818285649),(1267,9335065929974743187604),(1268,1085495068713394377),(1269,139101174472878),(1270,130857454854342),(1271,8855301925678172479529),(1273,9445881516150320775340),(1275,138004548583588),(1278,9408654724793481027741),(1279,11806425149670160670752),(1280,4685909895569302077472),(1282,9408812373322977820831),(1284,1148540514956067020),(1285,8855513621256522236069),(1286,10921089541962830520356),(1288,13208337187766832390185),(1289,14093884489946423025695),(1290,65289669037080275546341511),(1291,8117540287063797440669),(1292,9335025395928627847325),(1293,1148557009912176828),(1294,9408812373322977894601),(1295,539803519761609985081052635269),(1296,9445602263833278414911),(1297,118208171532420),(1298,1148557009039663292),(1299,74960485212607560323203220),(1300,1040453574143418569),(1301,999917329072070806),(1302,1148557009375576286),(1303,9445881522747390484639),(1304,1139542110049312935),(1305,9408979025201223557279),(1306,77380661380308928101482672),(1307,14093884491595489198127),(1309,1720444882952659003),(1310,8781695141208057897161),(1311,990910129817288852),(1312,14094897809208430420000),(1313,108312969494662),(1314,8523251546600273993878),(1315,8117535783463230546077),(1316,4464580475937112850464),(1317,7932955736241568268447),(1318,623989487689483388551901184148),(1319,72845418376549429549342860),(1320,8892375605650314944687),(1321,257511175503540295367743766536),(1322,8191327264458147291268),(1323,7969961829224622252167),(1324,572010483352567839),(1325,7748194933777994114737284432904236),(1327,9335115471767049961629),(1329,77380144655278989489987729),(1331,999917878961037335),(1334,1121517267924459668),(1336,1148557009912430780),(1337,8855446076609772716231),(1338,981902929958609095),(1339,2398355985748178763798),(1340,968391031363379333),(1341,70126220951332925597876358),(1342,8560262142083443769477),(1343,7969952822025031950483),(1345,77380661420845722727334094),(1346,77380661434356521609445582),(1347,1144052860663341242),(1348,8523395679932774531204),(1349,9445881522748665798861),(1350,62870636662092569238446220),(1351,72845455265533977341075596),(1352,9445881521099398045855),(1353,38387453479834794720493599),(1354,4685968444011913281567),(1356,1148538315999994054),(1357,1076486768202145926),(1358,12987016787982040137801),(1359,3088737),(1361,8523368657784315240595),(1362,9335178533710866424028),(1363,1139548160853287132),(1364,14093884482798926438455),(1366,131404995559591),(1368,1860043277261791305),(1370,569517707998579934010404946054),(1371,14093884491596093440062),(1372,1035937876733272169),(1373,990912328840544404),(1374,1085495068713197741),(1376,77380587498746592842129556),(1377,12986944724889504325663),(1378,132506990731428),(1379,1062977070912151753),(1380,136905037242564),(1381,100615985488004),(1382,972895731307823254),(1383,1013430876733251732),(1385,1724939137402593318),(1388,1148557007496159389),(1389,136905171460193),(1390,227054990180374),(1391,15200585535083281694728),(1392,9445872506202488479932),(1393,7969961830873688367239),(1394,140754200232137),(1398,77380661294707545067479190),(1400,77380144799411771899830473),(1401,8117540287063193264261),(1402,1148557009174118590),(1403,111225861422538290866479152),(1404,9408884439714182586569),(1405,9445881521099398504670),(1406,8560239617486827618436),(1408,9445872513898734166173),(1409,1148557007965921437),(1411,70126220906306276448305288),(1412,9445881516149314142367),(1413,9335178530960543547549),(1415,567521729212481564),(1417,15975389310328519335968),(1418,77379554490087314904318097),(1419,972895731106570390),(1420,1121518367436087446),(1421,1148554810352140489),(1422,9335174015816043831444),(1423,972894631594926228),(1424,9408960992110882447510),(1426,1148554809748234456),(1428,140754200355032),(1429,77380661308242536426627217),(1430,999917878962176135),(1431,8191327264457945768071),(1432,11806353092075787255839),(1433,1121518367436087431),(1434,628946084066479763374172848263),(1435,1153058409375523017),(1436,8523395679382683246727),(1437,1121528813937500375),(1438,1139543212446990500),(1439,972895731106242695),(1441,77380661308244735986753693),(1443,140754200436952),(1444,9445746396616224137297),(1445,1139528917520589001),(1446,72846340893922941463986312),(1447,986407079945396372),(1448,633901773896568241688337932434),(1449,9445872513898734166189),(1450,1130525566757953671),(1451,990910679572709523),(1452,77380144857966262831538351),(1454,9335178524913699397813),(1455,11806488200064943972400),(1456,1153061706366836926),(1459,1396185707835744278),(1460,111225344864159680946511889),(1461,1135039063399170237),(1462,999919528296767623),(1463,111225344864159681416273961),(1464,9187518998432269648040),(1465,1720444884026400823),(1466,1139547611097399497),(1467,11806353092076257116189),(1468,569519521424225367597751271558),(1471,999919528296767638),(1474,1139543211977179324),(1475,140204713058524),(1477,1148557009039925461),(1480,38386715538020300621275180),(1481,1153058409375604949),(1484,1153060607123431581),(1485,206716307120201),(1486,959366236768223379),(1487,123709689569481),(1489,9445881522748464226476),(1490,9445872513898734149806),(1491,1017926228882333860),(1492,131957436235919),(1495,11474383756343523115049),(1496,1860056470931382303),(1497,8892402627796626940069),(1498,12987079838376688615455),(1499,13208440776058102145062),(1500,1153058409375506633),(1501,1139538264241643693),(1503,61151627840759837748313717404443615249),(1504,130857387614409),(1505,4685981958661636341798),(1506,1153061705090981983),(1507,8560307180278673342613),(1508,1720497661725778023),(1509,4848070369274782622717381442863238),(1510,990909030104375444),(1511,1148554810352263394),(1512,1148557009979580604),(1513,1139547610493493461),(1516,9445746396616225054880),(1517,11806488200064943783967),(1518,307037240588872628475169177628),(1520,1153058409979502805),(1521,633902075796053850299794063534),(1522,9335174030109628235964),(1523,1139534415213011092),(1524,1153060609002791125),(1525,1139547610493493464),(1526,1148557009174143198),(1527,1396172513025007638),(1530,1153060606586691772),(1531,995412079304810661),(1532,140200551743647),(1533,1396149423549374502),(1534,9445872508950931742893),(1535,66498779337646440900370566),(1536,1396163716931960851),(1537,13503584176538181550119),(1538,1148557009912447198),(1539,1139534415213011140),(1540,999917878961578119),(1541,1720444884026613847),(1542,123709689569425),(1543,1148557008301383839),(1544,1153060609606779053),(1545,1022438075987951764),(1546,1585320401457225760),(1547,1139547611097530584),(1548,119311306784854),(1549,191870819483724),(1550,136903760986196),(1552,111225344864159682557190192),(1553,14093884489946423287870),(1555,106111328813108),(1556,1736825),(1560,71939646596761015184359593),(1561,116010960257179),(1562,1540282755446333513),(1563,864795044384989340),(1564,8560329705974398238855),(1565,1783478785128718412),(1566,140203907670182),(1567,38387564200847577482453033),(1568,8707908162161353261224),(1569,1540282755446136851),(1570,4685896368825487982624),(1571,591805161882311353947127013526),(1572,1842007985816510510),(1573,13909417045358889328681),(1574,1540287703248461831),(1575,38387859353261304466300969),(1577,15237506058024617959497),(1578,106390158108042179981795401),(1579,1661884893657489481),(1580,1035941177416278159),(1581,810742502202318997),(1582,871608923411475771952847912968),(1583,1720444884026400827),(1585,1860056472676524126),(1586,1697926886091186270),(1587,4686017992406525075550),(1588,99135754523020228232028167),(1589,1819524072808636460),(1591,13208620918393929523270),(1592,1860056471401144375),(1593,12986944728737794744349),(1594,14647106637931078631428),(1595,111225344837124888237309997),(1596,1585388571379499040),(1597,15089828495700107870212),(1598,1148557008301703358),(1599,108202919607636518030991401),(1601,8560329705973257527431),(1602,11363487112520941248532),(1603,1139534963693428900),(1604,59847953106111429574983815),(1605,12953493558),(1606,12952453172),(1608,1639378441399410732),(1609,1139543210366369956),(1610,500954135271504588416002260820073466167328),(1611,76775645027646455489609894),(1612,132506990731460),(1615,111225344855152482161532969),(1616,106113677393950),(1617,732891937652792580756763607063),(1618,1819489987813892140),(1619,127006747828393),(1620,314467903397401870129397424169),(1623,9445881514501053210783),(1624,1148557008301310109),(1627,69277554573364),(1629,170437120548886),(1630,9445872513898734067886),(1631,9371648620262064889941),(1632,4295409716),(1633,75564874335436931207626906),(1634,8892375605650314879142),(1635,76473450434699699634307231),(1637,1148540514352070815),(1638,1139543212379513001),(1640,995412079304810628),(1641,8560307180278673342596),(1642,3023169),(1646,574473699433001609407595872390),(1647,1589827299619561545),(1648,4685981958111478079561),(1650,6752310067929776644246),(1651,38387564232378275183968294),(1652,111225344864159682556985361),(1653,11806425167262682431505),(1658,115457101755155197461012511),(1660,9445881522744169062557),(1661,10921269685947455537160),(1662,8818584118607547416748),(1666,16711688244),(1667,16711688277),(1669,1474645),(1670,1044959371854258309),(1671,837764099362381959),(1672,136351522422869),(1673,2031701),(1674,9445881522747591794847),(1675,8560329705973458788487),(1677,77380587377136757714043040),(1681,9372026945722454581353),(1682,77077581330138582339649705),(1683,131952670613609),(1684,1945624865596563550),(1685,1153061709319610556),(1693,9445818463007429484711),(1697,76473819441645366543835308),(1698,16711606324),(1700,1153060609606656157)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2608124,get4 s2608124 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2608124 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x180c33682051441 0x315424a86630b5a 0x1f62156c4e107ea 0x199400582c18ec6) (w 0xe8a165c4e1114e 0x3241acc009032e 0x18ec29881e30182 0xb042df85bd0c32)) (q (w 0x1114331865f0b9e 0xb2c45384e10c62 0x1f242c086330f1e 0x1ce4127807d0fb6) (w 0x640268cfa83c7 0xd740b28171071e 0xcf403c88a30b16 0x318c3ec87d10746))) (q (q (w 0xf9c1aec13b09c2 0x132c0a2851d061e 0x2e640f184950972 0x237c3c282ad0596) (w 0x1e5c3ca86f3114e 0x160431987990f1e 0x138403e87db0f92 0x5a409d824f0e72)) (q (w 0x17ac65741698f9e 0xafc520873283c7 0x1e5c45388df182a 0x18cc1068c6b0f1e) (w 0xab62708a490e7a 0xb2e10a85811491 0x99415581690f92 0x1e4c5cc87c4861f)))) (q (q (q (w 0xc3e0b4830f028e 0x2d21bccb990e99 0x148205ac23103f2 0x16b424a85fd178a) (w 0x1f8431c88f10cbe 0x1e64390832705be 0x237c3ca8785042a 0x621c4c6330f2e)) (q (w 0x16fc05a8c9f07ce 0x1e4478850f0b5a 0x11ec3d987ed0fc6 0xc7432384cf0996) (w 0x2d4494865e816b 0x4ec0a081470292 0x1e543c287c90712 0xc3c0b4807d0c66))) (q (q (w 0x2be423d40b584ca 0x18e4405865f0a7e 0x15c46918151030a 0x1f6187807d016a) (w 0x2bdc2248223088d 0xba41f685f70162 0x81c3d68c450a4a 0x1c8410a86470596)) (q (w 0x1e5c46f87990de6 0x28ec44187950f0a 0x1604319878f114e 0xde43ec40b189c2) (w 0x327c1fa87d10f8a 0x198c16e85ad0b92 0x18cc10a87950f0a 0x51c09d84e10b02))))) (q (q (q (q (w 0x133c3e240b58162 0x1f240588147016a 0x5a4187826500fa 0x844652407d8fae) (w 0x2582058c3290646 0x306c25840b587e6 0x88e6218c7a82d3 0x1e64387803901dd)) (q (w 0xe63c788831886 0x9961f984a70a39 0x237c3c788a71481 0xafc52d42dd8f2e) (w 0x1c8445388df040e 0x1e3c3cb82dd056e 0x138431982ad0f32 0x83419442ad828e))) (q (q (w 0x1a8c3e7430f856e 0x1c9a1bcc51700fa 0x319c2238449006e 0xdec02883368713) (w 0x1ce219bc3f5129e 0x126c1fa83ed0712 0x220c29085250fb6 0x18cc3cb88df0f1e)) (q (w 0xe2427087368713 0x1a3c3f043898c8e 0x1f6a1f7c7cf0797 0x1e5c46f852507ea) (w 0x20621f8c63306f2 0x28341c744098c52 0xcf4451858b02ca 0x17e43e887d90873)))) (q (q (q (w 0xd341f887db0ec6 0xb745ee8c0b088e 0x148429283e707de 0x1e6437980130c8e) (w 0x237c3c788a71106 0xde41c486330f2e 0xb7628b807d0f92 0xb743e784e10795)) (q (w 0x1f8216ec51700fa 0x1ddc0008c01095e 0x1440d183510412 0xe5c62e837b18d2) (w 0x180c1d584e309b2 0x149c1d685fb0b8e 0x3054270887907e6 0xd7c1f241a38c8e))) (q (q (w 0x287c4ab83a30012 0x8bc16688e3029e 0x1a3c3f687f71092 0x138c27084d9088a) (w 0x85c2e381a30f9e 0xeb430185fb040a 0xfcc05a8527092a 0x305427088790bea)) (q (w 0x237c3c282dd074a 0x1e5c3ca870f0e5e 0x1f432386330f32 0x20e20a7c7c90a2e) (w 0x1a8c2d98831158e 0x15ec2c28d270347 0x1f43e4814f0ae2 0x9840ac414f8a2e)))))) (q (q (q (q (q (w 0xe40288787002e 0xf34224839b0e1e 0x1e6437987970e5e 0x5e319878f1106) (w 0x153c2a8853f0b55 0x6b419885ad02ca 0x85c02989d30c06 0x1a8c3ed403986ea)) (q (w 0x322a0acc51700fa 0x1c9419b8353002e 0x18a424d87cb0d6e 0x138462a83cd04ca) (w 0x237c397878f0fc2 0x2c2a00bc6330f2e 0x186422185670a82 0x19a450c80c70b8e))) (q (q (w 0x1f64166853f001a 0x1d2c223834d0f8a 0x220c28e84950fc2 0x1e5c46f878f114e) (w 0x11f403e868f07ea 0xdd428b84450c62 0x85e27087e08413 0x5643e480170412)) (q (w 0x18cc03e80130d1e 0x208200bc7cf0a2e 0x138463142098c52 0xd7420183a2845f) (w 0x2aea0a2c7d1028a 0x8d412c81450caa 0x228c2c5800d0a92 0xcf411787d90a7e)))) (q (q (q (w 0x1f243e887e10f8e 0x1a3c07e813f0fb6 0xf2c03e40fd8d46 0x48422441458a2e) (w 0x9f400587d9156e 0x26fa005c1010f9a 0x5c406380091a2e 0x228c2c5800d02ea)) (q (w 0x1f1c3ec89570a7e 0x4ec3e282cd045e 0x1f440ac81450016 0x1e64379801701fa) (w 0x229c28b807d0d1e 0x53c319878f1106 0x14fc2c585488017 0x2c32a822f0fb2))) (q (q (w 0x1f440ac833d028a 0x1e3c28b807d002e 0x1f434782170c66 0x44c547400b8a2e) (w 0x185c609881f0cc2 0x97c14840178a92 0x2e00587ce81fb 0x145c03e86a31a4d)) (q (w 0x16140d1883a8203 0x40440185810af6 0x145c03e800b0ae2 0x136c24d85208017) (w 0x1bec3b981f48203 0xfb419382b7055e 0x1c8410a82cb123a 0x14943ca87850f32))))) (q (q (q (q (w 0x18cc3cb88df182a 0x1f2415687e08227 0x237c60a87db0d16 0x145c03e86330f2e) (w 0x1a2c3f041218016 0x4840a2c7db09c2 0x1f22090c51700fa 0x237c08086470226)) (q (w 0x882089c6330f2e 0xb2c19382b7055e 0x44c26f87c9042a 0x191c0808121016a) (w 0x237c3cc87210016 0x18cc3ca87850f2e 0x161c0cc856c8227 0x191c1e181688243))) (q (q (w 0x237c60a85250026 0x18cc3c788830f2e 0x1f340908008829f 0x14444cb87d90b8e) (w 0x1f1443e8c0b11e6 0x229c44187d10fc2 0x145c318844508fa 0x53c223834d092a)) (q (w 0x220c3cb88df0a42 0x1f2a090c6330f1e 0x2b4155825b0492 0x59430b8c130cc2) (w 0xcf42cd8c930a92 0x1b3434585b30242 0x237c29084950f32 0x1f43ed86330f2e)))) (q (q (q (w 0x44e00581130a2e 0x3c0e786d300ad 0x1f642aa81ab034e 0x7bc1a687d10872) (w 0x111c2d680370bfa 0xaac14a86610892 0x1f2410a82cb064e 0x1eb41fd86af0c72)) (q (w 0x12541f381130bea 0x1f431885210a4a 0x1c84005831d0a2e 0x1e3c44187990de6) (w 0x1e543c2879711be 0x5fc601400f8c66 0x1df417b81a70bfa 0x6ec0e781d30e26))) (q (q (w 0xa54110891d0e66 0xaac31c890507e6 0x85416586af064e 0x138c3e481450bea) (w 0x3c27084df09b6 0x145c03e86310c8e 0x1bcc390800b063a 0x1e143cb88df0f32)) (q (w 0x5a2007c6330f2a 0x328c17b4037986a 0x1c4c64881bd03a2 0x175c3bb877f0e46) (w 0xe640f7844910fa 0xeb418f80370642 0x308428e8c9f092a 0x504009864707ea))))))) (q (q (q (q (q (q (w 0x1f6201bc215028e 0x10841d1887d032e 0x110c21e83430c3a 0x133c4cb80090b5e) (w 0x31c3c940578a22 0xdd423e80570227 0x220c28b8631088a 0x1ec415e86330f1e)) (q (w 0x15e0a387c50292 0x166c20c80170f99 0x15c3e881ed067a 0x17d434585b30fc2) (w 0xaf409d86330f1e 0x1f1426781490f62 0x17541d14017828e 0x133c5e685af0842))) (q (q (w 0x1f4408983bf0c72 0x1f6c3328639006e 0x1f143d880170d5e 0x1f431882bd0f92) (w 0x1bcc390831d0a2e 0x237c3c788830f32 0x18cc3ca87850f2e 0x2c0078149028e)) (q (w 0x2c2c1698792802f 0x1a2c3ed8c9f0b5a 0x1f243e287e10c72 0x51c00b84e10a36) (w 0x18cc3ca8785001e 0x3e005851700fa 0xcf42a4853f0fb1 0x16142bd85710fa2)))) (q (q (q (w 0x5e2d9800f0f92 0xde31182531799 0x195401b84210745 0x3411a854915f2) (w 0xcf431c853f1146 0x5440c286af1016 0x145c03e8631002e 0x3c2b8800b063a)) (q (w 0x148424d891c8017 0x1724605400f8a4a 0x24fc1728694802f 0x31d201bc7330162) (w 0x2a7c319405781a2 0x1b444c880008163 0xdec1bf801100aa 0xda008c351189a))) (q (q (w 0x22442214055816a 0x44e06384cf1432 0x44e089892d08f9 0x1f62090c1eb0c65) (w 0x1eb409087db085e 0x1f0436c8cca8243 0x1520a2c68b1516 0xb4c49641018202)) (q (w 0xfb408087c5018e 0x4843e881450fb6 0x2c2928521092a 0x1e5c46f87990e42) (w 0x18cc3c7848d0f8e 0x48631487cb0ea2 0x2a2c3e086d90d71 0xb4c08941458d16))))) (q (q (q (q (w 0x44e3e284cf018e 0x137c0a287db0202 0x1f1c3e5812109b2 0x2c28b8631088a) (w 0x1e3c24687990e42 0x1d44319879711be 0x44c3e541018c52 0x1d443148101028e)) (q (w 0x2c28b8631088a 0x44e47687ca8203 0x48600581a10c52 0x15543ec858d0631) (w 0xba449d866f088e 0x40400587e109c2 0x18cc3c788a71106 0xcf41c741018242))) (q (q (w 0x9fc3e541218b46 0x1f340058629028b 0x168c4b441018202 0x56600687d8829f) (w 0x5b43e8833d1925 0x1e4c08085790016 0x2c66687d8832f 0x1f6a0cbc1970f26)) (q (w 0x4040d1c7d90ae6 0x1f6c2bf87d08377 0x8ec4488622837b 0x73e31c8d25058a) (w 0x5b40dd88a30379 0x1e4c0cb81010016 0x1f642bc87d08017 0xcc62787a68203)))) (q (q (q (w 0x1f44048131105a 0x1f3a019c00b10c2 0x93c570407d8592 0xcc098c5b30d42) (w 0x6ee20883a2832f 0x81426c83330a72 0x1c844538b5f11e6 0x1cf43cc878f0276)) (q (w 0x2b8415582e90c66 0x16cc552863b0d42 0x2ae436b821f0982 0x16cc55286191336) (w 0x7ae0cb80330982 0x1cf4102813b0665 0x1c8435082e916be 0x1ea43e686330f32))) (q (q (w 0x65c0f586f503f6 0x186431d899b1572 0x1a845708aa50556 0xce2d980330982) (w 0x4c40cbc00b0fad 0x7ae0aa89708263 0xddc2f181f30c21 0x1fbc56588cf0616)) (q (w 0x7ac1be41ed97fa 0x1f643e38351198e 0x1ea420281ed0fa2 0x7ec3aa83310692) (w 0x2a9c37a86190c76 0x229c39785b3170a 0x1e4c319878f0f2e 0x13040198ab90262)))))) (q (q (q (q (q (w 0xbfa019c1970d42 0x105c2d9833d0b36 0x65c350803308e6 0x17242ab4033888a) (w 0x1db20f5c8130263 0x1e3c49887db0262 0x61420487790c66 0x7b62e48c528263)) (q (w 0x1f3a0f7c6330f1e 0x4c601982090262 0x20e441d81ef1061 0xcba0f7c6a5079e) (w 0x8144f082df02be 0x23342e48af70cd6 0x16b432387db0f92 0x1e3c45382c915c2))) (q (q (w 0x130431987950f0a 0xcc0c281970262 0x55429c41318fb2 0x7bc09887ce83eb) (w 0x65c01981850016 0x1a1428087c68263 0xca42e382df027a 0x16b415585fd0642)) (q (w 0x1f143f08b8b11ee 0x1e643908b990982 0x7be10a87950f0a 0x1dcc29c81d312a1) (w 0x302c26c83a907ce 0xf343a58af716de 0x1f6c10a81ef0b92 0x1c8426086470f92)))) (q (q (q (w 0x1e143c788a70f32 0x1e4c3e886330f2a 0x4c40cb8033030a 0x24c40f5880c83f7) (w 0x25c082814a83d7 0x35c2568329012a 0x1b7c3a981d303aa 0xe6c37e87730db6)) (q (w 0x302c5b783a90302 0x2bdc5b48add0aba 0x1f6c10a83cd0b92 0x7ac3f08bb11896) (w 0x1b7449888a70f0a 0x1e643c787950e42 0x4c32383510c66 0x25634681850016))) (q (q (w 0xff419480850359 0x1dcc3a081d303a2 0x2dbc1d483c50dee 0x229c3c28c0b15ee) (w 0x1e5439086f31106 0x85431987990f1e 0x211442480858b92 0x7ec3468095100a)) (q (w 0xcc0c2800b0c8e 0x2563ec8131032e 0x180204bc42112e9 0x1e543c28c651692) (w 0xfc1c540d78b92 0x35c3194105872a 0xf9c5e4853281af 0x1e5445387850bf6))))) (q (q (q (q (w 0x1f842e486330f1e 0x54432d85ad0ea2 0x13044cd861908e6 0x1a943e741318fb6) (w 0x13f441141318262 0x11cc19e81d70746 0x266c30c865b0b7a 0x85406b87e10982)) (q (w 0x4c423981510fb6 0x130404a80330f92 0x2143f040d7832e 0xdd400586470fb6) (w 0x35c346813102a2 0x25401987c9032e 0x21612282928067 0xe8a019c0330fb1))) (q (q (w 0x196204ac401081a 0x68c3eb80d78d42 0xf9c0fa89e48263 0x140434285c70bf6) (w 0x1e1443d87c7062e 0x2e6c3cc87950e42 0x53a0a5c7db06ea 0x52a0a7c99b0c3a)) (q (w 0x23542d685310556 0x2c3c5c5868d11ee 0x130400586470fc2 0x18cc3c781ed0f96) (w 0x9fc3e6414b8fb6 0x1f3c0a787d10296 0x35c3e5816d050e 0x4c431481970982)))) (q (q (q (w 0xe52005c0330016 0x2c3ec4033836e 0x1f8434681ee8017 0x18cc098c7c90fb6) (w 0x53e12a81b88297 0x546330854704b9 0x2a07ec63101f9 0x1f45604181801a)) (q (w 0x1f60cb81810982 0x18c403e86a50521 0x71a03ec25f032e 0x18ec2de85bf06b2) (w 0xb245ae86630c7a 0x30406487cf0d4a 0x604260853f00fa 0x4d203ec00b032e))) (q (q (w 0x1104619844909b2 0xd242a741d18692 0x6041228cc083a7 0x192c2a7407d80fa) (w 0x1ce16f874500e6 0x161c2d98d3b1989 0xc7407e41d58a7e 0x74400440fd80fa)) (q (w 0x91c06780d901be 0x1f1c09d82df00f6 0x8e405783290642 0x1f6c09887cd042a) (w 0x1c8429f84450f8a 0x1f243c788830f32 0x7540c286330302 0x1f400581970982)))))))) (q (q (q (q (q (q (q (w 0xb4c16282ab01fa 0x74a03dc18112f2 0x25043e341d182ea 0x2674057800903a7) (w 0x4c43e682150472 0x18cc29f87c50fb6 0x74400581810f92 0x1a8432b864f030a)) (q (w 0x14fc169897900f6 0x2c0cb807d0302 0x2ec40e9407b81fa 0x1b8c00080930012) (w 0x1f342a981e70062 0x16b42a1879a8003 0x40e3863d0cc2 0x69c028804f02f2))) (q (q (w 0x1f3410a8239035a 0x2c29f87db0262 0x1e3c0b284c1170a 0x1e543c287990de6) (w 0x5c40ba87c90c66 0x289c0c280018302 0x18c407e807b170a 0x1f418e81810982)) (q (w 0x95c0c04031832e 0x5f4039827a80f7 0x85405787c701be 0x1f143ed82390332) (w 0x1f243e680010012 0x52c06480c10a7e 0x18cc3c788a7018e 0x3f403d8b85030a)))) (q (q (q (w 0x1f400581810062 0x63e881970982 0x6e2018c04d0701 0x71c4e5888d03f2) (w 0x23ac0c04073928a 0xc400c407b8002 0x1ec41028077029e 0x1cbc09d81430642)) (q (w 0x1e5c39e87c70e42 0x18cc17486750f32 0xaac0de87e10f8a 0x2514653833105a6) (w 0x14fc2c6816b058a 0x2200cc9790f9a 0xc611e823b00e6 0x9fc14c801902a1))) (q (q (w 0x73c03d88ab0982 0x329c018819701ae 0x249c0b5818102da 0x2c29f80010b1a) (w 0x1ec402c81b88033 0x1cf41908143040a 0xc631987990e42 0xc415b82af0dc9)) (q (w 0x1e5438787850dd2 0x1f1431982e90f32 0x6840de87db0fc2 0x6442c6855302da) (w 0x31c004827f0f9a 0x35c0e780190182 0x16b4653816b124e 0x163429f816d0a96))))) (q (q (q (q (w 0x2c0cb80010302 0xe2a000c7d100f6 0x3040048b9f06ca 0x13042398acf03ae) (w 0x162c0c08175032e 0x2c00088a3067a 0x2e1f48a5a8003 0x117200cc46f1649)) (q (w 0x305a018c41f08ce 0x176c4f640598b32 0x1ee3d4843a80e7 0x85454a407d883e) (w 0x35e34d86b2815f 0xe7420685f31765 0x160c61040fd8382 0x159c024819a8263))) (q (q (w 0x1a34542414b8ad2 0xa6c08480f4829f 0x42632f81250142 0xe7c1d08be90839) (w 0x2dfa0a8c4b51336 0x14dc31d89330212 0x10840a84109896a 0x10720b5c85302a3)) (q (w 0x42442e417d954e 0x554299816b0026 0x5f20b5c4b50a6e 0x18ec25a839f0742) (w 0x61666a85fe8303 0x14cc0b584790301 0x5ae25a853702aa 0x201c6188383194d)))) (q (q (q (w 0x15cc2c085c7109e 0xb1431985ff0ae2 0x1c7440d87910f0a 0xaac19486290e36) (w 0x21441f3865f1822 0x214410c865b0b5a 0x20cc3de817d082e 0xe7c1d080130002)) (q (w 0x2dfa0bec4b50c76 0x5f44258933024a 0x4ec0ab815502d6 0x49625a85330a6e) (w 0x544092862702d5 0x12d429b853302aa 0x54613a8568824b 0x5ae00981090fa9))) (q (q (w 0x5f641980011069 0x207424982c5020d 0x18ec000842113ce 0x18ec32f87d3096a) (w 0x42425a8537024a 0x41a0c0c62902d6 0x10844f384930536 0xc92083c4b50c76)) (q (w 0x213c4038857042a 0x20cc59485a11506 0x18dc303832d10a2 0x196c29b813b0a66) (w 0x212c429865f0556 0x60432f81070fea 0x14dc31d83a10212 0x41e0b58125096a)))))) (q (q (q (q (q (w 0x1f4a084c6291039 0xc6a092c7d50002 0x12413d416b8402 0x60631d8b508093) (w 0x65e17c8a45038d 0x29c232837116a6 0x60400380a101e6 0x12d41d0815702ba)) (q (w 0x11b4212863b1266 0x28635284f3020e 0x3cc053819706e1 0x1af2053c3a1000e) (w 0xbe405380f50536 0x11b431d84591822 0x12d43528933020e 0x3745a840a789e6))) (q (q (w 0x24cc31d80a708ca 0x1a9427984b5084a 0x1dc1138d1a814f 0x222c381827a81e7) (w 0xdc4079841d00fe 0x38c09b84650086 0xe7c1d080f10602 0x2c040534043884a)) (q (w 0x11b4499863b0086 0x12d43528539020e 0x2072021c0a109e6 0x217203fc81b0026) (w 0x28648a881d0c52 0x1fe000862900fd 0x18ec25a82830141 0x1f72050c0430d4a)))) (q (q (q (w 0x28403f80a78506 0x18ec02184b5122a 0x441240438d4a 0x214a03fc81b0e2a) (w 0x1fc31480a18506 0x29a03fc31d04be 0x1fe13e807f0002 0x28613e87690141)) (q (w 0x26e452a84f91179 0x2174053c41f08ce 0x10c05382830212 0x1fc13e80a10d4a) (w 0xa0c13e8d108087 0x1e342b7407f8086 0x189c03f40a18a7e 0xf4c1d140438086))) (q (q (w 0x29e27c8b1480ff 0x19ba078c4f3020d 0x25a079c4e50b9a 0x168c2a840978976) (w 0xd9c2b340f5867a 0x18b443a41098bca 0x65e27d8c7c8303 0x198c33086390d5d)) (q (w 0x70c0e282328337 0x6e624c839a835b 0x2ca20dec0c7122d 0xfe401c41cf8d4e) (w 0x1bec3ba85b08073 0x7562c4854c83a7 0x1fd20f5c2b514b1 0x242409841ed94b2))))) (q (q (q (q (w 0x16cc56241ef8aee 0x7e61d583a683eb 0x2fb20fdc1410e79 0x5043d6420989f6) (w 0x8862de854e843f 0xdc2113c63917a1 0x12dc610422f87a6 0x1a1457a86b0848f)) (q (w 0x93e2e48a948493 0x2a0a129c2f5187d 0x12cc29b425b8c7e 0x6f626181bc84c3) (w 0x1b3a0c5c0e30315 0x7fc2f842658d12 0x34a213fc56b0ace 0x11dc21d42938e1e))) (q (q (w 0xa6e27c8b2c8533 0xe8a156c4f31659 0x14fc1b386230922 0x2e7421182a485bb) (w 0xbe6346810685ef 0x1f7a17fc8fb12ed 0xc6600083018c4a 0x2ea18dc6931685)) (q (w 0x1e7c4ff40bb80b6 0xd9c039431f8c92 0xcce3548b46864b 0x21a19bc33d15f9) (w 0x1522043c09107b2 0xd4e2cc80918b6a 0x2dfa19bc3371295 0x160c12343598a0a)))) (q (q (q (w 0xd4435a4247842a 0xf8422e435d82fe 0xf8423143778ace 0x11453d437987ba) (w 0xdee1b388c6808b 0xca21bec42314fd 0x2dfa0a1c2b90286 0x1a9c299437f89e6)) (q (w 0x14fc0ea4381880a 0xe0e28287a883ab 0xb21c4c4bb0879 0x30421e43978692) (w 0x11c45ba43998846 0xea634b8a34874f 0xeae1ce83a109a9 0xcf422e81d714e9))) (q (q (w 0x2643c143c39696 0x96e1d0825a878b 0x14ea040c2030101 0x1a7c5724127824e) (w 0xf36453888e8797 0x28ac2828a7508c1 0xf3e071841f1696 0x2a221ecc4e911a5)) (q (w 0xc06543e79446 0x1b3c2a0872887df 0xff62378b2887e3 0xe0a202c36d15c5) (w 0x2b4c33543838a16 0x3b607681348813 0x10763d485b51931 0x10be54c8b6d06e1))))))) (q (q (q (q (q (q (w 0x20221cc0e308c9 0x2c4293408187c6 0xf4c44988808163 0x107c22e444987ae) (w 0x181432f444d88d6 0xbb433744538cc2 0x29d41c5449389d2 0x12662348b4b067a)) (q (w 0x14fc2c581ff0ad5 0x12b62f685f106c2 0xf920a7c4fb029d 0xe7428a43e586f2) (w 0x177c2848a2c895f 0xc962c383248963 0x4820c5c14d0315 0x254a090c05d06be))) (q (q (w 0x1d6c58c44b5883e 0x1c1f744b79666 0x136e0e5832687df 0x2a2a27ec349147d) (w 0x8044af45158d16 0x146e31c8683174a 0x11ac09684b714d9 0x56c29a451d883e)) (q (w 0x139e1f484e68a43 0x2f0a296c68b0a35 0x8042f8453185d2 0xa5c0ec88ba8a6b) (w 0x274421380e683b3 0x2ea073c4fb08ba 0x161431940bb881e 0x1f5418c87dc881f)))) (q (q (q (w 0xd346378a4a8a87 0x38c22f84630c42 0xd961b28c828aaf 0x121c2b9c5910745) (w 0x5c422083bb0b8a 0x108c060899d0a92 0x3434004833d1146 0x21d22bdc53f06ca)) (q (w 0x15ec42a82810c4e 0x14d42b4457b8b16 0x15fe2478271061a 0x334a08dc2750235) (w 0x15ee29f81710af6 0x22142c8c20104f5 0x27a42bf45ab832a 0xf7414b83a306de))) (q (q (w 0x8e429f856b04f6 0x108c30c81c3000e 0xa5e21480a5084e 0xd2c2b9c5730b89) (w 0x9542a6854b076e 0x1429f848f058a 0x109c21186190386 0xa5c2b444298852)) (q (w 0xa5e29f842904e2 0x3741d189e906dd 0x15a413d83dd136e 0xa8c32180070ad6) (w 0x8e414b86230e92 0x7160e181c50a7e 0x15342a583b70ae5 0x46c0608259178e))))) (q (q (q (q (w 0xa9431e8643038a 0x14fc0e182970c46 0x18943ee411b8472 0xa04060857b038b) (w 0x2eec2a581e504ba 0x14fc0ca81c702e2 0x1608d80050472 0x19ec2a585b70a69)) (q (w 0x9ec31181c704b2 0x8e404c809f0b56 0x15a42b583dd0236 0x97204cc53f000a) (w 0x27e0b8854b03ca 0x79611a863b0745 0xa5e312862b10a5 0xa5c214c9c310e9))) (q (q (w 0x188c0f28a8717fe 0xa0406e80a506de 0x27c0e3870b0b56 0x15ac2b483dd0132) (w 0x14fc003811b000a 0x10ac14e40058472 0x16dc1d0825d038e 0x34342a5836f178e)) (q (w 0x1522003c00302ea 0x16cc6a1845319a2 0xdac2d585f112f2 0x6642b58569008e) (w 0x14fc5dd823906ca 0x221204cc0050012 0x9744bc819501fe 0xc0ba8d0d178e)))) (q (q (q (w 0x26611c853f0132 0x71a052c1c50852 0x27c12e85c5058a 0x15342a58bc7068e) (w 0x240ba8d0d000e 0x15a42b388850332 0x1e00282390a7e 0xc3405489791985)) (q (w 0x2642ac86390bce 0x1c11c853f1776 0x290c1b2834a8133 0x17144bb854b02ea) (w 0x1d24311842b073e 0x26400282390a7e 0x2204cc0070bb2 0x15340148bc706ca))) (q (q (w 0x8e429f8171013e 0xa0405240a9800a 0xdba04cc0a90132 0x15ac02380091a1a) (w 0x2640ca85e90b56 0x1c00282390a7e 0x1ea404883a2800f 0x9ec15186230842)) (q (w 0x8e42b2836f008e 0x14fc5288abd038e 0x22048c5db000e 0x2960cc809982ea) (w 0x29407fc98d0011 0x2442b580a58332 0x246003853f000a 0x3fe004817501fd)))))) (q (q (q (q (q (w 0x1429f80a50ad1 0x10d42a640a5800e 0xc343118171013e 0x16ac13d89b70cf6) (w 0x3fc0cc856b008e 0x1c00282390a7e 0x34340044007814a 0x294003809106ca)) (q (w 0x3fa003c0050a7e 0x320a048c53f000a 0x176c2e240a586da 0x9742a583a3058a) (w 0x240148a43068e 0x2642a6411b8a7e 0x2a40e389370236 0x8e42b58567032a))) (q (q (w 0x1c0528091000a 0x194c2e240998a7e 0x71c3118195198a 0x9741d18937084a) (w 0x15342a58bc7068e 0x8e4054800902ea 0x14fc0528091000a 0x1c04c836706c2)) (q (w 0x1e3128870800b 0x17042de830d0c89 0xb1a048c39f0546 0xd1c1104099884a) (w 0x20fa054c1750746 0x1624689411b8c4a 0x1f720f2c7d3000a 0x22110c0050b12)))) (q (q (q (w 0xc2c13d804701b2 0xa0611c817502e2 0x21bc0f28001000d 0x216c00285870b12) (w 0x1e3a003c0050b0e 0x15c43ee863315ba 0x9ec067834d0b12 0xa5e11c80050ac2)) (q (w 0x1f2214ec92f0fb9 0xa5c16f829d042a 0x16342c485710556 0x204214bc007000a) (w 0x85440780010c4a 0x794002858d0b12 0x220c4c74007800e 0x142b886330f1e))) (q (q (w 0x1f7c15c87c4853b 0x97414087c68547 0x111c09182a3018e 0xb7c193892f0896) (w 0x1c84441829d04f6 0x431987990f1e 0x15841a685710472 0x1c14b81e5000a)) (q (w 0x1f5400285890fba 0x20f40be811a800f 0x142c4827d000e 0xe8a003c1e5085a) (w 0x13f40e884870776 0x133414080f88237 0xd0c04884410a9e 0xbdc13d82dd0922))))) (q (q (q (q (w 0x46c00480dd173a 0xd9c20f89110c46 0x15840f2800706da 0x1e00282390a7e) (w 0x1334322850d01f1 0x107c1a184410996 0x133c0cd40918922 0x3e416a85bf04fa)) (q (w 0x142428580a10c8a 0x119c04883a307c2 0xbdc4d784650922 0x16242c380dd173a) (w 0x107c3118007000a 0x2daa048c53f0472 0x74412e86510776 0x14d207cc4fd02ea))) (q (q (w 0x15bc13d83e10cf2 0x46e072819908ca 0x24207cc0c901f1 0x46c07c80090182) (w 0x8e429f841f0c46 0x24600380050b0e 0x3e60b882d104b9 0x71c05081950b21)) (q (w 0x1f52050c0070472 0x16242a1411b8632 0x2e9a048c0050122 0x8542fe412382e2) (w 0x74618087dc82fb 0x201a0f2c0911389 0x7943ee42818c4e 0x71a0f2c0050b12)))) (q (q (q (w 0x3dc2a785bf11f2 0x97405e802904e6 0x9d42b785e912f2 0x38c00481750152) (w 0x8e429f809901ca 0x1f52014c1e5000e 0xa4139c7d30026 0x9ca014c1e50122)) (q (w 0x794048802901ba 0xb445fa81228053 0x14ac27c80a10746 0x188c232847f0c7a) (w 0x9cc04c8427135e 0x162400380910052 0x8e40f280050b16 0x14d413d40dd8a7e))) (q (q (w 0x2a400481990ade 0x24401482730132 0x7940028587000e 0x48e06e853f0472) (w 0x21ca14bc171190d 0x5f6335884102fa 0xa7632e852f0cc1 0xa742d6817d0501)) (q (w 0x17a413d897905be 0x186411c85c70abe 0x1e143c788a708ca 0x13e423186330f2a) (w 0x79401482730246 0x1c2c3809104fa 0x884002858d0ae2 0x6ac3df89ee82fb))))))))) (q (q (q (q (q (q (q (q (w 0x101c045428192e2 0xa043e442a380f2 0x6c15480f70546 0x28411880bd0042) (w 0x5d42df825d04e2 0x6644bc8009053a 0x5f42b78179032a 0x186431987990de6)) (q (w 0x26427c846508c6 0x9f4110802904e6 0x161c2c680070122 0x79400285710b16) (w 0x48c06e853f0472 0x5d405e825c8043 0x25e465e800909a6 0xde42b781950332))) (q (q (w 0x84357847f1332 0x9cc04c8123073a 0x1c048827d0052 0x142c585870b12) (w 0x37429f823903ca 0x15bc33e827a8043 0x142405480090332 0x24401482730132)) (q (w 0x14fc11c81e5000e 0x3e2050c02101ba 0x241c18680a9019a 0x11fc0cb88c30d1a) (w 0x8431c80a108c6 0xa4139809901ba 0x1624003809103ca 0x14fc11c80050b16)))) (q (q (q (w 0x1e3168870800b 0x10fc21d84bb07dd 0xee456440218842 0x1cb40984029877a) (w 0x1f6c4b889e1129e 0x282c04540918fa2 0x2462e387c90122 0x1dea050c15f014d)) (q (w 0x29e0d6823303ee 0x16cc64c8bf703e9 0x33625f83a28153 0xbe206ec6990e61) (w 0x55443540f789ea 0x57e34e88a08247 0x1ca0bec69d1131 0x109415640738b0e))) (q (q (w 0x6b628484488333 0x22a20f2c68b09a1 0x3141cb41f78972 0x8ce1b383768443) (w 0xb620efc1df0fb9 0x68401c402f805e 0x1a5c31f86ca8073 0x1d240f9856884e3)) (q (w 0xd042a6427d8c2e 0xa5413342818b16 0x25dc1b58072852b 0xeec21080090746) (w 0x14fc221843f06fa 0x2ee03680ba80e7 0xa7626184750635 0x2b82151c4fb1659))))) (q (q (q (q (w 0x2fc5ab42a98d42 0xab62cc8b3a817f 0x2d5422e840b06e1 0xb1630c839d0a66) (w 0x14ea130c4f704c1 0x1a4c23c42c7835a 0xb661dd8ac885a3 0x15dc16ec17f0a61)) (q (w 0xbe62bb89da85ef 0xc6621084b31335 0xc6e31f85070d05 0xdbe5e68bff18b5) (w 0x291a0fdc2e703f5 0xd7c1c94377899e 0xe5e26c88f28727 0x10220a1c2190285))) (q (q (w 0xd1422143b982fe 0x2bf400e89688813 0x12a438f440b8c3a 0x2dda212c1470572) (w 0x1d2411b442985d2 0x171c0984237838e 0xfa61f485248263 0x3162215c4c30a41)) (q (w 0x189c42543df87be 0x14940e583c6886b 0x7a43d282f1182a 0x229c46f8bdb0926) (w 0x1e643c787970e42 0x7a61768141188a 0x1f2a143c2870f95 0xcf442342c98592)))) (q (q (q (w 0x66414d83a285e3 0x14fc2c38abc8537 0x10fe31f8682878f 0xdb459a804508c9) (w 0x110629f841f01fe 0x2822223c6a11269 0x143e544498a12 0x90e00982428897)) (q (w 0x96a003c69f000d 0x18bc42844538a06 0x121e572847708ff 0x121a247c0c51139) (w 0x1e6828845000e 0xbec18285b717c5 0x18b468243058656 0x341c45b83328657))) (q (q (w 0x2132003c0070c62 0x130c29b44878c5e 0xd7c1c5415d82ba 0xf3e23483ce86bf) (w 0x2bc2248c50b0871 0x189c42644d189e6 0x13f600d800889ef 0x7542a583430b89)) (q (w 0x2b22290c5890a7e 0xcf4686825900e6 0x1ce2c4853f1146 0xca2054c0a9112d) (w 0x6240544185830a 0x11c455140a981ae 0x1f7c002890081af 0x25fc1a482d88a57)))))) (q (q (q (q (q (w 0xb662c4853f0ec2 0xc542838635087d 0x14be2e28c40887f 0xc3422886350d05) (w 0x14fc38582370e92 0x10fc2f842378b12 0x26c1f180810746 0x20600185890a7e)) (q (w 0x22a20dc3d70835 0x14fc04d841b0102 0x2c1a040c5170b12 0xa0400e89ab08e2) (w 0x14ac2c4800d0682 0xa0600287cb0a7e 0x143e5800d1355 0x14ac140800901ae))) (q (q (w 0x35e29f858906ca 0x6141558c790cbd 0x6162ff878911be 0x4ec27583350579) (w 0x20400a87bb030a 0x8c00e89df002b 0x2b240ea85ad0b7e 0xb5c18e809b0b8e)) (q (w 0x16242958285000a 0x8c400a40238a7e 0x942a589830b5a 0x109c0118a43003e) (w 0x119416b86350c32 0x9d41ce837907c2 0x171c2b5827f032a 0xa14295831d0136)))) (q (q (q (w 0x162429f80a5000a 0x4ec09b82bc802b 0x6bc2448062803f 0xbb41ec40238272) (w 0x61410a88130fde 0x212405787f2804b 0x941fa8063900a 0x18d422b801f0046)) (q (w 0x1fba00fc63b063a 0x17fc10a88130926 0x1d643af88a70f0a 0xaf403183f50a4a) (w 0x7c5bf835909b2 0x16f41d1809904de 0x7041018c410b5a 0xd9c55689b70a6a))) (q (q (w 0x14fc04d85c7002a 0x14142852b0b12 0x16fc0ee8a70802b 0x5446b82371306) (w 0x162429f80d704e6 0x1468540158a56 0x8e13a8378803f 0x1f3400a801f10a1)) (q (w 0x26743b08008802b 0x704620864b0caa 0x29420f82330be2 0x14142846b0d9e) (w 0x1f5200fc53f0b12 0x96002852b001a 0x540128265003d 0x14ac2c4853f0136))))) (q (q (q (q (w 0xa1405440158f9a 0x1429580150d36 0xcfc5f240158f9a 0x4a200fc005050a) (w 0x2945218241084e 0x12aa012c5890a7e 0x543e740638a0e 0x20614187cc802b)) (q (w 0x11bc0784015802a 0x16f41d187d70d3a 0x26e29583671592 0x2ca433b827508c5) (w 0x16242b3856b046e 0x11bc3eb40a98a7e 0x2a413f8023015f 0x78404d856b0ace))) (q (q (w 0x162429f8ac903aa 0x26dc0e0852e8047 0x116c1d1885f0132 0x9bc13a889b06ce) (w 0x142c4853f1652 0x26c41a380af02a2 0x26e01185890a7e 0x26604c837f0d59)) (q (w 0x1f5a054c3470745 0x31040e186450d3a 0xd2c21383b70c46 0x2643d480a90012) (w 0xa0c0528b2904da 0x28f404d8023000a 0x159c1b385630ad2 0x266057853f0b12)))) (q (q (q (w 0x296237846b090d 0x7044cc8673136d 0x14fc2a58c41004a 0x9659480050b12) (w 0x14bc13f81c1136d 0xedc3eb869d164a 0x2945948379004a 0x14fc011809b0132)) (q (w 0x5400287cb0b12 0x1a7424540238f9a 0x1ab2012cb29000a 0x2ca40128859001a) (w 0x1bba012c0050506 0x162401288d70d26 0x9659480050f96 0x26aa04cc52b0f99))) (q (q (w 0x264006885908ea 0x143e58023004a 0x7a00ac7cd002a 0x2e444b81890b4a) (w 0x162429f869b0b66 0x1214094401f800a 0x7c4ad40238c86 0x1f3400287cb002a)) (q (w 0x22002c7cd050a 0x2200ac81512ae 0x14f200fcaf3017e 0x38411440258826) (w 0x26e161811c8133 0x10ea052c28b0f95 0x1022054c41f08d6 0x2b0a057c3a31246))))))) (q (q (q (q (q (q (w 0x2205cc48d0eb2 0x35e58e8511018a 0x33c45383971631 0x13ac5bb8a770e2e) (w 0x1f1c04c80d70f8a 0xba43ea841f14b2 0x259c5094151800a 0x15b43e382670b8e)) (q (w 0x2cfc1b68099019e 0xacc3e280d70452 0x9943f082e902a2 0x343ea8c1d083e) (w 0x26600287cb0fa6 0x256a0a8c50d07cd 0xa2c3e585970132 0x6160d0863111d2))) (q (q (w 0x2e4c0c4c69d12b5 0x1f4c3e581850fae 0x2d9a0c2c5970516 0x1364067866f12ce) (w 0x656174845d08c2 0x6120e1c8a716e5 0x61614587cb0c5e 0x1f5c3558b930fa5)) (q (w 0x8a631581dd8b12 0x77421683fd04e5 0x8a43ef88b50fae 0xb9c3e341dd863a) (w 0x5e432685208453 0x171c0a585690382 0x1c6c45386ed0cd6 0x162429f825f0e2e)))) (q (q (q (w 0x101c215414b800a 0x27c1b58307166a 0x3fc5a786210f52 0x46421e811d0886) (w 0x1f1426180c7017e 0xc9c15582b90276 0x1f442c1814b0642 0xa3c3f0807305d2)) (q (w 0x1f7c29f8589164a 0x73c3ed82150562 0x1f3c002825f08ea 0x260404fc1850f92) (w 0xff208cc1dd0fae 0x46404f82730d3a 0x3204fc1dd0fae 0xcac3ef400d8512))) (q (q (w 0x3072006c7cf001a 0x1a7c59482891a16 0xa24245800d0f9e 0x165459b400d8f9e) (w 0x52e122828e8233 0x140e7c25f063a 0xe8a0eec185001a 0x152c2e0834b012e)) (q (w 0x179c4fe817103aa 0x229c55487e10bca 0x2e43c087c50f8e 0x160c6108003084a) (w 0x97c3e88bcb07ea 0x3410a87d5000a 0x162429f81850f92 0x1f2c04f8adb0b8e))))) (q (q (q (q (w 0x11dc039423183ba 0x7743e582310d92 0x10841c440738c8e 0x2f3c16d87e083bb) (w 0x1f5403987db0a7e 0x1ce006809f000a 0x8c610a83f50849 0x2e2119c9cb11e9)) (q (w 0x97c14740b987ea 0x340028185063a 0x110416c8150846f 0x18c42c486c91832) (w 0x191c0c2800504be 0x1ab20a8c073088a 0xd8408c861d140a 0x1412f8471124a))) (q (q (w 0xc7404f8517030a 0x4660398647001a 0x27c27580ab02a1 0x1f1c11b8073001a) (w 0x1e2c15c8b12846f 0x171c0558b6f0f8a 0x1cc0068adb02a2 0x160c04f83f5046e)) (q (w 0x1f6c3e381190fa2 0x4c20a8c1850f92 0x27fc38e8adb0f0a 0x1f440a887cb056a) (w 0x1f6c3e382150232 0x27c0c282370f92 0x91c3e84119801a 0x2b6c5b885c70263)))) (q (q (q (w 0x1cc0c2825f0f92 0x340a0800505ce 0x4663ed8119013e 0x24dc1d1841d0d91) (w 0x2af42ee81c70476 0x14fc56d83250f96 0x163c039809f0c5a 0x8c1d140738232)) (q (w 0x32f40e38a1b0476 0x179c1478bbb12f2 0x2b6c36286390d12 0x97c3ef853f0b12) (w 0xc7404f8185000a 0x28a011c073001a 0xf8c1f08455029a 0xe8c13984d30bd2))) (q (q (w 0x4e2051c4850862 0x9cc282848908b2 0x80c21b83a304fe 0x5ac0e381d50bd2) (w 0x28c094823b049a 0x145c24a83550f62 0x1f1c5dd8b2905d2 0x1c243ed8215152a)) (q (w 0xc7412f828f0a7e 0x1f242c480730fbe 0x140c2800d0fc2 0x28e04f8adb0b8e) (w 0x226c12383850fa1 0x95451884eb03aa 0x1f6c051865f1236 0x1f243f082e90e12)))))) (q (q (q (q (q (w 0x162429f80730fbe 0x2ca404f8adb0b8e 0x614002825f051e 0x33f2051c00d063a) (w 0x2b6c051863b0c7a 0x97c1478bbb013e 0x3418e8185000a 0x14fc2c480730fbe)) (q (w 0x2b2412a8bf48147 0xa3c05185bd04f2 0xc740c2800504be 0x14fc03987df001a) (w 0x13404840a38b12 0xd341988583069e 0x1f444aa81650406 0xa42f8827f1592))) (q (q (w 0xe742de823504f2 0x162429f831d0a2e 0x1f6c10a809f15b6 0x1cc3ef80a30d36) (w 0xa60c287c9001a 0x108409482510cc1 0xd2a048c63b0972 0x1412f827316e2)) (q (w 0x46603987df030a 0x13ac2f484cf14bd 0x2eec04882470746 0x10b419e80990fa2) (w 0xba42a3802b0232 0x6143e4800d000a 0x162429f80730fbe 0x26604f8adb0b8e)))) (q (q (q (w 0x4ec08c8247133d 0x11453d8c470006 0x3418e825f07ba 0x14fc0c287c9000a) (w 0x27c56d85c70b12 0x13ac26c80ec8233 0x160c12387a30276 0x9ca076c21507ea)) (q (w 0x3b43e88b7112d2 0xe8c2f885350406 0xba412f80990232 0x2a543e385890a7e) (w 0x28c34d87db042a 0x1f843e480730fbe 0x171c0028185001a 0x266014809f15b6))) (q (q (w 0x174c139842106dd 0x80c07687d116e2 0xe842f8827f0a6a 0x162429f82e904be) (w 0x1f6c10a8a950f8e 0x343f087c90d36 0x2b6c2e38005030a 0x28c32a81d5013e)) (q (w 0x1f7c04c8ac90b7e 0x4ec09840ed80e6 0x29ec01e8c47071e 0xf741eb8c97008a) (w 0x26407683a30bd2 0x85454a87c70052 0x171c051869b0fb6 0x1f7c29f858915b6))))) (q (q (q (q (w 0xc7404f825f0f92 0x1f841748073030a 0x1600680050046 0x9ca006c6890a35) (w 0xc5c09a402388e2 0x1ac4fe402980ee 0x9201ec029022a 0x70c38b402582b6)) (q (w 0x2f6427a83a2808b 0xde2012c0250a6e 0x53c10481ad024e 0xf5c4da407389f6) (w 0x96c541867f073a 0x27e0c486368133 0x117a051c69d020d 0xe4a076c42701b6))) (q (q (w 0x26f2083c3a3173e 0xce206833b0066 0x45653a850b07c9 0x23a208cc4cf15e5) (w 0x4c63188127863a 0x4e600284f504b5 0x54623d87a90151 0x142444083dd12bd)) (q (w 0x2c7c4ec847c82d7 0x6262878866830b 0x1f2a0e1c4e903d1 0x31c3e541bd837a) (w 0x7a6208844683ab 0x80e2d987a91931 0x8d62f08b590d01 0x110a11bc4df07d1)))) (q (q (q (w 0x10ba120c4cd0686 0x1f2a126c3a10a06 0x1a44584423d847a 0x26e063809a84a3) (w 0x1e643908667064d 0xd72063c7950f0a 0xb3c3e540d381a6 0x97612e87ca84b7)) (q (w 0x1f2a065c2450195 0x95c3e540c18182 0x32606487ca84af 0x1f2a12cc2590f95) (w 0x8ec3e542398472 0x5b60b687ca8477 0x1f2a0b8c1710f95 0x9140bb417582ea))) (q (q (w 0x95612a87ca82ef 0x1f2a132c2d30f95 0x25e43e542678586 0x9be50c87ca84db) (w 0x1f2a055c0ab0f95 0x232c3e54275915e 0x9fe48a87ca84f3 0x1f2a140c24515f9)) (q (w 0x8ac3e5428994f2 0xa2e5cc87ca8457 0x30da147c9110f95 0x91405b42b1848a) (w 0x30e06187ca816f 0x1f2a15ac9fd0f95 0x34343e542c39a2a 0xbe122802e859f)))))))) (q (q (q (q (q (q (w 0x692169c3030f95 0x9140ac41a5848a 0xb5e122886c82b3 0x1f2a16cc3990f95) (w 0x3fc3e542db86fa 0xbb655e87ca81ff 0x8207cc0f90f95 0x2f43e54021848a)) (q (w 0xc0e12283ee817b 0x1f2a14bc2970f95 0x914205430786ee 0x91612283368643) (w 0x1f2a195c3c70f95 0xf43e540918122 0xcd650b87ca807b 0x213a04dc09b0f95))) (q (q (w 0x1e8a19bc853000a 0xc7a19fc21907f2 0xb443ee431f8572 0x23c4017826c8683) (w 0x41c1c68541047e 0x3c427d80e71812 0xf741ff839d00e6 0x1a342368cb1029e)) (q (w 0xbe0cb82090402 0x1ce320823b0c45 0x39e13388b90569 0x252a03ec46700f9) (w 0xfc14780ff0c3a 0x3fe16d838b072a 0x99a083c9311421 0x2b32014c03d0052)))) (q (q (q (w 0x53e1c6803d8076 0x28720cbc17f1285 0x22b2100c41f08d2 0x12fc25983a3078a) (w 0x302427e426787a2 0x107c19e894b071a 0xe8c5cf8a7509f2 0xf4425f84b308da)) (q (w 0x140c33f426784ce 0x16cc154434b8c7e 0xd3e00987de8553 0x301c58b837f0f51) (w 0xb1a1aac41f08ce 0x4fc5da42c789f6 0x16d42cd854886cb 0x2541ca433b8676))) (q (q (w 0x17245b740958b36 0x26140ec860c86d7 0xdb611e86e083b3 0x28521b7c3b109a9) (w 0x147c0c043778806 0x6dc07a43798c12 0x6c032862906f2 0xe8c21084b91296)) (q (w 0xe2c1d884190802 0x1962cd833d0722 0xcf45a581d70745 0xc844a540f586b6) (w 0x18619e80610036 0x154430486cf0301 0xcf400d8027072a 0x60200dc7830b36))))) (q (q (q (q (w 0x6e3c1801b096e 0x2c6c07e803302ed 0x740c089bd0b36 0x13541b789bd072a) (w 0xd8407a801b0906 0x1942cd833d04ce 0x1a9c28f401b8c52 0x16cc34d860a804f)) (q (w 0xe1c1ee80270756 0x27340028cdd06e6 0x166c19e80650036 0xcec39a84d48037) (w 0x6d4122861d00ba 0xc18180211296 0xe2cd833d0036 0x187421187610195))) (q (q (w 0xcf4001843b0886 0x2d341d140038b36 0xa04004833b00ba 0x265c05f861d0842) (w 0xc2cd833d0876 0x2420081208037 0xcf421183a30502 0x10041af40218b36)) (q (w 0x22744a540278746 0x133425d80270042 0xcf42cd80030036 0x8403080948043) (w 0xcf4001801b0976 0xb6c00440038b36 0x41200dc33d0006 0x9d2010c027081a)))) (q (q (q (w 0x6a013c2cf0c3a 0xc013833d0042 0x9642a8401b8b36 0xcf40eb81d08043) (w 0x182401040338036 0x2408280330c6e 0x10844a582db004e 0xcf42cd80030036)) (q (w 0xc234811a8007 0x8602380488037 0x9e2db81710aa1 0x6c2168375116d) (w 0x1fec43b40038006 0xce02d83768037 0x22023c7730c05 0x1263c182890182))) (q (q (w 0x75202dc6fb001d 0x133430c8185010a 0x1960b8825c80c3 0x2161158069149d) (w 0x7d204ac5090f51 0x11ac02c40918122 0x32e4738cf4817f 0x14ca07ac16b02a1)) (q (w 0xbac51b40fd973e 0x46e1f585fa820b 0xdc2090c3cd0f01 0x5ae23788db0332) (w 0x1fa0c0c4db0e79 0x186422e8533058a 0x141d0816a80ff 0x6166358b7682d7)))))) (q (q (q (q (w 0x13ec34680f701f9 0x17941d140f788da 0x3dc104802f098a 0x10b40098434805f) (w 0x111c1d140f7824a 0x3c401784170962 0xbe352846d09f6 0x1f8401780f70681)) (q (w 0x26ec1d1402f84be 0x1f1c650852900e2 0x15dc2e483b905ea 0x1409880070fb2) (w 0x9cc00084730fba 0xdd435285170faa 0x99c3614007805e 0x3414689402f800e))) (q (q (w 0x1c13387d3005e 0xbe16b8462800f 0x11d45ec832d02f9 0xba038c4c10d4a) (w 0x574299843d07a6 0x13e44dc841f08ce 0x1c43ee80010faa 0x1572017c6a50982)) (q (w 0x2224498826914ce 0x1f842e481ab0dd6 0xab411f87db13c2 0x143ec817f09f2) (w 0x2844b886370ae2 0x23a400386a508de 0xbc18e82730fba 0x3c445e402f8c52)))) (q (q (q (w 0x11d445e407188ce 0xbc1cf87dd0d4a 0x221c0ac40a18c52 0x13643e489730fa2) (w 0x28c146832d04c2 0x18ec32f89cd08ea 0x1a943ea80a10746 0x1c4260802f000e)) (q (w 0x1b0c003c02f0d4a 0x1c614387c8805f 0x1a9401782c90f39 0x29c27f84ee8143) (w 0x28417d832f03b6 0x18ec1648ae10516 0xa1c35284c104fe 0x1a94485802f02ae))) (w 0x286260802f0592 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139102516093015),(1,16174981321),(2,2040039),(3,9335065928324132298805),(5,519972560117253549196936086890193782947884),(6,1148557009912316124),(7,123323420617480157859676189),(8,56831149707677812535844777337190416400),(9,16979255381),(10,544757999522158235036050137222),(11,14093884491596093415511),(12,1148554809748234455),(13,9372062969021512474679),(15,8117540287063193264262),(16,896320791733747847),(17,1139547609486753993),(18,633902377437140877203553362065),(19,1085495066699866164),(20,5172564142671518223299024740556852),(22,59243416400319521383055493),(23,1139534413735321653),(24,1013431976379195590),(25,7969925795479465107591),(27,6490650874821122007319212233850909),(28,61151141169391593414181528538412556305),(30,7969961830873687990407),(33,139103321989303),(34,1445725306756800567),(35,61147003104702867231287880841762832428),(36,968391031362994228),(37,9261089779952412516502),(42,58492522465413235592690020433908727837),(43,1787976884513071108),(44,139104932995288),(45,7139687984254185859946244645060637),(48,5091498896483796889289324968083613),(49,77077101530108795473338518),(50,846774598091571252),(55,38387564200847577683779625),(56,12952436776),(57,1148542163887808564),(61,8117549295912521187534),(62,8302025744948517314766),(63,5192918373956085552022920720220375),(64,16711688246),(65,1080990361453142057),(66,5172611198597926350718359449935924),(67,7637744768020833730696),(72,76473450484245343655075892),(74,9408843900169972523205),(75,1148538315798208669),(76,348491517981192893463843736415967293112476),(77,66498779175494311507755060),(78,3579091739247999762464),(79,1121523865665339445),(80,9335065928324133150775),(82,16711491636),(84,1121517267924459716),(85,968361341596360756),(87,65894427121817113412665477),(88,4464580493531446640672),(90,12987016787980898795549),(91,85767611654165),(92,34155733464316877956636703),(93,61964864567030738534408327),(94,86321663098932),(95,1139547611097391317),(96,117107988783156),(97,81922609283100),(99,7646782891502649991184493312344096),(100,117107988668468),(101,21103786600415720133422095515993243679),(102,1013431426824708302),(105,3800421132487614603295),(107,76473745542069733964357766),(110,1148550410023739551),(115,5172559195142638352926123196817460),(118,999917878961758355),(119,224851335888900),(120,9445872500154771898583),(121,14093884491595690663998),(122,5192928284428608723548177992163538),(124,1139508573870653492),(127,70125667490469417988948020),(128,126457259958377),(129,9445872508950931685533),(130,14093884491595489222703),(131,15237479035874883067945),(132,9408884439714182652111),(134,62870636581021727692275848),(137,4295393320),(138,4422100148680436111876926670553233),(139,67405731727066671241920652),(140,9335025395928023670917),(141,111225344864161882050256969),(144,1661898089072222270),(145,8301967182756440096913),(147,12952993832),(148,137454457340082),(150,990910679573217413),(152,16711688232),(156,9445881520549575532763),(161,11806479219254303629329),(162,12282306612),(165,105565331456053),(167,534855084593338399711531925639),(168,9335174017465445949646),(172,139095066730549),(175,1139547610023633044),(180,37480131907821365579317276),(181,1121520016971981000),(182,11342749748),(184,11611185204),(186,11074052148),(187,774711505958502453),(189,77380661434356521609183406),(190,1139547610023633084),(192,96718530149646271223537696),(193,13208337187765825708079),(194,1000352270494066312076704710685),(195,15089896044747857125382),(196,77076658808251026444042385),(197,67103315912816914783772817),(199,1148557009912266953),(202,534855084482612858585164030007),(203,38387195094810625283792928),(205,626472622134718654160500687036),(209,131956831363177),(210,7084410015748688412725),(214,9445881502405955821775),(215,1139531116677685405),(216,139100905914525),(217,140204444623064),(220,15053106167432971141196),(221,1085491219885859022),(222,1013428127953821748),(223,37478951172067865758367772),(225,1697926885017133087),(226,2031741),(228,96725429056282854917668884),(230,13577312605488242360365),(231,92363339259957),(233,4575283464424686731308),(234,117108525670452),(235,1139531116745236676),(236,633902378470253133023191826621),(238,986407079945412756),(239,1013428671870861384),(241,9445881505703953555615),(242,9408979020802640289975),(244,9335137992517187469517),(245,4686035998006323879967),(246,64078898182713123105415228),(247,2292184663154700393794777030926374),(248,500916249433740749382464885348342731997225),(251,9445872504552818409685),(252,12101532537847171063878),(253,36573843402994766131421215),(256,1148536116775346377),(257,9335137995815453892814),(259,11806488200064071442464),(267,139644487065687),(271,36574175444404036694450207),(272,7859051652060552429701),(273,123625283051928447866822660),(275,140204713058492),(276,86865781186615),(279,1035942826683719814),(280,37783101264007120459997213),(281,70126220951342822947627143),(282,77380661420846272885686447),(283,12986944724889437282336),(284,12282388532),(285,12550823988),(286,12013690932),(288,972894631258988692),(289,712789),(291,279807697917532493240246542368),(292,631424382291869182459486142654),(293,9445818464106941382829),(294,9408875425917187055816),(295,38387564200849226951163935),(296,9408961006404130816159),(297,38387564200847577012576287),(298,12684927028),(299,12684795956),(300,11074183220),(301,103915459944500),(302,846774597487591476),(305,255035295425001063863829135382),(306,139100905775156),(307,123709488275657),(309,11437373174605322436639),(310,139100905914420),(311,9335025395928627650612),(312,1148550411634614491),(313,16980295892),(315,139103053660317),(316,1148557007965921332),(318,77078282337941882249027756),(319,9445872513898734166068),(324,968391031362986036),(325,1153060607123234868),(327,117107988676660),(329,1400689310684733534),(330,1396149423549374486),(331,1139534963693428788),(332,9187469457737461080260),(333,8302007728900404772999),(334,9408960997608440193181),(335,38387564200843729393082399),(336,572008833413857311),(337,9408852906269715611783),(338,124258908332187),(339,34155954870293305429254217),(340,1139543211977121980),(342,136905372737751),(344,864795044049289269),(346,9408623198495705374772),(349,11363433064927097757716),(350,86867928686625),(351,12987079838376621506589),(352,1720501510016475230),(353,9445881522747591614516),(355,77380661308242536896782496),(356,139101174472756),(357,4464621008333759127584),(360,140204444491977),(361,584376011005927966967048994868),(363,702644564997996597),(364,990910679572701236),(365,972894630654926900),(366,38387564205356125113475113),(374,1085495068713132084),(376,1135024217307185224),(379,4685981958109330333737),(380,111225861386506744732450857),(381,106115691282591),(382,9445881516149313994911),(383,9298240004618700071108),(384,2064505),(385,85771907293237),(386,633902075796035834799290048671),(387,9335020892328060756020),(389,105015642783903),(390,140200551833772),(391,11806208965891655467037),(392,345764107516461582118808967110381446242440),(393,1445725306757038142),(396,123709756711113),(397,1153061707037786271),(399,309519165960660268822827368477),(402,132506655056079),(405,132506654711860),(409,136905372664001),(410,8117540287063797243956),(411,116556286443604),(415,2576145827361938025331563516379153),(421,1153061708313092311),(423,8322211925),(425,1121528813534683332),(426,1139534415213011094),(427,123709890871453),(428,986407080079646870),(430,3800421132487614603286),(434,12987079838376688607261),(436,8191322758109539254407),(437,911162256478245238451875618857),(438,64381166666242057993084980),(439,9298167940976811319452),(445,8523409190731657134287),(447,1013430327178879126),(448,75264524615086170844102863),(449,1004420928699408543),(461,224306412503116),(467,1139547611097391305),(468,77077913376038260135559344),(471,127558517137613),(476,38387453524891682654838825),(479,1139523419156750481),(481,76472749417889753649004745),(484,12101532538946816909380),(485,1139547609419555009),(487,9335020892328396513439),(488,120960709206217),(495,126457260597391),(500,12986944728737727979552),(504,633901773859652265782103515293),(514,8523368657785120546951),(519,206716306792489),(530,4612122911576070422557),(532,96718751479049958212427805),(537,9445872513898264248477),(540,8191322758108935544991),(548,140202699579596),(549,15503646772),(550,1121518367436087494),(551,3468379737512246435871),(553,9445881515601102069975),(572,140754200305865),(573,139103053717710),(575,131955623329845),(579,123159530176565),(583,117108525670534),(584,7933045821429597528223),(588,76473118361778427094761673),(590,38085258954455229361668140),(592,138544975421525),(598,9372026984761090752713),(599,1144037465621373086),(600,1148557009375387855),(602,972895731307413637),(603,9187478466036428349572),(606,9445872513898667016349),(611,9408965514402811355295),(616,77380144799410672321093833),(622,1824027674583752780),(627,12986944720490987782175),(629,85768417058849),(630,9408979025202968649887),(631,139104127500494),(632,38084668604606074516504606),(635,123159530381408),(649,9445881522747256332447),(650,1148557009375371469),(653,1153061709319749852),(654,1121518367771648213),(662,1148557009375445212),(683,59487456041162079727955041471888687207),(727,76472675441731484377055377),(744,38387490413869084560539692),(746,1148555357825917087),(759,9445872504003532390573),(824,38387564205356127059755070),(860,1139532216055480524),(863,222652312633348),(864,1544804498760589406),(865,1736757),(867,1080990367828877417),(871,1153058409375523029),(889,3547433),(892,222105241501740),(893,224854020571180),(896,972895731307806868),(898,99136086640987943144570948),(899,257522660298858163390787141640),(902,139104932864201),(903,3547447),(904,108313439338637),(912,3547457),(919,3514697),(921,222657145061452),(925,1153061709319733421),(926,4464580475937247166496),(929,16711606336),(931,16710631478),(935,257515709381291302889053274120),(939,77380144799411771899838671),(945,1720444884228038750),(947,1860047126223708230),(949,3137895),(951,11474370266987869290534),(952,9445872506201682968733),(953,4575283472122610548780),(961,118211795820692),(962,3481969),(976,3416373),(977,314470926191642825358326612016),(978,1720444883154198590),(980,119861063303365),(982,4464621025928227135520),(1057,1080990367828746281),(1087,1720444883153903647),(1089,3383639),(1098,1153060609606951132),(1103,279803768023161519357078847496),(1106,1139547611097473237),(1107,3383679),(1112,1148557009912430812),(1113,1067469668241768532),(1115,119305065365576),(1118,77380587521267341637361870),(1119,11843278096073809510408),(1124,1148557009912299708),(1131,1148557009912398040),(1132,15637348424),(1135,3514721),(1136,2892097),(1138,77380661308242536427020448),(1140,8053588008),(1143,9335025395928628043977),(1150,176475777458214),(1157,1153060609002799292),(1158,1153060608666992819),(1159,3320765255823988736044),(1161,968384434159108228),(1164,9408852893621573304462),(1167,1441256888481480736),(1168,122113314269304000203948064),(1169,121510330744989),(1173,1724914395571945504),(1176,3383655),(1179,1017933926738911410),(1180,1148557008301629628),(1182,38387564200831634563792928),(1183,1819489987679600669),(1187,3449161),(1188,141303956250748),(1189,972894631594893460),(1190,279805884528888644087987830792),(1196,16710549556),(1197,2064437),(1198,279807698175895011507852148768),(1201,12986944719391476154397),(1202,141304358969397),(1205,210560637919270),(1206,1157562001888608368),(1208,109960826789897),(1209,86867257516055),(1213,13614165527149926465572),(1218,1153061709319880894),(1221,1013431976379195542),(1222,1044959372659425413),(1226,138551350526005),(1232,959367336615452819),(1234,138552693194805),(1235,116561117970485),(1236,139652204838965),(1238,12102005439999112716358),(1240,118209782145156),(1244,1139534415213011077),(1248,1035937873579024425),(1251,1153060609606951100),(1252,8855473099851636269140),(1264,131951059410985),(1269,139101174472878),(1273,9445881516150320775340),(1275,138004548583588),(1279,11806425149670160670752),(1280,4685909895569302077472),(1298,1148557009039663292),(1300,1040453574143418569),(1303,9445881522747390484639),(1305,9408979025201223557279),(1311,990910129817288852),(1316,4464580475937112850464),(1317,7932955736241568268447),(1318,623989487689483388551901184148),(1321,257511175503540295367743766536),(1323,7969961829224622252167),(1329,77380144655278989489987729),(1334,1121517267924459668),(1337,8855446076609772716231),(1338,981902929958609095),(1342,8560262142083443769477),(1345,77380661420845722727334094),(1350,62870636662092569238446220),(1352,9445881521099398045855),(1353,38387453479834794720493599),(1357,1076486768202145926),(1358,12987016787982040137801),(1368,1860043277261791305),(1370,569517707998579934010404946054),(1382,972895731307823254),(1388,1148557007496159389),(1391,15200585535083281694728),(1393,7969961830873688367239),(1394,140754200232137),(1398,77380661294707545067479190),(1401,8117540287063193264261),(1405,9445881521099398504670),(1409,1148557007965921437),(1413,9335178530960543547549),(1415,567521729212481564),(1419,972895731106570390),(1420,1121518367436087446),(1423,972894631594926228),(1424,9408960992110882447510),(1429,77380661308242536426627217),(1430,999917878962176135),(1431,8191327264457945768071),(1432,11806353092075787255839),(1433,1121518367436087431),(1436,8523395679382683246727),(1437,1121528813937500375),(1438,1139543212446990500),(1445,1139528917520589001),(1450,1130525566757953671),(1456,1153061706366836926),(1463,111225344864159681416273961),(1467,11806353092076257116189),(1468,569519521424225367597751271558),(1475,140204713058524),(1480,38386715538020300621275180),(1481,1153058409375604949),(1485,206716307120201),(1487,123709689569481),(1489,9445881522748464226476),(1492,131957436235919),(1495,11474383756343523115049),(1499,13208440776058102145062),(1500,1153058409375506633),(1503,61151627840759837748313717404443615249),(1504,130857387614409),(1508,1720497661725778023),(1513,1139547610493493461),(1516,9445746396616225054880),(1520,1153058409979502805),(1522,9335174030109628235964),(1523,1139534415213011092),(1525,1139547610493493464),(1526,1148557009174143198),(1527,1396172513025007638),(1530,1153060606586691772),(1532,140200551743647),(1533,1396149423549374502),(1538,1148557009912447198),(1539,1139534415213011140),(1542,123709689569425),(1543,1148557008301383839),(1547,1139547611097530584),(1548,119311306784854),(1550,136903760986196),(1553,14093884489946423287870),(1555,106111328813108),(1556,1736825),(1564,8560329705974398238855),(1565,1783478785128718412),(1566,140203907670182),(1567,38387564200847577482453033),(1572,1842007985816510510),(1575,38387859353261304466300969),(1579,1661884893657489481),(1583,1720444884026400827),(1585,1860056472676524126),(1592,1860056471401144375),(1593,12986944728737794744349),(1595,111225344837124888237309997),(1599,108202919607636518030991401),(1602,11363487112520941248532),(1604,59847953106111429574983815),(1606,12952453172),(1610,500954135271504588416002260820073466167328),(1620,314467903397401870129397424169),(1627,69277554573364),(1629,170437120548886),(1631,9371648620262064889941),(1634,8892375605650314879142),(1637,1148540514352070815),(1647,1589827299619561545),(1648,4685981958111478079561),(1650,6752310067929776644246),(1651,38387564232378275183968294),(1652,111225344864159682556985361),(1653,11806425167262682431505),(1660,9445881522744169062557),(1666,16711688244),(1671,837764099362381959),(1673,2031701),(1685,1153061709319610556),(1693,9445818463007429484711),(1698,16711606324),(1700,1153060609606656157)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2608124 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f54000817d0035 0x28401782c91272 0xa6c004401b8fa6 0x26e42338bf505b2) (w 0x9fc30c801b180e 0xb2435287d30982 0x34143ee401b805e 0x6e00d8627005e)) (q (w 0xcfa017c00104e5 0x31c438b40a18b92 0x5ec158865e8147 0x17940bd40a78c72) (w 0x3de5d1830d0bd6 0xc0207ec44b0345 0x1f42017c445005e 0x1f642bc81258006))) (q (q (w 0x24fc0c241578896 0x268435f87c502bb 0xc3c02780510126 0x1f1427581a903ce) (w 0x292c4d08179033e 0x3e40ba830b0012 0x1c8437983cf0fa2 0x18cc0e187990f8e)) (q (w 0x1f8422581570f9e 0x1f543ed82a90fae 0x8e412e8165005e 0x13e14781450f92) (w 0x258c26e83e90735 0x237c37c86fb057e 0x29243cb82e3041a 0x1f3c27586330e7a)))) (q (q (q (w 0xd244d840938f8a 0x2c7c25c83a3162e 0x5ee20f8701087a 0x1f440a280930f91) (w 0x2f9c3eb817b08d2 0xaac132826d03ce 0x1f6c0ab828f009e 0x13e3f0802f0faa)) (q (w 0x99413681e70125 0x64c67240938556 0x151451f417b81ca 0x10542dc84cb0c1e) (w 0x8144b885f30746 0x69c0d4850b0a0a 0x292c010817908ca 0x5943e480e5083e))) (q (q (w 0x3e4185417b82f6 0x1bcc049825d02f6 0x70c3e887990f8e 0x8e43e784690c66) (w 0x1f8422587db02ae 0x5143e48be70fae 0x5ee01787d5009e 0x10f458f8b170d71)) (q (w 0x13c072841f02f6 0x1d9a0bdc02f0faa 0x1e3c24d84a70ba2 0x18cc50082b7055e) (w 0xaa43eb84eb0e7a 0x8426c825705be 0x1f3c5718b2d069a 0x1f140ab841f0472))))) (q (q (q (q (w 0x1744335418583aa 0xb7c39e8181055e 0x1e3c45387990e42 0x18cc3cb88df057e) (w 0x136400585248327 0x1f242328207061e 0x258c0c981450042 0x1c8445388df057e)) (q (w 0x1e643c7879709d6 0x119c31987d10fae 0x7543e2818508d2 0x1f6402780e502f6) (w 0x1f843ed81570896 0x1f5420f82390f9e 0xabc37d400b805e 0xe6c49082110416))) (q (q (w 0xafc27284dd018e 0x1c8446f8525016a 0x1e643cb83f509d6 0x119c31987d10fae) (w 0x13e3e287cf08d2 0x1f6426c82df0ce1 0x1014596834d0042 0xa3c0ea804f15c6)) (q (w 0x17d407e841f0472 0x1f44049825c818f 0x514144802b0f92 0x10f423d8b171362) (w 0x1abc145804f0e02 0x3f40638be70fae 0x18c420f800b0bea 0xbc3ea82390fc2)))) (q (q (q (w 0xbe0a287c88017 0x1f6c3d889e119d1 0x24e25187c4809f 0x73a063c62b066d) (w 0x5b43e440e58342 0x1162e4804481fb 0x21407386b103c5 0xfe01f8acc81cf)) (q (w 0x28920abc62710c9 0x5b616482790776 0x1d3a052c0a50f91 0x1dac63f417b82fe) (w 0x6162e485770ec6 0x1bea0c9c5a10f91 0xc8c19482e3041a 0x67a0ccc2071892))) (q (q (w 0x62c09b81c100ea 0x1ac20c5c3150a1a 0x7cc0468681082a 0x18404d807703fe) (w 0x189c3e98001099a 0xe8c036818b0faa 0x8e413d80630312 0x45a030c7dd062a)) (q (w 0xb2031c50f1246 0x4741a2805f04aa 0x2bc49183a308fa 0x74044402d80d2) (w 0x1ac40858b6104ba 0x4ac016808501ce 0x404b80630052 0x2431380690fa6)))))) (q (q (q (q (q (w 0x37c06c87d50186 0x1f740a2806101c6 0x1ec427583151a8a 0x145c0a38149057a) (w 0x7618e813b0472 0x1f7c014cd450389 0xb600e87d7181e 0x4f43328029161d)) (q (w 0x7600e802d0f8e 0x1f14016c13d0f8d 0x18615e87d680bf 0x72031c4eb0fad) (w 0x5243eb401d8896 0x1f7c0058c2880db 0x7418e87dd0052 0x11dc011400b9a8a))) (q (q (w 0x8e3498138803b 0x1ec2014c50b165d 0x53405d406d80da 0x2160028a8280ef) (w 0x52046c68d0585 0x56c0124015829a 0x26e0028248804b 0x1f22057c68b03b1)) (q (w 0x8943e440bb8b4e 0x3662d487c88187 0x1f2206fc59d0f91 0x168c3e440e78b1a) (w 0x45e2c987c88217 0x1f2208ec2850f91 0x86c3e4412b843a 0x17602e87c88273)))) (q (q (q (w 0x1f2209ec18d0f91 0x5bc3e441458322 0x5be0d0819c8293 0x5da0c4c1a1033d) (w 0x68414841778342 0x19e0d080668317 0xe20a5c1a10295 0x3f42a640398bea)) (q (w 0x15340f08176831b 0x37c0c641918a92 0xc5c2f3809a831b 0x18ec16684bc833b) (w 0x68600287d8833f 0x30e061812b038d 0x2a3208dc5cb0235 0x12cc1d141398272))) (q (q (w 0x69e02187cc8347 0xf5c1198a7d0011 0x2f042c5853f095a 0x31425b41ab86c2) (w 0xb9c5d7826a818b 0x107c07a41b582fe 0x6de55a8acc81eb 0x39c29f81491319)) (q (w 0xf61b1803c81cf 0xe7458f830306e1 0x11841a681848293 0x107c59980e109b2) (w 0x7161a6876e830b 0x2920e7c21504c5 0x1ab457241d185ee 0x76e495866a83b3))))) (q (q (q (q (w 0x29b20c8c61d0321 0x23c045810d0222 0x44620f81b6821b 0x2201dc03b007d) (w 0x4dc07480eb1a1e 0x64414c403f8266 0x8d2074c59f067a 0x34ac32d826d0762)) (q (w 0x184a075c6390b72 0x3312099c5df035a 0x1d5a0c8c117027a 0x10c41541b789f2) (w 0x5da0f0c8330036 0xa8c5bc402b8056 0x92c13e417789f6 0x27da0f1c5d90752))) (q (q (w 0x5ce2e08173068e 0xa3c21e8b1f0345 0x79e314802e8347 0x74a0e5c1cb18ed) (w 0x171c2fd81cd075a 0xb7c17082e50d0e 0x2a6c22e41cd89b2 0x1a0c342861916aa)) (q (w 0x7fe2dc83a283eb 0x6ea0d3c1a70fbd 0x2bec30b81e30212 0x78e138869709f6) (w 0x1a2c075834b0745 0x9dc2d740eb8962 0xd3408340bd817a 0x622083c0cf08c6)))) (q (q (q (w 0x1cc0e341fd83fa 0x19612d806480e7 0x74a104c23b126d 0x1040fe41d387e6) (w 0x3ac2f0826c8083 0x33c65d40eb844e 0x54070836883fb 0x18e420f85d50362)) (q (w 0x15545fd4015899e 0x1540b481bf03f2 0x66c2d6811b0bf6 0x60419382ab0416) (w 0x125424081cd0e7a 0x10b431887ad0162 0x1c8461486390c8e 0x237c39787990e1e))) (q (q (w 0x18cc3ca87850f2e 0x543d4405587ea 0x18c0308307012e 0x1f645df87b100aa) (w 0x237c61486390fb6 0x18cc3ca87850f2e 0x18c435887cd0c52 0x1f4200ac7d10d8e)) (q (w 0x18429287db07ea 0x237c00a84d90a1a 0x1f5c36386330f2e 0x13ac02a40158f9e) (w 0x5461486290516 0x1f343ec87db0d8e 0x60c49f40158602 0x1f5c00a87d080ab))))))) (q (q (q (q (q (q (w 0x11241e140158f9e 0x46e234841f1696 0x244c004805d0719 0x10ec16d892306de) (w 0xce4234841f0512 0x1ac422986290746 0x18c400a82010236 0x14b200ac1e71852)) (q (w 0x46e28a84b10d72 0x5a600a8c290602 0xc41ee8bed0601 0x107c00a846702ee) (w 0x189461340159852 0x199400a86290063 0x2cb43148048802b 0x30a420f801508d2))) (q (q (w 0x1dfc01a8186802b 0x12742eb829517f6 0x82c0cd85ad0bf6 0x2cc427382ab0396) (w 0x18c43e3806103f6 0x1c843eb83f50f9e 0x1e5c46f87990e1e 0x1f6c5cd87950f0a)) (q (w 0x12041e484f0806b 0x1eb405880b50662 0xa3c03187c5147e 0x47c0ce8b39017a) (w 0x1e145df87b1006a 0x1e5c3ca872f11be 0x1f343e783f51736 0x11ec3eb87d10fb6)))) (q (q (q (w 0x107c33284450c72 0x18a400a8a290aa6 0x119201ac3011852 0xd9c387809b03fa) (w 0x18cc01a87990bca 0x30a400a841f0f9a 0x18a43328030806b 0xdec0d14031806a)) (q (w 0xd620f84670546 0x8f400481451871 0x15343d4863f0252 0x39c07e853f0212) (w 0xbc01a80310ae2 0x30a420f80150c52 0x18a40388168802b 0xcac09e80728063))) (q (q (w 0xc43148c3d0a7e 0xc66148015083e 0x190406180df0265 0x107c0bb85df0cfe) (w 0xd634b846704ce 0xc401a811703c5 0x62c00acc29002a 0x46c3ef40318c62)) (q (w 0x237c3c28c94806b 0x2c3cb87950596 0x18e420783f5042a 0x19943ef87db196e) (w 0x30a401a80150b0a 0x5631480310fa2 0x18a400a8665184d 0x11a45968048802b))))) (q (q (q (q (w 0x18a4614841f002a 0xc0200ac7d70c4a 0xa8c314828f17ce 0x30a400a8467083e) (w 0x1f3c10f87da802b 0x14540b687d70f8e 0xe8c28684fb09b2 0x30a400a85090a06)) (q (w 0xc631286290fbe 0xd63ef8b4b0fa1 0xa3c489836f029d 0x2c7c16d843b03aa) (w 0x11a41448b4b0672 0x30a420f86290fa2 0x142428183a309f6 0x215a00ac031002a))) (q (q (w 0x24c3e94031997e 0x24e07187c680e7 0x1f7204dc3f506d5 0x352422440b5823a) (w 0x2f600686890c72 0x30e006850d0f8d 0x1a40358bf9007d 0x1a646b87e0807f)) (q (w 0xe8a035c0d908e2 0x183430b85e3075e 0x307431b40e78c2a 0x18bc222869b0176) (w 0x16f422441098fba 0x1c1208bc8b1001a 0x11843ae834d128e 0x12bc1fa80e10a4a)))) (q (q (q (w 0x145c1db88b11092 0x1f8208dc33109b2 0x1474054811b0892 0x1f8208dc46b083e) (w 0x46a061c1410186 0x432035c0c300d6 0xf7c53987b1040a 0xba40ca80a10f46)) (q (w 0xfd41a1811d0f9a 0x145c3ec87d10b92 0xec26c841f000a 0x1f6c03583d108d6) (w 0x1474054846b01ae 0x12543ee81090d86 0x1f642ba87d08077 0x1f4c3ed83d100d7))) (q (q (w 0x1f7400281090076 0x10a201dc4950c5e 0x140c0ff4045808a 0x28625888b1001a) (w 0x112405385c30349 0x22c400688c90d12 0x305a053c0a1000a 0xf4408840c38176)) (q (w 0x10a2084c2d70606 0x422051c2b30146 0x107c2358a6d025a 0x43600286c30213) (w 0x256c24a803b0fba 0x46e31689a48077 0x180c5b785cb0ee5 0x1c743d087850576)))))) (q (q (q (q (q (w 0x8541fa89ff0e32 0x47e2be81470566 0x1e843c28c85008d 0x11e10a87190e3a) (w 0x11c3c285cb16dd 0x1f72023c5770e3a 0xac2a441298342 0x16cc44a8617167a)) (q (w 0x40c0e0802b8b32 0x2b453687d28267 0xefc08a83a2827b 0x125409e4115835e) (w 0x2f43f0413d8fba 0x93c1c187c6828b 0x147405487db042a 0x1f4c24a87df028a))) (q (q (w 0x126c08f82f0828b 0x21543f580a9094e 0x53e0a2849510e2 0x2a408f833d1091) (w 0xc443984a70936 0x422018c4950fda 0x47e24a8109800a 0x41462f82bb121d)) (q (w 0x229c3d083ed0a32 0xca438b8719008e 0x129c24d82b3028e 0x21444e487e9042a) (w 0x53c0538031023e 0xc7424a813d028a 0x1f74002862d0076 0x7cc0b740318252)))) (q (q (q (w 0x29e2388114808f 0x215a018c62f0061 0x25b45f088550142 0x38c02540a18bea) (w 0x225469d82ab03da 0x2fc4598be50b32 0x1a6c1d381030296 0xc405085f50fbe)) (q (w 0xc7401d862d0fba 0x17bc0e3403b892a 0x225415886170c7a 0xe9c0848be50b32) (w 0xb5c088404b8d36 0x29b409680030606 0x12c42a841f08d6 0x125401d831d000a))) (q (q (w 0xc601887dd0c5a 0x4ca015c69b0055 0x18bc018403b8d36 0x1b3c59d884c8063) (w 0xee34d803b0176 0x52c0a883db15c5 0x12e23586cf03ee 0x17240308a930ff1)) (q (w 0x1a744318383042a 0x12c34e886909b2 0x2a4536848f017a 0x143ec831d0a3a) (w 0x2fac3eb404b8fa6 0x2faa050c46b0326 0x213405ec46f0326 0x125401d804b0142))))) (q (q (q (q (w 0x13440b540318062 0x21201dc1bb0d4e 0x13ec29981ad00fe 0x256a025c6930046) (w 0x12a018c62f0062 0x17ba025c46f000a 0x16ec32d85990c2e 0xea03fc69b0056)) (q (w 0x13ec02585330702 0x43201dc46f0d26 0xc63ee8031092a 0x7a407881b70745) (w 0xccc3e7404b8d42 0x1fc09840a18062 0x1fe01884950f9e 0x128405fc4451839))) (q (q (w 0x284235807f090e 0x22542d980e680ff 0x1f3c34f83f08143 0xc424a80a90212) (w 0x59c4bd82f881cf 0x5fc1dc8b91041e 0xf0409885c90aee 0x16f414183a30f9a)) (q (w 0x16b40cf80050fb2 0x1f1434f82cd0cc6 0x1f6c24b849f0946 0x39c4d384950fa6) (w 0x39c243803100fe 0x3c6018899481cf 0x6140bf82a10f8d 0xa0c3ec87db0f9a)))) (q (q (q (w 0x147426c846b000a 0x12540848a6d091e 0x4c403f80e701e2 0x1f4a03fc0e701e2) (w 0x1fc08d40f18942 0x424039407f81ce 0x12543e787e11606 0x140c04a40738062)) (q (w 0x1a1204ac51d0152 0x2543f040e79752 0x1fc24a807301e2 0x18ec05040738fae) (w 0x1ce03987dc80ff 0x1f627984f900f9 0x256c021801b0f99 0xc601887cf00e6))) (q (q (w 0x1192021c4e904a5 0x10413d407381b6 0x1061ef84390c42 0x119c260807d0095) (w 0xd6423d807a8097 0x4da03dc41f162e 0xacc02240958082 0x50427480ca808b)) (q (w 0x18bc05f87dc8143 0x2560718094817f 0x2612065ca3319f1 0x1d942e38721123e) (w 0x18da078c52712ba 0x42635681058326 0x1b0c06b80e100f5 0x2d43e680450f8a)))))))) (q (q (q (q (q (q (q (w 0x1f3c05087c7017e 0x1f6c3f083f5024e 0xc43ee80050fb2 0x2fc3ee81270212) (w 0x1a2408240458a2e 0x11602280bf0fba 0x2ccc06284b50011 0x18c15e850d01da)) (q (w 0x1144ad40b58a2e 0x316317884e808b 0x35e126868901e9 0x33c22681c517dd) (w 0x1f1c0a8807b0a16 0x1b3c0bf804303ee 0x1724141869f0f9a 0x10e00287d90fb6))) (q (q (w 0x1f343e3809300f5 0x10c3e782f70142 0x10e3ed80050fb2 0x210c02180d70fc1) (w 0x256c3ed83f5000a 0x2a426681488087 0x10c361407b8746 0x2fc3ee8031008a)) (q (w 0x1f425b40318fa2 0x1f2021c9b90982 0x256a022c4f9019a 0x1f5c022851d0982) (w 0x1f7401887d702d6 0x28600280c48063 0x10a2018c0310d85 0x4c43e740a98566)))) (q (q (q (w 0x29d41ea844c817f 0xf440eb847b0932 0x11c420f88ef067a 0xc406c87d3018b) (w 0x26a2066c62f0fba 0x31424340f5818a 0x11c406681d88213 0x1f7401880bf063a)) (q (w 0x2fc06c809e817f 0x27e01887dd08e2 0x11c406c88d712b5 0x3360768008817f) (w 0x1f7401880bf013d 0x1f3c1e587de813f 0x18b401887dd08e2 0x43618e814a817f))) (q (q (w 0x24c44538bc90aad 0x74c2fe41118b92 0x1bfc3c081c916de 0xb8c17581110e2e) (w 0x15dc10a81db05be 0x29c03641158b92 0x29c027411b80c6 0x44408a8781016e)) (q (w 0x24c08d893d05be 0x172412787d30f8e 0x31432380a10aee 0x11c4572859f0d5a) (w 0x85418e810d0a2e 0x1ab4062847e809f 0x145c2388ae50b3e 0xc404f804f063a))))) (q (q (q (q (w 0x1ab2027c0bf0fba 0x11c4572859f01ea 0x2fc027831d0a2e 0x422027c7dd0062) (w 0x167c2388ae50d3a 0x13c3ee803112b6 0x11c44b28ae4809f 0xc63ee8031009e)) (q (w 0x1b0a027c7dd0b32 0xc402786a90d9e 0x305c4ca404f8fba 0xc43ee846b0b32) (w 0x13e02789a7009e 0x1b0c23580c312b5 0x2c5c1c1807a813f 0x24c58c8acd06b2))) (q (q (w 0x52c3ef81eb0f8e 0x1420f846b182e 0xab43eb8599063a 0x1f7404f87e10d86) (w 0x6ca027c04f0062 0x1f7402786c308d6 0xe9c4d2404f8062 0xc402780030c5a)) (q (w 0x337c29240318fba 0x15f45588ade809f 0xc444f5407b86a2 0x1ea049c22d14c6) (w 0x28a03dc3f700a6 0x8dc1cd409f89c2 0x1d640cc8963057e 0x272050c1470e2e)))) (q (q (q (w 0x5ea04ec1470952 0x562051c57d06a2 0x1f6c01887d519c2 0x256c3eb87e10fa2) (w 0x138c26387c6814f 0x564027863909b2 0x251c00840b787ea 0x1d7410a82191106)) (q (w 0x149c4ae87cf0eb2 0x301400685c7092a 0x13a008c57507ea 0xfd40ac801109b2) (w 0x1f543ed87cd016e 0x1f52008c0310fba 0x1ed205bc03102b2 0x81410c804d011e))) (q (q (w 0x5841eb895d129a 0x2142e383e3092a 0x138c602800d145e 0xfd431c868909b2) (w 0xd442ba87cf009e 0x1f541fa8283016e 0x29c00880310fba 0x13bc45840118fb6)) (q (w 0x131c283850f08f6 0x4fc13987cf0f8e 0x1f740188011028e 0x1f443e280a70c72) (w 0x1f52008c95b0fae 0xc4c054408f8062 0x23a43f085c905d2 0xaec02d40a782b2)))))) (q (q (q (q (q (w 0x1bfc3ac82f305de 0x3a02dcc63187e 0x1d6413480b30446 0x318c14986c100b6) (w 0x564053817f0fc2 0x23c3e682170fbe 0x5fc673400f8fb6 0x23a43e685770b92)) (q (w 0x6843ed87e109c2 0x1f74047800f028e 0x36446b87de801f 0x22dc0c787de80b7) (w 0x1f741a780a786ea 0x3e0478011001e 0xb02054c7430fb9 0x1c5c45387e109c2))) (q (q (w 0x474159800513fe 0x29c3ee80a90fb6 0x1d0a053c34f0fba 0x1f7400780a7028e) (w 0x1f14316808f0022 0x3034595400f8fae 0x1f7c00381a68023 0x1f5400981e10f9e)) (q (w 0x39a003c0310fbe 0x25cc48c85010612 0x18b40034013819e 0x7c417c4007801e) (w 0x5e10a85c9002e 0x412053c73b01ed 0x434139869d08ea 0x18b401887dd0fbe)))) (q (q (q (w 0x1f82054c007001e 0x1e146428017014e 0x1c6438e88a70f42 0x2f6409d89ff0e2e) (w 0x2b40fb88bd0782 0x11d4260815f1726 0x4a43e9811d00d6 0x143ef834f0d3a)) (q (w 0x1f7401887d50566 0x1c00780a90c5a 0x1c343ef40078fb6 0x18b4003800f0fba) (w 0xcc1d140078f8a 0x5e19e800f83ae 0x1f7c6708ad90fc1 0x1c09487d70fa2))) (q (q (w 0xce3e780310faa 0x2ee2053c11901d1 0xdd43ef869f11b2 0x29a054c7dd0066) (w 0x23a401987dd08ee 0x2a4003883f099e 0xc43ea834f0fa6 0x1dc00b40338fb6)) (q (w 0x133c00687e0802f 0x1b2053c4d900ef 0xe8c1d983bd0272 0x22c409d80970a1e) (w 0x18e43448433099e 0xfd4027406d80c2 0x1dc03687e0809f 0x13e67080a7009e))))) (q (q (q (q (w 0x1c8467580170f61 0xba43e38c230f5e 0x1f343f085c9053e 0x1f4402d811d003e) (w 0xd3c267804f116e 0x1f7400387d50342 0x1f7c01980310fae 0x1f4457980e8802f)) (q (w 0x1f7400388b7099e 0xc43ea834f002e 0x16b462b8602803f 0x1f8400688b109b2) (w 0x15dc00f8ce107ea 0x1f5400384cf0252 0x1f5c00b82150fba 0x363ef80330062))) (q (q (w 0xd3c006827310a9 0x363ed80310faa 0x7dc0878bd91179 0x11d434e84c902fa) (w 0x9cc3ef815f17a6 0x1f74018800d0fbe 0x23842914007800e 0x5e4b9835c801b)) (q (w 0x9460688e506ad 0x18b4003401f82b6 0x4ac03f8894800f 0x1ae2012c4cf0206) (w 0x1454602851b0bbe 0x13e121808e8067 0x16e1d187a906a5 0x133c3b882d50055)))) (q (q (q (w 0x1c2d987dd0d36 0x1b63538b928057 0x1c05d80250f89 0x1f3404f895b0fba) (w 0x23a43ee87e1023a 0x1f72012c0310faa 0x9431680071292 0x4743e640258fa6)) (q (w 0x18544d6809280ef 0x1aa400285b3060a 0x256c0a9822d0b32 0x2ac406787b10e56) (w 0xa0c3e6835d00f6 0x15f428b80070f9e 0x1f8427081a106a2 0x1ee01887d50fba))) (q (q (w 0x68406987470fb9 0x1f1c01887d50fba 0x28203dc02500f6 0x138401587c51562) (w 0xc43ea80050fb2 0x943e9895b0fba 0x332a012c7e100f6 0x136422787c709da)) (q (w 0xc43ea85150066 0x256c3ee80070d22 0x1f540d0835100ee 0x1f7401288e90062) (w 0x185c02d402b8fa6 0xe8c28a895a80b7 0x5c06e83090636 0x1f740d080070d22))))))) (q (q (q (q (q (q (w 0x2043e780310faa 0x943e987dd0f9e 0x79435c40178056 0x256c28a8b87044e) (w 0x9407287cd000e 0x5e3e9802b002e 0x1f4c00b8125000d 0x1c45287de802f)) (q (w 0x5c31687d70fba 0x1e314804f0fa6 0x1f7a00bcb390011 0xd52012c1a70036) (w 0x1cca015c9b91362 0x258c15f84dd07d2 0xc941014031828e 0x1de1858a4a809f))) (q (q (w 0x11203dc4a50371 0xba4090407f86fe 0x161462740818136 0x1c1328b0a811f) (w 0x71c00382088127 0xc940c8818d0f52 0x26e003853f0656 0x42c1b1805d0721)) (q (w 0x1c19e804908d2 0x10a402a832680bb 0x44c17480630062 0x1f14390893111be) (w 0x24c3cc878f0f2e 0x4043ec86170c66 0x37c04d8b3d0fae 0x1f8407e804b0b66)))) (q (q (q (w 0x1f5402e87d1002a 0xda02ac0070002 0xa2c3e2806312c6 0x1f5c35780f30f4a) (w 0x1f3c17487db0c62 0x43ea80150fc2 0x1f45964037800e 0x2f9c2608467051e)) (q (w 0x43ea841f006e 0x1e3c45387990e42 0x1f6c5cd879711be 0x1540388037800e) (w 0x43ea805d0fa2 0x1f3202ac0070fbe 0xbe0038055005e 0x172417a84e90f45))) (q (q (w 0x1ec43ec87c707f6 0x16040d5802913c2 0x1f5c060847b001e 0xcf402484690fb6) (w 0xd4133878307a2 0x1f7c3f087d1024a 0x13a007c007002a 0xd600385b30122)) (q (w 0x107c1a48383002d 0x3e007802e802f 0x1f34024846914ad 0x13e003841f0fa2) (w 0x7cc388808b02c5 0x2403381890156 0x2540208021045e 0x107c1a483830872))))) (q (q (q (q (w 0x8e403b830b01c6 0xd342ad4021800e 0x8451f847b0922 0x107c07c807702f2) (w 0x18cc3c789310472 0x13a010c0071382 0x298c4b8400f801e 0x5940b881a905f6)) (q (w 0x185c1b282d30f8e 0x271c48687c5092a 0x1a8c164828b1216 0x1f640bf808f0f9e) (w 0x1f841ba85b3006a 0x237c3cc86f3002a 0x1c2c286330f2e 0x1f640bf8bb6806b))) (q (q (w 0x1e3c49880150fc2 0x161401a87db0c66 0x5c1c180728083 0x1c141a6887f0f8e) (w 0x3ea00bc41f0662 0x4d406d804f854a 0x4ec23282fb00f2 0x2c41b384d90f8e)) (q (w 0x12e423d8a9d06ca 0x543f0841f092a 0xfd4319879711be 0x13a463940558f8a) (w 0x4bc282804e80bb 0xbec03a80e11672 0xa3c02e87c702a6 0x1f1402a8a3f0182)))) (q (q (q (w 0x14fc00b8307052e 0xe41fa87b10082 0x18c401a87db006e 0x1bcc00a87e1083e) (w 0x1cbc3c788a70f32 0x1e543c2879711be 0x5e00385850c66 0x57201ac0071919)) (q (w 0x7543e28031061e 0x70c10387c70042 0xdd401a87cf0016 0x1c8428b80150fc2) (w 0x18cc3cb88df0f32 0x1f3422587d90b0a 0x3c3ef8007002e 0xdc3e6400b805e))) (q (q (w 0x1f5c012802b0096 0x1f5400787df0016 0x292000c7df0002 0xf41c8400b800e) (w 0xcf402483630b3e 0x1f72007c00708d6 0x12d200ac0010016 0x172412340178192)) (q (w 0x1406b402185d2 0x844ac4025801e 0x1c00287d909d6 0x1f5c0218be68043) (w 0x1f6c01287e10042 0x3c13787d100b2 0x43ee8c190f9e 0x543ef841f088a)))))) (q (q (q (q (q (w 0x43ee4015800e 0x1c00a8d050043 0x341465487ce802b 0x49445287d712b2) (w 0x1c00580050fb2 0x13840378958804b 0xae00380050fb2 0x1c0af825702f9)) (q (w 0xc668287ce805f 0x2c01287db0056 0x8401787d70faa 0x9600380150fbe) (w 0xcc05783e108f5 0x16cc2cc8227170e 0x22dc46b402b8d12 0x144c340403391b2))) (q (q (w 0x1f1c07885c7092a 0xd441fa80b903de 0x1f6c2bb82150066 0x1f34275817f0056) (w 0x1a2431c8d450516 0x1f5c01287e1196e 0x421687d90016 0xbc00a87d5000a)) (q (w 0x600387df0042 0x200ac0071a09 0x1c1b640218c4a 0x1c0ba8220804b) (w 0x14c10980a28057 0x23f45bb402f87ee 0x29cc644403382fe 0x50c02988be806b)))) (q (q (q (w 0xbb201bc2150b06 0x1c00b40398c3e 0x119c03f898a802f 0x8601087dc807b) (w 0x10600381d500c9 0x13643e38b330199 0x5fc4b5866d10fe 0x144ac87d905d2)) (q (w 0x3c3e84043800e 0x2ac11440498042 0x2ccc0678009039e 0x90449184491642) (w 0x2c20f81d5066a 0x1c01080170fb6 0x136400689fe8097 0x1f1425b82b90952))) (q (q (w 0x3620f8647149a 0x84018c0070061 0xab402187d6809f 0x10e010800b002e) (w 0x1f343ec82dd0fb5 0x14021808300ab 0x13c02480210016 0x1660d987e08087)) (q (w 0x2d41fa804b0019 0x1f343ec87d70fb6 0x1400087e1049a 0x124005800f002e) (w 0x840218059009e 0x17c17381ce801b 0x1f343ec87db0f8e 0x33c599800901da))))) (q (q (q (q (w 0x5ac0de803d008a 0x13c0218059001a 0x1f5400b800f0016 0x84002842d183a) (w 0x2c010400d800e 0x15442d6831e801f 0x166401c8040802f 0x2a4201cc0070042)) (q (w 0xe415a82fd00b6 0x1c0108691012e 0x1f6465487d08073 0x1b43eb403d800a) (w 0xc007800d007a 0x1f5a001c0210b32 0xf645b87d91952 0x106270806f0fb5))) (q (q (w 0x167c07f8319173d 0x10e0038021067a 0x1f5c021884300a9 0x3401080050082) (w 0x143ec8003001e 0x11d401e40038042 0x18c4002842d0006 0xe007800d0042)) (q (w 0x5a01ec0590041 0x96424a87c509d6 0x18744a5829903aa 0x167c07f87db05fe) (w 0x840008647067a 0x11c01a4017800e 0x1401f80870112 0xd603c814d0a1e)))) (q (q (q (w 0x94026802b0012 0x1f843d88973113e 0x9040ee83a30fb6 0xd4428b817f03aa) (w 0x1f441ae80cf005e 0x3c001803d002e 0x106003800d0042 0x1043ed82310f89)) (q (w 0x3c00080170fa2 0x77a00bc003007a 0x4ec52940418c62 0x2f644b882e7008b) (w 0x130c00f83a30f8e 0x210c0ea8241053a 0x1f6c10a80050086 0x1c01080230d26))) (q (q (w 0x1ec400887c68087 0x1f1415c8037036a 0x1f8434980230086 0x5c3eb80410fb6) (w 0x34010800102fe 0x1f64001803d001e 0x9a008c021000a 0x27cc128831b0f52)) (q (w 0x27401984d905be 0x1a4401c87c50572 0xc3f083510b32 0x25cc00084750fae) (w 0x18c421688b706ba 0x44002800f0fb2 0x5e003800d0042 0x30ec1d280350745))))))))) (q (q (q (q (q (w 0x94004807b054e 0x15c07781d5012e 0x1442e587c50056 0x227c0f78425009a) (w 0x5c3ed821507ea 0x33c06a80d112e6 0x5fc017835d0f62 0x1f643f087d706a2)) (q (w 0x4423a8477116e 0x343188001085a 0xc0078021000a 0x1c0108959000e) (w 0x1c0108d45009e 0x461487dc8003 0x360008c288007 0x167c00e8c170fb5))) (q (q (w 0x43e9400f8fbe 0x1f8427581968023 0xaac13287d90f9e 0x45f280eb1a0a) (w 0x1f7c3ed8007000a 0xd3c3ea800f0016 0xc4ac80030022 0x18ac008400f800e)) (q (w 0x7443ec400f801e 0x3c0038005002f 0x7403440218006 0x1254078401d8b3e) (w 0x1f841fa8689022e 0x210c10a801d0fa2 0x1f54010801d0016 0xc00287df069e)))) (q (q (q (w 0x18ac00780110bea 0x5c00e40218022 0x18ac00380050fbe 0x5e008800f0006) (w 0x2043f086890195 0x1f4403084eb0016 0xd3c3ea87d900d6 0xc00285170fbe)) (q (w 0x5c0108011001e 0xa45aa8084801f 0x18ac00740178a1a 0x3e00180310022) (w 0x1c00789590005 0x761a787d4801f 0x3512010c00702e1 0x1c0464025800e))) (q (q (w 0x9cc1568d12800f 0x1f7c00780010fae 0x4431587db0022 0x21840028156804f) (w 0x3c00084f68053 0xa617b80288057 0x3c015800b10c9 0x21340148026805f)) (q (w 0xa6007802f0002 0x20dc015801510c9 0x1f72014c00f0052 0xa43ef800d017a) (w 0x3600587dd0c4a 0x1f3c00682f7004d 0xa43ef801b0fb2 0x6c00280028037))))) (q (q (q (q (w 0x31c014c6250037 0x6c006800105ee 0x54429400d804e 0x18ac00d402b9066) (w 0x400680290056 0x44315801c801b 0x2c001400d801a 0x14c1fc80a28017)) (q (w 0x6e00787d68023 0xb1a006c00d0fc1 0x7c1ab8971008a 0x41c38b401d842a) (w 0xb410a8327039e 0x1f640bf801d0f8a 0x13ec00281f505be 0x642b880150f9e))) (q (q (w 0x17d4011803b05a2 0x9c005846f0d26 0x7e001801b001a 0x26426b81730011) (w 0x1c00b80ed17f2 0xb7c0bf801d003e 0x7d42b887d90f9e 0xec00c84fb05a2)) (q (w 0x400686930046 0x1400580270bea 0xc00d801508de 0xb7c0268706800f) (w 0xfc03c81230112 0x554280817f06ae 0xed44fb80848013 0x2426b839d0b82)))) (q (q (w 0x303457685390042 0x85400887b102aa 0x4c4b987cf0a02 0x1f44035835d019e) (w 0x8c23c87d904e6 0x1f5c3ea800d0d26 0x9c2fa800f0002 0x1c00180050016)) (w 0x9400140018f9a 0x2 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h44 h58 h59 h64 h76 h92 h114 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have good : Claims4 f s2608124 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4018,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1170 85),Z2043,(R Z2884 u64 64)⟩,⟨(R Z352 u69 69),(R u92 Z1424 92),(R u37 Z2278 37),(R Z3259 u123 123)⟩,⟨Z684,Z1585,Z2418,Z3564⟩,⟨Z946,(R Z1844 u44 44),Z2665,Z3826⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4043,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1217,(R u121 Z2096 121),(R u121 Z2944 121)⟩,⟨(R u65 Z443 65),(R u85 Z1487 85),Z2341,Z3304⟩,⟨Z730,(R (R Z1628 u28 28) u64 64),(R (R Z2458 u44 44) u64 64),Z3619⟩,⟨Z989,(R u101 Z1895 101),(R u114 Z2688 114),Z3875⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4078,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 Z1277 121),(R Z2168 u122 122),(R u121 Z3144 121)⟩,⟨Z495,Z1530,Z2367,Z3327⟩,⟨Z787,(R u114 Z1754 114),(R u114 Z2579 114),Z3690⟩,⟨(R u85 Z1060 85),Z1958,(R u114 Z2798 114),Z3916⟩⟩,⟨⟨⟨Z183,Z4134,Z183,Z183⟩,Z1358,(R Z2220 u123 123),(R Z3209 u122 122)⟩,⟨Z556,Z1554,Z2388,Z3495⟩,⟨(R Z826 u76 76),Z1799,Z2630,Z3762⟩,⟨(R u85 Z1109 85),(R u101 Z1998 101),Z2841,(R (R Z3939 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4025,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1189,Z2047,Z2899⟩,⟨Z401,(R u92 Z1433 92),(R u101 Z2311 101),Z3291⟩,⟨Z700,Z1589,Z2425,Z3575⟩,⟨(R Z962 u17 17),Z1855,(R u114 Z2675 114),Z3831⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4050,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1223,(R u121 Z2109 121),(R u58 (R u57 Z2950 57) 58)⟩,⟨(R u65 Z450 65),Z1496,Z2345,Z3308⟩,⟨Z757,(R (R Z1632 u28 28) u64 64),Z2462,Z3649⟩,⟨(R Z1013 u28 28),(R u37 Z1908 37),Z2693,Z3883⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4113,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1309 u25 25) u28 28),(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R Z3182 u61 61) u64 64)⟩,⟨Z505,Z1539,Z2371,Z3335⟩,⟨Z797,(R u114 Z1758 114),(R (R u114 Z2588 114) u122 122),Z3716⟩,⟨(R u21 Z1077 21),(R u37 Z1969 37),Z2811,(R (R Z3922 u12 12) u76 76)⟩⟩,⟨⟨⟨Z284,Z4140,Z284,Z284⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2251,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z645,Z1560,Z2392,Z3506⟩,⟨(R (R Z908 u17 17) u50 50),Z1809,(R Z2642 u123 123),Z3786⟩,⟨(R u21 Z1131 21),Z2016,Z2851,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4032,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1197,Z2051,Z2909⟩,⟨Z405,(R u92 (R Z1445 u76 76) 92),(R u101 Z2322 101),Z3295⟩,⟨Z712,Z1596,Z2429,Z3602⟩,⟨Z972,Z1868,Z2679,Z3860⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4067,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1230,Z2144,Z3052⟩,⟨Z466,Z1511,Z2354,Z3316⟩,⟨Z772,Z1712,Z2474,Z3660⟩,⟨(R u92 Z1017 92),(R u101 Z1933 101),(R (R Z2778 u50 50) u53 53),(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨Z157,Z4120,Z157,Z157⟩,Z1319,Z2197,Z3192⟩,⟨Z528,Z1544,Z2375,Z3352⟩,⟨Z807,Z1773,(R (R u114 Z2593 114) u122 122),Z3724⟩,⟨(R u21 Z1083 21),Z1983,Z2823,(R (R Z3928 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4163,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u92 Z1372 92),Z2257,(R (R Z3237 u59 59) u61 61)⟩,⟨Z660,Z1569,Z2408,Z3514⟩,⟨(R u114 Z927 114),(R Z1814 u97 97),Z2647,Z3811⟩,⟨Z1154,Z2023,(R Z2856 u117 117),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4038,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1202,Z2056,(R u121 Z2940 121)⟩,⟨(R u65 Z434 65),(R u85 Z1478 85),Z2332,Z3299⟩,⟨Z720,Z1600,Z2437,Z3615⟩,⟨Z982,(R u37 Z1879 37),(R u114 Z2684 114),Z3864⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4072,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u121 Z1265 121),Z2161,(R u121 Z3132 121)⟩,⟨(R Z480 u12 12),Z1516,Z2361,Z3320⟩,⟨Z776,Z1749,Z2485,Z3666⟩,⟨Z1038,(R u101 Z1938 101),Z2793,Z3903⟩⟩,⟨⟨⟨Z173,Z4124,Z173,Z173⟩,(R u92 Z1328 92),Z2205,Z3204⟩,⟨Z550,Z1549,Z2382,Z3424⟩,⟨Z817,(R Z1788 u33 33),(R (R Z2616 u49 49) u59 59),Z3758⟩,⟨(R u85 Z1104 85),(R u101 Z1988 101),Z2837,(R (R Z3933 u12 12) u76 76)⟩⟩,⟨⟨⟨Z335,Z4167,Z335,Z335⟩,Z1381,Z2266,Z3251⟩,⟨(R Z668 u69 69),Z1580,Z2413,Z3524⟩,⟨Z936,Z1831,Z2655,Z3821⟩,⟨(R u85 Z1159 85),Z2030,Z2869,Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4019,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1171 85),Z2044,(R Z2885 u64 64)⟩,⟨Z358,(R u92 Z1427 92),(R u101 Z2304 101),(R Z3260 u123 123)⟩,⟨Z687,Z1586,Z2420,Z3569⟩,⟨Z954,Z1845,Z2666,Z3828⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4046,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1218,(R u121 Z2100 121),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u65 Z446 65),(R u85 Z1488 85),Z2342,Z3305⟩,⟨Z731,(R (R Z1629 u28 28) u64 64),(R Z2459 u64 64),Z3620⟩,⟨Z995,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u114 Z2689 114),Z3880⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4107,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1282 u81 81),(R Z2169 u122 122),(R u121 Z3150 121)⟩,⟨Z502,Z1532,Z2368,Z3328⟩,⟨Z791,(R u114 Z1755 114),(R u114 Z2580 114),Z3707⟩,⟨(R u85 Z1062 85),(R u37 Z1959 37),Z2799,Z3917⟩⟩,⟨⟨⟨Z186,Z4137,Z186,Z186⟩,(R (R Z1362 u25 25) u28 28),(R Z2221 u123 123),(R Z3210 u122 122)⟩,⟨Z557,Z1557,Z2389,Z3500⟩,⟨(R Z829 u76 76),Z1800,Z2636,Z3763⟩,⟨(R u85 Z1110 85),(R u101 Z2000 101),Z2842,Z3940⟩⟩⟩,⟨⟨⟨⟨Z35,Z4027,Z35,Z35⟩,Z1191,Z2048,Z2906⟩,⟨Z402,(R u92 Z1435 92),(R u101 Z2316 101),Z3292⟩,⟨Z707,Z1591,Z2426,Z3577⟩,⟨Z968,Z1865,(R u114 Z2676 114),Z3832⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4054,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1224,(R Z2112 u97 97),(R u58 (R u57 Z2952 57) 58)⟩,⟨Z455,Z1500,Z2347,Z3309⟩,⟨Z761,(R u92 Z1637 92),Z2467,Z3652⟩,⟨(R Z1014 u28 28),(R u37 Z1910 37),Z2698,Z3884⟩⟩,⟨⟨⟨Z139,Z4114,Z139,Z139⟩,(R u92 Z1315 92),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3186⟩,⟨(R Z506 u76 76),Z1541,Z2372,Z3337⟩,⟨(R Z799 u12 12),(R Z1760 u97 97),(R (R u114 Z2589 114) u122 122),Z3719⟩,⟨(R u21 Z1078 21),(R u37 Z1970 37),Z2812,(R (R Z3923 u12 12) u76 76)⟩⟩,⟨⟨⟨Z287,Z4150,Z287,Z287⟩,(R (R Z1366 u28 28) u59 59),Z2252,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z647,Z1562,Z2394,Z3508⟩,⟨(R u114 Z922 114),Z1810,(R Z2644 u123 123),Z3787⟩,⟨(R u21 Z1133 21),Z2017,Z2852,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4033,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1199,Z2052,Z2910⟩,⟨Z406,(R u92 (R Z1446 u76 76) 92),Z2325,Z3296⟩,⟨Z714,Z1597,Z2430,Z3612⟩,⟨Z979,Z1869,Z2680,Z3861⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4068,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1231,Z2145,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨Z476,Z1512,Z2356,Z3317⟩,⟨Z773,Z1723,Z2482,Z3661⟩,⟨(R u92 Z1020 92),(R u101 Z1934 101),(R u114 Z2790 114),Z3896⟩⟩,⟨⟨⟨Z160,Z4121,Z160,Z160⟩,Z1322,Z2198,Z3193⟩,⟨Z531,Z1545,Z2377,Z3353⟩,⟨Z811,Z1774,Z2594,Z3746⟩,⟨(R u21 Z1085 21),(R u101 Z1985 101),Z2824,(R (R Z3929 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z322 u5 5),Z4164,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u92 Z1373 92),Z2260,Z3239⟩,⟨Z663,Z1571,Z2409,Z3515⟩,⟨(R u114 Z928 114),(R Z1817 u97 97),Z2652,Z3816⟩,⟨(R u85 Z1156 85),Z2025,(R Z2858 u117 117),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4039,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1214,Z2058,(R u121 Z2941 121)⟩,⟨(R u65 Z437 65),(R u85 Z1481 85),Z2333,Z3301⟩,⟨Z721,Z1601,Z2444,Z3616⟩,⟨(R Z983 u81 81),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u114 Z2685 114),Z3866⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4075,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u121 Z1268 121),(R Z2164 u122 122),(R u121 Z3137 121)⟩,⟨(R Z481 u12 12),Z1517,Z2362,Z3321⟩,⟨Z777,(R u114 Z1750 114),Z2486,Z3668⟩,⟨(R u21 Z1044 21),(R u101 Z1939 101),Z2794,Z3906⟩⟩,⟨⟨⟨Z174,Z4129,Z174,Z174⟩,Z1331,Z2211,(R Z3205 u122 122)⟩,⟨Z551,Z1550,Z2383,Z3430⟩,⟨Z818,Z1796,(R (R Z2618 u49 49) u59 59),Z3759⟩,⟨(R u85 Z1106 85),(R u101 Z1995 101),Z2838,(R (R Z3936 u12 12) u76 76)⟩⟩,⟨⟨Z343,(R Z1393 u123 123),(R Z2271 u76 76),Z3252⟩,⟨(R Z669 u69 69),Z1582,Z2414,Z3525⟩,⟨Z941,(R Z1839 u44 44),Z2656,Z3823⟩,⟨(R u85 Z1166 85),Z2031,(R Z2880 u64 64),Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4022,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1182,Z2045,Z2887⟩,⟨Z371,(R u92 Z1429 92),(R u101 Z2307 101),(R Z3262 u123 123)⟩,⟨Z696,Z1587,Z2421,Z3570⟩,⟨Z956,Z1846,Z2667,Z3829⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4047,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1221,(R u121 Z2102 121),(R u58 (R u57 Z2947 57) 58)⟩,⟨(R u65 Z447 65),(R u85 Z1490 85),Z2343,Z3306⟩,⟨Z751,(R Z1630 u64 64),(R (R Z2460 u44 44) u64 64),Z3632⟩,⟨(R Z1010 u28 28),Z1905,Z2690,Z3881⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4110,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1288,Z2170,(R Z3155 u117 117)⟩,⟨Z503,Z1533,Z2369,Z3331⟩,⟨Z792,Z1756,(R u114 Z2583 114),Z3708⟩,⟨(R u85 Z1066 85),(R u37 Z1960 37),(R Z2803 u117 117),(R (R Z3918 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4138,(R Z188 u76 76),(R Z188 u76 76)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z2222 u123 123),Z3211⟩,⟨Z558,Z1558,Z2390,Z3501⟩,⟨Z883,Z1801,Z2639,Z3764⟩,⟨(R u85 Z1111 85),Z2009,Z2849,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4030,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1193,Z2049,Z2907⟩,⟨Z403,(R u92 Z1438 92),(R u101 Z2317 101),Z3293⟩,⟨Z708,Z1592,Z2427,Z3578⟩,⟨Z969,Z1866,(R u114 Z2677 114),Z3854⟩⟩,⟨⟨⟨Z87,Z4056,Z87,Z87⟩,Z1228,Z2117,(R u58 (R u57 Z2953 57) 58)⟩,⟨Z459,Z1501,Z2350,Z3314⟩,⟨Z763,(R u92 Z1644 92),Z2472,Z3654⟩,⟨(R Z1015 u28 28),(R u37 Z1913 37),Z2753,Z3885⟩⟩,⟨⟨⟨Z141,Z4115,Z141,Z141⟩,(R u92 Z1316 92),(R (R Z2195 u44 44) u59 59),Z3187⟩,⟨(R Z507 u76 76),Z1542,Z2373,Z3339⟩,⟨Z805,Z1765,(R (R u114 Z2591 114) u122 122),Z3721⟩,⟨(R u21 Z1080 21),(R u37 Z1971 37),Z2814,(R (R Z3924 u12 12) u76 76)⟩⟩,⟨⟨⟨Z288,Z4153,Z288,Z288⟩,(R u92 Z1369 92),Z2254,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z648,Z1563,Z2399,Z3510⟩,⟨(R u114 Z924 114),Z1811,(R Z2645 u123 123),Z3789⟩,⟨(R u21 Z1142 21),Z2019,(R Z2853 u117 117),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4034,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1200,Z2053,Z2911⟩,⟨(R u1 Z408 1),(R u21 Z1449 21),Z2329,Z3297⟩,⟨Z718,Z1598,Z2432,Z3613⟩,⟨Z980,Z1870,Z2681,Z3862⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4069,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1232,Z2152,(R u92 Z3097 92)⟩,⟨Z477,Z1513,Z2358,Z3318⟩,⟨Z774,Z1727,Z2483,Z3663⟩,⟨(R u92 Z1023 92),(R u101 Z1936 101),(R u114 Z2791 114),Z3897⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4122,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u92 Z1325 92),Z2200,Z3198⟩,⟨Z532,Z1546,Z2379,Z3385⟩,⟨Z812,Z1782,Z2613,Z3752⟩,⟨(R u21 Z1086 21),(R u101 Z1986 101),(R Z2829 u53 53),(R (R Z3930 u12 12) u76 76)⟩⟩,⟨⟨⟨Z331,Z4165,Z331,Z331⟩,(R u92 Z1375 92),Z2261,Z3240⟩,⟨(R Z665 u69 69),Z1572,Z2411,Z3521⟩,⟨(R u114 Z929 114),Z1818,Z2653,Z3817⟩,⟨(R u85 Z1157 85),Z2028,Z2859,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4040,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1215,Z2060,(R u121 Z2942 121)⟩,⟨(R u65 Z440 65),(R u85 Z1482 85),Z2336,Z3302⟩,⟨Z723,Z1606,(R (R Z2456 u44 44) u64 64),Z3617⟩,⟨(R Z984 u81 81),(R u101 Z1889 101),(R u114 Z2686 114),Z3868⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4076,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 Z1271 121),(R Z2166 u122 122),(R u121 Z3138 121)⟩,⟨Z491,Z1519,Z2365,Z3322⟩,⟨Z780,(R u114 Z1752 114),Z2487,Z3670⟩,⟨(R u21 Z1046 21),(R u101 Z1941 101),(R u114 Z2796 114),Z3907⟩⟩,⟨⟨⟨Z177,Z4130,Z177,Z177⟩,(R Z1339 u122 122),(R Z2217 u123 123),(R Z3206 u122 122)⟩,⟨Z554,Z1552,Z2385,Z3458⟩,⟨Z819,Z1797,(R Z2619 u59 59),Z3760⟩,⟨(R u85 Z1107 85),(R u101 Z1996 101),Z2839,(R (R Z3937 u12 12) u76 76)⟩⟩,⟨⟨Z346,(R u92 Z1421 92),(R Z2274 u76 76),Z3257⟩,⟨Z671,Z1583,Z2416,Z3540⟩,⟨Z944,(R Z1842 u44 44),Z2657,Z3824⟩,⟨(R u85 Z1167 85),Z2033,(R Z2881 u64 64),Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4023,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1187,Z2046,Z2897⟩,⟨Z400,(R u92 Z1431 92),(R u101 Z2310 101),(R Z3263 u123 123)⟩,⟨Z698,Z1588,Z2424,Z3572⟩,⟨(R Z959 u17 17),Z1851,(R u114 Z2674 114),Z3830⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4049,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1222,(R u121 Z2106 121),(R u58 (R u57 Z2949 57) 58)⟩,⟨(R u65 Z449 65),(R u85 Z1493 85),Z2344,Z3307⟩,⟨Z756,(R (R Z1631 u28 28) u64 64),(R (R Z2461 u44 44) u64 64),Z3645⟩,⟨(R Z1011 u28 28),(R u37 Z1907 37),Z2691,Z3882⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4112,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1305,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3158⟩,⟨Z504,Z1536,Z2370,Z3333⟩,⟨Z793,(R u114 Z1757 114),(R u114 Z2586 114),Z3712⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1961 37),Z2806,(R (R Z3919 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4139,(R Z191 u76 76),(R Z191 u76 76)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2250,Z3231⟩,⟨(R Z559 u76 76),Z1559,Z2391,Z3505⟩,⟨Z894,Z1808,(R Z2641 u123 123),Z3784⟩,⟨Z1129,Z2011,Z2850,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4031,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1195,Z2050,Z2908⟩,⟨Z404,(R u92 (R Z1441 u76 76) 92),(R u101 Z2320 101),Z3294⟩,⟨Z709,Z1595,Z2428,Z3579⟩,⟨Z971,Z1867,Z2678,Z3858⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4064,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1229,(R (R Z2139 u41 41) u44 44),(R u58 (R u57 Z2956 57) 58)⟩,⟨Z465,Z1503,Z2353,Z3315⟩,⟨Z771,Z1656,Z2473,Z3658⟩,⟨Z1016,(R u101 Z1932 101),Z2769,Z3886⟩⟩,⟨⟨⟨Z151,Z4117,Z151,Z151⟩,(R u92 Z1317 92),(R (R Z2196 u41 41) u59 59),Z3188⟩,⟨Z512,Z1543,Z2374,Z3341⟩,⟨Z806,Z1770,(R (R u114 Z2592 114) u122 122),Z3722⟩,⟨(R u21 Z1081 21),(R u37 Z1972 37),Z2815,(R (R Z3925 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4162,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u92 Z1370 92),Z2255,(R (R Z3236 u59 59) u64 64)⟩,⟨Z651,Z1566,Z2401,Z3512⟩,⟨(R u114 Z925 114),(R Z1813 u97 97),(R Z2646 u123 123),Z3792⟩,⟨(R u21 Z1144 21),Z2022,(R Z2855 u117 117),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4035,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1201,Z2054,(R u121 Z2939 121)⟩,⟨(R u1 Z417 1),(R u85 Z1475 85),Z2330,Z3298⟩,⟨Z719,Z1599,Z2435,Z3614⟩,⟨Z981,(R u37 Z1873 37),Z2682,Z3863⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4070,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1233,Z2154,(R (R Z3099 u122 122) u123 123)⟩,⟨Z478,Z1514,Z2359,Z3319⟩,⟨Z775,(R (R Z1737 u33 33) u50 50),Z2484,Z3665⟩,⟨(R u92 Z1029 92),(R u101 Z1937 101),(R u114 Z2792 114),Z3900⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4123,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u92 Z1326 92),Z2201,Z3199⟩,⟨(R Z533 u12 12),Z1547,Z2380,Z3412⟩,⟨Z813,Z1785,(R (R Z2615 u49 49) u59 59),Z3756⟩,⟨(R u85 Z1103 85),(R u101 Z1987 101),(R Z2832 u53 53),(R (R Z3931 u12 12) u76 76)⟩⟩,⟨⟨⟨Z334,Z4166,Z334,Z334⟩,Z1378,Z2263,Z3245⟩,⟨(R Z666 u69 69),Z1579,Z2412,Z3522⟩,⟨(R Z930 u81 81),Z1825,Z2654,Z3820⟩,⟨(R u85 Z1158 85),Z2029,Z2862,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4041,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1216,(R u121 Z2093 121),(R u121 Z2943 121)⟩,⟨(R u65 Z441 65),(R u85 Z1484 85),Z2340,Z3303⟩,⟨Z724,Z1620,(R Z2457 u44 44),Z3618⟩,⟨(R Z985 u81 81),(R u101 Z1891 101),(R u114 Z2687 114),Z3874⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4077,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1274 121),(R Z2167 u122 122),(R u121 Z3143 121)⟩,⟨Z492,Z1525,Z2366,Z3325⟩,⟨Z781,Z1753,(R u121 (R u114 Z2516 114) 121),Z3680⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1957,(R u114 Z2797 114),Z3914⟩⟩,⟨⟨⟨Z180,Z4132,Z180,Z180⟩,Z1341,(R Z2219 u123 123),(R Z3207 u122 122)⟩,⟨Z555,Z1553,Z2387,Z3475⟩,⟨Z823,Z1798,Z2627,Z3761⟩,⟨(R u85 Z1108 85),(R u101 Z1997 101),Z2840,(R (R Z3938 u12 12) u76 76)⟩⟩,⟨⟨(R Z349 u69 69),(R u92 Z1422 92),(R Z2275 u76 76),(R Z3258 u123 123)⟩,⟨Z683,Z1584,Z2417,Z3563⟩,⟨Z945,(R Z1843 u44 44),Z2664,Z3825⟩,⟨(R u85 Z1168 85),Z2042,(R Z2883 u64 64),Z4017⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
