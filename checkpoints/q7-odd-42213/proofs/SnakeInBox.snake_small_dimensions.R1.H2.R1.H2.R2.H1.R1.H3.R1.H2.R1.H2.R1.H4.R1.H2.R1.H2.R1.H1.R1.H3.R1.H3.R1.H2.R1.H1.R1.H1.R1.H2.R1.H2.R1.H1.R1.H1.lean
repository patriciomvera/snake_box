import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2613318 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457321) (lf 57349) (lf 57349)) (node (lf 99517413499013) (lf 14362894422) (lf 99517413499013) (lf 99517413499013)) (lf 141300197744801) (lf 66527500755017)) (node (node (lf 1155085) (lf 3424615) (lf 1155085) (lf 1155085)) (node (lf 15906349229) (lf 138554572243056) (lf 15906349229) (lf 15906349229)) (lf 15906480325) (lf 8855513644349823500462)) (node (node (lf 1237015) (lf 10469269532) (lf 1237015) (lf 1237015)) (lf 12282388627) (lf 8120885333) (lf 8523800663)) (node (node (lf 18144022454295) (lf 17046986878) (lf 18144022454295) (lf 18144022454295)) (lf 139100906021021) (lf 123710025162911) (lf 141304358772929))) (node (node (node (lf 1409359877) (lf 3359031) (lf 1409359877) (lf 1409359877)) (node (lf 127005338443943) (lf 14362001480) (lf 127005338443943) (lf 127005338443943)) (lf 1728707) (lf 16175145129)) (node (node (lf 96217938927759) (lf 3441009) (lf 96217938927759) (lf 96217938927759)) (lf 12819226791) (lf 14966972615) (lf 9445818464107210014896)) (node (node (lf 14429905047) (lf 10603487262) (lf 14429905047) (lf 14429905047)) (lf 1499191) (lf 14967070875) (lf 8523833435)) (node (node (lf 53328528793629) (lf 139649252048936) (lf 53328528793629) (lf 53328528793629)) (lf 9298023808193998979228) (lf 53332555735073) (lf 3227907))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13221798021) (lf 13221798021)) (node (lf 10920940892388331929608) (lf 16912449620) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 127007486173319) (lf 13429734148749316948012)) (node (node (lf 7674638256168252833928) (lf 3219847) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446953) (lf 62127843385361) (lf 811059)) (node (node (lf 1269787) (lf 139648580960286) (lf 1269787) (lf 1269787)) (lf 12819341499) (lf 68725718556749) (lf 141304224768189)) (node (node (lf 123705863954577) (lf 105565330604086) (lf 123705863954577) (lf 123705863954577)) (lf 69823216607263) (lf 13060772241828601151522) (lf 3244303))) (node (node (node (lf 13355901063) (lf 3211609) (lf 13355901063) (lf 13355901063)) (node (lf 1532079) (lf 139653010145376) (lf 1532079) (lf 1532079)) (lf 1794255) (lf 62129856897071)) (node (node (lf 46731190509587) (lf 9663963152) (lf 46731190509587) (lf 46731190509587)) (lf 132504104607913) (lf 6241820693) (lf 8121131093)) (node (node (lf 1286173) (lf 14362001443) (lf 1286173) (lf 1286173)) (lf 35738221977629) (lf 69825498701915) (lf 115457101795695841518534718)) (node (node (lf 811043) (lf 12885491776) (lf 811043) (lf 811043)) (lf 140200551768223) (lf 108203214755541699262988326) (lf 3522845)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195179) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6641602578041397330052) (lf 15436636262) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 869299194305052832) (lf 66528037642281)) (node (node (lf 9887797121270329483268) (lf 3260777) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 4228259887) (lf 139654889193596) (lf 4228259887) (lf 4228259887)) (lf 15906480269) (lf 62129856946225)) (node (node (lf 47830836371463) (lf 105563585773596) (lf 47830836371463) (lf 47830836371463)) (lf 11363464594523139899412) (lf 8120967253) (lf 7986667575)) (node (node (lf 86441664369572614550798358) (lf 11274838056) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115557073053) (lf 140202699612375) (lf 141304224686305))) (node (node (node (lf 2483200005) (lf 3522871) (lf 2483200005) (lf 2483200005)) (node (lf 127005875364007) (lf 1925192) (lf 127005875364007) (lf 127005875364007)) (lf 46734143692805) (lf 893035)) (node (node (lf 927837190414786694) (lf 3359091) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040583343) (lf 14966972559) (lf 9445818463007429755056)) (node (node (lf 118208171532423) (lf 100066161770526) (lf 118208171532423) (lf 118208171532423)) (lf 11437512780695877238806) (lf 1810525) (lf 16980598971)) (node (node (lf 35736342732817) (lf 13087703092) (lf 35736342732817) (lf 35736342732817)) (lf 69823350956091) (lf 123710025113761) (lf 3318163))) (node (node (node (lf 2617368583) (lf 3490121) (lf 2617368583) (lf 2617368583)) (node (lf 1044931881915957412) (lf 14362173526) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 4899528773) (lf 16175177901)) (node (node (lf 82814444134824463330082835) (lf 3441021) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 97318524493969) (lf 132506252353741) (lf 2007267)) (node (node (lf 32437673615379) (lf 12080930868) (lf 32437673615379) (lf 32437673615379)) (lf 16845889723) (lf 105180088500219139439820828) (lf 9445872513900345131196)) (node (node (lf 15100813469) (lf 12214501430) (lf 15100813469) (lf 15100813469)) (lf 106115691372719) (lf 1099008067021586596) (lf 3178773))) (node (node (node (lf 40134925950983) (lf 3391835) (lf 40134925950983) (lf 40134925950983)) (node (lf 3288703013) (lf 136354877866086) (lf 3288703013) (lf 3288703013)) (lf 1679437) (lf 69826438291503)) (node (node (lf 46732801187861) (lf 105562780467216) (lf 46732801187861) (lf 46732801187861)) (lf 8855234388183685070992) (lf 5839052823) (lf 7852433461)) (node (node (lf 85837127663781805736280076) (lf 15435874339) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 68723839311901) (lf 69825498701855) (lf 1153061709118423230)) (node (node (lf 1859747) (lf 126456722931776) (lf 1859747) (lf 1859747)) (lf 9371810785588751483038) (lf 128108608413863) (lf 3293473)))) (node (node (node (node (lf 1597573) (lf 3326251) (lf 1597573) (lf 1597573)) (node (lf 30239321546759) (lf 16107724912) (lf 30239321546759) (lf 30239321546759)) (lf 1153027620231053472) (lf 13282196226605859799080)) (node (node (lf 95118293082253) (lf 3342701) (lf 95118293082253) (lf 95118293082253)) (lf 7449468967) (lf 6375989319) (lf 13577312605488510992432)) (node (node (lf 10671546515) (lf 117658213859356) (lf 10671546515) (lf 10671546515)) (lf 11363716799950764670996) (lf 1549304248285167688) (lf 140754200461544)) (node (node (lf 7010483411371519295630) (lf 117659019165736) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 139100905971885) (lf 122609976598687) (lf 141303956250817))) (node (node (node (lf 10000343173) (lf 3277117) (lf 10000343173) (lf 10000343173)) (node (lf 8486322021408760414342) (lf 17046683720) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 56630151028807) (lf 1941739)) (node (node (lf 82209907429036952849055752) (lf 3375481) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35737416622121) (lf 62127843434569) (lf 958515)) (node (node (lf 10805764245) (lf 10603888670) (lf 10805764245) (lf 10805764245)) (lf 104465887019174) (lf 51133398294557) (lf 9372081034554964132026)) (node (node (lf 10625756950164884652048) (lf 123157382692916) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 69823350956079) (lf 141302345375905) (lf 3416479))) (node (node (node (lf 4765048839) (lf 3260747) (lf 4765048839) (lf 4765048839)) (node (lf 1044931881915941000) (lf 138552827412566) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 5436416009) (lf 16980484301)) (node (node (lf 14161191059) (lf 3359103) (lf 14161191059) (lf 14161191059)) (lf 132503030849681) (lf 1080978823360118928) (lf 2056403)) (node (node (lf 120407194837147) (lf 12886237248) (lf 120407194837147) (lf 120407194837147)) (lf 1548349) (lf 139103053766813) (lf 9445872510601273245884)) (node (node (lf 15100813457) (lf 12214689846) (lf 15100813457) (lf 15100813457)) (lf 140200686117039) (lf 1099008067021340836) (lf 3277079))) (node (node (node (lf 9731907719) (lf 3318163) (lf 9731907719) (lf 9731907719)) (node (lf 7315365933) (lf 16108052592) (lf 7315365933) (lf 7315365933)) (lf 7315497029) (lf 132507192058031)) (node (node (lf 10537312403) (lf 117657408552976) (lf 10537312403) (lf 10537312403)) (lf 3959857203) (lf 122609976533143) (lf 2072821)) (node (node (lf 121508719730843) (lf 1925283) (lf 121508719730843) (lf 121508719730843)) (lf 68723570745373) (lf 69825364418591) (lf 141304359002353)) (node (node (lf 29139809902597) (lf 136352327729216) (lf 29139809902597) (lf 29139809902597)) (lf 11806208975238779502624) (lf 1071984270166999206) (lf 3260709)))) (node (node (node (node (lf 1335443) (lf 3424565) (lf 1335443) (lf 1335443)) (node (lf 56628540137479) (lf 16913031292) (lf 56628540137479) (lf 56628540137479)) (lf 680003) (lf 136905372803303)) (node (node (lf 918828892453707908) (lf 3285391) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702695) (lf 14027448519) (lf 13577312604388730732592)) (node (node (lf 12282224791) (lf 131951865233436) (lf 12282224791) (lf 12282224791)) (lf 1098981675319574676) (lf 104576584825608357357961242) (lf 2056315)) (node (node (lf 8191210140077751713934) (lf 15771959336) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 9298023808194401697964) (lf 9371950412022486253726) (lf 9482770506746634698944))) (node (node (node (lf 11074117765) (lf 3440961) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128487) (lf 876628) (lf 57727649128487) (lf 57727649128487)) (lf 98530627489893313900199942) (lf 1941613)) (node (node (lf 7674566190327676371080) (lf 3473785) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 26941055115281) (lf 62128917192781) (lf 1007715)) (node (node (lf 10738647188) (lf 10604077086) (lf 10738647188) (lf 10738647188)) (lf 855784546461073558) (lf 53332555767837) (lf 14020088513050675347516)) (node (node (lf 10805829777) (lf 131953475846196) (lf 10805829777) (lf 10805829777)) (lf 69823216705567) (lf 9445746397716005126304) (lf 3178761))) (node (node (node (lf 13355786375) (lf 3490133) (lf 13355786375) (lf 13355786375)) (node (lf 1433773) (lf 15772418144) (lf 1433773) (lf 1433773)) (lf 1679555) (lf 9298240007368015970476)) (node (node (lf 14161240211) (lf 3473791) (lf 14161240211) (lf 14161240211)) (lf 106114751766673) (lf 14430134419) (lf 1728691)) (node (node (lf 981871590655615122) (lf 589859) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064504349) (lf 139103053652125) (lf 14093884496544902529086)) (node (node (lf 1335331) (lf 138550679928886) (lf 1335331) (lf 1335331)) (lf 140200551866527) (lf 61029808136231) (lf 3277083))) (node (node (node (lf 92918464454789) (lf 3514795) (lf 92918464454789) (lf 92918464454789)) (node (lf 15906250925) (lf 16913358972) (lf 15906250925) (lf 15906250925)) (lf 14027432133) (lf 140203773452463)) (node (node (lf 12147990677) (lf 136349106503696) (lf 12147990677) (lf 12147990677)) (lf 12282405043) (lf 122060220711062) (lf 8121147495)) (node (node (lf 8117414157133615939732) (lf 16644333688) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557187741) (lf 140202833862875) (lf 141304358969569)) (node (node (lf 11611218085) (lf 1597512) (lf 11611218085) (lf 11611218085)) (lf 1441187619047604256) (lf 1908841) (lf 3309863))))) (node (node (node (node (node (lf 155653) (lf 3506473) (lf 155653) (lf 155653)) (node (lf 12148121765) (lf 15033172035) (lf 12148121765) (lf 12148121765)) (lf 141300197728433) (lf 66527500754985)) (node (node (lf 24740957921293) (lf 3457383) (lf 24740957921293) (lf 24740957921293)) (node (lf 15906218125) (lf 139654083887216) (lf 15906218125) (lf 15906218125)) (lf 13758931085) (lf 9372026984762365821102)) (node (node (lf 30238650327059) (lf 10940022812) (lf 30238650327059) (lf 30238650327059)) (lf 12550824083) (lf 6510272585) (lf 8523800631)) (node (node (lf 52229017165851) (lf 98967321215016) (lf 52229017165851) (lf 52229017165851)) (lf 106115557138605) (lf 140202833862863) (lf 141304224751857))) (node (node (node (lf 2483101701) (lf 3408183) (lf 2483101701) (lf 2483101701)) (node (lf 100616656707719) (lf 15033172040) (lf 100616656707719) (lf 100616656707719)) (lf 1859779) (lf 16712016041)) (node (node (lf 113810124972175) (lf 3457393) (lf 113810124972175) (lf 113810124972175)) (lf 11745419407) (lf 16040714439) (lf 8892402629997261095088)) (node (node (lf 118208171532435) (lf 10940039198) (lf 118208171532435) (lf 118208171532435)) (lf 11437260579116744491030) (lf 14698569883) (lf 8523833403)) (node (node (lf 35736342749201) (lf 100067638165556) (lf 35736342749201) (lf 35736342749201)) (lf 1564735) (lf 12986944728738600452128) (lf 3252619))) (node (node (node (lf 1105927) (lf 3293511) (lf 1105927) (lf 1105927)) (node (lf 10920940892388331913224) (lf 17046683732) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 127008023044231) (lf 13429788191944845393964)) (node (node (lf 1204243) (lf 3375485) (lf 1204243) (lf 1204243)) (lf 62125695639569) (lf 62128917192721) (lf 679987)) (node (node (lf 17044376608787) (lf 11274616867) (lf 17044376608787) (lf 17044376608787)) (lf 12685107355) (lf 51132995575837) (lf 139105067180221)) (node (node (lf 123708011454623) (lf 12214362166) (lf 123708011454623) (lf 123708011454623)) (lf 106115691405495) (lf 1892579) (lf 3457297))) (node (node (node (lf 13356032135) (lf 3227993) (lf 13356032135) (lf 13356032135)) (node (lf 1925295) (lf 15435915366) (lf 1925295) (lf 1925295)) (lf 1925327) (lf 69826572574799)) (node (node (lf 46732801122323) (lf 10939924496) (lf 46732801122323) (lf 46732801122323)) (lf 132503030800529) (lf 102762974726246480931749908) (lf 8121131061)) (node (node (lf 51129237069845) (lf 14362632278) (lf 51129237069845) (lf 51129237069845)) (lf 68723839311925) (lf 69825498701911) (lf 141304358756543)) (node (node (lf 1351843) (lf 12885590080) (lf 1351843) (lf 1351843)) (lf 7084410014100092207262) (lf 108203214782563847118569510) (lf 3359007)))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 1597547) (lf 1368103) (lf 1368103)) (lf 1153027620231151792) (lf 62129453998121)) (node (node (lf 9887797121271134789636) (lf 3309929) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7449485359) (lf 1695823) (lf 62129856913457)) (node (node (lf 47832447049751) (lf 13087506460) (lf 47832447049751) (lf 47832447049751)) (lf 11363716799950764785700) (lf 8120868937) (lf 2039929)) (node (node (lf 86441664369572614550798350) (lf 13087604776) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 139101174472877) (lf 122610245099679) (lf 141304224686273))) (node (node (node (lf 4630814725) (lf 3359035) (lf 4630814725) (lf 4630814725)) (node (lf 127005875298439) (lf 16107044936) (lf 127005875298439) (lf 127005875298439)) (lf 13758931077) (lf 909419)) (node (node (lf 927837191354310790) (lf 3391859) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040452239) (lf 16040714383) (lf 974965)) (node (node (lf 118209782210711) (lf 105563719991326) (lf 118209782210711) (lf 118209782210711)) (lf 11437512784544503480342) (lf 53332555817045) (lf 17114816731)) (node (node (lf 53328528777233) (lf 12080185396) (lf 53328528777233) (lf 53328528777233)) (lf 35738356211759) (lf 141302345490593) (lf 3326211))) (node (node (node (lf 4764852231) (lf 3162443) (lf 4764852231) (lf 4764852231)) (node (lf 8560081976655523119240) (lf 15772336214) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5436416071) (lf 139104396091597)) (node (node (lf 10134659219) (lf 3473789) (lf 10134659219) (lf 10134659219)) (lf 132503030849705) (lf 123709085556881) (lf 2007251)) (node (node (lf 10404369013426366930962) (lf 12214255651) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12550824091) (lf 105181121531399715726917660) (lf 9445872513900345000124)) (node (node (lf 123705863938193) (lf 117659958689846) (lf 123705863938193) (lf 123705863938193)) (lf 106115691372703) (lf 1062977070576468132) (lf 3227925))) (node (node (node (lf 40134925950981) (lf 3178845) (lf 40134925950981) (lf 40134925950981)) (node (lf 7315267629) (lf 138553901154406) (lf 7315267629) (lf 7315267629)) (lf 6241787981) (lf 110620845065368920025317422)) (node (node (lf 46732801122309) (lf 13087408144) (lf 46732801122309) (lf 46732801122309)) (lf 8855301943827497320592) (lf 52232641372183) (lf 16980582645)) (node (node (lf 85837127663781805736230924) (lf 15436374118) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 33538661785629) (lf 69825364451415) (lf 1153061708313116862)) (node (node (lf 1351717) (lf 12885778496) (lf 1351717) (lf 1351717)) (lf 9371810785588483047582) (lf 127008828350631) (lf 3178789)))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 16643981379) (lf 56628540153895) (lf 56628540153895)) (lf 1153027620096835744) (lf 16175145191)) (node (node (lf 112710479126669) (lf 3162479) (lf 112710479126669) (lf 112710479126669)) (lf 4228243471) (lf 7449731143) (lf 111225344864161882050265136)) (node (node (lf 12282159251) (lf 123155772080156) (lf 12282159251) (lf 12282159251)) (lf 103915996995749) (lf 1794139) (lf 17181909236)) (node (node (lf 8191075032088930599054) (lf 123156577386536) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 139100905971869) (lf 140202699579551) (lf 141303956119745))) (node (node (node (lf 11074084997) (lf 3350935) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 14362001492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 56630687899719) (lf 1958123)) (node (node (lf 79724190736521) (lf 3408249) (lf 79724190736521) (lf 79724190736521)) (lf 62125695688745) (lf 62128917192783) (lf 1007735)) (node (node (lf 10134659209) (lf 117658348077086) (lf 10134659209) (lf 10134659209)) (lf 104465887019158) (lf 68725718605853) (lf 2072701)) (node (node (lf 10805829789) (lf 126455917625396) (lf 10805829789) (lf 10805829789)) (lf 69823350956063) (lf 1153045214564942032) (lf 3514795))) (node (node (node (lf 9597689991) (lf 3293515) (lf 9597689991) (lf 9597689991)) (node (lf 385069) (lf 139652339056726) (lf 385069) (lf 385069)) (lf 99135754491495030974873608) (lf 16980484269)) (node (node (lf 10403111059) (lf 3383707) (lf 10403111059) (lf 10403111059)) (lf 106114751766697) (lf 1728595) (lf 2056371)) (node (node (lf 102814874558611) (lf 1597475) (lf 102814874558611) (lf 102814874558611)) (lf 35738222026805) (lf 139103322218701) (lf 2089087)) (node (node (lf 15101075617) (lf 15772074038) (lf 15101075617) (lf 15101075617)) (lf 140200686117023) (lf 1892455) (lf 3293463))) (node (node (node (lf 92918464454791) (lf 3375457) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879686309) (lf 16643981419) (lf 11879686309) (lf 11879686309)) (lf 5167947789) (lf 140203907735759)) (node (node (lf 12147925139) (lf 123154966773776) (lf 12147925139) (lf 12147925139)) (lf 3557187603) (lf 122060220809414) (lf 16980549813)) (node (node (lf 121506572181645) (lf 16107044899) (lf 121506572181645) (lf 121506572181645)) (lf 95509714830349899919622172) (lf 69825364353055) (lf 141304359002337)) (node (node (lf 10773096719422698307588) (lf 138551351017536) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 1441187619047702576) (lf 1044962122311188646) (lf 3309861)))) (node (node (node (node (lf 1597587) (lf 3473717) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 17046683715) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 811075) (lf 132506789404841)) (node (node (lf 43432789811215) (lf 3342703) (lf 43432789811215) (lf 43432789811215)) (lf 12819243183) (lf 14966989007) (lf 141303419363565)) (node (node (lf 14429708439) (lf 136349911810076) (lf 14429708439) (lf 14429708439)) (lf 1098977826827436180) (lf 14967087323) (lf 8523849851)) (node (node (lf 1318945) (lf 131952670539816) (lf 1318945) (lf 1318945)) (lf 9298023808194401697948) (lf 1843297) (lf 3162371))) (node (node (node (lf 13221601413) (lf 3473729) (lf 13221601413) (lf 13221601413)) (node (lf 10920688686960707141640) (lf 1925204) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 98531217821735768159698950) (lf 68727060930637)) (node (node (lf 7674638247921714299016) (lf 3506553) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62125695672361) (lf 53331750395921) (lf 1007699)) (node (node (lf 10067542152) (lf 131951999451166) (lf 10067542152) (lf 10067542152)) (lf 4228358203) (lf 68725987057741) (lf 14020088513050675216444)) (node (node (lf 12953329823) (lf 136351522422836) (lf 12953329823) (lf 12953329823)) (lf 34638307647519) (lf 1153045214564843680) (lf 3211529))) (node (node (node (lf 11208351879) (lf 3359063) (lf 11208351879) (lf 11208351879)) (node (lf 1417379) (lf 131956428636256) (lf 1417379) (lf 1417379)) (lf 1794253) (lf 1957999)) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607917) (lf 14698569875) (lf 1126034062429536434)) (node (node (lf 981886983952629915) (lf 1335368) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723570860085) (lf 1008927827197264028) (lf 14093884496544902398014)) (node (node (lf 303139) (lf 139650191573046) (lf 303139) (lf 303139)) (lf 105015642808479) (lf 108203214782563847118798918) (lf 3326235))) (node (node (node (lf 11342520453) (lf 3228003) (lf 11342520453) (lf 11342520453)) (node (lf 12684992677) (lf 17046683755) (lf 12684992677) (lf 12684992677)) (lf 14832771277) (lf 131407143362735)) (node (node (lf 12147925125) (lf 138548129792016) (lf 12147925125) (lf 12147925125)) (lf 12550840499) (lf 999917328870719638) (lf 8121147479)) (node (node (lf 8117414157133615939724) (lf 16912449571) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139101174472891) (lf 123710025195679) (lf 141304358969537)) (node (node (lf 99517145063557) (lf 688195) (lf 99517145063557) (lf 99517145063557)) (lf 1441187618913386528) (lf 66528037642343) (lf 3375401))))) (node (node (node (node (node (lf 286725) (lf 3522857) (lf 286725) (lf 286725)) (node (lf 11611185285) (lf 15033983072) (lf 11611185285) (lf 11611185285)) (lf 141300197728417) (lf 57731273269289)) (node (node (lf 42333143965709) (lf 3539303) (lf 42333143965709) (lf 42333143965709)) (node (lf 1433647) (lf 138555109113976) (lf 1433647) (lf 1433647)) (lf 15906611405) (lf 9372022478413690945710)) (node (node (lf 47832446984211) (lf 92369446043676) (lf 47832446984211) (lf 47832446984211)) (lf 6863008549520194945170) (lf 8120885321) (lf 7986798679)) (node (node (lf 52229017165847) (lf 100066832859176) (lf 52229017165847) (lf 52229017165847)) (lf 106115557138589) (lf 123710025097375) (lf 141304224751841))) (node (node (node (lf 4630585349) (lf 3424567) (lf 4630585349) (lf 4630585349)) (node (lf 127005875314855) (lf 15435874376) (lf 127005875314855) (lf 127005875314855)) (lf 1613893) (lf 136905372803241)) (node (node (lf 113811198713999) (lf 3482023) (lf 113811198713999) (lf 113811198713999)) (lf 16040452263) (lf 13893165199) (lf 9445818464107209818288)) (node (node (lf 118209782145171) (lf 92369580261406) (lf 118209782145171) (lf 118209782145171)) (lf 11437512784544503578662) (lf 16846119067) (lf 17114833147)) (node (node (lf 53328528793617) (lf 105565196386356) (lf 53328528793617) (lf 53328528793617)) (lf 35738356244535) (lf 141302345490653) (lf 3260675))) (node (node (node (lf 1543577607) (lf 3342663) (lf 1543577607) (lf 1543577607)) (node (lf 128104447402121) (lf 123159664394326) (lf 128104447402121) (lf 128104447402121)) (lf 963883583311200390) (lf 16980517101)) (node (node (lf 1543675923) (lf 3391869) (lf 1543675923) (lf 1543675923)) (lf 62126769446929) (lf 132506252353743) (lf 111830139851395718072385586)) (node (node (lf 32437673631771) (lf 11275624488) (lf 32437673631771) (lf 32437673631771)) (lf 16845873339) (lf 68725718556701) (lf 141304224653501)) (node (node (lf 10805813393) (lf 13087719478) (lf 10805813393) (lf 10805813393)) (lf 106115691405471) (lf 15906709669) (lf 3490065))) (node (node (node (lf 7305658333200028598407) (lf 3277145) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1532067) (lf 15772467302) (lf 1532067) (lf 1532067)) (lf 1794243) (lf 69826572574767)) (node (node (lf 29139004465157) (lf 92368640737296) (lf 29139004465157) (lf 29139004465157)) (lf 7084346957107568115856) (lf 1761367) (lf 8389566549)) (node (node (lf 51129505521685) (lf 15033172003) (lf 51129505521685) (lf 51129505521685)) (lf 35738221912093) (lf 53332690001951) (lf 1153061709118554334)) (node (node (lf 1368227) (lf 117660629778496) (lf 1368227) (lf 1368227)) (lf 9371810785588751548590) (lf 108203214782563297027211302) (lf 3522847)))) (node (node (node (node (lf 1204357) (lf 3260715) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 1925315) (lf 30239724216359) (lf 30239724216359)) (lf 1153027620231151776) (lf 66527500509225)) (node (node (lf 86321394720901) (lf 3178861) (lf 86321394720901) (lf 86321394720901)) (lf 4228243495) (lf 6376005711) (lf 62129722499121)) (node (node (lf 47832446984199) (lf 10469572636) (lf 47832446984199) (lf 47832446984199)) (lf 11363716799950764785684) (lf 8120967241) (lf 1693419988264583272)) (node (node (lf 86441664369572614550765582) (lf 11274879016) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 139101174472861) (lf 140202699612319) (lf 141304224555201))) (node (node (node (lf 78582687194285503361908741) (lf 3391803) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 6715398561535624495238) (lf 16643981384) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 112163408068740) (lf 876643)) (node (node (lf 1187857) (lf 3539315) (lf 1187857) (lf 1187857)) (lf 8781505959783715618958) (lf 8781650092566125265038) (lf 1007733)) (node (node (lf 118209782145159) (lf 13087522846) (lf 118209782145159) (lf 118209782145159)) (lf 93696104730988573316399126) (lf 68725987057755) (lf 17114816699)) (node (node (lf 53330676293661) (lf 12080283700) (lf 53330676293661) (lf 53330676293661)) (lf 35738356211743) (lf 141302345474257) (lf 3350935))) (node (node (node (lf 2617434119) (lf 3195211) (lf 2617434119) (lf 2617434119)) (node (lf 1044928033423917192) (lf 131955757547606) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 4899528713) (lf 139104396091565)) (node (node (lf 10403094675) (lf 3506557) (lf 10403094675) (lf 10403094675)) (lf 106114751783057) (lf 132505178579089) (lf 2007219)) (node (node (lf 87421711769747) (lf 12215148598) (lf 87421711769747) (lf 87421711769747)) (lf 16845856923) (lf 139103322218715) (lf 9445872513899808129212)) (node (node (lf 123708011454621) (lf 123157516910646) (lf 123708011454621) (lf 123708011454621)) (lf 140200686117047) (lf 1099005867595432100) (lf 3326229))) (node (node (node (lf 40134926016521) (lf 3277149) (lf 40134926016521) (lf 40134926016521)) (node (lf 4094009381) (lf 139653412798566) (lf 4094009381) (lf 4094009381)) (lf 7315529805) (lf 140203907735783)) (node (node (lf 10182836931262867980292) (lf 9664266256) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1466419) (lf 103367511432038389123694614) (lf 2040053)) (node (node (lf 86322065875085) (lf 1925155) (lf 86322065875085) (lf 86322065875085)) (lf 68723570810925) (lf 69825364451359) (lf 1148555359906676926)) (node (node (lf 29140078370853) (lf 15772155968) (lf 29140078370853) (lf 29140078370853)) (lf 9371806279240076607646) (lf 131407143297191) (lf 3195173)))) (node (node (node (node (lf 1335431) (lf 3375413) (lf 1335431) (lf 1335431)) (node (lf 56627600613383) (lf 16644595832) (lf 56627600613383) (lf 56627600613383)) (lf 565315) (lf 16712016103)) (node (node (lf 112711552868493) (lf 3211631) (lf 112711552868493) (lf 112711552868493)) (lf 7449468943) (lf 7449862223) (lf 13577312605488510795824)) (node (node (lf 14429642899) (lf 126454307012636) (lf 14429642899) (lf 14429642899)) (lf 846776247694688404) (lf 6376104027) (lf 16712106216)) (node (node (lf 8191210140627843104918) (lf 126455112319016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100905906333) (lf 140202699514015) (lf 141303419248833))) (node (node (node (lf 13221568645) (lf 3375425) (lf 13221568645) (lf 13221568645)) (node (lf 1384489) (lf 15033172052) (lf 1384489) (lf 1384489)) (lf 56629748359175) (lf 1925347)) (node (node (lf 114908697059465) (lf 3424633) (lf 114908697059465) (lf 114908697059465)) (lf 62126769446959) (lf 53331750395977) (lf 974931)) (node (node (lf 87970997764232) (lf 123155906297886) (lf 87970997764232) (lf 87970997764232)) (lf 100617260679318) (lf 53332555767885) (lf 68726792364093)) (node (node (lf 106113677910173) (lf 12080472116) (lf 106113677910173) (lf 106113677910173)) (lf 34638576148511) (lf 1013431976714698912) (lf 3547567))) (node (node (node (lf 10134560903) (lf 3342667) (lf 10134560903) (lf 10134560903)) (node (lf 368675) (lf 126458870415456) (lf 368675) (lf 368675)) (lf 12175328519692063703106) (lf 15906480301)) (node (node (lf 14161207443) (lf 3408255) (lf 14161207443) (lf 14161207443)) (lf 97318390276241) (lf 5704933395) (lf 1859795)) (node (node (lf 120407060603027) (lf 1335363) (lf 120407060603027) (lf 120407060603027)) (lf 35738222026781) (lf 123709890863261) (lf 69826438225983)) (node (node (lf 123708011454609) (lf 131953610063926) (lf 123708011454609) (lf 123708011454609)) (lf 105015911309471) (lf 61029942616103) (lf 3162395))) (node (node (node (lf 11342520455) (lf 3408225) (lf 11342520455) (lf 11342520455)) (node (lf 12685025453) (lf 16644923512) (lf 12685025453) (lf 12685025453)) (lf 7315628109) (lf 140203907735727)) (node (node (lf 99516339626131) (lf 126453501706256) (lf 99516339626131) (lf 99516339626131)) (lf 3959873587) (lf 122060220809366) (lf 2007221)) (node (node (lf 6936696433977169445004) (lf 16107462768) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 95509714816837451367415836) (lf 105784551419033653416149022) (lf 141304359002305)) (node (node (lf 10773132750418740527108) (lf 139650862661696) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1441187619047702560) (lf 1071984270166769830) (lf 3211559)))) (node (node (node (node (lf 873787397950718084) (lf 3506485) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811084653856798556166) (lf 17047249022) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1614019) (lf 136904835915945)) (node (node (lf 9961593105863934074886) (lf 3375473) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11879702671) (lf 16040730831) (lf 141303419347153)) (node (node (lf 12282159239) (lf 138548935098396) (lf 12282159239) (lf 12282159239)) (lf 9002857884217955877012) (lf 14832853147) (lf 8389615707)) (node (node (lf 18144022470673) (lf 136350717116456) (lf 18144022470673) (lf 18144022470673)) (lf 9298023808194401632412) (lf 53332690051153) (lf 3187075))) (node (node (node (lf 11074183301) (lf 3506497) (lf 11074183301) (lf 11074183301)) (node (lf 10920940892388331929636) (lf 16107044948) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 127008023109831) (lf 68727060930605)) (node (node (lf 7674638256168252850316) (lf 3539321) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62126769446957) (lf 62128917192777) (lf 1007667)) (node (node (lf 10738647176) (lf 136350046027806) (lf 10738647176) (lf 10738647176)) (lf 4228341787) (lf 53332555702301) (lf 14020088513050138345532)) (node (node (lf 15100813471) (lf 138550545711156) (lf 15100813471) (lf 15100813471)) (lf 69823216672815) (lf 1153045214430625952) (lf 3244301))) (node (node (node (lf 13355835527) (lf 3424599) (lf 13355835527) (lf 13355835527)) (node (lf 1532077) (lf 136354475212896) (lf 1532077) (lf 1532077)) (lf 1925325) (lf 69826572574823)) (node (node (lf 1220629) (lf 85771570872336) (lf 1220629) (lf 1220629)) (lf 132503030833297) (lf 981902380672499858) (lf 2007157)) (node (node (lf 981886983818403986) (lf 688163) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723570860061) (lf 1135028616763637916) (lf 14093884496544365527102)) (node (node (lf 319523) (lf 12885450816) (lf 319523) (lf 319523)) (lf 140200551833775) (lf 108203214782563847118798886) (lf 3391773))) (node (node (node (lf 11342585993) (lf 3342691) (lf 11342585993) (lf 11342585993)) (node (lf 11611185293) (lf 17047576702) (lf 11611185293) (lf 11611185293)) (lf 15906513101) (lf 140203773255855)) (node (node (lf 99516339626117) (lf 139647641436176) (lf 99516339626117) (lf 99516339626117)) (lf 12148170899) (lf 6510272597) (lf 8121147447)) (node (node (lf 8117414157133615890572) (lf 16912769148) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 103916399665309) (lf 123710025162959) (lf 141304358904033)) (node (node (lf 12148088997) (lf 1597524) (lf 12148088997) (lf 12148088997)) (lf 106115691421873) (lf 62129454243913) (lf 3408169))))) (node (node (node (node (node (lf 286739) (lf 3162411) (lf 286739) (lf 286739)) (node (lf 12148056197) (lf 15435874371) (lf 12148056197) (lf 12148056197)) (lf 141300197630113) (lf 66528037642313)) (node (node (lf 24740957888517) (lf 3178857) (lf 24740957888517) (lf 24740957888517)) (node (lf 3288719399) (lf 139654620758136) (lf 3288719399) (lf 3288719399)) (lf 14832738445) (lf 1974385)) (node (node (lf 30238650327047) (lf 100066027552796) (lf 30238650327047) (lf 30238650327047)) (lf 1482805) (lf 6510256201) (lf 7986798647)) (node (node (lf 52228882882575) (lf 105564391079976) (lf 52228882882575) (lf 52228882882575)) (lf 139101174472885) (lf 140202833862815) (lf 141304224751809))) (node (node (node (lf 4630618117) (lf 3473719) (lf 4630618117) (lf 4630618117)) (node (lf 100617059360903) (lf 876616) (lf 100617059360903) (lf 100617059360903)) (lf 46734412161093) (lf 1117024664621465768)) (node (node (lf 783713206245908614) (lf 3539313) (lf 783713206245908614) (lf 783713206245908614)) (lf 12819226767) (lf 16040845519) (lf 9445818464106941382832)) (node (node (lf 100615985488007) (lf 98966650126366) (lf 100615985488007) (lf 100615985488007)) (lf 11437512784544503578646) (lf 9224371956933029675162) (lf 16980599003)) (node (node (lf 53330676293663) (lf 12080144436) (lf 53330676293663) (lf 53330676293663)) (lf 35738356244511) (lf 141302345490641) (lf 3293443))) (node (node (node (lf 1543626759) (lf 3424585) (lf 1543626759) (lf 1543626759)) (node (lf 792726454291169416) (lf 126458199326806) (lf 792726454291169416) (lf 792726454291169416)) (lf 1035941177349128326) (lf 16175177933)) (node (node (lf 1812111379) (lf 3416479) (lf 1812111379) (lf 1812111379)) (lf 106114751783081) (lf 123709085573265) (lf 2056437)) (node (node (lf 50029859676187) (lf 12080021539) (lf 50029859676187) (lf 50029859676187)) (lf 12819325083) (lf 68725718491165) (lf 9445872513900345131228)) (node (node (lf 12953329821) (lf 12214403126) (lf 12953329821) (lf 12953329821)) (lf 140200686117051) (lf 1099008067021586628) (lf 3522835))) (node (node (node (lf 1122313) (lf 3342681) (lf 1122313) (lf 1122313)) (node (lf 1053944579064430754) (lf 131956831289446) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 1053962173398220994) (lf 69826438291535)) (node (node (lf 46731190509573) (lf 100065222246416) (lf 46731190509573) (lf 46731190509573)) (lf 8855301943827497320616) (lf 6376054807) (lf 8389566517)) (node (node (lf 85837127663781805736280084) (lf 15033720928) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723839311917) (lf 69825498701903) (lf 1153061709118554302)) (node (node (lf 1466531) (lf 123158187999296) (lf 1466531) (lf 1466531)) (lf 9371810785588751548574) (lf 131407277777063) (lf 3211553)))) (node (node (node (node (lf 1335429) (lf 3309867) (lf 1335429) (lf 1335429)) (node (lf 56628003282983) (lf 16107044931) (lf 56628003282983) (lf 56628003282983)) (lf 9445602264933595480224) (lf 13282196226605860044872)) (node (node (lf 95117487743109) (lf 3309933) (lf 95117487743109) (lf 95117487743109)) (lf 3154436111) (lf 7449747535) (lf 13577312605488510992464)) (node (node (lf 10256777031044682629126) (lf 10469670940) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 11363716796102272647188) (lf 1549291054145634376) (lf 140754200461544)) (node (node (lf 122608365609119) (lf 11274977320) (lf 122608365609119) (lf 122608365609119)) (lf 103915996946589) (lf 140202699579599) (lf 141303956250849))) (node (node (node (lf 9463472261) (lf 3522875) (lf 9463472261) (lf 9463472261)) (node (lf 8486285992611741450374) (lf 16912449608) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1630279) (lf 1007723)) (node (node (lf 82209907429036952849072136) (lf 3252619) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1450033) (lf 1712209) (lf 958563)) (node (node (lf 7896026205551422750854) (lf 10603790366) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 100617327796375) (lf 68725718605909) (lf 16846119099)) (node (node (lf 53330676293649) (lf 117659824472116) (lf 53330676293649) (lf 53330676293649)) (lf 69823350956087) (lf 141302345474209) (lf 3391749))) (node (node (node (lf 4764917767) (lf 3244363) (lf 4764917767) (lf 4764917767)) (node (lf 1044931881915957384) (lf 136353804124246) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 7047094345) (lf 132507057627309)) (node (node (lf 12013707411) (lf 3539325) (lf 12013707411) (lf 12013707411)) (lf 132504104607919) (lf 132506252353681) (lf 2056419)) (node (node (lf 102815008792731) (lf 12885426211) (lf 102815008792731) (lf 102815008792731)) (lf 9224227824150620029082) (lf 123709890977949) (lf 9335178535360133824700)) (node (node (lf 12953329809) (lf 126456051843126) (lf 12953329809) (lf 12953329809)) (lf 106115691307167) (lf 1099008066618687652) (lf 3227927))) (node (node (node (lf 9740205138888510980100) (lf 3211615) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7315234853) (lf 16107044971) (lf 7315234853) (lf 7315234853)) (lf 6241755205) (lf 132507192058063)) (node (node (lf 10182981046450943836164) (lf 9664364560) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 3691421747) (lf 118211661586583) (lf 16712114357)) (node (node (lf 103914386186389) (lf 1335403) (lf 103914386186389) (lf 103914386186389)) (lf 68723570810909) (lf 69825364418639) (lf 141304359002361)) (node (node (lf 24741763391493) (lf 131954281152576) (lf 24741763391493) (lf 24741763391493)) (lf 1581121) (lf 1071984270166999238) (lf 3227941)))) (node (node (node (node (lf 1597575) (lf 3391797) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 16912449603) (lf 56628540203047) (lf 56628540203047)) (lf 581699) (lf 15638257833)) (node (node (lf 112710479093893) (lf 3244399) (lf 112710479093893) (lf 112710479093893)) (lf 91277957943850287122137102) (lf 7449731087) (lf 13577312605488242360368)) (node (node (lf 10671546503) (lf 10469859356) (lf 10671546503) (lf 10671546503)) (lf 1098981675319574692) (lf 6376087635) (lf 17181909224)) (node (node (lf 8191210140627843072142) (lf 11275165736) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 7084401006900703232156) (lf 9371954918371161129118) (lf 9482770506747171700928))) (node (node (node (lf 10000375941) (lf 3408193) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663461) (lf 15435874388) (lf 26940786663461) (lf 26940786663461)) (lf 56630687883271) (lf 2056427)) (node (node (lf 6493974569610265067656) (lf 3449251) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416605737) (lf 62127843418185) (lf 974899)) (node (node (lf 87970997764232) (lf 126454441230366) (lf 87970997764232) (lf 87970997764232)) (lf 104465886920854) (lf 68725987057749) (lf 14020088513050675347548)) (node (node (lf 123705863954589) (lf 15772057652) (lf 123705863954589) (lf 123705863954589)) (lf 69823216705591) (lf 1153045214564941984) (lf 3383707))) (node (node (node (lf 11208302727) (lf 3391829) (lf 11208302727) (lf 11208302727)) (node (lf 10994736881380318609442) (lf 15033262176) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 1695949) (lf 139104127393965)) (node (node (lf 12013756563) (lf 3441023) (lf 12013756563) (lf 12013756563)) (lf 132503030833321) (lf 14698602707) (lf 1859763)) (node (node (lf 120409073885339) (lf 1597603) (lf 120409073885339) (lf 120409073885339)) (lf 68723839311931) (lf 139103322218653) (lf 14093884496544902529118)) (node (node (lf 8265006124671624773776) (lf 136351656640566) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200551866551) (lf 61029808365639) (lf 3244315))) (node (node (node (lf 9731907717) (lf 3490145) (lf 9731907717) (lf 9731907717)) (node (lf 11879686285) (lf 16912449643) (lf 11879686285) (lf 11879686285)) (lf 7315496973) (lf 140203773452495)) (node (node (lf 10537312389) (lf 131951059927056) (lf 10537312389) (lf 10537312389)) (lf 3691405331) (lf 118211594469526) (lf 8523817079)) (node (node (lf 8117288054694580748428) (lf 16643981347) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115557187765) (lf 123710025195735) (lf 141304358969585)) (node (node (lf 99517413531813) (lf 589891) (lf 99517413531813) (lf 99517413531813)) (lf 11806208975238779502624) (lf 1071983720075411622) (lf 3227943)))) (node (node (node (node (lf 1089541) (lf 3522869) (lf 1089541) (lf 1089541)) (node (lf 96218610196615) (lf 688200) (lf 96218610196615) (lf 96218610196615)) (lf 1630403) (lf 16712081641)) (node (node (lf 113809185431687) (lf 3408241) (lf 113809185431687) (lf 113809185431687)) (lf 16040468655) (lf 14027448463) (lf 9445818464107210014928)) (node (node (lf 14429642887) (lf 139648446742556) (lf 14429642887) (lf 14429642887)) (lf 1098981675319459988) (lf 14967070931) (lf 8389615675)) (node (node (lf 35736342749213) (lf 138549740404776) (lf 35736342749213) (lf 35736342749213)) (lf 9298010295745849426076) (lf 6510321697) (lf 3195139))) (node (node (node (lf 13221666949) (lf 3522881) (lf 13221666949) (lf 13221666949)) (node (lf 10920940888539839889416) (lf 16643981396) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 118211393151111) (lf 62129722466349)) (node (node (lf 7674638256168252850312) (lf 3187075) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416572945) (lf 53331750363153) (lf 811091)) (node (node (lf 10738630792) (lf 138549069316126) (lf 10738630792) (lf 10738630792)) (lf 94905178124558541550665754) (lf 68725987057693) (lf 14020088509751603462204)) (node (node (lf 106113677910161) (lf 139650057355316) (lf 106113677910161) (lf 106113677910161)) (lf 69823216672799) (lf 1859683) (lf 3293453))) (node (node (node (lf 11208417415) (lf 3178841) (lf 11208417415) (lf 11208417415)) (node (lf 1433763) (lf 138553498501216) (lf 1433763) (lf 1433763)) (lf 1695939) (lf 62129856897103)) (node (node (lf 29139004465171) (lf 86871082516496) (lf 29139004465171) (lf 29139004465171)) (lf 106114751733905) (lf 51132995624981) (lf 8389599349)) (node (node (lf 981886983952621714) (lf 1335380) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738221977645) (lf 1826911) (lf 14093884494345342271550)) (node (node (lf 417827) (lf 13087801408) (lf 417827) (lf 417827)) (lf 140200551833759) (lf 108202919607636519910162470) (lf 3490077))) (node (node (node (lf 756683911430455428) (lf 3359079) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15906218149) (lf 136355548954736) (lf 15906218149) (lf 15906218149)) (lf 14832738501) (lf 9372026984762366017742)) (node (node (lf 810733704834072708) (lf 86871887822876) (lf 810733704834072708) (lf 810733704834072708)) (lf 12550856883) (lf 5839167561) (lf 8523800679)) (node (node (lf 1302559) (lf 17046683683) (lf 1302559) (lf 1302559)) (lf 139100906021045) (lf 140202833862871) (lf 141304358904001)) (node (node (lf 11342749829) (lf 14362001475) (lf 11342749829) (lf 11342749829)) (lf 106115691421857) (lf 62129454243881) (lf 3424553))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2a2e0cf83ad07e9 0x2a362868509143d 0xc5618a86cd063d 0xc52547c2f90665) (w 0x1c6c3ad4a9183f6 0x2a5638183bf1527 0x2a5e13d827d02e9 0xf1e1e383d104cd)) (q (w 0x1ad635a86bb0eb5 0x1d363a886c70e99 0x216a3a8c58f09e5 0x234c410485b91a6) (w 0x2a6e2b48a949533 0x21d454ec8c71189 0x172c36485d090eb 0xef410683248b97))) (q (q (w 0x1fac40581f304ae 0x1e6c3d0879d0f46 0x1d622e8c7030012 0x27c05d4a9f8cba) (w 0x1d9205dc4670132 0xd0c0af4aa18da2 0xc9a551c17702fa 0x15ec2334aa58d7a)) (q (w 0xbbc193457b8b0a 0x2aa63928746954f 0x2342555c11b09e9 0x2abe4618aad91a6) (w 0x1c042b8873b0eb6 0x45c00e4ab18e36 0x2a7444f4ab38222 0x1bac3b78aa8913f)))) (q (q (q (w 0x28f43228a409553 0x1e1c3c289e6956b 0x297c3c989f2956f 0x6f409e4ab7956e) (w 0xf141e782669573 0xf3e0dd813c878b 0x22c23eec8c70fb9 0x20da55dc8d111a6)) (q (w 0x23044264abd918e 0x74c0dd8934957f 0x1d2a561c13d1583 0x22a43624ac58e4a) (w 0x1e042db48a98f6e 0x2b263b78716958f 0x2062565c1bd026d 0x2b0c4f34819916e))) (q (q (w 0x74c0de892a9587 0x2052561c13d1586 0xf7c1994acd9532 0x215e4638856959f) (w 0x21da3dbc7b71029 0x2af440b487790f2 0xc24569c3f115a3 0x2b5e375871295ab)) (q (w 0x1d2256cc58109e9 0xebc3ad4adb8e4a 0x2b7e469883495bb 0x23fa570c6e109c5) (w 0x2a6441a4ae3838e 0x20e440c831095cb 0x2b5656a83f10d62 0xc92573c2d304cd))))) (q (q (q (q (w 0xc3a147c293051e 0x1ac4184429385de 0x234c44e43098622 0x26f2574c87f0623) (w 0x1d32575c6ef0dd6 0x1ea43e94aed8c8a 0x1f4e57283f88f53 0x28fa3d9c7b30fbd)) (q (w 0x21c442947df8dd6 0x2bbe12b8455101e 0xc62578c2230669 0xe1c3a54af385fa) (w 0x1eb44084af58de6 0x1b2c27b481184ae 0x205c46388b295ef 0xf2c111833695f3))) (q (q (w 0x2bf6394826695f7 0x1f3a555c5931555 0x3e44d647cf915e 0x9cc1334aff921e) (w 0x2c0e46388169603 0x28564bc8a150039 0x1564582c64b0e99 0x2c261c98318960f)) (q (w 0x2342585c3d704cd 0x2c361fc8adf95be 0x2162587cad107f5 0x71c4f3485990f2) (w 0x6cc49a4b118392 0x7941264b138392 0x22dc45a4b1583c6 0x1c3458cc839162f)))) (q (q (q (w 0x13e258ec3f91637 0x234c43f4b1f8b02 0x2c86390875a90ff 0x149a591c6d90669) (w 0x154c2d94b258e4e 0x1a82594c4c9164f 0x203c12b4b2b8c8a 0x6f42c385ba901f)) (q (w 0xc4618888d0965b 0x149a597c6cd0e8d 0x2a7a0aac4db02aa 0x4fa26dc6ff15be) (w 0x72598c1c701f2 0x454496c923125a 0x24ca599c11b023e 0x2ccc4b18a011566))) (q (q (w 0x257c55989309667 0xcd44a64ab393fa 0x2c2259ac1e503ce 0x104a584c2f90de6) (w 0x288259bc1c7071a 0x2b941fa4b39887a 0x206640c88c89677 0x1cea464c8b71191)) (q (w 0x2cfe1848b3d9032 0x29025a0c53f0e75 0x26b25a1ca2f0a0e 0xc8a5a2c9ab0a0e) (w 0x2d1e1d68a8b15ca 0x1cea5a4ca991185 0x20d446183f50b3e 0x1c0c192882111a6)))))) (q (q (q (q (q (w 0xc92410c71b075e 0xebc381873b1692 0x11f42e34b4b8e36 0x141c4e44b4d88f2) (w 0xebc1924b4f938e 0x2d4e376871496a3 0x2d564f1877b1485 0x27845abc50713c5)) (q (w 0x2d6e2f48b5296b3 0x1c0c1d78b3b0649 0x2d7e283898e96bb 0x2af44624b61931a) (w 0x1ff25b1c3f5157b 0x4fa5b2c817118e 0x22dc41c4b6781ee 0x1b9c4104b698ffe))) (q (q (w 0x1cbc36d482186c6 0x2dae59e830a8e5f 0x2db6373836f0a7e 0x2dbe22a8abf1129) (w 0x7ac11e4b718cd6 0x217645b885c96e7 0x1d92423c8b7108d 0x22dc4124b758e4a)) (q (w 0x1d6c192882591ae 0x202c45787a096ef 0x9fc32c4b798012 0x99a5bdc5c70b9a) (w 0x22dc3ff4b7d8722 0x2df61bf8b7c8fff 0x2dfe3d888c50e75 0xc6a5c0c2ef0615)))) (q (q (q (w 0x15442934b8385f2 0x1c0c5a84b8582a2 0x2e2632885c8970f 0xc5a5c5c2ef0649) (w 0x1c0c5c54b8d8406 0xe041ca8266971f 0x64c1a383e48703 0x1eb43d543e5832e)) (q (w 0xf5413d82668f57 0xbe4547831b0632 0x2bce07a8af28f5b 0x2e3a5c8c71b0e6d) (w 0xebc5bb4b8f875e 0x2e5639386da9727 0x2dda5cbc71b0e75 0x1c6c3818569077e))) (q (q (w 0x2e6e1e1840c9733 0x1cea5cec351081d 0x2b441fa4b9f96c6 0x1a7a5d1c30d1743) (w 0x99a5d2c6a704f2 0x2af439c4ba78e5a 0x2eae31e87389753 0x1ce2424c8791091)) (q (w 0x1bbc3884bad8d12 0x1e8c3d08008975f 0x1e8e37685c68f43 0x102e15082990815) (w 0x1cda397c4d70e5d 0x2234320447188e2 0x2ec622a884b0f3a 0x20125d9c2f9062d))))) (q (q (q (q (w 0x1ed441448058f6a 0x1d625dac3251053 0x1ed440f4bb78746 0x207e5bc82568f6b) (w 0xc92405c80b04ad 0x213c22a4b798d82 0x2ee61bb8266909f 0x2eee1c7837d04cd)) (q (w 0x228a5decabd0e7d 0x9ec18c48a3914a 0x1c0c5668b50977f 0x1d063a086da96a3) (w 0x23b206bc0d70609 0x1722182c4bd0986 0x1af43ad4bc18ca6 0x1e743cd80089787))) (q (q (w 0x1e7645288008f37 0x119a400c637174d 0xeb41954ba782a2 0x2dcc2e64bc58e12) (w 0x2f1e392876696e7 0xc8e19586b70645 0x24ea195c2ef0651 0x1ac45cf4bc9877e)) (q (w 0x2e7e38d8b5d075e 0x2e2a5e5c3df0ed9 0x157c27a4b3b9676 0x24405e4bcd8202) (w 0xc3435e873a979f 0x1ec440b88c517a3 0x1f5645f87d48f63 0x36a40bc2ed0665)))) (q (q (q (w 0x20745e848c5829a 0x2e2466c6e7119a 0x1c0c5c94bd380ee 0x2f560cd81389727) (w 0x2e2a5ebc0cd0325 0x2e841854bd9875a 0xd341a586da97b7 0x2f761778b98869b)) (q (w 0x2f7e31e836d0e71 0x2afe22a8abf10dd 0xe625f0c08d17a5 0xa8c0544be38686) (w 0x2f9e0a6819297cb 0xfea5f4c2c507ed 0xdbc4844beb857e 0x2fbe377871497db))) (q (q (w 0xc6a5dcc3831771 0x9741d04bf1840e 0xc44348439b8736 0xe8633282b30eae) (w 0x2fce1fc8ae50645 0x65c0ca84a5174d 0x17222bdc41f0af6 0x16d25d3c5cd0902)) (q (w 0x66c1fa4bf58932 0x15c41d9875a97ef 0x2fee08c833297f3 0x2ff6353847d0d41) (w 0x2ee25ffc2a30155 0x3006208840d059a 0xc5a601c6ef0e25 0x9e43a486d304e6))))))) (q (q (q (q (q (q (w 0x301e32e8756980b 0x51e0a2814715dd 0x1d5c188c3110d2d 0x302e45b88d69813) (w 0x1864606c78f0e21 0x96412e83e8981f 0x304e2e185f29823 0x1bbc60ac7930e25)) (q (w 0x30662be84f2982f 0x306e26b857709e5 0x307609284d909ed 0x9ce20982730629) (w 0x179e35285e70d51 0x307e1e6857f0ed1 0xde61bc838904cd 0xe2603080630669))) (q (q (w 0x5f2610c4a30d05 0x19a4577427d84fa 0x1bb43894c238cce 0x309e2e185f0984b) (w 0x220434888b71141 0x30a6150822e9143 0x30ae36c8b230666 0x1772616c89d0d2d)) (q (w 0x15c09e48a19142 0xccc1c48c28985f 0x30a609084f7066a 0x3ec09f80330635) (w 0x104c1e483789863 0xde45cd4c338822 0x30cc16d82cf04ce 0x2e6e35c85da86f3)))) (q (q (q (w 0x28aa619c5450e75 0x1edc4684c358c3e 0x234660588808f6f 0x220a604c71b1811) (w 0x16042dd4883914a 0x30de0908b349817 0x15f42dd4c299852 0x153c2db4c39898a)) (q (w 0x15c449f4c3b8aee 0xcd261eca511512 0x4e261fc4f70bd2 0x2d4a620c13d0062) (w 0x186438b4c438c2a 0x3e418a4c458f1e 0x312614c8410988f 0x312e1c18bb9078a))) (q (q (w 0x103420982d90789 0xb3405082ac989b 0xe0c5dc8c4b078a 0xb6c13340a1989a) (w 0x103420983c30792 0x22d646488b49897 0xf0c13348c98e76 0x31461e68330989f)) (q (w 0x314e01880330629 0x289260fc781183d 0x290262ac60d0c06 0x1d2262bc6df0dc2) (w 0x197451b4c598c8a 0xa6c5804c5b947a 0x317602c85f29603 0xc6418f82fb1601))))) (q (q (q (q (w 0x227c34c431f8826 0x1b5c18b489f8e6e 0x1b5c18d4c5f8d92 0x11f42de4c618d92) (w 0x1eae3d5800898c7 0x59c0b58083028d 0x15dc27c4c65833a 0x31a62bf84f898cf)) (q (w 0x31ae2e186130be5 0x31b61e48c490661 0x2fc2637c22b0669 0x187c38b4bf18dea) (w 0x31ce3808bf898e3 0x2ac263ac34107d1 0xf745854ab18766 0x31de130839c9617))) (q (q (w 0x1d9c63cc2a50661 0xcd263dc72507ba 0x31f617c8a8f0542 0xc6a63aca8f18ea) (w 0x15fc27a4bbf977e 0x82c1d1833698ff 0x320e32e86909903 0x321616082bf11ed)) (q (w 0x2ac2643c3450db5 0x32261b485450dca 0xfdc41fc841107d 0xa8c0cb4c8b91b6) (w 0xcda646c3db066e 0x2c2c5474c8f8532 0x324e26780c09923 0xc6463e87ad18e9)))) (q (q (q (w 0x31ec5be47ad85f2 0x20043b34c7585f2 0x23bc1618a3c98f7 0x28ac16188ec992b) (w 0x1c4630f8710992f 0x1d7a64cc05f0661 0x10cc32e85e311a2 0x22dc4404c9b8e02)) (q (w 0x22de1908c369103 0x32761c5837b04cd 0x327e12c8261073d 0xa7e64e829f178d) (w 0x1042650c5c30bdd 0x17da647c3c9191e 0x13046044ca38cb6 0xb0c4f74ca58586))) (q (q (w 0x322c5fc4ca791d2 0x322e38083b30e36 0x1d623f2c8410fc9 0xda45f54ca98e36) (w 0x2fe25f5c8ff11be 0x2fac49f4bf98e36 0x27641b4890697d7 0x1da433a88009957)) (q (w 0xda448a4cad8ed6 0xda44864caf94d6 0x2c32659ca2f1963 0x28aa65acbf90766) (w 0x2b3a65bc60d0c12 0x32ee17c8cb98232 0x32f61c182db0825 0x1d1c65fc6cf0b9d)))))) (q (q (q (q (q (w 0x99c1ec87689983 0x18c43a44cc39002 0x103418c831f0da6 0xbf4097431f870e) (w 0x16c5ff412f85f2 0x2f9602d8be497ff 0x1cc2118c1e50461 0x18cc34246378c6e)) (q (w 0x19fe319867e8d0b 0x111a340c6330d01 0x107c2224447883e 0x137621084dc888b) (w 0x8b2216c41d0859 0x794119422d83ca 0x8be0f2822e8467 0x1962341c6330d05))) (q (q (w 0x78c10446598c62 0x1cc63778bb28413 0x35a5c1c6ef1705 0x78c58040d78696) (w 0x18ce3198c208697 0x1902321c6290c85 0x77410d46418c52 0x8760ee821c8437)) (q (w 0x10ea21cc4170871 0x18ac335443b882e 0x170631685c08cd7 0x7d20f9c1db03e5) (w 0x1b8c14941f583b6 0x49e0938afa8527 0x2f0257dc6f11711 0x7145f04b018de2)))) (q (q (q (w 0x2f0637f8a9e9713 0x2b725f0c6f70eb5 0x42c5e24add8e06 0x30863788cc0978b) (w 0x30125fcc70117f1 0x6dc2bd4c058722 0x31360df8c4c8af7 0xa7a5bbc70316ed)) (q (w 0x1c0465a429f8806 0x326e2fe8c9a8807 0x282611c62b1845 0xc8461440a1837e) (w 0x2ee00b80ba9853 0x222e8c1db0ba1 0x1e7c00447a78f4e 0x263d280088f3f))) (q (q (w 0x322016c7af0059 0x201c12b40c98f8e 0x1ebe40482568f4b 0xa5a12bc80d04ad) (w 0x20ac19f42979026 0x201e416833e8f8f 0x115219fc82f067d 0x213422a48099096)) (q (w 0x204e4288454901b 0x1152415c85308a9 0x21a428c445590aa 0x20b643d85c08a33) (w 0x1b122e0c87d0b81 0x22b4362482f9156 0x1f8e46987e28d8b 0xb23e3c8d30f8d))))) (q (q (q (q (w 0x231c403402d918e 0x14664638518900f 0x1f0a417c8c7105d 0x229414b47c3914a) (w 0x1f1643c87c4852f 0x3223f0c8410fc1 0x210419f40c99082 0x210645f8892867f)) (q (w 0x20223d2c8bf0f49 0x23043f64809917e 0x1e7e460879e8fdb 0x20323d7c8c10f5d) (w 0x22bc3e5480d9182 0x1fbe45787ee8f97 0x218a3fbc8af0fed 0x22bc416484b915e))) (q (q (w 0x1fc644c87f0905b 0x22426c8991111 0x226412b40099132 0x204e44c881284af) (w 0x1fa23dfc8710f7d 0x21c442147e990e2 0x1e9e43887a69087 0x1f6a415c8711055)) (q (w 0x20cc3e647db9066 0x20ce506801c8f9b 0x7222fc45f0039 0x107400e44218842) (w 0x21464a9801c883b 0x72429ca0b0039 0x108c00e441f883e 0x116622c801c8847)))) (q (q (q (w 0x72232c4650039 0x27e400e48559316 0x21a64fe801c90c7 0x72438c9df0039) (w 0x287400e48799432 0x21f6508801c90f7 0x72444ca010039 0x282400e4893938a)) (q (w 0x2296502801c9133 0x72455c9a90039 0x242c00e48ad91d6 0x6e00d8466803b) (w 0x119a457c95708cd 0x5c23340118022 0x119e4b888ae802f 0x35a419c9711065))) (q (q (w 0x76442840d783ce 0x214e4b7885290a3 0x1702211c1e90845 0x78441645c183c2) (w 0x21564a28854905b 0x21a2431c95b10c5 0x2544438486992be 0x21e64be887890e3)) (q (w 0x21f243dc98110f5 0x258c444487d92ea 0x224e4a688929113 0x229244cc96b1131) (w 0x252445548a592ce 0x22b647188ac9157 0x301200ec9030039 0xff414f48af8de6)))))))) (q (q (q (q (q (q (q (w 0x2ee00580ba853f 0x24721fec3b31639 0x207a45fc36106c6 0x7c4460c2f305e2) (w 0x2852463c309061a 0x29d400880170036 0xfec3d8883691a7 0x3a437483610a8a)) (q (w 0x4740898a1491c7 0xeb4085832691d7 0x191c264869e9207 0x254614d82ea9217) (w 0xbbc3868af90619 0x255e585833292a7 0x25c63868b1907e9 0x141450f498b8766))) (q (q (w 0x26ca4e2c5011353 0xf8a4efc9ab0866 0x1c945ba87690552 0xecc1d689da93f3) (w 0x28061628b1c93fb 0x1082502cb1b1515 0x16ca504cb230446 0x28362c18a0b898a)) (q (w 0x284649783ad138d 0x327414f83d10821 0xb3416c8c4e853f 0x10421e8c413081a) (w 0x32741668a198792 0xa7c20643d187a2 0x287625780c0853f 0x2c6e14d82a7016d)))) (q (q (q (w 0x2bf258ec03d062d 0x2bf63a6874b04f2 0x8561078215103d 0x99a602c7250ed1) (w 0x2c82166c2d9059a 0x12e422a45618ac2 0x1b4427b44b38966 0x313e16083fa9643)) (q (w 0x32d6314862b0d21 0x33060ee81db0479 0x1c9c2c584d71709 0x136409180da970b) (w 0x331607a814d05fa 0x223e415888f0c85 0x20c2663c3cb0665 0x17821bac37504ae))) (q (q (w 0x12143a54cc98426 0x5c00d88709997 0x8441944ccd8022 0x4400b887a999f) (w 0x19742ed4cd194fa 0x33561dc875a99a7 0x18a4317873914ed 0x33662c884f899af)) (q (w 0xd7466dc71f0e75 0xa24145875886bb 0x337e09584f699bb 0x2dd2670c2f90631) (w 0x1b042f04ce38ee2 0x339e144832499cb 0x1782674c35719b5 0x24fa675c04d009e))))) (q (q (q (q (w 0xc92676ca890b26 0x19b43534cef8746 0x1bcc1c38bb28d4f 0xea43918be099e3) (w 0x33d61a883f499e7 0x8fa67bc0410839 0x1bcc5204cf98052 0x33de0f18cf699f7)) (q (w 0x13e267ec12b0671 0x27b46664cff8abe 0x33fe2178cfe999b 0x1c8c3ac4d018202) (w 0x34163398b749a07 0x2b6a683c8831171 0xe4637983910c9a 0x17c244dc89b0cd5))) (q (q (w 0x2222684c6710452 0x292c00d8011002e 0x34365b482409a17 0x20fc1fa4d0f87f2) (w 0x1d7c359875c9a23 0x1d7e1fc8adf0ebb 0x1d72689c7290e9d 0x1af456e4d1591a2)) (q (w 0x345e54c8aad064e 0x34663bf83c71959 0xb6c16783c718f5 0x2ab43ad4c7b8efe) (w 0x347621784f89a37 0x2d8c5cb4d1f8202 0x1d22690c3af16c7 0xaa46614d238e52)))) (q (q (q (w 0xe461c88c0516ea 0x99c5be864d0e91 0x349e41488849a4b 0xfc25d4cba907e9) (w 0x34ae1208d2996d2 0x334653e801b19a1 0x24c2696c7030eb1 0x24ba697ca430b26)) (q (w 0x2b3a698ca310b26 0x1dbc56d4d338256 0x34de1058d0e9a6b 0x28460082a91771) (w 0x99a050c1bf189a 0xc5a0dfc2db059e 0xc6a600c1e703c6 0x14dc4ec4c4d8da6))) (q (q (w 0x33263838cc89a73 0x29c400d801710f9 0x20d454c83269a77 0x345e3818d169a7b) (w 0xd9c31e8bbd07f5 0x34fe55e83fa977b 0xfe268bc3af1a2d 0x35061d78d17106a)) (q (w 0x343a6a1c21317e5 0x2cd46154d458426 0xc62277c32109de 0xaa43404b1d963a) (w 0x35266028b751a8f 0xc8a665cccb1a69 0x353627c8d4b8202 0x136e38d84db07f1)))))) (q (q (q (q (q (w 0x1d5a6a7c4d90841 0x24c0be4d518e36 0x35561d9875e9aa7 0x85c1924d578ad2) (w 0x2f26acc7070756 0x13ca6adc0bf005e 0x2d6c2f84d5d8b12 0xd8c39c4d5f8bde)) (q (w 0x358e25184469ac3 0x18425084f10889 0x3596069815e89e3 0x2a26b3c7910e2d) (w 0x35a60ca8193054e 0xfaa6b5c78515ad 0x1c4a1f3c3e704c2 0x5cc04c43eb8ef2))) (q (q (w 0x2fc13b8037090e 0xe0c13941738172 0xc7a139c781078e 0x2f8213bc78d0de6) (w 0x1e243a3431f8abe 0x3fc009807e890f 0x35b66208139027a 0x286214fc3cd053d)) (q (w 0x312c1bd8c9d037e 0x35c609081389adf 0x111a63dc66d18f5 0x13dc2be8d7380b2) (w 0x46c56c4d7589ea 0x35e63c98c249aef 0x132400b801100fd 0x15c62e4d7b899e)))) (q (q (q (w 0x35f632385ca98bb 0xfaa6bfc6470d51 0x1dec3894d818dda 0x328e651875c9b07) (w 0x4ea43ac8750b45 0x13d26c2c33500ae 0x2dfc46a4d878242 0xa7e3ba829e96ff)) (q (w 0x4fa6b7c78b1add 0x362e07b8d8980ee 0x363637587870e25 0x363e378861f0e29) (w 0x36460908b2309ed 0x360a6c9c7770e2d 0x12842234d958dda 0x366627b84f51b2f))) (q (q (w 0x45c09e4d9b89b2 0x176a6cec0710372 0x1d72218c65f0862 0x47c09e4d9f8cba) (w 0x18044ca4da180e2 0x15409f4da3931a 0x101418a4da58272 0x369e01a8041027e)) (q (w 0x178a6d4c0a9032d 0x80c2e44ae995d2 0x181c4cd4dab8c92 0x3c407b88549b5b) (w 0x36c61ed8bfa9b5f 0x1c426d9c5c30b91 0x170c3d147118eee 0xaa463c4db58c2a))))) (q (q (q (q (w 0xbe464c8a8e98f3 0x18542e18d5e9933 0x301a6dcc9951b6f 0x3f45f84c078dfe) (w 0x2e361c18b8c9b77 0x6640cb81b502b9 0x36f646887588333 0x326a0eac1d507a1)) (q (w 0xc921e8c3b30ae2 0xc726dfc1dd03be 0x2a644584dc18dea 0x1bb42e186da9b87) (w 0x371e2e184469b8b 0x280e501850713ed 0x1d626e4c07b16cd 0x230c1f98bad975a))) (q (q (w 0x20bc454883711aa 0x106c20c82ef06c6 0x27da6e5c3af0e36 0x5f26e6c9fb0a16) (w 0x27ea6e7c08d01ee 0x133c2dc4dd18a16 0xda42a28b629ba7 0x375e33687649bab)) (q (w 0x2a8a5fac57d17e9 0x1bc43a34097812e 0x1daa6edc6451bb3 0x65a6eec6730b06) (w 0x3a41864ddf893e 0xd0c1c2815c9bc3 0x37960dd81389bc7 0x5660e381bb02b1)))) (q (q (q (w 0x1d3a6f3c7ef03e5 0xbc09b4de98ca2 0x16ea6f5c0f702fa 0x128427b4ded898e) (w 0x74c09c4def89ea 0x37ce0cd817c9be3 0x30126fac6510e99 0x280c4fd4df78ede)) (q (w 0x37e669e83f49407 0xc626fdc2bf07f1 0x1bb43884dfd8dde 0x380638d8adc9bff) (w 0x176a701c7930e2d 0x105c32e8bc111a2 0x310c5034e058836 0x13cc03084f49c0f))) (q (q (w 0x382e21f84f89c13 0x69c1fc4e0d8252 0x34542ed4e0f875a 0x384e32285c89c23) (w 0x13da70ac42d0b99 0x148c26e4e1780be 0x372e3738dca9c33 0x1da270dc1b70b6d)) (q (w 0x2dda6a3c7651a8e 0x158c7004e1d8426 0xbbc373830c9c3f 0x388e1b0830c9c43) (w 0x3822712c3c50811 0x318c3a64e278da2 0x2f04356870c98c7 0x20ba714c6fd075e))))))) (q (q (q (q (q (q (w 0xbbc1864e2b85de 0xbf426c80da9c5b 0x16ca717c11501e6 0x19146914e318afe) (w 0x38ce458870c9a47 0x382a71ac29b0d49 0x38de2be8e0b823e 0x2c9271cc5c30b99)) (q (w 0x1bc462c4b258aee 0x38ee1d783f298b3 0x149e2bc872b0a4d 0x38f624d849d0ed5) (w 0x372a71fc3bf064d 0x283c4ee8dcb8e06 0x1e3c3c98a1b142e 0x2eaa720c7790f0a))) (q (q (w 0x6dc2da4bab86ce 0xebc1934e438aaa 0x130434b4e4585de 0x30945094e47858a) (w 0xa0432c4e499b9a 0x39362fc87149c97 0x285c38d8a0f1c0a 0x18545f74e058dde)) (q (w 0xebc7028e069c9f 0x277472089a70e06 0x1e3c3bc8a1b0f26 0x284c72487851386) (w 0x135c70449c39b9a 0x381627f89f69b9b 0x280a703c61d0e29 0xb0434b49c39386)))) (q (q (q (w 0x39061b1830a9407 0x2d8a724c39315d9 0x1dc41c84e518dca 0x394e0d683f48723) (w 0x13d272ac44709e5 0x37445094e5789ae 0x39664fb8b531ba3 0x1d7a6c2c11d1b09)) (q (w 0x277450d82c10cba 0x66c1d184010ec6 0x164031813d066e 0x13d42af84a1088e) (w 0x484503898909ee 0x1bfc70849dd9386 0x1d8c2af8a1b0cba 0xe2419984f90746))) (q (q (w 0x4844ee8c2b0db2 0x281c4fd8e0513fe 0x188c6218713141e 0x255420b86ed0c3e) (w 0x39642fc89c30836 0x2bb24eec9f71ba2 0x1dc43a34a078f12 0x286e37887250c8a)) (q (w 0x3746375876f0e25 0xcca702c3cd066d 0x89419a4e118db2 0xd401f813a9cb3) (w 0x39761a0874c9cb7 0x397e02b80591b21 0xc6a730c45b0b2d 0x4f2731c2f90dea))))) (q (q (q (q (w 0x160c6824e658336 0x106c20b8cd29a0b 0x334e1ef8338882f 0x2944733c4ff1481) (w 0x6c4344e69945e 0x39ae51d80170022 0x39b607980fb10d1 0x13e427a84431a9d)) (q (w 0x3c407b88689a9f 0x155404981769cdf 0xe94062881e9ce3 0x207e1928d590652) (w 0xc5a739c61f16a5 0x2b9a73ac1fd05f6 0x145422a4ae7858e 0x1041044e7788ea))) (q (q (w 0x1784148821a9cf3 0x17f42184e7b8bb6 0x6bc0d388de8863 0x1ac435583269cfb) (w 0x99c1c08d128d57 0x38c07587aa9a27 0x2f5e0658bd69cff 0x2c962a684d71649)) (q (w 0x299a740c34702b9 0x99a741c6010c0e 0x1d2c3a382810682 0x29c40088d3a9d0b) (w 0xa43d58e769a77 0xc2c39d830d0e72 0xf401882469d0f 0x2306460830c9d13)))) (q (q (q (w 0x64a6aec4d71ab9 0xdbc5a04e8b9d02 0x3ec5df4b418e36 0x3a3e09084f89d1b) (w 0x1fbc0868ccf03e5 0x333e407880b0f4e 0x1a02748c26f0e7d 0xc2a749c2ab0956)) (q (w 0x2a74581836d1d22 0x96413083989d23 0x76c0ef8e409d2b 0x3a5e11d89429c83) (w 0x248474ccb991295 0x77c0ee811b0242 0x3a7628189589d37 0x3a8674d8e9f92c2))) (q (q (w 0x250c3ce82c30475 0x71c75081389d47 0x209c75188e09d43 0x19c194807700f6) (w 0x45c09f894b10a2 0x7740dd81190222 0x3a8e08081db03be 0xbe442884051861)) (q (w 0x252c08e811319c2 0x1c0475189211732 0x251c0ee8e9b12c2 0x1c6c750890116da) (w 0x3a62751c1db03be 0x6ec2008921151e 0x251c3778ea30272 0x1c6c750890116da)))))) (q (q (q (q (q (w 0x25fc4b2897b12e6 0x1dec3c987870f22 0x1e1e0ed81df03ba 0x25b40ec86ef0f59) (w 0xd8c5d08e409d33 0x252c74c89470dce 0x7740d383b31732 0x2e863a9894f03be)) (q (w 0x6cc4a38b6d1201 0x76c0ef81391d32 0x20bc372895c96db 0x158c4b084f509a6) (w 0xebc4118b770abe 0x2db44a58703170e 0x253c0f081df03ba 0x2e84490871b0ea6))) (q (q (w 0x252c5478946905f 0xfe45c383610746 0x77441f882907f6 0x1f44a14b6d83be) (w 0x2e8616282c111c2 0x24844a183b31a1d 0x66c0ee81b900fa 0x1d542d14e9980ce)) (q (w 0x21dc45384e10d2e 0x8ec6878803100a 0x21423aac1db03ba 0x187403a807b1b36) (w 0x250c3aa895c9d43 0x3a6447084c31d42 0x66c37587150bf2 0x4ec5d080670272)))) (q (q (q (w 0x1e0c4b98e9f01ba 0x1e1c4a7882f12f6 0x1ffc74b475581ba 0xda41fd88390c46) (w 0x22a417c1db03ba 0x229c058869908ee 0x1440188050f8a 0x2c3c720408b84aa)) (q (w 0x2fbc36e894706c6 0xd8c07642558e2a 0x20ec3de83fb0f96 0x130c11d879d0116) (w 0x71475088e11286 0x20bc74e890112c2 0x4e40cd82550bf2 0x76c003800503ba))) (q (q (w 0x2e84033897b01ba 0x25cc06e8787129e 0x1d544bf876f0eee 0x25a2002c0dd0276) (w 0x236c5e080079886 0x24044908b6d0766 0x2e840cd81c9037a 0x25fc38d813b0272)) (q (w 0x1e143bc897312f6 0x253c00289650f1e 0xfca002c0dd0f0e 0xf444ac408b906a) (w 0x48408c89611242 0x236c5e040ed83ba 0x252c5c383af1052 0x774621896901da))))) (q (q (q (q (w 0x25cc4bf871b03be 0x252a076c78f0ef2 0xf4649081191726 0x209c4a1879d0475) (w 0x2144384832900f6 0x46c088894b12c2 0x76c0ef81dd0232 0x8ee02a80670202)) (q (w 0x11de5e283ad0fa5 0xeb403d8d0f1285 0x48408a894b10a2 0x9542fc8e9d12c2) (w 0x7740768965034e 0x8ec490805500ce 0x2584090894a81db 0x69c74e8d4104ab))) (q (q (w 0x1e144bf89650ad2 0x2484076897b0ede 0x251a076c1010476 0xfd401983631706) (w 0x236c089883f10a2 0xecc5cc8c731296 0x1540ef81dd034e 0xf4474d89610e36)) (q (w 0x1c6c74d89610ac6 0x1ddc4bd896512fe 0x2e844b987830f1e 0x253c0ef81dd01da) (w 0x1b9c72040ed8f0e 0x25940de813e8477 0x3b408d89611d3a 0x71416288e087a3)))) (q (q (q (w 0xd843c1890112e6 0x8ec1fc83f512f6 0x208c54c8b03106a 0x66c0ee83ad0646) (w 0x256464d89688dbb 0x33023aac1dd0c3a 0x250c16083f916d2 0x17e42b483b30eaa)) (q (w 0x1c544bf896512e6 0x1bac3b787850f06 0x1cfc34685a28eab 0x23840e289010a7e) (w 0x25944b98565058a 0xfec4bf87790eee 0x21dc41b88cf17f2 0x207458187b5155a))) (q (q (w 0x8ec3738363102a 0x4844b0875512f6 0x4fc0cd86dd1296 0x4041e8892101da) (w 0x250a11dc787129e 0x159616083511522 0x252c4288d4116ba 0x2584090811f022a)) (q (w 0x25cc2b481a70eaa 0x1e143c1897f12ca 0x253c0ef81dd0ede 0xf4449081010f0e) (w 0xfe2346c23b128e 0x25cc41a83f50aca 0xeb419187771532 0x3a6c4a5885112fe))))))))) (q (q (q (q (q (q (q (q (w 0x774090811f022a 0x24840808787129e 0x25ec11d894707a2 0xda448045658d1a) (w 0x20d447083f5038a 0x2f1423b8a99058a 0x11de0cd81dd075a 0x44c5c1820710a1)) (q (w 0x11de23b894b023a 0xbe441f8cf51bf9 0x2e645fc894b11b6 0x25cc3bb897f0766) (w 0x7742b2896108ee 0x24843c3894f03be 0x25ec11d894707a2 0x95211dc19b0d1a))) (q (q (w 0xda41628b470806 0x25cc4bf890111c2 0x1e3c3bc81c903a2 0x7740cd823b12ca) (w 0x4043c3894f03be 0x1a344bd83d11242 0x37400280ed027e 0x3b644a866a800b)) (q (w 0x257211dc65d12d1 0x259412ac9590a0e 0x178223bcd6b07a3 0x7840ee87050866) (w 0xe2450484ee8acb 0x13e427a8d4f01e6 0x32443b18bbf1d1a 0x25b40ec8121151e)))) (q (q (q (w 0x3a7c60186ef05f2 0x1a341f589648d1b 0xe8c5fd468d8dde 0x2fe43ac86dd9242) (w 0x19742ee888311b2 0x1c0438d81e103ba 0x23645db8a8e8eab 0x17744b088830242)) (q (w 0x25a437f865d0eaa 0x253c3c789730c2a 0x2fbc60b87130bf2 0x1bbc17c81e103ba) (w 0x25ec346897f0e36 0x15a436e475588ee 0x220c46c8c070eb2 0x7840ee865d0bba))) (q (q (w 0x187c4b946dd8dfe 0x1c6c17c85f90dba 0x1d544b2847712f6 0x1c54346897f12d2) (w 0x13da23bce4f0dde 0x19742ee468d8242 0x1d562be84468dbb 0x25c23c3c12d15e1)) (q (w 0x3a3a3dec369033e 0x142c4ac47c58afe 0x1f4e1618cc08f97 0x200e3ce88b90e19) (w 0x20be3868d070bb9 0x309a428c19f07e9 0x74405f49018452 0x142c4ae4a09899e))))) (q (q (q (q (w 0x2bc64bb89591523 0x397c09e447788ee 0x25dc3c28712961f 0x1f2e379895d0f96) (w 0x25625a3ca991c65 0xc6a5b4c5f90aca 0x80c5804b6d8db2 0x2e6668a85dc9727)) (q (w 0x1a1e8c7cb07a1 0x1e23b894b0e0e 0xebc3e5c8250eb1 0x77c0ee871b170e) (w 0xf444bd84771296 0x1a5c25e89589743 0xb046608805114e 0x2ede377871112e6))) (q (q (w 0x1bbc613c6230e29 0x2ede5db894318e7 0x393264dc4810859 0x2ede5db8cf58dde) (w 0x341e3b686d109f5 0x164c3b686d109e9 0xe8c1d681011242 0x1fec54c8dbf0652)) (q (w 0x31cc4a182c11982 0x77c0ee8bb70cb6 0x33d400384771296 0x2edc3888972976f) (w 0x1bbc1f589650dde 0x1c5430f87988e23 0x166c1e886ef0e26 0x25ca1e8c71107de)))) (q (q (q (w 0x1c543c786150476 0x2e841e889650e26 0x1c377871112fe 0x95460a89648477) (w 0x8ee377823b129e 0x42c47080a11241 0x20a440283290fa6 0x25a44ac8565110a)) (q (w 0x77431186151286 0x1c4b681d903be 0x258470185f90f26 0x28623b894b0476) (w 0xabc0ecc1d30821 0x20146df8cc10746 0x15944a188851052 0x25a470185f90c4a))) (q (q (w 0x2844b98c0f12b2 0x1bbc23b894b0f26 0x1e11d8961000e 0x7741f58b8712fd) (w 0x1bbc23b894b03be 0x25a2003c007129e 0x220c38a861516d2 0x25843778007104e)) (q (w 0x13f44b040078476 0x257400389650476 0x6ec712400795e2 0x1bd41bb8e748143) (w 0x956304870c8477 0x31621e8c7891bb5 0x1418744778ee2 0x251c37481db03be)))))) (q (q (q (q (q (w 0x126c2de4005800e 0x77e1d983f483b7 0x159638d88cf0e75 0x25fc3da83630a6e) (w 0x1ddc002897b12ca 0x1ba463887830f1e 0x1e4ae8007128e 0x1e0038d67129d)) (q (w 0x1c4636586cd1851 0x1b72003c61f000d 0x21fc30a89690dfe 0x25cc0f081dd102a) (w 0x25620eec5f9000e 0x25cc1608cc10c16 0x1e40d879d000e 0x250c0f0c62316a5))) (q (q (w 0x7744bf4007800e 0x253c5a98c250ef6 0x144ae4007800e 0x16da002cc25000e) (w 0x1ec09f40078afe 0x14548897683bb 0x104216400592b2 0x192c26486a88dbb)) (q (w 0x23862a98c628fa7 0x24860e884cf0b75 0x1c324a1c38d160d 0x106c41649478bf6) (w 0x170620d85c0905b 0x250a4a5c6eb1a69 0x1df450649438f16 0x25663788d22929f)))) (q (q (q (w 0x105a4aec1cb1ce1 0x18a473b44178dfe 0x240e384890292c3 0x332a4b2c0131b35) (w 0x1b9c5a049698e4a 0x254e37e895292db 0x35ea447c629111d 0x69c6ab4973898a)) (q (w 0x25ee01f8da692ef 0x7524bfc5fb1c51 0x1bdc4c541d58f1a 0x281637e8a049317) (w 0x34921fec6f707f9 0xaf45de4a0d8de6 0x25a63b789689523 0x2e624a9c6e312a5))) (q (q (w 0x155c7244af18dfe 0x2d0662a8da2960f 0x374a5b4c77316e9 0x12043a64b998efa) (w 0x2ede23f86dc9743 0xa245bccb790bb9 0x10cc2ed4bbd8516 0x303e39286da8867)) (q (w 0x21ea614c57f1241 0xc9a631c11f022a 0x2c07f4cc19b86 0xbdc1944ccb8026) (w 0x1fac0fa4cf5820a 0x348e07d8d889a2b 0x349608a80f30271 0x34d637b86fd13b5))))) (q (q (q (q (w 0x23fa6a0c6790ed9 0x23720d5c8df0356 0x6960d581a1034a 0x6ae26184bf1455) (w 0x20826abc6cd1cb1 0x76c2db482185de 0x35ee3b78b7483b7 0x13ea6cdc5570e9d)) (q (w 0x15542dc4da38afe 0xf2c19b4da78992 0xa1c14886969b7f 0x34f669e83f29b87) (w 0x374e1d7870305de 0xc9c192804d021d 0x17c03184f89c4b 0x15402c84f89c53))) (q (q (w 0x2aee55d870c9c67 0x353a720c6f7152a 0x6400685810246 0xc46188875c9c93) (w 0x3936390856b0ead 0x142b5856f15dd 0x132c26380108ad7 0x51e00281468adf)) (q (w 0x308a632c00518c9 0x144634c23800a 0x8560028214918f 0x223cdc0050f35) (w 0x143cf4009800a 0x1eae00287aa8f3f 0x1e9a3d0c0050f41 0x1440747a7800a)))) (q (q (q (w 0x20460028810901f 0x1e92405c0051015 0x143d747a5800a 0x95e00282568f5f) (w 0xdd2577c00515dd 0x1440f4375800a 0x230600288c0903f 0x39fa727c0051d0d)) (q (w 0x146674e71800a 0x2f0e35b8bc2800b 0x28fc667c5071459 0x1bac6af8a6a9ceb) (w 0x168a364c7150d92 0x1e0c51e4d5f8a7a 0x3dc50a4e779482 0x69c5d14e7f81e2))) (q (q (w 0x15a43ad86ad1786 0x1fe410e4e878766 0x2a3473a4e978f4e 0x62c02387aa9d33) (w 0x3940b180df0312 0x624023818a9d37 0x3a7e738814b1d3b 0x2674750c509131d)) (q (w 0x3a963d3880e9d47 0x3a9e5b086eb184d 0x52c28884bf1abd 0x1f5c4278867013a) (w 0x12fe3d087ab0f82 0x1444308884d10c9 0x1444425884e8faf 0x1b22433c4bd0972))))))) (q (q (q (q (q (q (w 0x622364cdb90c46 0x1f22063c0c5018e 0x1f56077814b0faa 0x1e946afc1ed1d4d) (w 0xa543ad87230c56 0xecc3ae81a7031a 0x7b43644db98ad2 0x112c02481470bc2)) (q (w 0x144425f844f096a 0xa54385862b0cb6 0x12ec04e4049892e 0x12c3d087c1109e) (w 0x36e442f804909da 0x125c3ea81630b46 0x1ad40c4818d052a 0x216c01486b90c56))) (q (q (w 0x2d0c0d380c710fe 0x1c8c3ae85610fc6 0xecc2b48a930eb6 0x7b43088e7a8093) (w 0x225c315880b0cd6 0x7cc30782408097 0xa4444387eb013b 0x12c12986690516)) (q (w 0x12cc42784bb00de 0x221c3dc862b091e 0x51e24b818a8097 0x168c29e8163109e) (w 0x1e9c3d587f90096 0x140c27481090f42 0x1d743158bc31206 0x1d6c39186b90ac2)))) (q (q (q (w 0x69c06387c901de 0x12e01483b30ad2 0x58c74d814708a9 0x1b220a3c62b0a7a) (w 0x134335828b1a1e 0x20343d0889519d6 0x113c25a8451109e 0x51c2d1848f10ce)) (q (w 0x217c077804b0a22 0x1ae4315865b0f92 0x15843ad80290e16 0x69c063875d1526) (w 0x272025c3b30ad2 0x27612986690516 0x19ac0f687d719d5 0x1fb4426809d1016))) (q (q (w 0x144443088651096 0x123c4338809096a 0x62c3ea81630b46 0x4240268045008e) (w 0x12402588410f36 0xa438586b90c56 0x2a640d380c710fe 0x1c8c3ae85610fc6)) (q (w 0x11e1d985690eb6 0xa5404e80450319 0x1fc442682570522 0x18ac74e814b0fb2) (w 0xa44037809c808b 0x202c3f9888b0f76 0x1143d087a70f3e 0x15a425c84bb1abe))))) (q (q (q (q (w 0x3a7a022c70b0c56 0x123c02284550fb6 0x141c27080e90b46 0xa43158b43008e) (w 0x2a4c2b0875b0e46 0x69c3f180c70eba 0x21dc4ee83b30ad2 0x20d441c883d0ffe)) (q (w 0x3a1c1d981a707ea 0x2f0c0d38bdb1d32 0xecc2b4875b0d5a 0x11e21a85e0808b) (w 0x17c2024cd571c0d 0x170c112804b8c2e 0x31e2838a24813b 0x141c51b4109946e))) (q (q (w 0x39d46db8108828f 0x196c02286ff0dee 0x1162b483b30eba 0x3662084c07d048d) (w 0x28cc09087871aae 0x1b343658a1f0a06 0x58e34286a28297 0x1140c4cd1111b5)) (q (w 0x1ee2022c1a70766 0x1e9c3f9418d8f36 0x1fdc10d429583e6 0x12f4188421b9016) (w 0x113e25e86968897 0x2292247c5630eb9 0x296400d8011002e 0x12ce3d58454892f)))) (q (q (q (w 0x2e2a25ac6c10bb9 0x85c33483bd0f96 0x136409284f48977 0x13a623f8ba0897f) (w 0x29b2288c6d3165d 0x16f229ec6f70df2 0xa040be456183a6 0x148c0ae460f8506)) (q (w 0x38cc09b415d81b2 0x4841994523823e 0x21ac2a446118db2 0x111c27c45499012) (w 0xa414a46b59a9e 0x2da14ac30b061a 0x1b2603b82cd011e 0x1d6e12c8261072d))) (q (q (w 0x2f423dcc28b0cd5 0x2a74581854501d2 0x1f0607d8bf08f77 0x16d23e5cb0b0ed9) (w 0x2a2a3eac48508fa 0x1f5e1d6832715ca 0x1f6637483611bc1 0x2714510850b1465)) (q (w 0x1f8e2858a288fb7 0x4fa259c4270965 0x1fc62168035007e 0x1d6411e87ff11ad) (w 0x1c0c32e85ff0426 0x1b742e447f38e36 0x18d4318845d0b8e 0x1fe610585f68fef)))))) (q (q (q (q (q (w 0x17c2404c0dd0525 0x18c2f7483d8c26 0x48419a48418be2 0xbbc5a383269097) (w 0x1f8e3f18a3a909b 0x216e09e80cb027d 0x2a7a42fc2131715 0x15b461148658e36)) (q (w 0x31c2433c7591526 0x142424b486b8f22 0x1c6c464870c90ef 0x200e4018242910f) (w 0x173a3f1c7e314e9 0x8f40f5888b8fe2 0x17fc31a863108ba 0x1fda44bc99914e2))) (q (q (w 0x34742f147f78dda 0x240e25785ba9193 0xcc253ac63d15dd 0x84c1204a9f845e) (w 0x326417c8a9e965f 0x2d965b2830a953f 0x2e862e48e790b8d 0x16da5e8c11d0889)) (q (w 0x17c1164c238aba 0x30be02f8c2e9933 0x4f2675c19f07f9 0x2f0c1924d118242) (w 0x22f44588829155a 0x2c8e59184f49a3b 0xc8a6abc1191571 0x2b441f944eb89d6)))) (q (q (q (w 0x258673889609abf 0x1ce45cb82190cce 0x2e2c3ac8add061a 0x2a645568b03153a) (w 0xbbc1f98835106e 0x1c6c37486ff075e 0x3e41ce4db786c6 0x2e1a6dcc3170636)) (q (w 0x20a437f821319ca 0x3396458887f117a 0x124c21c87ab1089 0x1be0c6806e8873) (w 0x28a40c6c5071475 0x1fbe3f7880a8927 0x381e38e852f0e6d 0x2dda73dc11b09f1))) (q (q (w 0x347438686b10d5a 0x4da74dc55f1d0f 0x13aa74ec4f71ae6 0x22f46728d1d1052) (w 0x13ae10983af0dfe 0x111a70bc0631c2d 0x19845774e9f80c6 0x2a64160808a9d4f)) (q (w 0x3aa638d87388117 0xc3419380c50529 0x2eac10c82ef10be 0x1c6c3738363171e) (w 0x2a7446d87b51052 0x3aae1d7886511aa 0x2962756ce9f1645 0x28a46128793031a))))) (q (q (q (q (w 0x1fdc30f8a70831b 0x13e40318c2a94e3 0x2662615cb2309ea 0x90a4ccc7f70c46) (w 0x2b7c6034eaf83d6 0x29e41b1871b07f6 0x274c54f8d6b136e 0x19743af83a3075e)) (q (w 0xb0413183eb14fa 0x29640c689ed14e2 0x29944cc82350926 0x124c6c08a5884c7) (w 0x46c6208d4e936f 0x84c44b4a9f837a 0x397c4194897846a 0x4844b2813d1882))) (q (q (w 0x236c402889713a6 0x1a1c1318c070336 0x6344f68a710582 0x1fdc30a8a651332) (w 0x35ac53c871b0dda 0x26dc53e849314b2 0x7ac0cd888a84c7 0x11741d787f309b6)) (q (w 0x117616086350c62 0x274c0908ead1d1d 0x118c131855f08ba 0x2664538818d13da) (w 0x299437689b714fa 0x35ac53c87f70c2a 0x4f20c6c49314b2 0x13fc51d426380e2)))) (q (q (q (w 0x636514818d1496 0x3aaa22ec3af1a89 0x2b7c1f944638dfe 0x111a249c6ff10ca) (w 0x7ac2e7463180ba 0x1fce178830a8c6b 0x159e2b386670ead 0x17823abc7a51119)) (q (w 0xea468147f7842a 0x222e10887a09067 0xb041f9488d9016 0x26661098322912f) (w 0x26de38f835b0e71 0x301a4e9c6651015 0x2aec54949ed8e36 0xfca514c6df0dee))) (q (q (w 0x292e1b38a3b857a 0x296634b826b0d1d 0x1a623fac7af0fe9 0xe8c1fa4a6588d6) (w 0x1cdc235868e94e3 0x228c4598a9d0c76 0x1fd410e446b9172 0xec41d4880e843b)) (q (w 0x29e65f281968feb 0x1f8a53ecb9b1781 0xafc1f9418d831a 0x351610585e28fc7) (w 0x301c755c6b90bb9 0x4343d04ead8cba 0x379e6f3880a821b 0xfcc5c582370615)))))))) (q (q (q (q (q (q (q (w 0x3ac641f88290f6a 0x389671280090fa1 0x2312759c0350859 0x1bc42e448c58602) (w 0x3ade07587a09d6b 0x123624a848d0d2d 0x152a75cc7731809 0x33322a5c81310da)) (q (w 0x2c1a409c54f0aaa 0x1a3c537486d8f12 0xdcc12b8830960f 0x238432284d084af) (w 0x20c665d893486e7 0xbe419a81e51921 0x3e45844cbb831a 0x20c641889cc9613))) (q (q (w 0x3aee1c3878d0825 0xcca75ec2c11969 0x8ac2f94ebf879a 0xf240f282669d83) (w 0x63419983350786 0x33e60108cf89d87 0x3b1601080290485 0x237a763c2f90669)) (q (w 0x3aea764c1bd03a2 0xd7c1844ecb83a6 0x1c8c66a4ecd83da 0xbbc0f685d099ab) (w 0x184c3368ca08ba3 0xaec159880a9d9f 0x1504297884e8577 0x288c2ab890c9da3)))) (q (q (q (w 0x1fce1ad87f29da7 0x299276ac1bd11fd 0x123428a854b08ea 0x7b41b5830894cb) (w 0x3b6617888a89daf 0x20f62e1866d1079 0x178a76dc3cd0ed1 0x9bc1214edd8426)) (q (w 0x27343c489d49dbf 0x3b8e30985c69dc3 0x3b8a772c2c10d31 0x6341e34ee38b86) (w 0x99e0c68266878f 0xf1205dc18d0175 0x6341c043c5831a 0x2eee0c68bba8703))) (q (q (w 0x2ee25bdc18d16f5 0x6342bd4bb9831a 0xd2e0c6834a8af7 0x312a585c18d1615) (w 0x63464e4c4b831a 0x2df60c68b7c993b 0x1eb2661c18d1985 0x63463a47ad831a)) (q (w 0x32460c68c9098eb 0x424abc18d12ad 0x63457e4011831a 0xb360c682cc95fb) (w 0x6a00bc18d002d 0x6341c8401b831a 0x28360c68a0c8723 0x9ca68cc18d1a31))))) (q (q (q (q (w 0x6344b94273831a 0x6fe0c681be92e7 0x35ba63dc18d18f5 0x63414f4d6f831a) (w 0xde60c68378853f 0x3a120eac18d03a9 0x6345734e85831a 0x344e0c68d1295cf)) (q (w 0x2822b7c18d0add 0x6343e540a1831a 0x6360c686c88f97 0x244a0fac26f03e9) (w 0x2982364c1c703a6 0x22aa418c9b11062 0xeac4074ee78022 0x314662888929dd3))) (q (q (w 0x3bae008801b1125 0x2262776c01b10f1 0x3bbe008801b002e 0x3b9a064c1430191) (w 0xf1a0a1c01b002e 0x3b9e206841305a6 0x3142778c0e90d91 0x79c007801503ca)) (q (w 0x6c42a4c518032 0x2b9c2084ef38022 0x3b9c1c5837b078e 0x2b8a3bac1d30eea) (w 0x8ec5734ae38376 0xf0c573423b9d76 0x286275dc413081a 0x3aec1bd8c9d15ce)))) (q (q (q (w 0x28661f0826686f7 0x65a75dc2fb13f1 0x194c56d4ee79d16 0x3bde1b1873e9deb) (w 0x38e277cc8110b81 0x5c7764e398c2e 0x9a41f94eed8022 0x203a77dc30b052a)) (q (w 0x241277ec35306be 0x78c18d4eff86d2 0xf846024f0183ce 0x3c1674981969e07) (w 0x1daa6a0c3e11a81 0x3b544894f078cb6 0x7f45d94ed59626 0x3c407b88a49e13))) (q (q (w 0x2b8c0d9892a9e17 0xa7e628829e95c7 0x31460e981c91211 0x99a784c6f51e11) (w 0x1d921eac3db07aa 0x5c00e4f0d8946 0x1d32787c0110036 0x1c7428c4f1184f6)) (q (w 0x32617980c88a33 0x3c4e0e481d111b9 0x3baa779c0171de5 0xf0c1334eeb802e) (w 0x3c5629c891e8787 0x99a78bc6610d2d 0xf241e14f19869e 0x1bcc600823a8787)))))) (q (q (q (q (q (w 0x3c6e310824e8477 0x1d62214c4290965 0x1ae45e044b38cca 0x3c7e137830a9e3b) (w 0x1ee63ac87b907e5 0x3c863c484c50b71 0x27ca1bcc79506f1 0xfca791c7950f12)) (q (w 0x6fc2074f2599ba 0x4640de8138881f 0x3ca631985f09e4f 0x4740898d6b10f1) (w 0x2efc76187ac9e57 0xecc49e4f2d85f2 0x2b163b78ac49e5f 0x234a798c6710be1))) (q (q (w 0x132c4694f338a9e 0x133c2de4f35898e 0x2e6a79cc7891e6f 0xe4c6234b9b8cba) (w 0x3cee14d8196988f 0x28b279ec47f0859 0x3d062808f3f89fe 0x3c0e18a8f0316f9)) (q (w 0x1c5a7a1c1111125 0x3d1e3128f458f1e 0x17342e484810cb1 0x3e45dd83149e93) (w 0x3c0478189f89e97 0x3c0e18a837f070e 0x326a7a6c83f114d 0x326e2e685c9007e)))) (q (q (q (w 0x6a53ac63b14e9 0xfe27a7c54f0aaa 0xa443ac4f4d9e9a 0x19f633e876c8523) (w 0x2da27a8c5571c35 0x15547994f538cee 0x296c1f58a829e67 0x3c961d88f249eab)) (q (w 0x3d5e18684e10e75 0x3d660cb8e930ed9 0x3d6e41f87b51df5 0x1b1673885c10d89) (w 0x107a738c1171e85 0xa641194f438712 0x3d7e128824d1ebb 0x15143ec88191ded))) (q (q (w 0x14bc5774f618dd2 0x1d5c3204f638a82 0x2e5c5578e1e8eaf 0x387e1ed8338955f) (w 0x1f627b2c4c90b79 0x44c19a4f679606 0x386e2c38e1a9ed3 0x3dae0f181e50491)) (q (w 0x234a7b3cf671045 0x32727b6c54d0aa6 0xe947744c6d98da 0x3dbe1d98d9e9dd3) (w 0x95e19d826d04ad 0x247a136cd6b14a9 0x228c349433b81d2 0x17460f885d09ee3))))) (q (q (q (q (w 0x301257ec29b15f9 0x3dce3928767094e 0x10a27bac8a3089d 0xa9419b4415882a) (w 0x2df477a8cc28853 0x10ca602cc0507c2 0x1ba471544338e0a 0x38ae2e8830e9987)) (q (w 0x13a277ac1c31249 0x10473c842d0716 0x191430985c70b92 0x6fa73cc5c30de2) (w 0x1bc470941bf92b2 0x17e40f181e91c27 0x3de665b898c9eef 0x3dee4ca860914cd))) (q (q (w 0x3df643f8aad1d59 0x3dfe0dd8119191d 0x31960b5808518c9 0x2b6a794cf290be5) (w 0x3ddc4ba4f818ca2 0x5c4314f778c12 0x32727c1c01b0022 0x99a350c6a10ce2)) (q (w 0x2b7c5e14f858c9a 0xbcc17887f69f0f 0xf6450c4f898d82 0x1ca4684826687b3) (w 0x66c5384a198d9e 0x34263098db294e3 0x2f1a141c28302e9 0xa741734bc78d02)))) (q (q (q (w 0x4f26d9c0c10172 0x1e9c77e4f8b8232 0x19442ac87469f1b 0x217c4128d9e9f1f) (w 0x3e4e0e485bc9f23 0xe5a5e3cf73178d 0x8a470f4f958682 0x194c7888b009c3f)) (q (w 0x3c4617787d89603 0x2f2a753c65f1d4d 0x2f2e1ef81191e0a 0x2e8a782c1ed0615) (w 0x14840af4f879f0e 0x36606c8e189f2f 0x2ab45818bc30619 0x2f0e1f98835106e))) (q (q (w 0xc32034c0690481 0x357e17783af1abe 0x25a270cc0711429 0xbe43e049698dd6) (w 0x2b8e0b08ae28f83 0x3412738c1191ce1 0x1c047264d058ee6 0x30a63be8c289c9b)) (q (w 0x33d23e9c7890fa5 0x1bdc6a84cf58e12 0x2e4636f8b909aa3 0x391275ec6091d79) (w 0x1b8c7164e458e06 0x3e3e3788f8e9c5b 0x9521c8c5930721 0x17ec64142558dbe))))))) (q (q (q (q (q (q (w 0x2cbe3018b2e9f33 0x217a432c6ff10c9 0x2774037485f8e0e 0x3b763838edc80df) (w 0x159a5efc6e717bd 0x7341bc45678dfe 0xa7e190829e839b 0x3582064c0df0191)) (q (w 0x1b9c77b43798dce 0x3a463738e909ac3 0x1eea0c6c00f0319 0x1c0c25d47bb8dce) (w 0x34763818d1c8977 0x3aea54fc581153d 0x18a453a4ebb85f2 0x3bde37f8f7c94eb))) (q (q (w 0x1eb2753c62b1d4d 0x1b8c72047ad9e02 0x2ef610b8bbc9c83 0x3e42756c6ff1d59) (w 0x32d45324f7d8e06 0x207e383881e94cb 0x393a002c7090009 0xe1c11d4e4f8dce)) (q (w 0x6360e7818c8477 0x2ef23ddc36f0f75 0x161c6024bbd8e0e 0x236c3608bb4980b) (w 0x2ed632e8d9f15e2 0x3e4631c86af1141 0x299a7cdc4990bdd 0x3bca7cec60b0c0a)))) (q (q (q (w 0x1ca47c24f9f898e 0x3e161c0874b0e9a 0x13f427f8d6b1445 0x13f427f8a229f43) (w 0x2b36566885e9f47 0x13a434f867116f9 0x171c103842d0992 0x1bcc30985c31a12)) (q (w 0x1782274c6450f12 0x8f2693c3251a4e 0x1f0c41d4fa58bfe 0x5440ca40b18162) (w 0x3e9e73f813882a3 0x3cfa7c3cf8707e9 0xf8433e4fa19f42 0x1dc09b467d8b2a))) (q (q (w 0x243407489aa9f53 0x2f1c1a083e29f57 0x3cec1f243e38eb6 0x3eb645188269e77) (w 0x3ebe2fd86031335 0x36b665b8dad1ef1 0x10b27bbcf771289 0x14047d04f7988f2)) (q (w 0x3ec60e48cca9f43 0x28927d9c1011c89 0x203a7daca2b0bf6 0xe8c40b47bf8f7e) (w 0xb3405e4817861a 0x3ede1148266859b 0x3ee62a685531cd5 0x2bf62068afd0825))))) (q (q (q (q (w 0x243a7ddc29b04cd 0xdac4074fbd8aae 0xbc41864fbf86b2 0xd7c15e8d5e9f83) (w 0xbbc0f680049f87 0x6a002c3211386 0x1f24077415582aa 0x274a3cdc9dd0f36)) (q (w 0x12dc34c86970c7e 0x2e2a15dc84f0576 0x239231fc3bd041a 0x25423e4c2c1058a) (w 0x13442da49519822 0x3f162648eea93a7 0x1e9a44dc8111135 0x3f1e7df80df01ca))) (q (q (w 0x39aa7e4c6f11a11 0xd844708fbd03b6 0xa8464e4fcb86a2 0x2caa7e6c4110826) (w 0x9d43524b2b8c36 0x1b3c62c4fcf8c9a 0x3f4e2bc8dd69fa3 0x17ba741ce831f69)) (q (w 0x7542684fb5893a 0x28ac2ff8a249fab 0x17f44ca4f9d9f3a 0x3f5e7ce899b131a) (w 0x3d4a6b7c1d31add 0x13a473c4f538b06 0xec415883f889d3 0x3f661a181909cf3)))) (q (q (q (w 0x1b3c1c583871741 0x2e863228ddb15da 0xcc2168c2d104cd 0x84c77b4fdb8456) (w 0x300660089489fbb 0x29ba7efc0710269 0xadc1fd4ebd9d7a 0xa9c64e436586ca)) (q (w 0x73c05f84130822 0x22b2153c2df00fa 0x540f181e50212 0x432084c019001e) (w 0x18ac5834105820a 0xa40f9410d8c52 0x3f863038a30960f 0x3f8e4ea8607138d))) (q (q (w 0x24627f0cfe11505 0x27827f2c90d0c0e 0x28c27f3c9e90c02 0x27a27f4ca6d0c02) (w 0x1c327f5c9ef0bf6 0x3bd44c34fed89d6 0x3fbe0e885b49deb 0x283a428c36110a1)) (q (w 0x3c742194417882e 0x283e32e887f155a 0xaf41af8f1f1f31 0x3e661d883f29e3b) (w 0x1e6a7f8cc5d026d 0x1d44524ff3818a 0x6b40d788dc9feb 0x26841d789849fef)))))) (q (q (q (q (q (w 0x1a0625186809ff3 0x43653784bd0219 0x360e75f86cd1b05 0x3fee51c850b144d) (w 0x29cc7fecc4314c5 0x141c51c4fff9ff6 0x1b8c3865001944e 0x20fc4288916a007)) (q (w 0x310444289b50392 0x214c37c85e51d1a 0x29cc10589390746 0x34cc19989570712) (w 0x18ac4b783eb1646 0x1f1421784bf0c5a 0x27ac36c86cb0afe 0x48463f86d1183e))) (q (q (w 0x22d438645e593a2 0x40042f28a56910b 0x17967ff8a7b1492 0x31d439885c51295) (w 0x14dc51c45c5975e 0x26d41bc89ea8e63 0x3c472f8852916b 0x314409c8c41027a)) (q (w 0x18a41bc836f122e 0x13d2429c1210c5e 0x43451349179c22 0x157c3ae410d8bf2) (w 0x31d619b8b230746 0x157c53185e909f1 0x18ac317875d1782 0x16445ad8e9e9a67)))) (q (q (q (w 0x24e436c84f509ee 0x34cc1d183b30666 0x43444e8aad18ea 0x295c38a89eb14de) (w 0x35ac3758d8d1b1e 0x111a086c1210c56 0x13dc70b84a10bd2 0x1b3436c871509ea)) (q (w 0x3ff25adc1210666 0x18ac31685f915e2 0x2d6c1d1820b16a6 0x1bfc6de85de95e3) (w 0x1c542fc85e914c6 0x13e427a842f0d96 0x18ac3178af10abe 0xe8c10581210c5a))) (q (q (w 0x1cc452b45df96b6 0x2a7466b873710a6 0x26d43738c7511aa 0x29dc2ef833505f2) (w 0x18ac3178629021a 0x180c417410d8242 0x29ca2efc62d0c56 0x4364e8810d1ff6)) (q (w 0x3282316c4d91ae9 0x1b2c27947318cde 0x292408685e48e6f 0x1796106888c821b) (w 0x1e6a417c65b0ebd 0x1e844278ed10a66 0x514403485393ba 0x297c3c78a80911b))))) (q (q (q (q (w 0x1d6434483789493 0x20543da8aad119e 0x1b9c177830d1abe 0x16d2578c7030e36) (w 0x113a2c2c5851bbe 0x3a45d14b5b8c16 0x7ac2df85c89943 0x1e74441823d0bba)) (q (w 0x34ce09083388b7f 0x36f61118ec71995 0x28d4312814b0e29 0x17e462d86968297) (w 0x1bac51e87150092 0x2a74451896d1482 0x130c1fb88371076 0x6b40a58a3d058a))) (q (q (w 0x28d402289310232 0x2594434404986c2 0x111a0a5c07b00ea 0xfde27a84f70b22) (w 0xccc6efc6cd184d 0xe8c0244e118232 0xf3c4f18ab91c22 0x26b448781b911de)) (q (w 0x6cc09d8dbd1cda 0x2b3a024c1191f16 0x12452181191bbe 0xcd41228b528093) (w 0x1ec03a88690602 0x364a024c1190092 0x18c1164d938c4a 0x31226dec5f10bde)))) (q (q (q (w 0x1dcc6a44c498542 0xf461e884d09a93 0xf426efce09088d 0x1c9c22d846103a2) (w 0xf462a685b70b66 0x275c1778f671c89 0x3a361b0898a9c23 0x116c2308d6f1fa9)) (q (w 0x2263df80889da3 0xf423dfc0630671 0x3d9e3c683d18aee 0x3f564d68fa1135d) (w 0x16f276dc5791db5 0x258c3c6854d1da2 0x28fa768c1d31ece 0x3e843ef878d0e26))) (q (q (w 0x144463647df9da2 0x12bc34c86390e9a 0x1c3445c88a30b7a 0x28f40ea8609192a) (w 0x1b8c1bd898f1ade 0x1f7c37d8fd512be 0x2bd40e98ed11f42 0x1e343938f670a9a)) (q (w 0x80c1e1840c8df7 0x37d23efccf1070e 0x1d6257ace6b1f72 0x182c5164c6d9d56) (w 0x1bc45d08cf194fe 0x2e862fc899d0f1a 0x170c2fb81e51f6d 0x36b42748b409beb)))))))))) (q (q (q (q (q (q (w 0x3fa274c78d1eee 0x3e844af4ed18036 0x4842cc4f6792c6 0x238464e8f7f191e) (w 0x16dc0ed85bd09a2 0x74c14f86fb0f1a 0x39aa14fc1d51ade 0x3d9a2cccd0b1f42)) (q (w 0xa7e14f86fb916e 0x35ac7d087db149d 0x1e3437d87de991f 0x1f6c51f47df83a6) (w 0x3d9e2728fa11adf 0x35ac7b38c8f1465 0x323c0908d6c991f 0x1bec1bd81d50fbe))) (q (q (w 0x1e340e9829f0aae 0x3fc03f813e83ab 0xdee6248c98853f 0x1bee27986d50bed) (w 0x1bc42e686d509e5 0x323e313803d0fbf 0x323c09f80330fbd 0x12741bd86fb0c4e)) (q (w 0x30e42be85bb0932 0x47c08a829f0022 0x1e346b587f11ada 0x155c2a981d303aa) (w 0x5c223429f8a9a 0x142c7c1437b8932 0x15342a98c8f9eda 0x35b628589c69933)))) (q (q (q (w 0x142c4d54f6793ae 0x1b8c5b24f779376 0x1c4c0f58a3f0486 0x325430586f11842) (w 0x1b41778351147a 0x2384264847d08f2 0x263c47789ad1392 0x15840ea8a1f1cd6)) (q (w 0x74c2db857703b6 0x11e46104b658f1a 0x3a40f58f0f08fa 0xbbc3748e2d0616) (w 0x1bf4374870c9eff 0xd441c68f7e9f6f 0x3dfc1b9874c9eff 0x76c7db88bd0f6a))) (q (q (w 0x2e821b9c4e90f1a 0x3aba274c5f91c06 0xc3440d8c210f3a 0x29fc48d82c301d2) (w 0x11e40368351071a 0x28b447084c908fa 0x13a44ce88d311f2 0x158456b82ef06e6)) (q (w 0x74c2db857703b6 0x3d9c5b286e90f1a 0x2d943c68ad703aa 0xa7c5b28f7706e7) (w 0x132c14fc78d15ae 0x15dc0ed85610286 0x50e3c681d30b6e 0x3bbc1058aad1945))))) (q (q (q (q (w 0xefc7be8d1d1162 0x107c211892d1f6e 0x3bcc7758cd108ce 0x34ec6d680170036) (w 0x3ce479a84cb0ade 0x15fc2c0814306e6 0x16dc0ed855f0aee 0x2b5c0e981d50ac2)) (q (w 0x131c64c41438f1a 0x16ec2be8c8e86e7 0x154c3c68ad703a6 0xdcc14f44e98a9a) (w 0x13a40a1878d15ae 0x37b414f41438286 0x74c3c68fb90afa 0x132c735429f8286))) (q (q (w 0x76c2bb8b6506e7 0x50c14f85610b6e 0x1920a1c1d30f1a 0x30bc038809f087e) (w 0x19657a8869023e 0x323c14fc57d1bd9 0x153407d82e900ca 0x238457e82770536)) (q (w 0x300445781bf081a 0x1bcc76583871a4a 0x2b5c0e98143060e 0x3a2404c40658f1a) (w 0xa9c7e68b1b0996 0x2cdc09f838b193a 0x1f420984110212 0x74c3c680ad05be)))) (q (q (q (w 0x111c633801a8133 0x2cac66580ff0266 0x2cdc624823b1e36 0x1e3416384110552) (w 0x3b42056c1d300ca 0x2b426885610a9a 0x2cdc04c81d30476 0x2b63c68065058e)) (q (w 0xaa462486cf0095 0x74c3c682c70822 0x216c26c8d751bb2 0x158423e80ff022a) (w 0x2cdc11d80ad0aa6 0x74c032878d058e 0x3a45818e2c8097 0xbbc19388691046))) (q (q (w 0x285400e88ab0e06 0x40408a8c631126 0x75402581391b4a 0x97c3ba823b15ae) (w 0xe8c2098351166e 0x1943c682c70822 0x3a240ee404b83a6 0x1e341638c490096)) (q (w 0x2382025c06503a6 0x1e340078011193a 0x11e40f18c20815b 0x23842b08c9d08fa) (w 0x4260e9878d0aa6 0x5c099c50b10d1 0x42400d88d31f06 0xf4456b804b015a)))))) (q (q (q (q (q (w 0x1f7a025c1d30f1a 0x330480140ad8bf2 0x34d46b6810985de 0x50c42689c88287) (w 0x40469a86e3015a 0x3220a1c3a309f2 0x31947df87a709aa 0x18e434988a70fc2)) (q (w 0x85c10c86f10e92 0x82c37d8a690cba 0x29fc53984f90202 0x197434940c9833a) (w 0x38e43a48a690c72 0x3eb4196429b8de2 0x29fc17780c90536 0x23e449e8a871236))) (q (q (w 0x270c0a18a3f13ae 0x17e41d184f90202 0x142c4d640c98fbe 0x3244dd81439356) (w 0x26411d8ad703aa 0x1fc42ab85290916 0x12745b484af03b6 0xabc20684f90236)) (q (w 0x30e422b80650826 0x15f40e985bb0932 0x29a204cc78d0096 0x26469a89d70e0e) (w 0x2b9c06e83491c72 0x103400f81dd007a 0x75464e845f0826 0x19422b87f115ae)))) (q (q (q (w 0x45408f849d16d2 0x16ec24c873709f2 0x12c2be81d30f1a 0x2b41df81088133) (w 0x25e449189811a6a 0x4040f1894d1292 0x312412340ad89f2 0x1ec0ee803d058e)) (q (w 0x454056845f0132 0x13e45b4811b023e 0x16ec3f88499093a 0x8ec02584570afa) (w 0x2b5c0e981d500ca 0x40471f404b8f1a 0x1966bb84f7125a 0x2665908af70e8d))) (q (q (w 0x2b639e86ad0e7d 0x13e427b851f0b2d 0x19dc21e85ee8193 0x8ee31e82948213) (w 0xa6e1b383570ad5 0x29ba153cee91a79 0x15fc75c42c7996a 0x97413082e885bf)) (q (w 0x3b3c031883c85d3 0x13a61b68f048717 0x1b4438c831f09e9 0x5c41a1839c863f) (w 0xe76296845482e3 0x1364180812501b5 0xf445948f828a3f 0x1a4e36c84f28ad7))))) (q (q (q (w 0x1cf620f842109e5 0x28a239fc3511b81 0x1d6443d47758abe 0x21a23c6c65b0cda) (w 0x3e844e447df8a12 0x14044f2484d9396 0x2c5c355870c9247 0x253641a88391532)) (q (w 0x190e40888910c85 0xc6256bc78f1805 0x67c1a88ae795fe 0xc1c1d984030926) (w 0xcd46178e6c95eb 0x24c455981bd1e4e 0xbe416087c115ea 0x263a559ca37147a))) (q (w 0x29045f78ab30c46 0x1bbc1f58a431ad6 0x2ace60b89e315ae 0xc1c1a8836915cd) (w 0x15cf 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,421967749017621098016838501415330152333316),(3,9445881507354093740192),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(22,126033025614159698469126149),(34,4685909879624235917343),(35,886400735277397600362601693191),(36,1121496923871895636),(37,139103322169537),(50,3456921795629737614559920598234507849431965746),(52,89464347903039054343880711),(55,2656412220204165152772),(68,262466260059102798556430442500),(69,11474383756343523115049),(75,4462669916623847844076646281920645),(76,77380587570808036982833302),(78,130857387352233),(80,7121289985950399873183),(86,1711436585126035516),(88,97019248719316160239206408),(93,4422080338314117699579800034803847),(99,126450683093077),(100,76775054655261157344133270),(107,100067639189659),(108,14363025563),(118,14462751817976295047214),(130,14647106643980540108804),(132,9408884439714182652111),(134,7181353014),(147,869295344739147911),(151,7896021713497137275014),(153,657599221734514761),(161,12080586804),(163,126450683093065),(165,8486470640745078399060),(168,67103463518288104782012566),(170,75566055071188231870718099),(172,981890832444645522),(174,116010960257179),(177,5152328797761643523430703074508974),(184,9298154414233064145051),(185,66800826099900788803485832),(196,1724914395572043808),(198,7121280977100065587333),(204,4503234732205480656826965045690510),(210,711654512695975969),(213,131947905556497),(223,77380587593311189900599458),(230,8892344059559316570269),(234,139103321989303),(236,1153045212618539184),(237,1153045214430617760),(238,92919471177861),(239,11806488200064943783967),(240,2039977),(249,1315075283132653572),(250,1315111018065862660),(260,810742502202318980),(266,2150190453584585897409895756611588),(269,262460819745340580137078677510),(270,262474118076930293647676858374),(278,819750800968704134),(279,1035923583082487942),(280,1035927981128999046),(281,1035927981531652230),(285,3434484921033274554085603151239220394750787590),(298,13872514559911377379369),(299,307041168638461097597651427356),(305,87970997739655),(307,102266259734690),(310,1139547610358268000),(313,631417429234200762587020525716),(315,76472859994752709356159124),(318,66497856833789775383339156),(321,71635791567149200395419796),(327,11437512780695877312527),(328,115457101795695838296924199),(329,11363739315200122454036),(330,51177630760659505729110241412768743430),(331,128452426897000134244352014),(333,21104029996757999467943174895263260718),(335,9445746393866841620625),(339,67128407373934418065678652638176313366),(349,4416048466056957611287766147088211074752135209),(355,1657456611449176112),(358,515041393876433066745964642444),(360,8892168410377017901201),(367,1148557008301646014),(372,1080966726785761424),(386,79172421296209),(388,1387141674136010772),(392,314470926191642825358326612016),(394,103366241058964),(399,115461677007078480159907902),(401,1396149973036613654),(405,11437512780696078565398),(413,9371648620261259255829),(415,130870721258093759498174490),(421,105015844151461),(422,1099002567986733211),(430,14020088509750529450013),(434,11806208965891655467037),(441,8302016732800855711828),(442,307041168527758110209454997532),(444,14020088513050138124341),(445,1035947775090065607),(448,1139514621251829917),(452,109413689344135),(453,140203907670151),(456,77078356138419626764943519),(461,1135012671898681500),(462,1010196854899879905402200621122),(464,2576168112700828905866535981408297),(481,869299743725289634),(482,869299742987010207),(483,1148524020670759074),(487,106113543618696),(488,1153060607929049303),(490,860288145685758111),(492,1148522919883980959),(497,348491518001450541242993035496662464970908),(498,5152281742740121736583994464714894),(499,1144019871287656606),(501,140204444647649),(507,8486470663285670854790),(510,314473344264642967556124311583),(513,38388006850631808615448607),(517,1153027620096827559),(519,633898145016045481903791554720),(522,262470492295739760873408970758),(523,13208949690512576405571),(526,887298196832829572),(527,896305396087570564),(528,950348591616016516),(529,124804368744580),(532,1076464776828543126),(534,13691822212),(536,108203214796074095909396553),(537,108202919607636519910301769),(540,274848683283127074027672223748),(541,12027736550504854511622),(546,117661570228358),(547,126457663250566),(549,2576145827361938038853907807453232),(551,111225344864159682557190192),(554,15053020595190753755202),(556,923326993851793540),(558,2576123542324171682469133957726216),(559,932334193106534532),(561,314474553079777614694311190581),(562,986377388634980484),(563,119860593524899),(565,933444573054567718107344601165),(568,114852565098911131373248581),(571,1148557009979580604),(579,76473782561672966145056988),(582,13577312602189103489072),(583,14093884489946423287870),(585,314474553079777614144354091056),(587,1008926177124515936),(601,115457101795695841719599151),(602,108203214782563847118413862),(605,4686022490505305563183),(607,122060220588179),(621,314474553079777614144353992736),(622,119861130453138),(628,93091900318791571029205033),(629,933445176853336177676560818217),(631,69521167678161807717236870),(632,14966907031),(648,1153060608667254963),(652,126035128804232467466305562),(655,968374535534575763),(657,999917325514866823),(659,9408852908469007302810),(670,139653412757623),(676,2150173130585465956269840052797468),(677,2515281263158786803703400460992540),(688,1153045214430625985),(690,15938558905564990767164),(691,14093884496543895789647),(693,633901773564549401548034785352),(695,1013429776952729733),(701,68009604521225754697244822),(706,68010194853064910488985750),(716,1139530566855147724),(735,578520570006689934129253466007215079235622),(736,27381252195),(738,77380661434361466257318050),(741,129757942939812),(744,421971238626495623837783361260723659489286),(751,36574359997420315548655654),(754,2150098843603716459575852614696964),(755,77380144848956314797605031),(775,8744747577974843482260),(776,118211661512887),(790,8486515702030119624841),(792,126457663250575),(793,1144046262788087982),(794,1099008066618687525),(795,1144052860663316666),(799,93696437024583479422476329),(800,1639371844329504812),(801,37480722275684918933962796),(812,1135039063399170220),(821,13503521126143398363182),(830,1148555357825917087),(831,1144046262788341966),(832,1080995317645107374),(833,1144046262788145326),(834,1144045712428351662),(838,118211594469559),(841,122060220711091),(848,42540427911505465924779328036943560866),(851,77380661380308928101482672),(853,1396180210076278806),(858,67103316016394208050987140),(866,4817127040286137966448878706248486562033737734),(868,106113677393948),(878,13691822245),(893,8781690632659889864870),(904,1103508366972870824),(919,9003029041897000100018),(920,1085495069048955078),(923,134705074331846),(926,8191322731717166416004),(927,815249400095998013),(928,77682819061743789494739122),(934,1153060608667254972),(936,1148536116574019782),(938,8486515706432528638086),(939,33853944816841031409844268),(941,864795044384989340),(942,1720444884026638398),(943,38387453479834795660148768),(954,8227819882754733834302),(963,968374537145360519),(966,63475525451249372615276299101779443774),(973,3099179116718851145732),(974,3481897),(975,1769950938648330244),(976,1787965337157812228),(977,1121526065158439108),(978,1751958533056086060),(979,1823994134176776196),(980,3318039),(981,1842008532686258180),(982,76775792421428668772040852),(983,1769972931565568044),(984,126035128903311657187844116),(985,3514653),(986,3547445),(987,3137845),(988,4259940559476217273453168278638742062718500924),(989,1878069769794920477),(990,2535600817613557656686692804059165),(991,7342659925882862485639),(992,12282404997),(993,3481873),(994,1148541614467629239),(995,124826092160020613624643610),(996,756683909819277361),(997,77078245444448234050519202),(998,3350805),(999,3252503),(1001,9335137996365679403184),(1002,1067476821644779680),(1003,292173496529775496914805170198),(1004,11363577191111095369757),(1005,1753209),(1006,3416349),(1007,657599221734514785),(1008,3547421),(1009,11806208975238779445265),(1010,3547423),(1012,3318049),(1014,3219749),(1015,1319612968828518444),(1016,13691822240),(1017,11363757363134139375652),(1018,14905541226988472623148),(1019,32702415023542671729326757736682564768141433520132),(1020,1071983720075411495),(1023,3449129),(1024,1148555905367113890),(1025,299617157098853683939135225864),(1026,3547433),(1027,126035017979635242799349786),(1028,11363865452273706901540),(1029,1783483730447679532),(1030,14499618272979467206722),(1031,1819512527466643500),(1032,1842030525603495980),(1033,8302030241949530955840),(1035,762626378090587292930887032852),(1036,3121461),(1039,3456759802610970310560007358970267057571020804),(1040,38388006895667805359087654),(1042,3137847),(1044,3547447),(1045,14942340130748496445506),(1046,26643054691),(1047,72238003618342918676676640),(1048,8264708851355110244382),(1049,14093884494345342033979),(1054,140203907670182),(1055,3547457),(1056,1071984270166999175),(1057,3318087),(1059,3449161),(1060,3514697),(1061,118209782366374),(1062,139102583701558),(1063,14610298737421724516418),(1064,11806208975238309601309),(1065,2535563671855190644012429787316228),(1066,756685010740740136),(1067,3416405),(1068,3514709),(1069,10738622600),(1070,3449175),(1071,11437445230550093045801),(1073,80273342496840),(1074,14093884498193834369086),(1075,4259615217133407037068699517697311712884391967),(1076,80273342496852),(1077,16712081601),(1078,1139543211976859805),(1080,864771401797632064),(1082,14056855885013754445856),(1083,8265123243004034752597),(1084,1134987379439861884),(1085,1143994578694602878),(1086,1080944183911415920),(1087,3383655),(1088,3449191),(1089,3481959),(1090,1715937986401435752),(1091,314474553374993101358482817084),(1092,963850593599782998),(1093,119988322814690197361541124),(1094,1032478867289171909012273487901),(1095,37480722203628425615786028),(1097,819735405523927094),(1099,11806425149670295044137),(1100,1035908187637710950),(1101,277332120402588641210264829996),(1103,2535603292889062655211326757535792),(1104,2393604140929220610521119093817382),(1105,3481969),(1106,1008886589873487968),(1108,124826092412252981700476978),(1109,810728206269186100),(1110,657604719426961424),(1111,1153060604975915181),(1114,114855037223830736656498795),(1115,14429905059),(1119,1134992872366907445),(1120,419247152002633912475140212974032112369668),(1122,63475357754257671850197139),(1123,419247152002633912475140212974033521770502),(1124,7261652348470038079608838326902822),(1126,15790975927630359339028),(1128,3137895),(1129,1117012568181407864),(1136,9445872500153832145056),(1137,37782068102212808392048669),(1141,1116993323036344440),(1152,1071984270166646959),(1153,1153045214564450385),(1157,9445818464106941522125),(1163,999917327528419478),(1168,1153054010859307153),(1169,963875881494421568),(1174,711649014467035166),(1185,1139543210634780829),(1187,13872496543863466238055),(1189,1148557009912430780),(1190,97020761667621763777224726),(1191,1148550411231920335),(1192,76775644847480476873769104),(1193,4464580473187998277652),(1195,9408663734191759048854),(1196,1153060609002537147),(1198,8301958157414907936913),(1200,2211017883516157902312198535028742),(1202,126458266828947),(1204,1148557009912176828),(1206,14020097521897922011165),(1208,299617157098853693286393544736),(1209,8892344073304956797065),(1211,4685968444011913281567),(1213,1157533419083047045),(1215,945899833727092297571810943031),(1221,314473344264642967556929617951),(1228,11437445230550092947478),(1236,8120885332),(1243,14020088509751603191861),(1249,1491011),(1250,991319),(1257,594279229125681128751108456592),(1262,67),(1263,1035926876180766772),(1270,14093884498193834369118),(1276,633902378470167539338148495518),(1278,1144014365272825887),(1280,2454463750954141672437497559515153),(1281,111225344864159681416273961),(1282,299616552193046385068060434461),(1283,1139543211977179324),(1284,8892344050210917433480),(1285,9445818456959444811983),(1286,633901773896662832675353378978),(1287,1022576860013929463193266626622),(1288,819741998432395327),(1290,1116972980930379896),(1292,626473528865958842727098843298),(1293,140204713058524),(1294,6493974569610130817105),(1300,4686036011203080994878),(1309,11806425149670295044141),(1316,9482761497890326970464),(1317,11806479219254303899693),(1324,13577312605488242360365),(1330,61147003104702867452716371966354128924),(1336,1441256894924070972),(1338,309519165997544756919495245870),(1340,549707644132933932576710770832),(1342,63477898215840277688793395428265082942),(1349,11806208974138932191261),(1350,991329),(1351,104465887043734),(1352,37783212016539602115731488),(1353,14093884498194169839678),(1354,14093884498192558907423),(1355,6383316631413488566420),(1356,3383607),(1357,14093884498192760234015),(1358,3416445),(1359,1040455223410442399),(1360,1153061708313116883),(1361,544759509646406076895413289100),(1362,11437535333329435811862),(1363,11437512784544503603222),(1364,1148557009912430812),(1365,140202162667679),(1366,3383679),(1367,2576175539736011340463570250334263),(1368,314474553190408551085539557407),(1369,75264118786695106138923092),(1370,130300450308180),(1371,1157562001754161216),(1372,123705729663112),(1373,1724945185656176744),(1374,3121473),(1375,12950091770787864870978),(1376,106113677393950),(1377,675614717339238430),(1378,9408979025203170083004),(1379,9408852909568585900192),(1380,140204713124072),(1381,1013397337400311944),(1382,11400551742402673942569),(1383,1148518522240098454),(1384,2629941),(1385,11400380605617169367072),(1386,160950945671151468505186172948),(1387,136905372737717),(1388,1013428127752511638),(1389,9445881522748867313852),(1390,14093884496543291547703),(1391,3137857),(1392,102763159193687218027266068),(1393,88521222651934),(1394,2629943),(1395,73751153519556521301123133),(1396,111527760786504077349011494),(1397,136905640345652),(1398,1153060609002799292),(1399,262470492037476332793191841836),(1400,2576175538828136249009048058765332),(1401,1098981675319402643),(1404,3088693),(1405,1139538264241840292),(1407,81919253839900),(1408,9445872504003532390573),(1409,3416373),(1410,9445872508950931939516),(1411,1315075283132653589),(1412,139100503318685),(1413,1148522920622260386),(1414,1724914395571945504),(1415,968374535937245319),(1416,88521222914112),(1417,88521222914078),(1418,127554691555464),(1419,3449209),(1420,3088705),(1421,7047444454062500708488),(1422,1098981675319574661),(1423,1013428126947205270),(1424,138003139313814),(1425,999917327058518166),(1426,1139534415481462938),(1427,9445872500154973159629),(1430,1153061707440586911),(1431,89464975227449398050234376),(1432,106115020071048),(1433,83021986971678),(1434,10939973686),(1436,1040445326731427912),(1437,292173496603584993958035767328),(1438,11400650854583918886972),(1439,309521886338902304169849552916),(1440,126455112474729),(1441,16912449633),(1442,12080390196),(1443,1400686012485501032),(1444,3121463),(1445,2576175539735826751410799137669158),(1446,1099005867595538637),(1447,12214607926),(1448,11400659830442998251558),(1449,2040040),(1450,1157562001888280640),(1451,105559626424384),(1452,12885696576),(1453,111225344864155832655675433),(1454,38385793119740276106379296),(1455,92365486891048),(1456,11275083816),(1457,314474553190408538990710325280),(1459,87971467427973),(1460,1148557009174143198),(1461,309521886338902304169849667620),(1462,1098994319703179412),(1463,13540387581146570522690),(1464,2271904730338006202848682145497134),(1465,6004197427546102059795050794393638),(1466,1153061709319880926),(1467,38387896201690914952200230),(1468,7261870196599025378302320429162534),(1469,76171329727821077353693380),(1470,1139514621721690274),(1471,14130768977492932526140),(1472,11363716799950899028004),(1473,1121496924677243028),(1474,1139531116677685405),(1475,11437553318590417354790),(1476,936835043887792261),(1477,11437512784544503603238),(1478,1098984424098644141),(1479,11437553318590417379366),(1480,14020097521899533074524),(1481,1139538264241643693),(1482,9335151503865624019122),(1483,14020097521899197399100),(1484,77077913344508114605703313),(1485,886403456061535570322036416582),(1486,9445602264932790042685),(1487,314474552304843223513463832608),(1489,287221736446443471758726266900),(1490,9445818464106941382829),(1491,1099005867595505828),(1492,309521886338974364513270726688),(1493,114852565098911132782436397),(1494,520014597561169297226174272228399463759921),(1495,140754200363189),(1496,277331515939624790701357154348),(1497,1098981675453816996),(1498,2576158207669025284389225705693222),(1499,14832672933),(1500,869298644079460514),(1501,851279847053607069),(1502,108210298305266000844955695),(1503,1098977826827509908),(1504,14093884496544566927422),(1505,2576153250165031468994611160416276),(1506,11437373174605322436639),(1507,77380661434356521609183406),(1508,8855148793948214386743),(1509,631424986754742959874925396127),(1510,118211593625623),(1511,62870636653085369849487502),(1512,963883583311110295),(1513,7674566190327676371077),(1514,10067542049),(1515,8191075032088595030158),(1516,93696104744499372399837215),(1517,287221736446443471758726299680),(1518,38388006895662307666608159),(1519,14020088513050473570349),(1520,14093884496545103724606),(1521,9298023808193998979227),(1522,113260906021007),(1523,67101286662874168734933134),(1524,96718234826099057001496593),(1525,6490995042706660274804602572111902),(1526,7084252354570109820981),(1527,16712007861),(1528,99517748904069),(1529,19647332212727234408218646),(1530,8302025743298712887456),(1531,1441240395807178812),(1532,14093884498192089227295),(1533,104465887019167),(1534,9445818464106941358256),(1535,113260906135695),(1537,17181909173),(1538,633902378470266636671556796575),(1539,14093884496544566927454),(1540,2576175540341064627155384631164976),(1541,9445746393866908729503),(1542,1121530463808979169),(1543,9408979022453182972082),(1544,1144019871287582878),(1545,127558852591782),(1546,136905574064321),(1547,136904298733749),(1548,1013428127752904902),(1549,123709756727494),(1550,118210789040275),(1551,9408965501208202059959),(1553,633901470742785174533391515804),(1554,2097401),(1555,16712106153),(1556,1148550411231879313),(1557,69521425950584441060737174),(1558,15200626083974682902576),(1559,11208491143),(1560,1098977826827403397),(1561,114852565098911130903347229),(1562,136904834941000),(1563,118209782243382),(1564,9445818456958974943392),(1565,9445746396066401747101),(1566,9372081014208897974367),(1567,70428452356703584127434902),(1568,10738647173),(1569,2040039),(1570,136905372786913),(1571,139100368961693),(1573,77380144655277889642840224),(1574,1130537659036631188),(1575,11806425149670160670752),(1576,123705863176220),(1577,103366240837765),(1578,126451958226985),(1579,16912425077),(1580,1153060609606951100),(1581,1080990362929848404),(1582,1044962122310688903),(1583,124807187701924),(1584,124806717800596),(1585,1144032512986611838),(1586,3166850113202627106908418604445470220431294481),(1588,1148541614467629206),(1589,132506654916774),(1590,7748766872050815134043690043424806),(1591,1040432131183132807),(1592,17181909233),(1593,16711590057),(1594,115460348697398782632910958),(1595,9298023808193663434908),(1596,131403921899695),(1597,9408924972108614082722),(1598,100617462079638),(1599,1148541614467727510),(1600,100615380787239),(1601,111225861386506744800010288),(1602,1080943079768596521),(1603,9003029036947452944562),(1604,38388006850642804872568861),(1605,314474552120375782775898505247),(1606,8191178623676855869590),(1608,9408663735841026490518),(1609,72846082459336082153635976),(1610,1080943081043664937),(1611,1080943080238358569),(1613,1099005867595169941),(1614,1139516821281816738),(1615,1135011022027219100),(1616,2352969983477604519072596129742877),(1618,21104030026474001425656910898033664017),(1619,8855301925678172479529),(1620,14093884498194169970750),(1621,9297978754048064987190),(1622,77380661380303427791585442),(1623,9298194926832661831741),(1624,702630266178904125),(1625,1134992872836702269),(1627,131949516365865),(1628,140200014921887),(1629,1148518522441531542),(1630,9445818439364506919072),(1631,1130537662727880868),(1633,1032478869355378396349382189109),(1634,968373436358566035),(1635,869295345343127702),(1636,108202698242201285109932073),(1637,98966516703367),(1638,981897982156210240),(1639,136347495702613),(1641,9408663734191356371094),(1642,14093884494344268242975),(1643,1711506404651393084),(1644,968387732626989206),(1645,14020088509750529458235),(1646,14093884496544902029359),(1647,968389381894627487),(1648,1098981675453816980),(1649,1148557009375576286),(1650,933445176853336168330711982121),(1651,93696104699460627078701094),(1652,14020088509750529499195),(1653,314473344264642967556124303389),(1654,9298163434072474353694),(1655,11437841578103627202598),(1656,1117024657037140009),(1657,14093884495993535733819),(1658,1396163716931960851),(1659,108312969494662),(1660,10920940888539839766533),(1661,134702322122836),(1662,7932955736241568268447),(1663,118207567093831),(1664,118203875909655),(1665,14093884494345342009403),(1666,1148557009375469775),(1667,77077802650529023699435670),(1668,1099010816069132452),(1669,981902380337037398),(1670,11843278096073809510408),(1671,257511175503540295367743766536),(1672,118209782218888),(1673,626471413061253001856599474333),(1674,1747425245675167748),(1675,15237582613718174720022),(1676,9408924967160811716770),(1677,15237582629114894598206),(1679,122060219670551),(1680,314474553190408538990576066592),(1681,99516540919941),(1682,118209648001171),(1683,2393581855892524201324165458182182),(1684,10957658747848140128288),(1685,2109531549725444853037173026586632),(1686,14093884496544365264951),(1687,1004420922860011550),(1688,1004420922859913246),(1689,968378385771675814),(1690,139650191532151),(1691,413503407590982971325019324424),(1692,9297978721614351212598),(1693,1080983771162443888),(1695,1715907196182986784),(1696,9408965504507206557855),(1697,255035295425001063863829135382),(1698,108205022599515166275854406),(1699,77380661420845722727334094),(1700,77078356133924276428062926),(1701,1396198901773951014),(1702,93699942342885263777652774),(1703,8523395679379461947524),(1704,14093884498194371297374),(1705,66498484090639526938181777),(1706,38387453479834794720493599),(1707,123707340349576),(1708,11437445232199360462895),(1709,7674638256168252850309),(1710,140202431144134),(1711,314471831225602389870454898708),(1712,14020088505352482988085),(1713,131407076188294),(1714,981886983952621719),(1715,136905372795073),(1716,549707643026093256057979797638),(1717,16980582625),(1718,100063678996534),(1719,16644751444),(1720,118209782218900),(1721,126457663250569),(1722,8486515702034146181257),(1723,123709488251039),(1724,16711950529),(1725,1148557009912447198),(1726,1085495067304034468),(1727,9445818460806795862192),(1728,17114800353),(1729,1148554807130644630),(1730,100617260531847),(1731,122060220809399),(1732,87970863521925),(1733,87971467501701),(1734,16980582593),(1735,16980582641),(1736,118210789040294),(1737,140204444623017),(1738,17114800321),(1739,126458804101254),(1740,1035946125889290374),(1741,76473782561670216627486877),(1742,10671497351),(1743,14093884491596093440062),(1744,118208238592135),(1745,9408852905719624155286),(1746,10738630791),(1747,77380144799411770892746909),(1748,4503205020737253030085446568378502),(1749,9003096603038974386349),(1750,131952670613609),(1751,756691059061342248),(1752,100617260753055),(1753,4868293345967529398097962876371080),(1754,136905037242564),(1755,2576175535806559587752570792615984),(1756,623995531359215644281723519140),(1757,99517748977797),(1758,71939646596776408078729384),(1759,869295344537821334),(1761,13577312602188096593959),(1762,1126036811544150194),(1763,124808395808902),(1764,92919471251589),(1765,38388006967726499579748405),(1766,122060489285767),(1767,8117414157133615865989),(1768,17114833145),(1769,38385793119740276307787798),(1770,314474553190377013793318502429),(1771,9445881521099398504670),(1773,1153060609606951132),(1774,9445881516150522241214),(1775,8486502191235264528583),(1776,93091568137790504300855325),(1777,8043649714781443809426),(1778,106113543618708),(1779,32038674249289998237212676),(1780,9335178535359059959996),(1781,8117414157133615906949),(1783,118211594543254),(1784,123708011364500),(1785,8117414155483744403489),(1786,8781690619463804051628),(1787,1148557009912316094),(1788,292173496603584993957834391574),(1789,11806208975237504303121),(1790,1121499673456427156),(1791,17114800369),(1792,14093884498192558989367),(1793,136904768757953),(1794,1148524020133838998),(1795,14020088509751603454037),(1796,122060220809351),(1797,122060220784775),(1798,999917328669073543),(1799,11806353092075787255839),(1800,5030488230267736517742854200860694),(1801,1139543212446990500),(1802,9003056067342316634244),(1803,118211594215559),(1804,9150242665829321703544),(1805,9445881507354093281437),(1806,314473646016437487651898409001),(1807,8523220018653901873302),(1808,11363757332347545362452),(1809,93091568047714663261249556),(1810,421969742839352174943318742096617521856516),(1811,138003609215111),(1812,122060220457095),(1813,231997675199934759797019889317968914386248728664227846),(1814,11363739317949035880468),(1815,118209647952019),(1816,9445881507354093740240),(1817,122060220211335),(1818,77380144857966262831538351),(1819,123709488226439),(1821,11806488200064943972400),(1822,1153061706366836926),(1824,314474553374930038865783070751),(1825,8302034746649542385821),(1826,11437553318590417379350),(1827,111225344864159680946511889),(1828,1040455223410417811),(1829,1135039063399170237),(1830,1720444884026613847),(1831,34714098371530974360876913147404806476809793323014),(1832,314474552304933298255260254240),(1833,11806353092076257116189),(1834,8486502191235264528518),(1835,122060489285782),(1836,1040432131183288470),(1837,13221675141),(1838,9445872506202152755387),(1839,118209782030471),(1840,9371954918370355814558),(1841,100617461989524),(1842,10067443745),(1843,138546787311689),(1844,16913186940),(1846,99515802632276),(1847,86321663098964),(1848,87421308928054),(1849,2040049),(1850,16643981409),(1851,1157562001754292308),(1852,11806488200064071442464),(1853,122060220711071),(1854,711647912471830561),(1855,1116979029250982008),(1856,981889732597473426),(1857,131956831363177),(1858,633901773896676362166604251298),(1859,314473344338429959794820833318),(1861,4503234731599910820776388678795406),(1862,2576165636215955190222519139557405),(1863,122060220711095),(1864,15385147558008279416877),(1865,131957436235919),(1866,1135012671898681519),(1867,252559716987521837668862312452),(1868,2031713),(1869,552159645380695914853813379110),(1870,69521167673662054836912276),(1871,126457663250599),(1872,92367097700392),(1873,136350716928040),(1874,262463237744553761983627837444),(1875,279808000370424893023302664236),(1876,14020097521899197530172),(1877,108203399286036679835312166),(1878,945894393560867997995703713830),(1880,71946858883413538964472055771764768809),(1881,13691822217),(1882,1139540463667921060),(1883,119989023840511190087385094),(1885,633902378470167539337812926622),(1886,13577884568688433569833),(1887,1148524020133937302),(1888,8560329705973257527431),(1889,869295345343234198),(1890,10920940892388331790341),(1891,100617462005910),(1892,123705862897680),(1894,11363487112520941248532),(1897,1139532208202645532),(1898,88517128732700),(1899,11363433064927097757716),(1900,1022575349041176426090307477557),(1901,77380661420837475651690679),(1902,108202919607636518030991401),(1903,89464532510091380156342280),(1904,9482765964655509372982),(1905,1099010816069132484),(1906,111225344855152482161532969),(1907,549711269803552101045015560334),(1910,1135026966690889852),(1912,7121168344774156394517),(1913,981897982156013608),(1914,8301791526421677801502),(1915,124826276857169123925016614),(1916,3911169165218134999084),(1917,3568538478916091037698768639644746277009375238),(1918,14905446628856040955950),(1919,6198808639032118452264),(1920,134152566628500),(1921,5192928284428424274103145426354324),(1923,1153061707239112815),(1924,103366375415977),(1925,1008892638194090080),(1926,9445881521098123239623),(1927,981897982155915292),(1928,11363577191111229612061),(1929,123705862881296),(1930,9371648620262064889941),(1931,111225344837137533896097839),(1932,619027450555899340452879679642),(1934,500946821961624773695481621470613831303213),(1935,93091568245876895357747245),(1936,76473450434700800018735264),(1937,1157557610485874752),(1938,945882908765622199109221318703),(1939,123707340349588),(1940,76775645027646455489609894),(1941,9187491959238963527804),(1942,76775792380895171339010196),(1943,9150296699128104099903),(1944,8892375605650314879142),(1945,9150598491985956544632),(1946,9150598490336890331256),(1947,9445818456959310102673),(1948,9335137992517052792977),(1949,5152281742740121750094793346826382),(1950,14832672900),(1951,136347495620693),(1952,16643711061),(1953,7342628397935618048132),(1954,136905372795105),(1955,136905372737705),(1956,76171329727821077353431204),(1957,815247201072857245),(1958,1661864000788758560),(1959,1013431426018943123),(1960,9445872500154972758173),(1961,1148557008704381135),(1962,9187577558966287073376),(1963,7708078258235267946324730235494450),(1964,5172633491494854327299237135769750),(1965,589388334651804284785403324724320158236678),(1966,1035927981732978822),(1967,70126183859670450447646854),(1968,37782916742518788984291357),(1969,2535563671855448907461402672087084),(1970,9445818456959310471328),(1971,136351656353846),(1972,100617260679315),(1973,127555161366691),(1974,9335169517714511872120),(1975,115457101755155197461012511),(1976,128452537793670347789828144),(1977,1153061709319626942),(1978,128452537793668148296753200),(1980,14027366532),(1981,8855473075661977755750),(1982,314470925933343354736255344681),(1984,9445881522748867059900),(1985,119860593524808),(1986,633901773675301922482066571421),(1987,2576153250165031468994611160285204),(1988,3991994021428548795075370103158827757202644996),(1989,100616052662408),(1990,2150098845719558045365482201071620),(1991,1153060609606656157),(1992,4807223265279966923562076994928678),(1993,1153045214430625949),(1994,7084410015749225414812),(1995,1004404982089474194),(1996,11806488200064943915055),(1997,8781695141208057848015),(1998,131956831232041),(1999,68010121075103512023670824),(2000,16979255381),(2001,15033098325),(2002,89464680079540369936924708),(2003,9150305722822047088760),(2004,720658413684662405),(2005,810733700538499093),(2007,1080956277666685031),(2008,1013408883010609287),(2009,11437661439067005837365),(2010,8560329705973995921606),(2013,860289795288826018),(2014,1139534415614607388),(2016,11363716799951167463444),(2017,314471832996512338944708681748),(2018,72846082648514208632062006),(2019,262463237855265752723526688774),(2020,1139543212715466916),(2021,5192923324204826885310747958026293),(2023,77380587593335930254500013),(2024,1153060609002856636),(2025,77380661420846272550281435),(2027,131956831748201),(2028,57430950143215849929097358),(2029,1040435979809603719),(2030,1022576860013929463193736241193),(2031,720658413684662407),(2032,1144046255204147305),(2033,1080963974248079414),(2034,1080949680596918300),(2035,1035933475532513344),(2036,1144040757646008425),(2037,8855473088856117289024),(2038,21103948896836493291974489747940106281),(2039,1013431976714698897),(2040,70126220951312032729301127),(2041,3099179117818564100100),(2042,8264902533632448561248),(2043,702640713217089569),(2044,9371765736939972976680)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613318,get4 s2613318 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613318 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30ba559cc431565 0xcd47368e290b56 0x2acc51981210f5a 0xbe41f58c171806) (w 0xb9c05d4ab38dde 0x75c22b849b1ce6 0x10040c785971822 0x88c617876309ae)) (q (w 0x39b47148e171cbe 0x2a3c377871301f2 0xbe4090833518fa 0x2efc5858f2c95eb) (w 0x28cc0908a8f15ea 0x2acc37782f912be 0x2bde2818a1e95eb 0x2bd45598afd946a))) (q (q (w 0x2bd668d88349567 0x3992594c3610089 0xd8c0224b2b80ce 0x37fc5214b3793c6) (w 0x68c15f8c8b16cb 0x4fc4c7807711de 0x24c40908a331b92 0x39bc08988690232)) (q (w 0x29041b1811d121e 0x2e8655989ad1b1e 0x72451a804516c9 0x363c52083631742) (w 0x24c455989ad121e 0x34a41214b658232 0x21425d0c2bf00da 0x29045fc88db107e)))) (q (q (q (w 0xecc0228a351ad6 0x2d941b08dff1486 0x4845198ab3135a 0x380a5b2c1191262) (w 0x2d965b289e30c3e 0x28cc5b285031469 0x29025b2ca1f0242 0x3ec46174c019b1e)) (q (w 0xcd4150822f1b0a 0x3d1c38986cd0666 0x2d9457e8c218f1e 0x21a2624cab31886) (w 0x319e620813d1cbe 0x243c15f8d3f12d9 0x66c0dc81b311de 0xd8c022893118ce))) (q (q (w 0x1ddc4f18a4312ca 0x263c38887130f22 0x308451a8c01135a 0x28cc5598c4316ca) (w 0x2cdc49847119892 0x364c0248d671486 0x308451a87110c4a 0x2acc4d68b651802)) (q (w 0x1c7453a47119886 0x14fc1ae873b0eef 0x1c7e38f8776966f 0x201c762814901dd) (w 0xbc41d387cd061a 0x1cec2968a7508aa 0x198431d8b370e3e 0x228c50186990cbe))))) (q (q (q (q (w 0x20ec5818a9d0ffe 0x69c1fd88371072 0x360450f8a35097a 0x290416086e706c6) (w 0x27ec6c18dd113c6 0x17fc55989ad1472 0x1c4451e81e1131e 0x28ca077cc43146e)) (q (w 0x157c2b881499856 0xd8c1f943a792be 0x1e4c4f183b30a5b 0x243a38fc44f146a) (w 0x4e44b680711cde 0x1e4c0e78a35027a 0x1c7c1608c9513c6 0x228c3768713143e))) (q (q (w 0x235446c883f153a 0x2acc4d689ed11b6 0x28dc51e898f0bfe 0x290c1d3871118b6) (w 0x1c7e62181e101de 0x278c0d382c11aa9 0x29046b58d8d146a 0x290c62d83a70e3e)) (q (w 0x310c0f0898f01de 0x287a077c711147a 0x12e432143a78896 0x8f4501869103da) (w 0x82c77b87fb113a 0xe8c1d483b1066e 0xb042ff8a39074e 0x157c2b18148874f)))) (q (q (q (w 0x290c4f18c5b074e 0x35ac6e88d8d146a 0x2acc4d6895f1482 0x1c4451e8c43146e) (w 0x3bc4988049131e 0xe9e3cc8c248293 0x112e399871107de 0x310419b805710d1)) (q (w 0x6ec1e583cf0602 0x12e60778931198e 0xcdc1808c2f10d1 0x6f41d180310666) (w 0x112c2498f271572 0xb046218a370ea6 0x3bc4988049131e 0x278c1b18711147a))) (q (q (w 0x2acc4d681490972 0x17fc5748b5a8093 0x112e2818a328293 0x360436c8a351556) (w 0x287c0248a431972 0x112a024c0ef1262 0x3be50f80490242 0x28cc57e8d7913c5)) (q (w 0x124a225c0490242 0xecc4c784b98582 0x36045a98a430c46 0x1c4451e8c43146e) (w 0xd8c02481191262 0x3bc51a8d6b1482 0x12655989ad0896 0x3be22b847902c5)))))) (q (q (q (q (q (w 0x28d20b1c07b1fe9 0x18d4184444b9f42 0x7940f485f28e23 0x119e2a784668e3f) (w 0x3daa3bbc6251ed5 0x1bbc6dc47cd85c2 0x9940f181e704b6 0x3d7c03e82ea935b)) (q (w 0x78c00a825b0492 0x207a175c25f03ca 0x904274830d0042 0x20a440287b5086a) (w 0x84c38388a70292 0x310c4b3889916b6 0x215430582c11b02 0xbbc4b7895503c2))) (q (q (w 0x5400788b71126 0x25f41b186e70032 0x37fc43e40219ba2 0x6400a800f0042) (w 0xfec5998b2a8043 0x1e7441b8bd90482 0x205440d8b031532 0x2ccc3eb801c8293)) (q (w 0x4ec45681c50202 0x64033806d027e 0x2f5221ac015001e 0x20ec5ec83fb1666) (w 0x9043fd879d1532 0x52418680dd086a 0x310c44c82130e0e 0x3c00c860b0582)))) (q (q (q (w 0xd8c37382ef002a 0x174c31182ea8293 0x25d42728149128a 0x22dc449897d1bfe) (w 0x218c6e889ad1156 0x54007801910e2 0x25ac30e85f085d7 0x25d40a4894505d6)) (q (w 0x22ac010865b1bfe 0x37444d6889312fa 0x21c40f481e5116e 0x54007886309ca) (w 0x18547a440218032 0x78c12d87330dda 0x3d1443e414983d2 0x2fbc455895508c6))) (q (q (w 0x96e00c800f002a 0x96c4b58c451e51 0x11469989671126 0x7940f3892d07d2) (w 0x2604132825f03d2 0x2fbc45583630042 0x54007801910e2 0x3140148e9684cb)) (q (w 0xc3411b8287009a 0x1ed41f98e451702 0x1e3446d883f1052 0x1c0c1d782ef1042) (w 0x255400a800f0032 0x25ac1b186e70e36 0x17c43198c4512ce 0x7a40f2896b0be6))))) (q (q (q (q (w 0x36da062c98104be 0x2c543bb814b055e 0x259c4108213128a 0x174c231825b10fa) (w 0x99408d8b35018a 0x21c44aa8bef1156 0x260400a800f0032 0x30dc44940c58042)) (q (w 0x52e00a800f0032 0x64231861f10f9 0x8de4aa8015001e 0x8dc4b586190291) (w 0x5244d689488293 0x644388733018a 0x844c08015001e 0x141c4b340c58296))) (q (q (w 0x79c18d8d6b1cda 0x52637581e3002a 0xb0432e8f75104d 0x310c42a889910be) (w 0x5400780190c46 0x259c4ba85f9075e 0x26046b58d8f0e2a 0x218c0a488ab0dd6)) (q (w 0x52c00c800f002a 0x21c401080c512fa 0x8600a800f0032 0x218a062c76f178d) (w 0x3c00c895f09fe 0x25e40108963002a 0x5263228fc88043 0x3c431850b12bd)))) (q (q (q (w 0x119a0a5c019002a 0x2aec3ac41e78aaa 0x8de36f871b0dee 0x15d212dc4750a91) (w 0x15fc5b4425f957e 0xa1e26585b484cb 0x173a010c14b0041 0x1c9423b42eb8ca2)) (q (w 0x119e333825e886b 0x389223bc50b10c5 0x152617780e301d6 0x65c25284ab1a0d) (w 0x18760718eb68c33 0x13e46b484a50325 0x1dde22384fa8c67 0x1e364a286210f99))) (q (q (w 0x823e6c499088d 0x141c434481f9af2 0x256c00a800f0032 0x52c4bc881f12ce) (w 0x207e27f88688297 0x21c63c0857f0b75 0x7a60f481e3174d 0x340a45bcf4d089d)) (q (w 0x19744bb4949876e 0x258e1df8f7c92ab 0x351a4b5c47b0b6d 0x2eb471d496f8e56) (w 0x25d636f871b075e 0x2c7a4bbc4771429 0x52c39e49818236 0x1c343038f82935b))))))) (q (q (q (q (q (q (w 0x1c0c3708d171162 0x2acc6b588d29567 0x119408081211126 0x52c434845908be) (w 0x107c4d684f70abe 0x1cf255fc14b0842 0x2afc43d8ae98afe 0x197411b4abf8296)) (q (w 0x7ac39f4b158bf6 0xc9c1f9824305da 0x19c03e88550582 0x234c5f785f9027e) (w 0x22ac07c88691566 0x20fc41488051c8a 0x224c3818e0111b6 0x22b427b81010242))) (q (q (w 0x24b40cf81a31e1e 0x157c2bf858110f6 0x119455f8879135a 0x108422c845f083e) (w 0x13da39fc19b0296 0x26b60a58421083e 0x1cfc24b81a71666 0x52c22c845f08ca)) (q (w 0x337c496473f89ca 0x21ec1d783b31126 0x1cfc0a58421083e 0x2ccc2c984fa8e7f) (w 0x2afe27281a7125a 0x125a58fc52f0e75 0x119439f8abf15d2 0x108422c845f083e)))) (q (q (q (w 0x52c574473f8296 0x2afc2838496957f 0x52c232845908be 0x119422c845f1f06) (w 0x2dea55fc8690296 0xd8c6fc4ae98bf2 0x1f7c24b4b2b85de 0x2cde2c9873c8fbf)) (q (w 0x1cf25adc5970e79 0x2acc4344b658abe 0x52c22c845f08ca 0x3c3a559cabf10f6) (w 0xd8c1b488ab01f2 0x7446b5813f10f2 0xb04456885500fa 0x20d41fa83f9058a))) (q (q (w 0x116422f84651a2e 0x224c55988d30296 0x40408d81210b2e 0x1cfc210841f09ee) (w 0x117c22c8abf10f6 0x1cf42af814b08ca 0x2ccc27b45978296 0x2afc43d85970766)) (q (w 0x13940a58421083e 0x10c62188aee8b2f 0x48459983bf1125 0x1a0a39fc9ad09ca) (w 0x22b62f985ef054a 0x3ab24d6c5ff1fb9 0x209c414888311b6 0x11940958b5a9567))))) (q (q (q (q (w 0x166c3a9814b08be 0x52c210841f09ee 0x2afc6bc8496957f 0x119422f8597199a) (w 0x21e255fc14b08b2 0x2152599ca931b1a 0x310c31188991332 0x2a9c45586ef0e2a)) (q (w 0x40459988db1052 0x3334210841f09ee 0x224c381873f0b2e 0x119422c845f157e) (w 0x26660a58b650296 0x13ca55fc68715d1 0x2afc574ca290abe 0x107c20e84230dea))) (q (q (w 0x1cfc0a584590842 0x2afe43c8999142a 0x117c2cb804b1999 0x2afc0a5845908ca) (w 0x11644cc8a150fbe 0x1f7e0a5846508be 0x17e42fd88ad1131 0x117c20f84230d0e)) (q (w 0x266450a87530296 0x19617780648847 0x224c0ea8ae910f1 0x3334210841f00ca) (w 0x1164232845f0b2e 0x22f4414873f0296 0x1b8438687df1156 0x266450a86f70846)))) (q (q (q (w 0x119422c845f10ee 0x21a44cc8a150296 0x165c6ca8ccc80cb 0x52c22c846508be) (w 0x21da211c06510f6 0x117c032887b0afe 0x28540a5846508b2 0x107c27988690846)) (q (w 0x37d2211c14b0842 0x207c685473f98f2 0x119422c845f0846 0x9f23efc8630296) (w 0x9ee30785cf04f6 0x382213ec65d0865 0x74c56344338aee 0x100e0d184028c1f))) (q (q (w 0x207e24686631aa1 0xdc415c8edf0e71 0x3cc07d88888573 0x44c08e888890ef) (w 0x1dc038888890f7 0x22ae3bc8e1a9133 0x266669d80110fbd 0x2afe0568abd189d)) (q (w 0x2b1e15f81a307f5 0x1cc2574c4ff1461 0x84c1954731887a 0x30424f80b68657) (w 0x2d6e1608fa49667 0x2f6a5b2c58b1cad 0x22da5b4c6e706c6 0x14b245bc2c10c16)))))) (q (q (q (q (q (w 0xbfc1334ba78582 0x129c27c4bad9d86 0x10f460c44a78946 0x32c06981749803) (w 0x147628e815e81a7 0x2b260cc35b0bc9 0x5f21b8c3710c7a 0xfea0bbc17717c6)) (q (w 0x31c25f1c3690352 0x15dc72b4c218f1e 0x13143c785b29857 0x31162858a30986f) (w 0x290c624c5071461 0xf4067841e98cf 0x380424a8758819f 0x37c0268aad10a6))) (q (q (w 0x37e42a388350052 0x34841fa8b691746 0x1c0c38d82ef16ba 0x214e1b486e7075e) (w 0x297a638c5810d69 0x29aa645cdd107d6 0x3a45e14c8f9886 0x3266374891d117e)) (q (w 0x1a9a651c1a31bf5 0xebc2494cb58efa 0x25be230896e9973 0x84c2ff84b5170d) (w 0x260a25ac65d0dfe 0x235c44084b5184e 0xebc43288db1052 0x1e4c4d28785137a)))) (q (q (q (w 0x1e3c4dc8779137e 0x13b2660c6ed184a 0xa6c0d885190302 0x1cd453a87e70d7e) (w 0x1ebc13e846d0962 0x22047238a030d22 0xd5c1b4836710ba 0x136c46a88d7113a)) (q (w 0x1bfc4328a0f0926 0x249a0c0c2c10cba 0xe8c1d983370232 0x269c105820f0302) (w 0xea453a4181936a 0x219472684b10762 0x227446c8a030d22 0x6042f1887f1106))) (q (q (w 0x1bfc2e989a713be 0x60616089ab0cba 0x249c13ec6d91aed 0x4841d183b30666) (w 0x4f472f80648537 0xa6c26d819b1882 0x6044d7812112ca 0x17e431189830582)) (q (w 0x174c66089a30e2a 0x1e3c4dc86ed0b36 0x1e4c4d28779137e 0x1966128785137a) (w 0x25e22d8555012d 0x1960328c431365 0x3020c0c2ab0155 0xecc5b1429b806e))))) (q (q (q (q (w 0xfb61a083ec8557 0x3cda236c6631ec5 0xafc20144ed83a2 0x19603289b08807) (w 0x1bfc1d782131769 0x48c39e45198bfe 0x2de2091cd4f0252 0x192094c8291102)) (q (w 0xecc26d4065968a 0x178e0368b2e89b7 0x1afe34f82cf0d09 0x1aa239ec2f50bc9) (w 0x4a446b46bf8d7e 0x4a6381875911b6 0x1f9e1e5812b122d 0x18da42ec0651375))) (q (q (w 0x14961a686db0a4a 0x6fe1678c9d037d 0x36a48bc1a307f9 0x191c77140db8606) (w 0x35746e684468607 0x260e4428b90924f 0x6024d1c12b09f5 0x2a843a841818956)) (q (w 0x34b24d2c49d0932 0x46c72b49a7875e 0x50e0a1885c935f 0x197443f8aad14f9) (w 0x1b7c37b888690bb 0x26c675385da910f 0x26ce3a7869b0e95 0x13ea0dfc78b037d)))) (q (q (q (w 0x176a4dac6d9065e 0x2a944d349b9885e 0x26f62bf8d489377 0x39823e3c2f50f8d) (w 0x163c67149bf88ae 0x184c39846738ce6 0x277e22184f68e63 0x283e18081250669)) (q (w 0x111c23084a50331 0x331c11282ff0602 0x49e6df83cb024e 0x6666cf8c811d59) (w 0x2dd253ec6df1d51 0x1c943b48e850552 0x2d160e585b4954b 0x197409486b91141))) (q (q (w 0x1a0a450c707075e 0x3dc04b4b638552 0x398a5c8c1c9001a 0x2ed665d80f30406) (w 0x320601d84830859 0x32ee4d580f91219 0x21a21e7c11b079d 0x3eea660c11d0226)) (q (w 0x13da666c34104ea 0x13a2668cdef1ae6 0x1ed43738bab0d7a 0x2eae4598a9d117a) (w 0x280c120865b0ff1 0x351467e47f98582 0x13d427c86d9085e 0xaa419c4cdf8256)))))))) (q (q (q (q (q (q (q (w 0xc62671c2291202 0x2a3a683c2f90682 0x1bd40688d0701aa 0x356092844481a3) (w 0xd2467080cb151d 0x170c06886db068a 0x243a068c6f505f2 0xc721a4c9e306d2)) (q (w 0x80c2e4828101e6 0xbe42e1822904ce 0x341e06880190dea 0x341c17c80cb0669) (w 0x1724140831c9a17 0x338a68bc6f50406 0x342c68b826701aa 0x341c2f985f10946))) (q (q (w 0x170c009801901a2 0x326c5f8401985f2 0x321a068c6f5040e 0x118418e826709ba) (w 0x17242228c9b0c92 0x35637a800b040e 0x28644d98f3d0b8d 0x338c3418b7d0c8a)) (q (w 0x17cc2f880610882 0x2e4c37a82f90456 0x3e8444444418b86 0x110600c844110d2) (w 0x17ca341c5011429 0x8a4480867b088a 0x81c64d831d16fa 0xbe42e184410016)))) (q (q (q (w 0xdfc13344418dea 0x10ac68b831d0cb2 0x3542e685c91936 0x794115841f040e) (w 0x170c2f885ef1202 0x35600c86f505f2 0x2c2c06c8b7d1e31 0x110460787250cf2)) (q (w 0x1bd417c85c31726 0x81c21640d981aa 0x116c32c8b7b0b92 0x170c40086db09ba) (w 0x36400c86f505f2 0x345a06cc0d50cda 0xbe42e182031936 0xe242f941e58dea))) (q (q (w 0x10b617c85c30456 0x171c34d8baf0d05 0x21a4444841d115a 0x170c216841f08be) (w 0x36406a80190dea 0xbe42e180d103ca 0x17cc030844481a3 0x344114867b19c6)) (q (w 0x52c06a82f90b86 0x35637a8daa81a3 0x3b0206cc7df10f9 0x19bc32c442d8886) (w 0xc742e4801106fe 0x107401f8cf70856 0x25da01fc6f50b86 0x21a443e869b175e))))) (q (q (q (q (w 0x17342e382070846 0x794133872f007e 0x17cc2f7871f0452 0x10b400c86f505f2) (w 0x196201fc5c301a2 0x1b6c1148f310e86 0x4439784d704ce 0x172464d842b063a)) (q (w 0x79420f82070b9a 0x10b400c86f505f2 0x34401f843d0b86 0x78c0f48e148033) (w 0x1bd42e18019001e 0xfe2858a2a8033 0xbaa068c4d71729 0x1bd410380110856))) (q (q (w 0x81c21585ce83cb 0x392c2e741e98dea 0x1f047b48f4285d7 0x640a585e905f2) (w 0xddc39f8bb8883b 0x1bd417c8ce1177e 0x2eca211c41d0296 0x1bd41e18bb90406)) (q (w 0x11162b8875e8883 0x110226ec11d18dd 0x52c17c8fdb18f2 0x10742e1822b0bee) (w 0x2a3c63e84408ae3 0xe0c39f467b8296 0x36458e83771772 0x108c2b8867b0196)))) (q (q (q (w 0x184c0a586f505f2 0x362065c41d0032 0x184c17c87c109ba 0x255c3d6441d8032) (w 0x2632211c2f9177e 0x4943ed44dd8a16 0x52c37a8423083a 0x3cc20e45718196)) (q (w 0x27822b8c5710cf7 0x3f406c46838a16 0x19ec3d640f581ea 0x1f04475841d176a) (w 0x32c00c86150dea 0x3e844c840198ae2 0x321465340cb931e 0x23cc0d1893481fb))) (q (q (w 0x36b4678899c883b 0x28b427f8a4e8ae3 0x28fc7d08a4e8c2b 0x106420d8ed88cf7) (w 0x19ac44a880d0f5e 0xa2c345847504d6 0xde466b84950a2a 0x1d641f9870d172e)) (q (w 0x20dc45988cf17c2 0x205458187b5155a 0x1c6c36f87330dee 0x14545b8441986c6) (w 0x1d641458689092a 0x20fc37b83f317c2 0x335c4588aad117a 0x1c6c1bc84750e66)))))) (q (q (q (q (q (w 0x2a7436f8363172e 0xbfc1a5441b9166 0x19ae15f8be28697 0x19147718bb70291) (w 0x1ab45a38b868d13 0x2dba34dc6f70d7a 0x221c39c87b908ea 0x145438d86f70dbe)) (q (w 0x22f441f871b0e76 0x22c455688b3153a 0x125436f86f70e1a 0x3f7a38fc2371452) (w 0xbf43ef4117822e 0xc5437a82070632 0x1d0e0e58b988e7f 0x1e1c72c844709ed))) (q (q (w 0x15be615856e8f0f 0xd9c1f9826b0e71 0xfcc55e8b968f5b 0x2dda3dcc3af06d2) (w 0x3dea43ec2ef077e 0x48443d48959f5e 0x33e0f180ce90f7 0x6320f1c58b135d)) (q (w 0x7146e7418d84ba 0x21c60e988709203 0x26da4bbc72b1db5 0x4ac66349af8dce) (w 0x10ce26b84329367 0x26924a4c7031291 0xf2422049a58b1e 0x11063728e068793)))) (q (q (q (w 0x118a4dbc1bb1f15 0x1dbc2e244639b96 0x16562ca86188b8b 0x190a1b9c4c706e5) (w 0x1b9c27446198c52 0x25e006809689d3 0x226a321c11d161d 0x3c04796489b8c56)) (q (w 0x177e37c85de9433 0x3ba4a6c6fd1299 0x1bfc42e40ef8902 0x108e780842290bb) (w 0x3012587c6f31e05 0x1e242b54b1d8de6 0x2d1e6f78e9c8ad7 0xe6a4bac6f712e9))) (q (q (w 0x674632439b87c6 0xaee30582ba87c7 0x8ea2a4c9dd0a91 0xa74055423b8dce) (w 0x29aa05cc0c10172 0x273a14eca2f0c02 0x22d25b7c9c70c02 0xa646de48b58c52)) (q (w 0x3f4a351c6a30be2 0x32b25bdc77d0e56 0xa642f84b939616 0x12b2400c6cf1002) (w 0x180448a44ad898a 0x181c5404b95921a 0x181c49d4b99945e 0x9bc5c04baf925e))))) (q (q (q (q (w 0x1ed436f836d14fa 0x2ed64598a9d117a 0x31da5dbca8d1445 0x1a344494bbf84b2) (w 0x1cea346c41f0842 0x2a92449c71d0a2a 0x30162bf87730e6e 0x1dde00981250eed)) (q (w 0x303e2ab839302f9 0x248e4f8892313c5 0x288a632cce70479 0x47c4524c6f8a16) (w 0x3ec18a4c77822a 0x131c2658f8298f3 0x329e6c08a30990f 0x1f7a639cc731355))) (q (q (w 0xc546d2813f0066 0x32cc5798cbb0392 0x26ac377835106d2 0x1e14517879313c2) (w 0x39c2579c78f1456 0x271c547892f0f82 0x124c65c83a30766 0xb045798c43144a)) (q (w 0x28bc5158c73131a 0x1e4c3c2878f13c2 0x26ac37783eb1462 0x26ae4d586ef0e26) (w 0x2bce2bf87730b6d 0x1a8a639c57f1c11 0x170c10381fd1ef2 0x1bd43098ee31a12)))) (q (q (q (w 0x32b60d48dfa8d47 0x25ae2c0896b1815 0x310409e805918e1 0x31c608d8981037a) (w 0x2892663cfa1146d 0x18643474ce18a16 0x131c2be85b499c7 0x331e6638a4699cf)) (q (w 0x1b4422b8e271ca9 0x28942858a3699e3 0x341e6b58a6919ef 0x374a222c3b30889) (w 0x29245448361058a 0x342e2cd8779156e 0x29aa68bcaeb0e25 0x26942dd4d1b9b6a))) (q (q (w 0x16dc23d85ba9a3b 0x247445f8ca09a53 0x66c0e981c913e6 0x377c39b4ca185de) (w 0x34ee42e88349a5b 0x267a69ec2ef1745 0x28ba69fc6ed184e 0x35265288d4589fe)) (q (w 0x3912054c0b50151 0x4044ec8ca315ca 0x260427c8e8f127e 0x2d6263849911f6) (w 0x240441a8ca311f5 0x21e454c8351117e 0x47c08a8e451ba6 0x117468d4d558202))))))) (q (q (q (q (q (q (w 0x182c47d806d0346 0x28bc3ea84cb08f2 0xb046aa8c2b1dda 0x2d42d885ad1492) (w 0x2adc3bc8a890b4e 0x346e69f8c250b36 0x1ad26aec97d18e1 0x48409e8c411c66)) (q (w 0x357449f8d1b13b2 0x2adc69f897d016a 0x169c3bc8a890b36 0x2d67348c250b62) (w 0x65c2c28c2f0151 0x4647c58c8d066e 0xebc1d989d9127e 0x2a242cd8ab70746))) (q (q (w 0x16c42d385ad0ef2 0x38cc73440a9984a 0x4e462080f310f2 0x39a22d6c065027a) (w 0xd446fc497d823e 0xbb447d8c530346 0x3ec6188d23027e 0x349408d8879127e)) (q (w 0x1c0c5178e6714a2 0x1de4544859b156e 0x25f64be8101184a 0x346e79582f91861) (w 0x2bac2d6897d13b2 0x16c405480b500ca 0x346a054cc250b4e 0x25f205ac06515d6)))) (q (q (q (w 0x2adc05a89d9075e 0x30943bc8a890b36 0x28ba05acaeb00ca 0x17e41a881eb1742) (w 0xbb45f783190636 0x20d454c8703064e 0x1de454483b31946 0x34fc2cd8c25156e)) (q (w 0x27643e08f2a8b5b 0x4c449f88fb0b5a 0x2d40cd81bd03a2 0x2d6080806515d6) (w 0x276464c81211879 0x24fc47d8d0b0766 0x7240de81d1123a 0x292416087791512))) (q (q (w 0x34fc2cd8c25156e 0x35222d6c0b50202 0x9740af45b18242 0x1dc0468db302ea) (w 0x355407b88fb0a9e 0x45449f88791946 0x20d4734811b023e 0x374c54c8351117e)) (q (w 0x16c44ec83af1c8a 0x8d408080b50b5a 0x1de454487930f1e 0x309455b8a490582) (w 0x2a60548d3f0b36 0xd0c06b86371b89 0x1fc049895d02fa 0x146464c8a6b01e2))))) (q (q (q (q (w 0x13d4776855f0b4a 0x8d443c84d91bde 0xc841838d3f0582 0x2a2455b83af1942) (w 0x166c6128a490ef2 0x2d60548c2b0dd2 0x29ac3ff88a30ff1 0x182c28c88391076)) (q (w 0x157c65184c10daa 0x38cc47d84f7145e 0x19c1d7807100b2 0x2d662080b48b4b) (w 0xebc6508d3f0b4a 0x29243bc8a89156e 0x2a4374859b184a 0x18e42df45ad927e))) (q (q (w 0x84c38182c11142 0x4f22d8c5ff0cba 0x2adc1d78ca10152 0x166c61287791512) (w 0x16405a45bf8dd2 0x2a42df85ad1302 0x2a2455b83af1942 0x1ba42cd8c250ef2)) (q (w 0x30bc43c40b59cd2 0x24fc18081bd1882 0xe8c1d98333066e 0x4f472f8e688b5b) (w 0x82c68683f28b7f 0xc040788335117e 0x310403385bf10f2 0x182c160813d0272)))) (q (q (q (w 0x1b469b45bf945e 0x326461e88fb1646 0x16ac0e481bd03a2 0x182c2d685bf0336) (w 0x2a2405a89d9145e 0x2adc52482c10ef2 0x2a469f859b184a 0x19742228a50816b)) (q (w 0x16ac535893f1c52 0x30bc1158ab90336 0x3cc07d887900ae 0x1e4c17c8423066a) (w 0x292416087791512 0x34fc2cd8c25156e 0x2d40328aeb0152 0x21fc25a8c8e888b))) (q (q (w 0x66c1fc88351532 0xebc69f8a490582 0x166c55b844513b2 0x12d661287791512) (w 0x29444c085a5127d 0x21e402c8a2f1cce 0x4f409c8c4101e6 0x19422289d9096a)) (q (w 0x2adc69f80a9016a 0x1de4544859b1492 0x4a2032ca41184a 0x2b3a054c2130cba) (w 0x17fc64140b58da6 0x12d61808bfa888b 0x1ba205cc9f0815 0x1be11f823d0586)))))) (q (q (q (q (q (w 0x1da211ec2bf1a1d 0x1eaa11fc72b0b1a 0x3f1c14945a583e2 0x1a9a2d6c6e31702) (w 0x1abc69345bf8efe 0x1bf4672870d0d62 0x3cc7a146378426 0x45a353c2f901f6)) (q (w 0x1b1c62641178372 0x1ac63658b6c8d5f 0x29043bfc50b145d 0x45426c8c7e8f57) (w 0x1945a18a5e8ff3 0x328a43cc7ab150a 0xeb437e870d1632 0x25761d189709143))) (q (q (w 0x17724bec2c517c5 0x37e2524c661041e 0xb4255bc35705ea 0x1b2c69642d185ba) (w 0x1b942a287b8959f 0x2c662a28d2095d7 0x11025b6c3af1ca5 0x110644884550c82)) (q (w 0x190621e857d1d1d 0x1db2448c78112ed 0x3ea24bbc4fb0bda 0x1b343a74be381ee) (w 0x103e3c5840e97f7 0x13ec02d8127045d 0x65c3088337191a 0x189a093c12b0796)))) (q (q (q (w 0x30f62e385cf03fe 0x200a626c3ab0f49 0xc8a012c0250056 0x84c3018ce51a3e) (w 0xae45e8829075e 0x2802119c0570465 0x200e37e83ad0346 0x18c2070c0e11d49)) (q (w 0x3cc6fe4631894a 0x20146324c8385fa 0x38b2632c20d1052 0x323e0748c8d86de) (w 0xc325dccbb90285 0x3a4177836115a6 0xe1e1c3814295a7 0x4a2237c46f08e1))) (q (q (w 0x11c61d782130d36 0x3562e1861301a9 0x201a34dc72b0ed1 0x201e39182f5076e) (w 0x2c9a64cc5391481 0x1b2c2114b278f12 0x40c083879a9943 0x342e6fc879b8052)) (q (w 0x36200cc0190285 0x2e6c6034d1b93be 0x347e08a8c2a9737 0x278a693c11f13bd) (w 0xbdc39e4d2d8a16 0x34de4358a2a8e7b 0x2a3a088c11101b1 0x10042028dfd0262))))) (q (q (q (q (w 0x25ba69fcc0305f2 0x2ef414b4d498b12 0xef41478669042e 0xa3e2c48e56842f) (w 0x323c1b785451679 0x369406c42978dc6 0x6542548190967b 0x4b409280d8977b)) (q (w 0x2e4e2bf8b92991f 0x2a3c19b840b1759 0x221453e43c38786 0x290a205c6e306de) (w 0xcda442ca530a02 0x35d202ac05700aa 0x136450784c90bce 0x1a347c182db0502))) (q (q (w 0x310409e8c2b0786 0x4843218c391896 0x140451081d3039a 0x7543ca895b143e) (w 0x288a0e6c3211456 0x2bba16dc1cd0a12 0x287a1e1cbb1135e 0x28340a142db85b6)) (q (w 0x29f413783088bcf 0xf04577426f86da 0x80463c495b8772 0x14dc29f890e8403) (w 0x112e2258a44941b 0x2a5c2e482810505 0xa0e03081968503 0xf420a8c58d02a1)))) (q (q (q (w 0x10ac008458d8f0a 0x2a5e0328a5e94fb 0x16f2625c5790d35 0xd9c4084c798996) (w 0x35760cf88e29aab 0x16d26b3c3b31785 0x15be2c0812b0ade 0x3bca6b4c5811ea1)) (q (w 0x323c68d4d738996 0x44c03b87de9a37 0x361609c813f1b4a 0x426c9c51d02e9) (w 0x2e5a6d5c5550a9e 0x10f42fa4dad9032 0x1c421045f58cde 0x50a6d9c13717c6))) (q (q (w 0xd8c710497b92f6 0x2ade1d28ab69b6b 0x2bc2088c1110271 0x1342a44db9875e) (w 0x233c4148e450a93 0xebc4108045172e 0x1161b186e90e06 0xbbc19385490649)) (q (w 0xcb45e68a948a93 0x1c0c1df882311aa 0x2f3608f80d8865b 0x94e5b882531761) (w 0x270c193873d0645 0xbbc758473d8642 0x11d424a825296e3 0x94e70087590a2a))))))))) (q (q (q (q (q (q (q (q (w 0x114a5f7cbef0285 0x25ac7794dbd8876 0x1f240cf829f124a 0x32c6af8ba30b1a) (w 0xd84177878501d2 0x6c2cb85989b7f 0x16662a98011002e 0x2e5c66b825306f1)) (q (w 0x1c6c5b888cf11b6 0xd8c19089c30e06 0x368406c42538dce 0x2f365e68d4e99af) (w 0x242462888130b6d 0x270c1b68c189027 0x4546a74c198642 0x14c0c84bcd979a))) (q (q (w 0xf3c6928de301b2 0x36860dd811b1882 0x2cf266cc11b19b1 0x3e41c28d2518a6) (w 0x3102598c1c71662 0x3ac60c4b3d8236 0xebc12940eb81c6 0x3674691811084a7)) (q (w 0x36942cb41118372 0x165e69280f91a46 0x28f2129c73304a5 0x15645514c198a0e) (w 0x37163b78aa49b83 0x7142cbc5970285 0x36ac7a7841e9b93 0x261c77f899e883f)))) (q (q (q (w 0x27941b489109b97 0x266600b89989b9f 0x37662aa8f4f0a9e 0x31e24ccc01b1331) (w 0xa7c4cc4c798396 0x31e60e58c791876 0x31e25a2c4cb1689 0x20944d34ddf8aae)) (q (w 0x19dc2c78b749bc7 0x6ae0d588f696eb 0x26626f6c66314e9 0x1bac4b4874b0a36) (w 0x26626fac7250ede 0x2e8a2a8c5510ab2 0xa14794455986a6 0x37ee2e9820b043a))) (q (q (w 0x39120e1c1c312d5 0x36e26f1c71b1bc6 0x3c7c39c4db986c6 0x2b3a6fec6e706da) (w 0x380e36387371e1a 0xc32703c54513c5 0xbbc4298b9702ca 0x15720b2c3690dce)) (q (w 0x115c2d985bb0392 0xebc5954e1588c2 0x1bac3c2870e9c37 0xbbc1d78ba28e1f) (w 0x2d6e1098b5a9c43 0x264a626c3a51899 0xe140a14e2d8a12 0x38e627f898e870b))))) (q (q (q (q (w 0x15e6621857912dd 0x38fe6bc8b611325 0x26726f2c11b1bc9 0x395e71f8e4d89ba) (w 0x13744c74e59931e 0x337c49244dd933a 0x20a455689ba9cc3 0x1c0c1d788bd1162)) (q (w 0x24146e58b189377 0x263a58cc733130e 0x67c58c4e638a16 0x2c663728987120a) (w 0x3d92732c7791805 0x399e61c8ef30aa6 0x2c9a735c57d186d 0x38d43b34b278992))) (q (q (w 0x18c27747678cea 0x4846c38b2309f2 0x1ec637387b089df 0x50a07cc0f90285) (w 0x6e47d44a8f951e 0x39be283898c9c6b 0x249e2308589124d 0x263217ec2fd0285)) (q (w 0x13bc4c24e7189fe 0x157c44e8aad134e 0x1c6c32e8c090d2e 0x261c62189950dfe) (w 0x68c26d4e859c7e 0x32fe3638cbe89b7 0x33763328cdd0d2d 0x3a2643887811349)))) (q (q (q (w 0x50a1c7c38f0285 0xc5c0a141f783ee 0xc6e18d8142862f 0x50a18cc3190285) (w 0xe0c0a1437786ee 0xc7618e81428707 0x50a18ac3150285 0xc1c07f46f58dea)) (q (w 0x3ce079814281ff 0x50a07dc0fb0285 0x1bcc0a146ef8dde 0x7ee0fd81428de7) (w 0xe7a17cc2f90285 0xc1c1cb439f860e 0xc4e1898142872f 0x50a17dc2fb0285))) (q (q (w 0xdfc0a1437d86fa 0x7f60fe814286ff 0x50a101c2030285 0xc1c1044207840e) (w 0xe6618383988413 0x50a1c9c3930285 0x2eec0a14bb39766 0x2e0e5c181429777)) (q (w 0x50a06bc30701ad 0x314c0a14cbd997a 0x22be457814298a7 0x50a5becb7d0285) (w 0x31f40a14c919922 0x30c6618814298fb 0x50a5f8cbf10285 0x31840a14c5f98be)))))) (q (q (q (q (q (w 0x327e1838c9e98c3 0x50a662ccc50285 0x33ec0a1412f825e 0xe461c8814299f7) (w 0x50a139c2730285 0x36ec0a14e2f9c5e 0x300e60181429b77 0x3a52736ce6d0285)) (q (w 0x21b40a14e95860e 0x3496692814290db 0x332a691cd230285 0x1f040a14ccb860e) (w 0x1d6e183875a8f83 0x50a584cb090285 0x28640a14e979d8e 0x3a7675d81429433))) (q (q (w 0x50a752cf090285 0x3d2c0a1427784ee 0x2c3e58781429d53 0x50a623cc470285) (w 0xc1c7d54b1d963a 0xe6e183839a9d5b 0x50a757c3071f29 0x17140a14ae795ce)) (q (w 0x2b5e56b81428b8b 0x50a0bbc30702ed 0xf240a14c17982e 0xc1e18388b48793) (w 0x50a211c4230285 0x7940a141e983d2 0x3d607a814283cb 0x50a39fc73f0285)))) (q (q (q (w 0x303c0a146a38d46 0x1abe3578142916b 0x50a358c6b10285 0x34fc0a146a78d4e) (w 0x21de43b8142981f 0x50a650cca10285 0x320c0a142018402 0x35606a81429907)) (q (w 0x50a69fcda10285 0x4440a14b319662 0x2e365c681428223 0x3020a1ce650285) (w 0x310c51b44cd899a 0xd244b84da1947e 0x37861778de09ccb 0x256a758cccb1b49))) (q (q (w 0x97a4adc5730ada 0x1c6c3ac8a93092a 0x22c4556881e84bf 0x203a40fc8b91146) (w 0x1f4408783b50776 0xc22004c0090f4e 0xedc2e843b583da 0x1f4661788888777)) (q (w 0xcd46178245045d 0x35e45274245827a 0x3ade52287db1113 0x2afa746c6e31d19) (w 0x1ec441b4abf86d2 0xeb46874eb9989e 0xbec1be831c9d77 0x3b163728a3e9d83))))) (q (q (q (q (w 0x1cec763c545147d 0x235454e871b1d8a 0x1acc7554ec59526 0x3b2e2b18ef69d57) (w 0x39ea6aac3571aa9 0x1a43d34ecf8b26 0x1fbc0fa40698bca 0x21d44b641f58c7a)) (q (w 0x84c5cf45e58a7e 0xda4372873a8f4f 0x1a36010868c8fdf 0x22ca43acb490e75) (w 0x219a4b6c70d0f62 0x1e7c43048678e36 0x2aee55d8d9e8f3f 0x8dc514853308cd))) (q (q (w 0x151c4434467910e 0x369a233c36908ce 0x308451f4b49836e 0xc943608cc8973f) (w 0x22c44148ed190fe 0x26a45194ed9917a 0x3b6e73681389353 0x3b7e39585890ec9)) (q (w 0x28d44e481d513c5 0x3e846a241d59482 0x184456c8e689a8b 0x297c49f89d90256) (w 0x12c3ed4ad99cd2 0x90403389b69dd3 0x182438688bd100a 0x27344c9850b05b6)))) (q (q (q (w 0x1b8437b8ee9126a 0xb4c560840885b7 0x273464e812b175a 0x3ba44b38a45126a) (w 0x75456c8d4505b6 0xa2414681d50d06 0xa141d883c1077a 0x9f467e41d58746)) (q (w 0xb4e5b185f68513 0xb6e39b86930635 0xf066c381211941 0x102621785d91a99) (w 0x30ca2ecc1d11a45 0x347239bc6e506de 0x1c1c76c49b78afe 0x3c1c76e4ad98426))) (q (q (w 0x22c456c887f0746 0x132c04a82cc96c7 0x1e1c469825d00fe 0x35d41148ec30156) (w 0x136450783011bde 0x190c6208c2b142a 0x29740e98121027a 0x5f2166c9790a0e)) (q (w 0x5fc16647879b26 0x89c1148d98859b 0x293a114c6d9065e 0xb3627f89d7059a) (w 0xcbe10881070651 0x115c230855d03b5 0x21c423d860e92f3 0x3db42de460f8afe))))))) (q (q (q (q (q (q (w 0x46c6b24bad9872 0x11621a6c34d09f6 0x2b1227dc0f701e2 0xd846fc4ac58dd6) (w 0x84c4104c3385de 0x36dc1f58a52993b 0x1bb46218a4713fe 0x24cc26d8a5293ff)) (q (w 0x30847938d81149a 0xc6a68ecc43148e 0x35365c78b8705da 0x294c0a189ff1465) (w 0x9043fd8a991a9a 0x294468e89cb0426 0x310c52382bf1ad6 0x50e4c880670dda))) (q (q (w 0x18140a18eb713c9 0x22644c88a2111e2 0x2914018803300f6 0x50e0068c43148e) (w 0x4ba44ccd7913c9 0x4be09f813b037a 0x2f640808acb1265 0x28ca194c2ef0652)) (q (w 0xca44118b031bc2 0x264410987070dce 0xda46218a4703c2 0xca66b58a511132) (w 0x4be005812f17e1 0xca448881c9027d 0x136a097c12f1396 0x293452988f1190a)))) (q (q (q (w 0x30846c0893303a2 0x29440978d57027e 0x22646218a471ad6 0x24ca097c1e11322) (w 0x35ac6ab8a511aba 0x294c1608d5f1396 0xd846108d81149a 0x28cc48880dd0dd2)) (q (w 0x264409780f710ee 0x50c005889903c2 0x220c755412f8b36 0x19740a1c8270252) (w 0x2f62194c3af171e 0x4a2441ca8b15ca 0x286244cc213075e 0x27941b18dcf01f2))) (q (q (w 0xc040de87d093ff 0xecc19983371266 0x21ec4ff84930746 0xb0432e88991396) (w 0x294c526871b0bfe 0x1e143bc878f14a2 0x264444489e5184a 0x1bb40978c43148e)) (q (w 0x293c3768c27149e 0x1146d6830c825f 0x11629b82ef06c6 0x288409785071489) (w 0x154433e83808fa3 0x19f639287470e92 0x2cea3a4c7d11465 0x197450147d186c6))))) (q (q (q (q (w 0x27fe6d2873e9113 0x50e109814310bd 0x1d2250cc0f9027d 0xbdc0874a478fb6) (w 0x2b645c38323009e 0x226c3e782130c06 0xebc45e88291016 0x1f6c4358a4e8f9f)) (q (w 0x2302528ca4d13ca 0x7b40f886c11492 0x3c5a460c309061a 0x1843df42b38566) (w 0x1efe1ef893c80c3 0xc72524c77d1bb9 0x1b8c7114acb8406 0xeb40858c329677))) (q (q (w 0x2fe41d98188984f 0x4f472f8dae8313 0x118c4c281211b0a 0x23940e585978b2e) (w 0x3f5c27f8e471322 0x197434385d3131a 0x14dc4c988d91146 0x2a745cb8545120a)) (q (w 0x263c37289ed11aa 0x347637f894697f3 0xd8c0e480f913fd 0x2fe44c983511b96) (w 0x27fe399898716c2 0x27fc71f89471339 0x1b944f688d7162e 0x38b24a3c6ff131e)))) (q (q (q (w 0x263c71f899d0096 0x3c7417c49ff9322 0xebc0288cfd0436 0x249435e83a31ff2) (w 0x1d745cd820b051a 0x228c6798f6f180e 0x1ed443f8aad1dee 0x347445e88b11172)) (q (w 0x263c4cb86e10bf6 0xa3632e86ff0ea6 0x264a10dc0510435 0x26744cf8d6b1cde) (w 0x263c6a28991051a 0x1d761a98fc0851b 0x267c4ff828d130d 0xa364a3898f1a8a))) (q (q (w 0xaf4348827107e5 0x2d84610899284e3 0x27fe146899b128f 0x2d064ce8b411451) (w 0x260414485851d3d 0xecc0908925037a 0x26445a083a31ff2 0x26743a9898f0a02)) (q (w 0xa264c7899d1c5a 0x2d061d98af503bd 0x399c6bb819b124a 0xf441a886d10e32) (w 0x264c3c48a07090e 0x264437886451d42 0x26741448d45133e 0x1bfc2e9898f13fe)))))) (q (q (q (q (q (w 0x261a144c28d1336 0xa264c782891cae 0x1bc43b9857f1549 0x32e4a280cb051b) (w 0x26946a38cf11de5 0x15fc6108d490b66 0x1fbe2a287ee928b 0x263c2e989451c99)) (q (w 0x249c6738ef293ff 0x7441438a0783a2 0x261c482897d11ca 0x13ca5cdc57f133e) (w 0x2d3436a8c730f9a 0x15fc0e485b50c4e 0x1c3445e883f1736 0x1be44c7899f0dca))) (q (q (w 0x26743be899b112a 0x264c06589ff0ef2 0xa244d08e5916c2 0xec61e4bf98ba6) (w 0x36bc42a86d51546 0xdec705875119b2 0x1a6431c892709a2 0x281c2da87c9095e)) (q (w 0x2e6c5fc87f90392 0x22f445c883f1146 0x266c44a86f90e1a 0x27fc3bc877d133a) (w 0x1b9472c89870ba6 0x15fc4c780cb133e 0x2d844c982891342 0xec3768e4c8077)))) (q (q (q (w 0x39c44c8403b931e 0xee4c7803b0197 0x1372134c2691701 0xec4ca82899886) (w 0x1376258868e8077 0x263c34cc50b1339 0x306c219844690ab 0xe8c66f8ff8912b)) (q (w 0x1bfc3a9887f10ba 0x70414349ff8cba 0x27fc44e8e4711ca 0x15cc49288951de6) (w 0x17f42af848b0922 0x38fc4c389950cba 0x16d46738d72850f 0x24942ba81c10a26))) (q (q (w 0x7064c984e50abe 0x1e142c68f9f0b65 0x29d4577899f08d2 0x1ebc43781c10ada) (w 0x1a5c34788e504d6 0x157c4c489971c8e 0x70671f89871326 0x1d2c2db835117ed)) (q (w 0x1d644cf87190f0a 0x261c32e86ff10ca 0x2ab4453883f1c7e 0x39847fc426b913a) (w 0x21fc13583a30766 0x197437f8753113a 0x3fba135ce3f130e 0x391c0e088e5095e))))) (q (q (q (q (w 0x1bb44c3828704d6 0x2d7c4c988551c7e 0x19742fe803b0abe 0xfd20e0c289132a) (w 0x66c0e587851b96 0x38fc4c385b50b66 0x131c44a8ef2850f 0x391c47282870996)) (q (w 0x142c4ce8e3f130e 0x236c46c883f1146 0x17f437f898f1a06 0x2492143c9950cba) (w 0x26144c38ef5024e 0xa1c1db83a90772 0xa1e2838992824f 0x49e2af898f024e))) (q (q (w 0x227442e842f1cf5 0x261c1d882b5089e 0x113e32e85fd1c7e 0x124666e8dc31d55) (w 0x15a4492844f1d45 0x1242227c9950abe 0x2ab443f865d0dfe 0x124645c88a31162)) (q (w 0x12bc2608fef11c9 0x70422789930abe 0x15d601d8289024e 0x261c13582b50d2d) (w 0x142c4ce8e3f0dda 0x70422789930aea 0x263c2fe865d024e 0xa244ca803b0abe)))) (q (q (q (w 0x16cc678837a8077 0x1a62093c6d109e6 0x263c01d899b128e 0x15b42b984548077) (w 0xee01d898c8383 0x268414487791289 0x1a645b089930076 0x263a01dc98f131a)) (q (w 0x3b9a01dc03b0196 0x46c4c084d90c62 0x38e44c881e31aee 0x36fa065cc43131a) (w 0x267c3c28d170dd2 0x263c27789851632 0x261c1d98c43120a 0x32246a241e39c7e))) (q (q (w 0x32c49281e31322 0x38fc4c38905131e 0x78e27f89908197 0x38e477989b71321) (w 0x26843bc8d2912de 0x2634610899b0196 0x118444a40cb9886 0x78c4c7426b9886)) (q (w 0x267c6e58e5083c7 0x26842cc83b3033e 0x16042bf857d124a 0x146c610899b03c6) (w 0x241401d8529131e 0x1c4a0f1ce3f130e 0x1bb40f180cb0b5e 0x263c34c898d0076)))))))) (q (q (q (q (q (q (q (w 0x130474240cb931a 0x266c2cb88e50f92 0x310c61089951fae 0x267c4c68e63133a) (w 0x32c0e4803b0aae 0x26dc3bc885483c7 0xec2aa854f1de6 0x26440f189a10392)) (q (w 0xee4c680cb1c72 0x32e5c5804d154d 0xec4c38e3f0d31 0x2634143898d131e) (w 0x206439b403b931e 0x1b0c35d87d903c7 0xa1e466885909c6 0x2c12144c4cb1fdd))) (q (q (w 0x3e84521444f8aa6 0x146e02584ef94a6 0x287c7d0804b1441 0x2c9406b80d08aeb) (w 0x4bc7d08b9e81a3 0x4be2bb88d281af 0x35e774804b01ad 0x12c7748d8d0cf5)) (q (w 0x166624e8f9a8b2f 0xc844e18069101d 0xbbc3718efa80d3 0x309a2d7c3211386) (w 0x1d2a33dc709033e 0x1a663928bc70eb6 0x2a6455682911715 0x2852148c3bd0e06)))) (q (q (q (w 0x2dc01d807900e6 0x1342039c2af0582 0x2f0203cc46108b6 0x197443f8aad1d56) (w 0x27604e803a8e13 0x2c7a3a5cea50075 0x1442ed47c98e3a 0x202c35c8eab0c3a)) (q (w 0x2a74674873b0f62 0x1b7c3de405186c6 0x8f6036823c8c3b 0x7c44608215008d) (w 0x1adc36082f105e6 0x11e302830d0612 0x272210ac3af0835 0x326448e42f39a72))) (q (q (w 0x29f46be47bd941a 0x25f447748558022 0x7760e981dc90b3 0x27244988a951485) (w 0x7f401d486f9482 0x115c230855a83fb 0x26647c78396912b 0x8fc12c82611bea)) (q (w 0x310c0628f731bee 0x1d22062c76f0e4a 0x3a414343978e16 0x15cc04d818a850f) (w 0x62e1df8a288137 0xea453c77b1805 0x142c52e425184a2 0xc542028c031183))))) (q (q (q (q (w 0x3ec09f82071446 0x2a7419648e5946a 0x2734109873b05da 0x1bbc5c18a550636) (w 0x1c6c2858a5d1886 0x2302196c6e50d62 0x15141968a61114e 0xe1451188791226)) (q (w 0x314c01d8351070e 0x24d447281630066 0x28d407d800d1bca 0x3ec1038314801b) (w 0x360068a4682c7 0x15fc3c082730ed1 0xc9c1768bf084e7 0xefc2a2870310ea))) (q (q (w 0x246c4eb832d8e36 0x305c2858a87127a 0x9cc629838506a2 0x1b9400780330d5e) (w 0x24341968a308d63 0x1b9435889c7125e 0x9cc629838506a2 0xcb600780330d5e)) (q (w 0x201454e82b90e79 0x1c3445e88b31052 0x1c6c1df860d0dbe 0x287c4e4890f0dee) (w 0x28e44778931147e 0xe14139832d1486 0x19c0198c530d5e 0x4fc43c8de50202)))) (q (q (q (w 0x176401d8d710272 0x305c0ee81d304ee 0x3c00f80fb001a 0x4cc50a400d948e) (w 0x218c0e98d25182e 0xc620eec1d31a4a 0xc62139c6f3070e 0x349445242778dea)) (q (w 0xae6523800d03ba 0x21404187c715dd 0x1f943f0809b02d2 0xefc39d88cf1186) (w 0x273434d8a610e36 0xa1454785130a42 0x2ee41ff840502b6 0x295c4b3835106ee))) (q (q (w 0x151413b819b0282 0x2b040e786c911e6 0x1b8415c8b110376 0x28d463b83ef13ba) (w 0xbf413988791c5e 0x291c0ee88a501e6 0x1014692409b801a 0x26c52e8c031906)) (q (w 0x291c00681dd114a 0xec2af8ca4801b 0x1c403a8e3311e6 0x26e08f813d1446) (w 0xec26082c30d2d 0x236445186231446 0x23cc4e683bf10ca 0x26c56081cf181e)))))) (q (q (q (q (q (w 0x298437f8a5b0cba 0x229c52a87910bf2 0x36346018bef152e 0x31bc52e41699886) (w 0x9ce6378a3483bb 0x340b4827794ba 0x7ac18b4169948e 0x277c12186cb0db2)) (q (w 0x47c03380750076 0xc6636a84f68573 0xcb608f84430bee 0x24c44e4818b1485) (w 0xdde01d860d0a16 0x151438d8b7f1529 0x24bc5188cbb138e 0xdde36f8377143e))) (q (q (w 0x2a1c38183bf1d89 0xddc4eb891b127a 0x104a1bbcc1706a2 0x29a2167c795059e) (w 0xc4432d865d065a 0x29fc2b882c30982 0x1afa188ca2d0076 0x138a196c5f918d6)) (q (w 0x1b043618cc90892 0x215c54c887f064a 0x84c12187fd0ff6 0x31ac18b8a6903d6) (w 0x151437280dd0dea 0xbec19680f91236 0x16f413382af090a 0x25cc1678cbd0826)))) (q (q (q (w 0x1c0c1df83110f2a 0x28b44eb893d150e 0x30bc60b8a3f11f2 0xec02c807100ce) (w 0x15fc2be801706ee 0x38cc2af85810aee 0x4f432180f900ea 0x12c43c8da5023e)) (q (w 0x290a167c01503a6 0xcb65148311988a 0xe8c1968c6b18a9 0x1646178795081a) (w 0x16042bf83770076 0x3e403a8e330abe 0x369408f813d0c86 0xb3c0e9804b10f2))) (q (q (w 0x24dc1df8a6c870b 0x19c15c832d165e 0x325a15cc0750076 0x21bc6b682b90a16) (w 0x22f44588805155a 0x34d41c285710e1a 0xec1bb82cf0dbe 0x1d42af85810afe)) (q (w 0x190c71980f900e2 0x12c43c8da5027a 0x47c0b48c1703a6 0xc6a006ca47001a) (w 0x2a3a0b4c0f305fa 0x80215cc1210792 0xc140d542018706 0xb3e546800c8357))))) (q (q (q (q (w 0x3416781e11ce9 0xb3c73a800c865b 0xe0e69188f886ef 0x28521c2c12118f9) (w 0x335a1c3c115023e 0x1e440e78d251a46 0x2a6c49743c99806 0x21bc2838b4f1462)) (q (w 0x6942d18873155a 0x5720d2c1ab0f7a 0x34fc0c880a105d2 0x157c5c681a5078a) (w 0x334471986d909ae 0xae408f813d00a6 0x21e40a58d2501b2 0xbec1a740a19662))) (q (q (w 0xab45c682668323 0x56436c819100ba 0x38a471384f90cfe 0x157c7058dcd1c12) (w 0x310c0a586ef034a 0xf245988d8d10f2 0x10042038c0f0376 0x1e4464180d9023e)) (q (w 0x36340508c03080a 0x300c3c88c430dde 0x111c34940a18792 0x173c32c8457137e) (w 0x101461886d70626 0x8044bd8de502c6 0x1e44050800b01f6 0x310c6c68c030dde)))) (q (q (q (w 0x166c523832d06ee 0x229c73a40a1801a 0x3616780a1001a 0x2272050c1cf04c5) (w 0x84c50181598e12 0x3820b1c65d075e 0x386372837106ba 0x3620c8c1e10075)) (q (w 0x6966d2813f0066 0x28fa100c5010c29 0x34131ca1f0a0a 0x305c00684e50402) (w 0x98e7a082628403 0x28f215cc049147d 0x3d0451f42cf89fe 0x80457e800c85d3))) (q (q (w 0x36100800d1f46 0x289203ac0750075 0x8066218a3709fe 0x3e8a189c4ff138d) (w 0x28c2196cc250f26 0x157c604434f9b2a 0x38cc0d58c9706ef 0x259462088630142)) (q (w 0x24bc0dd811b079e 0x3f5c32e821317ba 0x310c0068a23144a 0x1c0c01d8d370d0e) (w 0x27b44688edc878b 0xd3a1e4c65d0bfe 0xcb43a481e1078a 0x1c6c39b434f8e16))))))) (q (q (q (q (w 0xd3e6bc834e878b 0x190c4b28c410fbd 0x310c4e383ff8242 0x34dc385832d0e92) (w 0x15a42f24401869e 0x4840d58d831462 0x271c511890d125e 0x73c69b8687001a)) (q (w 0x66c0e981c70376 0xcb43a4834f0802 0x310c1ff41ab8e16 0xffe28381aa869f) (w 0x259462080a101b1 0x2aa050c1cf1886 0xb640c680c1093e 0x63603b81cf04b2))) (q (q (w 0x30943c9877b14c1 0x13242b0440187fe 0x4544b244058aaa 0x84c43e44079886) (w 0x30542838a5a881b 0x121643581ab0dda 0xf3c6208e3300fd 0x35e452a43cf8376)) (q (w 0x10344e6449f9886 0x784376803b182a 0x121438d834f001a 0xcb43a483ff093e) (w 0x1b22206c4010e16 0x235454e840d078a 0x1214200800d13da 0x2732206c3ff093e)))) (q (q (w 0x217c0c845139af2 0xefc43288db1052 0x1004006834f0a26 0x1d241ff849f090a) (w 0xf8a1a7c70b065a 0x1f8455688a319ba 0x130446788c31196 0x23cc1b78545078a)) (q (w 0x73c3648ef114ae 0x10342b9834f03a6 0x17f438d800d13ba 0x127c37f81ab090a) (w 0xe7c40107fe 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,421967749017621098016838501415330152333316),(3,9445881507354093740192),(4,17614015394803177156301048845757890564),(6,1581108),(8,119860593524869),(11,119860593524871),(12,15503646772),(13,119860593524883),(14,702641815212294172),(16,1573027),(18,299617157098853695484477120517),(21,7647018130938571280943393435738153),(22,126033025614159698469126149),(29,1376296),(31,131949516423253),(34,2576175539736011313440872974442549),(35,32704533607949322257717609316852706240407930216468),(36,16711606356),(37,139103322169537),(40,20942606016411371638347428213423160801718952866052583467630636),(42,104465886683271),(48,896320791733747847),(50,138555177050236),(52,3300654586387551407578436753094382396029157380),(55,49183728013840390285115098396371238916),(57,41209313416391296599083807866649845809),(58,9195020328),(60,131956093886608),(68,262466260059102798556430442500),(69,11474383756343523115049),(75,68009641239055924328562821),(76,77380587570808036982833302),(77,304928727009067401660149248849181825368160),(78,130857387352104),(80,9187559530828378849425),(84,314473646385417427662821318697),(86,1711436585126035516),(88,97019248719316160239206408),(90,1148555905970987158),(92,515045321926098099812703469702),(93,4422080338314117699579800034803847),(98,631425893781194083677647396917),(99,126450683093077),(100,76775054655261157344133270),(101,11437512784544503603207),(103,896314743211597958),(104,626471412692340663122442764341),(105,6936696433976968110220),(106,132506654711860),(107,139104395993281),(108,131951194325124),(109,7748474768760792842387),(112,4237311747681774469810101278292298413587349508),(117,2535563669436711720926666868187157),(118,14462751817976295047214),(119,628946386297930151885222052014),(121,10000425012),(122,1080950232232017972),(124,10537312308),(125,10000310324),(126,1080969473349263401),(127,702643465285042229),(130,14647106643980540108804),(132,9408884439714182652111),(134,7181353014),(136,1080951331676626996),(139,87421107708039),(145,8523395679379462021252),(147,633901168695811224612172939479),(148,314473646274736963220564008998),(151,74961702855361106359713912),(153,657599221734514761),(161,314470019275912664308439752745),(163,126450683093065),(164,139104396042404),(165,163),(168,77077101530108795473338518),(170,75566055071188231870718099),(172,111528092841408203002986534),(174,116010960257179),(177,314470925970277385176596537385),(178,7708078258839841491549495354630173),(180,134151425646644),(184,9298154414233064145051),(185,66800826099900788803485832),(187,5111711971772292256281481385705525),(192,131402243891334),(196,38388006850631809420754975),(197,38388007003775639509983263),(198,58337054081503826298323077),(200,2039848),(204,7748766888976957276835357435682910),(210,1080954631016841362),(213,1121502418476638280),(223,1139543209829343394),(224,123315119551120690450546719),(225,9445746393866707673247),(230,8301904128510815764552),(231,1121502418476638239),(234,4686031507602916499503),(236,1153045212618539184),(237,1153045214430617760),(238,136354475016277),(239,11806488200064943783967),(240,2039977),(241,11400650854581838192669),(242,9335070434673411792948),(243,1013431426018992285),(244,1062973770631782452),(249,1315075283132653572),(250,2535581007852476854415173825634308),(251,95119098552372),(253,92919806599220),(254,11073388584),(256,16710942807),(257,11611185204),(259,11074052148),(260,774711505958502453),(266,7646782895130054670844387771473973),(267,70622499146272975151635090492348579887),(269,262464748901864310168371920935),(270,262474118076930293647676858374),(276,968374537212518567),(278,819750800968704134),(279,1035923583082487942),(280,1035927981128999046),(281,1035927981531652233),(283,4686036011203483729982),(285,419248647526212502388084480795719975976966),(286,257513593465923039463133675537),(287,1153061707037786271),(290,70428415319082655842304150),(296,1044931881580167208),(297,314474553042879622396837797929),(298,13872514559911377379369),(299,307041168638461097597651427356),(301,2211045119104011747347490360803356),(303,4259615217133325877717608864581077478777798686),(305,2031703),(306,1148557009174143191),(307,102266259734690),(308,93091568025197764837515309),(309,136904298946775),(310,1139547610358268000),(311,940927521831035346569444827156),(312,911220587149068666456068571181),(313,15033376864),(315,16644833376),(317,604183051597523993776805355668),(318,123709487997087),(320,604184865207510754666625581204),(321,67102725648525156399825031),(323,2535588430354003115126697465651229),(324,1013431976714674321),(326,9408979012007419895970),(327,140202431144086),(328,15237582629110666403887),(329,11363739315200122454036),(330,51177630760659505729110241412768743430),(331,37783433413493434687594525),(333,62870636594532526574338181),(334,1135033558257049705),(335,9445746393866841620625),(339,67128407373934418065678652638176313366),(341,314474553190408538990575878175),(345,111225344837137533896089641),(348,12281905236),(349,539068416266718458408634578121970246172713),(355,1657456611449176112),(358,74960521799798150146736159),(359,131948912238665),(360,1085469776657268881),(361,628946084029563746231822835878),(365,8191322751509583790132),(367,1148557008301646014),(372,16643981399),(373,623995533130283231988527112356),(377,1135007168165814326),(380,12282388532),(381,12550823988),(382,12013690932),(385,1099010815733375172),(386,79172421296209),(387,14020390255875379257397),(388,1387141674136010772),(392,17046683769),(393,100061397295158),(394,103365100077108),(395,1098981675118133300),(396,124808999780502),(397,1098976176620339252),(398,9002857882567748780084),(399,115461677007078480159907902),(401,1396149973036613654),(404,314470925970277376929588224038),(405,93696104915636158239940630),(406,136902150381653),(407,93696104699460626541699079),(413,9371648620261259255829),(415,130870721258093759498174490),(420,864776898751397949),(421,860288146155643045),(422,604183051671410072356545675419),(430,14020088509750529450013),(434,11806208965891655467037),(440,14020088508101261893661),(441,1013429776952729684),(442,307041168527758110209454997532),(443,4523291816167586794655856590454832),(444,14020088513050138124341),(445,1035947775090065607),(446,103916399468596),(447,139100906020916),(448,1139514621251829917),(449,9150305709625893617680),(450,118209782341684),(451,1117010915222388856),(452,109413689344135),(453,140203907670151),(455,103915459944500),(456,77078356138419625489850420),(457,139100905775156),(459,16711860310),(460,9298023808194401632309),(461,42540468473846978284891310307377643573),(462,1010196854899879905402200621122),(463,9298010295745312423989),(464,2576168112700828905866535981408297),(467,9372081033455855206592),(474,11363464594522804396052),(477,421971238626495625348940635779010127872006),(480,8191322748212323975220),(481,517249969179152949875868089096489562128428),(482,14020097521897116704797),(483,1148524020670759074),(484,314474553079777630087809523753),(487,67103315957850712034164880),(488,1153060607929049303),(490,860288145685758111),(492,1148522919883980959),(497,386578382959305066761281567924922548912145),(498,5152281742740121736583994464714894),(499,1144019871287656606),(501,140204444647649),(502,9371806280889344049310),(507,8486470663285670854790),(510,314473344264642967556124311583),(511,1121502418476736597),(512,1121502418544074837),(513,38388006850631808145678353),(514,9445818456958303740061),(515,16711868563),(516,767589927672524290240012599351),(517,314474553374993096960435986461),(519,626470504780333200254396809376),(522,262470492295739760873408970758),(523,13208949690512576405571),(524,765085332285368784425711026229),(525,7646782895130054670844387771531317),(526,8264852992934283845665),(527,68010231742054406217244806),(528,950348591616016516),(529,9002875899714097807412),(532,1076464776828543126),(534,8560329705974398378119),(536,32702415033070910310111986987623380248706257633324),(537,123709756727431),(538,140204713058492),(540,274848683283127074027672223748),(541,12027736550504854511622),(544,67798335410198960808242130852264820780),(546,111225861386506744732450857),(547,126457663250566),(549,139103255052384),(551,9445872508951267483836),(554,15053020595190753755202),(556,923326993851793540),(558,2576123542324171682469133957726216),(559,932334193106534532),(561,38388006967746290789048373),(562,986377388634980484),(563,11602063207603230047492104238926142863872901759005),(565,933444573054567718107344601165),(566,172884213875458018691234231915361341915180),(567,14020088513050675093573),(568,314473344043282059563471659049),(571,657599221734514773),(578,1121502418476859477),(579,76473782561672966145056988),(582,13577312602189103489072),(583,14093884489946423287870),(584,113945944480637461352546351),(585,314474553079777614144354091056),(587,1008926177124515936),(591,136902150504544),(595,131406069620886),(598,72846562295392469364818062),(601,115457101795695841719599151),(602,104465886863507),(604,314474553079777614144354091049),(605,4686022490505305563183),(607,122060220588179),(614,72845344589573133771571336),(621,314474553079777614143414329361),(622,111225344864161882050256969),(628,11363757328498919055401),(629,933445176853336177676560818217),(630,1153054010859290769),(631,139654957023358),(632,14966907031),(637,923326994590113926),(648,1153060608667254963),(652,38387564200847577683779625),(653,1144053408674095230),(654,995397782834733202),(655,968374535534575763),(657,999917325514866823),(658,76776087803544670194516123),(659,9408852908469007302810),(662,11806479192865823432752),(670,139653412757623),(676,6287839156976330528628998995689493),(677,2515281263158786803703400460992540),(680,1139542661952815261),(684,287221736446438968159098896404),(690,15938558905564990767164),(691,14093884496543895789647),(693,76473450434700799683182664),(695,557139516531424126707732455557),(698,139103321989192),(700,9445881520549575532763),(701,68009604521225754697244822),(706,68010194853064910488985750),(710,1139547610023682263),(714,77076954032733892203765910),(715,16980385985),(716,1044962122311278799),(722,123615100264526885496700934),(726,51177732271744540592822693277680771078),(727,435612607390971465481749575860554997841926),(728,8620628266413514715358334032470057),(735,77077913376038258994585776),(736,27381252195),(738,9408979025199075967028),(741,129757942939812),(744,421971238626495623837783361260723659489286),(748,123704789999668),(751,4464634542225271103526),(753,732897077063346537469573406737),(755,633901773896662832674883518516),(762,8892375605649576943782),(775,1148541614467686593),(776,118211661512887),(780,4575283464424686731308),(782,309521584181288422752305537053),(790,8486515702030119624841),(792,15436669071),(793,549710363109187388973622886534),(794,1099008066618687525),(795,2576165632589140860415081416417321),(799,93696437024583479422476329),(800,1040455223410811063),(801,118209782218887),(821,11806479192864413949969),(825,1148557009375387855),(829,3210026233041367851037),(830,5192928284428424355197624257863837),(832,1080995317645107374),(833,105561237135424),(834,1144045712428351662),(836,1139544862318452957),(838,7932964723096904826934),(841,122060220711091),(844,348491518001460447787023959742123198349365),(845,1153061707239350462),(848,42540427911505465924779328036943560866),(849,8892402629997193773108),(851,896316942033526836),(853,1396180210076278806),(858,67103316016394208050987140),(866,4817127040286137966448878706248486562033737734),(878,13691822245),(887,16712114228),(889,16980549684),(890,2007092),(893,8781690632659889864870),(900,124826276857169123924754470),(903,139104932921569),(904,762644817382671865780378181652),(911,172884214037719771400932070998304895778876),(919,9003029041897000100018),(920,132506655056079),(926,6287839163020111044943508718927876),(927,846758102799622196),(928,77682819061743789494739122),(929,77077913344508114605678737),(932,14362280022),(933,103366374359080),(934,1153060608667254972),(936,1148536116574019782),(938,8486515706432528638086),(939,33853944816841031409844268),(941,864795044049289269),(942,11363716802699946532884),(943,38387453479834795660148768),(947,77380661420846272885686447),(954,8227819882754733834302),(955,69521425950599287018021011),(959,138546787590229),(963,465521675725584822268471689356),(966,132504104493096),(973,25389471520405551241682965),(974,3481897),(975,1553778156534546436),(976,1787965337157812228),(977,1121526065158439108),(978,1751958533056086060),(979,2576175535806817837663254319800352),(980,3318039),(981,16912449657),(982,940931148534693700615275003949),(983,1769972931565568044),(984,15385147558008749203476),(985,3514653),(986,3547445),(987,3137845),(988,314474553190408538990240464925),(989,1878069769794920477),(990,138548934877277),(991,9408956475315101564958),(992,12282011700),(993,3481873),(994,1148541614467629239),(996,14020088509750462554172),(997,77078245444448234050519202),(998,126457864577158),(999,2311098319362081328184796555477713460535403047150168645662),(1000,309520675531379683284700413984),(1001,9335137996365679403184),(1002,1067476821644779680),(1003,292173496529775496914805170198),(1004,11363577191111095369757),(1005,1753209),(1006,3416349),(1008,3547421),(1009,11806208975238779445265),(1011,999917327729746079),(1012,3318049),(1014,3219749),(1015,14020088513048594620445),(1016,13691822240),(1017,11363757363134139375652),(1018,14905541226988472623148),(1019,32702415023542671729326757736682564768141433520132),(1020,140202833797267),(1023,3449129),(1024,631425288912419899384035377314),(1025,299616552525263421529078882321),(1026,3547433),(1027,15385156547615750807578),(1028,11363865452273706901540),(1029,1783483730447679532),(1030,14499618272979467206722),(1031,1819512527466643500),(1032,1842030525603495980),(1033,77379554490081816338759708),(1035,762626378090587292930887032852),(1036,3121461),(1039,933445177628180507861923258416),(1040,38388006895667805359087654),(1042,3137847),(1044,3547447),(1045,14942340130748496445506),(1046,26643054691),(1047,72238003618342918676676640),(1048,8264708851355110244382),(1049,14093884494345342033979),(1054,140203907670182),(1055,3547457),(1056,1071984270166999175),(1057,3318087),(1059,3449161),(1060,3514697),(1061,118209782366374),(1062,139102583701558),(1063,14610298737421724516418),(1064,11806208975238309601309),(1065,314474552821352054828417941533),(1066,8892375598502147031173),(1067,3416405),(1068,96719378794475643793317917),(1069,10738622600),(1070,124826276857169123924820030),(1071,11437445230550093045801),(1073,80273342496840),(1074,14093884498193834369086),(1075,519972560685220443149892958278675641761823),(1076,80273342496852),(1077,16712081601),(1078,1139543211976663092),(1079,115461787854193702896123988),(1080,1148541614467711169),(1083,963852242866847796),(1084,2064508),(1085,100615448461398),(1086,38387896201687066527186975),(1087,3383655),(1088,3449191),(1089,292173496529775498564542390301),(1090,139652339056761),(1091,4686036011203080978492),(1092,911162256478245238451875618857),(1093,119988322814690197361541124),(1094,1032478867289171909012273487901),(1095,37480722203628425615786028),(1096,1148541614736023735),(1097,14020088509750731038780),(1098,123160135065756),(1099,11806425149670295044137),(1100,314473646274736963220765335593),(1101,33854018585804027250196524),(1103,2535603292889062655211326757535792),(1104,299616552193046382318341840913),(1105,3481969),(1106,1008886589873487968),(1108,124826092412252981700476978),(1109,9408960997608909955229),(1110,76775645027646455489872070),(1111,1153060604707446836),(1114,76472859846120726573711412),(1115,279807697917532493240246542368),(1119,1134992872366907445),(1122,63475357754257671850197139),(1123,419247152002633912475140212974033521770502),(1124,7261652348470038079608838326902822),(1126,15790975927630359339028),(1129,1117012568181407864),(1136,9445872500153832145056),(1137,37782068102212808392048669),(1141,1116993323036344440),(1152,990895282651799685),(1153,1153045214564450385),(1157,9445818464106941522125),(1163,314473344264642967556124303377),(1168,1153054010859307153),(1169,136353804714048),(1171,140203169374423),(1174,711649014467035166),(1185,1139543210634780829),(1188,1720444884026351671),(1189,1148557009912430780),(1190,11843354688055209811990),(1191,1148550411231920335),(1192,76775644847480476873769104),(1193,4464580473187998277652),(1194,38387564200849226951163935),(1195,9408663734191759048854),(1196,1153060609002537147),(1197,314468810017930061362114166815),(1198,472929669367012683675196686368),(1200,2211017883516157902312198535028742),(1201,314470925933343350887830331423),(1204,1148557009912176828),(1205,9445746393866707402911),(1206,2535600817613557656701536076996628),(1208,299617157098853693286393544736),(1210,63478344906699133715565043604680835127),(1211,5172633488774476053746941877870742),(1212,9445867996554338762908),(1214,11806479219254303629329),(1215,945899833727092297571810943031),(1216,123709488152735),(1217,314474553374993101358751350876),(1221,314473344264642967556929617951),(1228,131956026753228),(1233,8191322758108935544991),(1234,1153061706769506511),(1235,14093884496544365289527),(1236,14362288212),(1237,136904297742388),(1238,124826276857168573564903465),(1239,1711436585125765173),(1240,3991994022591623291395634858234270115495886892),(1241,968380035039117471),(1242,8191322751510859112615),(1243,9445881507353758130336),(1244,108206203191135883687157858),(1245,13909417049207180025878),(1246,77078356133924276428005582),(1249,1491011),(1250,991319),(1257,594279229125681128751108456592),(1262,67),(1263,1040449725516660871),(1270,14093884498193834369118),(1276,633902378470167539338148495518),(1278,1144014365272825887),(1280,2454463750954141672437497559515153),(1281,111225344864159681416273961),(1282,299616552193046385068060434461),(1284,8892344050210917433480),(1285,9445818456959444811983),(1287,118209782268051),(1288,819741998432395327),(1290,1116972980930379896),(1292,87971467427892),(1293,140204713058524),(1294,6493974569610130817105),(1300,4686036011203080994878),(1309,11806425149670295044141),(1315,1753174),(1316,1148550411231813822),(1317,11806479219254303899693),(1320,117655261069376),(1324,13577312605488242360365),(1330,61147003104702867452716371966354128924),(1336,1441256894924070972),(1338,309519165997544756919495245870),(1340,549707644132933932576710770832),(1342,119860593467525),(1349,11806208974138932191261),(1350,991329),(1351,104465886789684),(1352,37783212016539602115731488),(1353,14093884498194169839678),(1354,14093884498192558907423),(1355,138555176222816),(1356,3383607),(1358,3416445),(1359,1040455223410442399),(1360,1153061708313116883),(1361,544759509646406076895413289100),(1362,77380661434358720095813794),(1363,11437512784544503603222),(1364,1148557009912430812),(1365,140202162667679),(1366,3383679),(1367,2576175539736011340463570250334263),(1368,314474553190408551085539557407),(1369,93998668456996079970009126),(1370,130300450308180),(1371,37783285587324972227100694),(1372,123705729663112),(1373,2576165636820861038088427181686846),(1374,3121473),(1375,309519165960660268822827368477),(1376,106113677393950),(1377,675614717339238430),(1378,1148557009912299708),(1379,11806208974137992667153),(1380,140204713124072),(1381,9002857882568352759860),(1382,11400551742402673942569),(1383,1103508367442895054),(1384,2629941),(1385,2352969983477604496554597858672669),(1386,160950945671151468505186172948),(1387,136905372737588),(1388,113945095885355379990126633),(1389,9445881522748867313852),(1390,14093884496543291547703),(1391,3137857),(1392,102763159193687218027266068),(1393,88521222651934),(1394,2629943),(1395,73751042600378757529706548),(1396,139646433157205),(1397,38388006841624609830600733),(1398,1153060609002799292),(1400,2576175538828136249009048058765332),(1401,9408979012007419895968),(1402,11843381719552337100862),(1403,6510272596),(1404,3088693),(1405,1139538264241840292),(1407,81919253839900),(1408,9445872504003532390573),(1409,3416373),(1411,1315075283132653589),(1412,139100503121972),(1413,1148522920622260386),(1414,1724914395571945504),(1415,633902378470167533839113682996),(1416,88521222914112),(1417,88521222914078),(1418,4686036011203685048382),(1419,3449209),(1421,7047444454062500708488),(1422,77380661434348270708318260),(1424,138003139313814),(1425,999917327058518166),(1426,1139534415481462938),(1427,1139543211977195725),(1428,4685909879623765975069),(1429,309520675531379683284700364822),(1430,1153061707440586911),(1433,7637744768020833730696),(1434,10939973686),(1435,77076953830054865602134148),(1436,1040445326731427912),(1437,93091752515155400356765716),(1438,118208238706821),(1439,309521886338902304169849552916),(1440,314473646569839811512787795999),(1441,16912449633),(1442,8302034753246612136081),(1443,8486470663285737963668),(1444,77380144799411770892738717),(1445,2576175539735826751410799137669158),(1446,1099005867595538637),(1447,12214607926),(1448,11400659830442998251558),(1449,2040040),(1450,1157562001888280640),(1451,105559626424384),(1452,12885696576),(1453,89464680079549716725309476),(1454,38385793119740276106379296),(1457,7647102322954005687761189808300073),(1458,120410952949910),(1459,87971467427973),(1460,37781330218939061262123040),(1461,309521886338902304169849667620),(1462,96718751479049958212427805),(1463,1035927977974374454),(1464,8782575547291691768124030245576745),(1465,6004197427546102059795050794393638),(1466,9445881522747994726607),(1467,38387896201690914952200230),(1468,7261870196599025378302320429162534),(1469,1148550411634614491),(1470,1139514621251829812),(1472,11363716799950899028004),(1474,1139531116677685405),(1475,11437553318590417354790),(1476,936835043887792261),(1477,11437512784544503603238),(1479,11437553318590417379366),(1480,1013422626704695429),(1481,633902378027459205012183679138),(1482,1035913684323213340),(1483,14020097521899197399100),(1484,1135039055815188585),(1486,9445602264932790042685),(1487,132506251624532),(1488,2109551357672841624852033526038545),(1489,287221736446443471758726266900),(1490,9445818464106941382829),(1491,96718677764131257546350633),(1492,309521886338974364513270726688),(1493,113945870693639722681868329),(1494,5192923331156999191128259740041336),(1495,1080950780108546078),(1496,277331515939624790701357154348),(1497,1098981675453677620),(1498,113945944534689999508381741),(1499,15033376840),(1501,851275997957562420),(1502,7637807818416556556438),(1503,1135012671898640540),(1504,14093884496544566927422),(1505,2576153250165031468994611160416276),(1506,11437373174605322436639),(1508,8855148793948214386743),(1509,631424986754742959874925396127),(1510,8855477608954727776388),(1511,62870636653085369849487502),(1512,963883583311110295),(1513,7674566190327676371077),(1514,10067542049),(1515,8191075032088595030158),(1516,93696104744499372399837215),(1517,287221736446443471758726299680),(1518,38388006895662307666608159),(1519,14020088513050473570349),(1520,14093884496545103724606),(1521,720662262109577349),(1522,113260906021007),(1523,67101286662874168734933134),(1524,96718234826099057001496593),(1525,6490995042706660274804602572111902),(1526,7084252354570109820981),(1527,16712007732),(1528,97866468073524),(1529,19647332212727234408218646),(1530,8302025743298712887456),(1533,9335178530961013309619),(1534,9445818464106941358256),(1535,113260906135695),(1536,1040455223410835663),(1537,17181909044),(1538,77078356066364783788081314),(1539,14093884496544566927454),(1541,9445746393866908729503),(1542,1121530463808979169),(1544,1144019871287582878),(1545,127558852591782),(1548,131948912320585),(1550,118210789040275),(1551,9408965501208202059959),(1552,16712081633),(1553,633901470742785174533391515804),(1554,2097401),(1556,1148550411231879313),(1557,123709756727446),(1558,15200626083974682902576),(1559,11208491143),(1560,1098976176351780916),(1561,292173496603562474858977927190),(1562,136904834941000),(1563,9187564039927511089359),(1564,9445818456958974943392),(1565,9445746396066401747101),(1567,70428452356703584127434902),(1568,10738647173),(1569,2040039),(1571,139099228053556),(1572,139646433239125),(1573,1153061707440677054),(1574,14352044306644888641580),(1575,11806425149670160670752),(1576,123705863176220),(1578,126451958226985),(1579,16912425077),(1580,1153060609606951100),(1581,1080990362929848404),(1582,1044962122310688903),(1583,124807187562548),(1584,124805576818740),(1585,1144032512986611838),(1586,1072091741169988442425332670500),(1587,17046683745),(1588,1148541614467629206),(1590,7748766872050815134043690043424806),(1592,1013428127484100767),(1593,1148541614467727495),(1594,115460348697398782632910958),(1595,1008924524165496928),(1596,77380107905922524633079953),(1597,9408924972108614082722),(1598,100617059221556),(1599,1148541614467727510),(1600,1613965),(1602,1080943079768596521),(1603,1013429776952729672),(1605,1148554810552713312),(1606,93091900341310668878880788),(1607,1080982120351064196),(1608,9408663730892552978484),(1609,72846082459336082153635976),(1610,1080943081043664937),(1613,1099005867595169941),(1614,314474552710815711071929016361),(1615,1135011021691519029),(1616,7785390790849267400756),(1617,11806208975237504294929),(1619,136904298184776),(1620,14093884498194169970750),(1621,9297978754048064987190),(1622,11806208975237504278545),(1623,9298194926832661831741),(1624,702630266178904125),(1625,1134992872836702269),(1626,77077913376038260135559344),(1627,131949516365865),(1628,314474553079777614144219832368),(1629,81918448533532),(1631,138004548583588),(1632,100615448461396),(1633,1032478869355378396349382189109),(1634,968361341596360756),(1635,139103657705574),(1636,108202698242201285109932073),(1637,85771907293237),(1638,105016045478050),(1639,136347495702613),(1641,9408663734191356371094),(1642,14093884494344268242975),(1644,118211393142943),(1645,14020088509750529458235),(1648,126451958202453),(1649,61147003104704681136526135748672733228),(1650,933445176853336168330711982121),(1651,8302025743298712567953),(1652,14020088509750529499195),(1653,314473344264642967556124303389),(1654,9298163434072474353694),(1655,11437841578103627202598),(1658,1396163716931960851),(1659,15436030054),(1660,10920940888539839766533),(1661,134698496589876),(1662,7932955736241568268447),(1663,118207567093831),(1664,118203875909655),(1666,1148557009375469775),(1667,139103657795686),(1668,1099010816069132452),(1669,1315858312389827324391628231970459787811061781),(1670,11843278096073809510408),(1671,257511175503540295367743766536),(1672,118209782218888),(1673,626471413061253001856599474333),(1674,1747425245675167748),(1676,9408924967160811716770),(1677,72544072541029185182908548),(1679,123709756727443),(1680,314474553190408538990576066592),(1681,87970662096948),(1683,127008023134343),(1684,1153045214564819104),(1685,2109531549725444853037173026586632),(1686,105561237037120),(1687,1004420922860011550),(1688,1004420922859913246),(1689,968378385771675814),(1690,139650191532151),(1693,97020983006032652906577982),(1694,287221736446443472858439221268),(1696,9408965504507206557855),(1697,255035295425001063863829135382),(1698,8322211925),(1699,77380661420845722727334094),(1700,9445881515601102069975),(1701,1396198901773951014),(1702,767596574883130921562048749606),(1703,8523395679379461947524),(1704,14093884498194371297374),(1705,66498484090639526938181777),(1706,15089999660526313381934),(1707,123707340349576),(1708,11437445232199360462895),(1709,7674638256168252850309),(1710,37782068102212808392040477),(1711,314471831225602389870454898708),(1712,14020088505352482988085),(1713,131407076188294),(1715,2576153250165031459983563279294484),(1716,9445872500154502996125),(1717,16980582625),(1718,100063678996534),(1719,16644751444),(1720,118209782218900),(1722,8486515702034146181257),(1723,123709488251039),(1724,16711950529),(1725,1148557009912447198),(1726,1085495067304034468),(1727,9445818460806795862192),(1728,17114800353),(1731,122060220809399),(1732,87970863521925),(1733,87971467501701),(1734,16980582593),(1735,16980582641),(1736,118210789040294),(1739,126458804101254),(1740,1035946125889290374),(1741,76473782561670216627486877),(1742,10671497351),(1743,14093884491596093440062),(1744,8053899348),(1745,9408852905719624155286),(1746,10738630791),(1747,77380144799411770892746909),(1748,4503205020737253030085446568378502),(1749,1013431426018943109),(1750,11400659863432441069628),(1752,100617260753055),(1753,522459663977790119690865098897),(1754,11363757335096324431892),(1755,2576175535806559587752570792615984),(1756,38388006967725399397015572),(1757,97867072053300),(1758,446504633550722663928413208842008329781254),(1760,5131989433544352968066905574359180),(1762,77078356174464369454448802),(1763,124808395808902),(1764,7932807096558781210676),(1768,17114833145),(1769,38385793119740276307787798),(1770,314474553190377013793318502429),(1771,9445881521099398504670),(1772,1080987620459790493),(1773,1153060609606951132),(1775,77380587588825184271048849),(1776,93091568137790504435097629),(1777,38388006954214600514904086),(1778,118210453299348),(1779,32038674249289998237212676),(1780,9335178535359059959996),(1781,8117414157133615906949),(1782,2576175538829833561149505236582446),(1783,118211594543254),(1784,123708011364500),(1785,8117414155483744403489),(1789,345766766337638051008532878608395730739206),(1790,114859316620756203868667949),(1791,17114800369),(1792,14093884498192558989367),(1793,9445881518349881163991),(1794,1148524020133838998),(1795,864759854173519901),(1797,122060220784775),(1798,999917328669073543),(1799,11806353092075787255839),(1800,5030488230267736517742854200860694),(1801,1139543212446990500),(1802,9445867996555345789135),(1803,118211594215559),(1804,9150242665829321703544),(1805,314474553264073912597447180310),(1806,314473646016437487651898409001),(1807,8523220018653901873302),(1808,314471831225602389870454767636),(1810,421969742839352174943318742096617521856516),(1811,138003609215111),(1812,122060220457095),(1813,231997675199934759797019889317968914386248728664227846),(1815,118207835955252),(1816,9445881507354093740240),(1817,122060220211335),(1818,716154814057291909),(1819,123709488226439),(1821,11806488200064943972400),(1822,1153061706366836926),(1824,314474553374930038865783070751),(1825,8302034746649542385821),(1826,11437553318590417379350),(1827,111225344864159680946511889),(1828,1040455223410417811),(1829,1135039063399170237),(1831,34714098371530974360876913147404806476809793323014),(1833,11806353092076257116189),(1834,8486502191235264528518),(1837,13221675141),(1838,9445872506202152755387),(1839,118209782030471),(1842,261362780276799363412950979442411819221024),(1844,16913186940),(1845,9187564039927376830671),(1846,81922609545268),(1849,2040049),(1850,16643981409),(1851,1157562001754292308),(1852,11806488200064071442464),(1854,711647912471830561),(1855,1116979029250982008),(1856,981889732597473426),(1857,131956831363177),(1859,314473344338429959794820833318),(1860,1148541614467702977),(1861,4503234731599910820776388678795406),(1862,314473343821745462803484106781),(1863,122060220711095),(1864,15385147558008279416877),(1865,131957436235919),(1866,1135012671898640437),(1867,100616455241780),(1868,2031713),(1869,552159645380695914853813379110),(1870,633902378470167539337678536756),(1871,126457663250599),(1875,279808000370424893023302664236),(1876,783716505988866100),(1878,702608275946250261),(1879,7084410015748688412725),(1880,87971400310837),(1881,13691822217),(1882,1139540463667921060),(1884,2535581002713029497046704324870164),(1885,2109531547609381915326955879915528),(1886,13577884568688433569833),(1887,1148524020133937302),(1888,9002853371271070253108),(1889,869295345343234198),(1891,1116961435118444573),(1892,123705862897680),(1893,1022576860013929463193937829926),(1894,11363487112520941248532),(1895,140202162569375),(1896,68627683121558699099494753616242483238),(1897,1139532208202645532),(1898,88517128732700),(1899,11363433064927097757716),(1901,720658412744638516),(1902,108202919607636518030991401),(1903,1153061708313092311),(1904,9482765964655509372982),(1905,1099010816069132484),(1906,111225344855152482161532969),(1910,1135026966690889852),(1915,124826276857169123925016614),(1916,3911169165218134999084),(1918,14905446628856040955950),(1925,1008892638194090080),(1928,11363577191111229612061),(1929,123705862881296),(1930,9371648620262064889941),(1936,76473450434700800018735264),(1937,1157557610485874752),(1938,945882908765622199109221318703),(1939,123707340349588),(1943,9150296699128104099903),(1944,8892375605650314879142),(1945,9150598491985956544632),(1946,9150598490336890331256),(1948,9335137992517052792977),(1949,5152281742740121750094793346826382),(1951,136347495620693),(1952,16643711061),(1953,7342628397935618048132),(1954,136905372795105),(1959,1013431426018943123),(1961,1148557008704381135),(1962,9187577558966287073376),(1963,7708078258235267946324730235494450),(1964,5172633491494854327299237135769750),(1965,589388334651804284785403324724320158236678),(1966,1035927981732978822),(1968,37782916742518788984291357),(1969,2535563671855448907461402672087084),(1971,136351656353846),(1974,9335169517714511872120),(1975,115457101755155197461012511),(1976,128452537793670347789828144),(1977,1153061709319626942),(1984,9445881522748867059900),(1986,633901773675301922482066571421),(1987,2576153250165031468994611160285204),(1988,3991994021428548795075370103158827757202644996),(1990,2150098845719558045365482201071620),(1991,1153060609606656157),(1992,4807223265279966923562076994928678),(1993,1153045214430625949),(1995,1004404982089474194),(1996,11806488200064943915055),(1998,131956831232041),(2000,16979255381),(2001,15033098325),(2003,9150305722822047088760),(2009,11437661439067005837365),(2010,8560329705973995921606),(2014,1139534415614607388),(2016,11363716799951167463444),(2017,314471832996512338944708681748),(2018,72846082648514208632062006),(2021,5192923324204826885310747958026293),(2023,77380587593335930254500013),(2024,1153060609002856636),(2028,57430950143215849929097358),(2032,1144046255204147305),(2033,1080963974248079414),(2034,1080949680596918300),(2035,1035933475532513344),(2036,1144040757646008425),(2037,8855473088856117289024),(2038,21103948896836493291974489747940106281),(2039,1013431976714698897),(2040,70126220951312032729301127),(2041,3099179117818564100100),(2043,702640713217089569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613318 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26c49a8b3d01b1 0x73c5608c250f26 0x127c2fe865d0dfe 0x21ac203848507fe) (w 0xcb43a481ab0802 0x141c54b409b8e16 0x3634517809b1b1a 0x3634520409b8136)) (q (w 0x2bdc3a441ab8136 0xcb66e88a42839f 0xd3e04d886b1479 0xeec0378cf9061d) (w 0x1fec40a843719ea 0x158c76583c91566 0xbbc37389dd0a06 0x1974109871b0252))) (q (q (w 0xf3a037c03b0bfe 0x28425e8c9506ee 0x1bc3a4811b143e 0x28d432e8bdd1262) (w 0x6ac1f7879316aa 0x3434387071472 0xec109834f0bfe 0x27243858da103c2)) (q (w 0x1bb4389809b0092 0x26e311803a80df 0xea050c6b91361 0x4846484129849a) (w 0x16442c584968357 0x3ac0818e2a83c3 0x93624a889a81d7 0x29a21a7c0291fe5)))) (q (q (q (w 0x1e1a1bbc5fd0c0e 0x9741c7809101a6 0xe0e1c18a1481a7 0xeee0be874301e9) (w 0x23c447c850111dd 0x22940d6801c8793 0x6b40d388fe879f 0x740cf892c87ff)) (q (w 0x24ca200c0fb01e6 0x237a206c9310a02 0x23fc49681a900ee 0x7403b88dc886f) (w 0x44c21b819f0346 0x66c09c8da5027e 0x4746178334803b 0x66c17c801d0802))) (q (q (w 0xbe402b8334803b 0x4f400e81190803 0x10de00e81190336 0x2b5c43b850111a5) (w 0x36422f868d08ca 0x3ec0798e6d08b2 0x10dc79380210642 0x3c9a00ec3ef003a)) (q (w 0x2f5221bc01d01f2 0x234a242c01d01f2 0x117c232850115ae 0x291c660845901b2) (w 0x4841f780210f82 0xe0a22cc113023a 0xe0e0cd893d0346 0x1bbc56b8c3101b1))))) (q (q (q (q (w 0x1404660446585f2 0x68c206449f90f6 0xe0c24f80770792 0x48408e811308ca) (w 0xe0e21b819b090a 0x66c1c184590269 0x24b200ec01d01f2 0x10721c1c8a5034e)) (q (w 0x1f041c143c99cfa 0x7408c811d0226 0x23cc0d489128707 0xcc63e8ea91fee) (w 0x66c07d813500ee 0xe0c00e83ef0042 0x100446288a4881b 0x4d607c81351942))) (q (q (w 0x10060cd83830271 0x3cc1e7cd9d079d 0x244c0d488f30802 0xfbc0cd8935026a) (w 0x4d62068383003a 0x3cc1ff83cf1fed 0x2f54206801d01f2 0x4e209ac383026a)) (q (w 0x67c0d3891301f2 0x66c00e8383026a 0x4d627f8048803b 0x113a1c1c19b1205) (w 0x163c4cc43cf8f12 0x32fc3a744018b12 0x10760e28be2881b 0x38c221bc45b1b81)))) (q (q (q (w 0x1de42bc444f8efa 0x116e2c88e0c88b3 0x9b20f0c58103c1 0x1c0c31f426d9886) (w 0xc1e317830688cb 0x1fca242c6fd154d 0x79c20f449f8dce 0x107e2aa8b4483cf)) (q (w 0x1f22289c6eb1b89 0x310c6a345218dca 0x15c637886888ac3 0x2e4a2bcc4d90eed) (w 0x1ba46f045a38efa 0x18560a58bcc8bcb 0x1d5a065c6fd0195 0x341e046238c52))) (q (q (w 0xace2ff82b28783 0x2c720c6c00b0319 0xd8c573463f8ee6 0x19fe3148bb08cb3) (w 0x102a344c6f71305 0xb1426d440b8dee 0x1a360cf8e8c89b7 0x7d2357c6651bd9)) (q (w 0xf1c34d41f58c52 0x18a61b18af0878f 0x3c92238c60308e1 0x7146d9469b8e36) (w 0x19f60a5867c8d63 0x1235fc6f71575 0x1bfc10b400583e2 0x264ee8008842f)))))) (q (q (q (q (q (w 0xa9a143c36f050d 0x2cd44ab42a785de 0xea364c2f90642 0xb5401d46258c4a) (w 0xb5e16b803a85ab 0xea0fbc1f70075 0x188401d42e185c2 0x185e30b803a8c43)) (q (w 0xea30dc61b0075 0xb2c01d42e385c6 0xb26164803a8597 0xea03ec07d0075) (w 0x7ec01d407b80f6 0x87e10f803a83f7 0xea110c2210075 0x7e401d4225844a))) (q (q (w 0x7fe0ff803a83f3 0xea111c2230075 0x91c01d42498492 0x93e127803a848f) (w 0x8c201dc24b0075 0x8d41164231846a 0x8be11a822e845b 0xb92104c2350411)) (q (w 0x8d4173424b846a 0xb9e11a862685cb 0x219a03fc23500fd 0x11dc43442358dfe) (w 0x11de06c861f142a 0x189e37a81fd0b99 0x17342e3827f0411 0x11dc5a98a148daf)))) (q (q (q (w 0x82099c8630266 0xa8411640218f1a 0x189e310862688ef 0x324a39bc6251e89) (w 0x1d0e04682e30396 0x1d5e03d8a0f0265 0x334c1ef859514f1 0x88c099412b8256)) (q (w 0x3afc36989768b2b 0x3a3a3bbc6111c0a 0x13323bdc76d0bda 0x8b430d44cd85c6) (w 0x19b436785ef0bee 0x1bc4f445ef9bae 0xb2c13347879886 0xc0f9478d85ae))) (q (q (w 0x1ea43d2810f0fd6 0xc3c77e835306be 0x15241938219061a 0x20a41778707064a) (w 0xd32001c6e90f6a 0x1b1c36786d10c62 0x5447ac8197032a 0x43e0d9811b0b26)) (q (w 0xb0442f8ae51c1d 0x15f40974151875a 0xebc3818326825f 0x28cc2c0893083e7) (w 0x137632f84dc869b 0x2f2198c2230661 0x822029c0c100a6 0x47409940398072))))) (q (q (q (q (w 0x4ca32fc85b027a 0xc3202ac65f00aa 0xd6c178849f160e 0x4ca32fc7ed0f5e) (w 0x310432186c781e2 0x4840e387919ae2 0x184470b8d988f27 0x13e2308c121066e)) (q (w 0x4042af86b91372 0xefc24286bf0eb2 0x2ab443f88bd1052 0x1bdc371870d1162) (w 0x4b419b47a58cba 0x142c48747a98446 0xd7c51d47af921a 0x1f2603e813c8f8f))) (q (q (w 0x4f409c8e5f0d8d 0x34b44f046c78242 0x1f967da85b48fbf 0x36a3f5c1010909) (w 0x164c09540db82a6 0x2fbc6a1809a8257 0xf2452f8b2b058a 0x35ec38383ad11e6)) (q (w 0x40463b89cd1712 0x361c24c84a50946 0x29542c787511bde 0x24d403789e71886) (w 0x26c5f744999556 0xeb409f819b1656 0x273427d807b0e0e 0x404090811f18ee)))) (q (q (q (w 0x279c6218a5512ce 0xeb469e475180de 0x1b343b187128fdb 0x273442587a90fe7) (w 0x66c37383630fda 0x4ec09e80dd01f2 0x13dc2238e9f00ea 0x374452f875109ea)) (q (w 0x2aac49a806f13ce 0x310c4938499092e 0xe243f983368ea3 0x361c27b84471d3e) (w 0x1f423d4cc430242 0x4f452f80f90336 0x1bc4f38dd10276 0x1f466218a550e0e))) (q (q (w 0x2a5c392876f1f1d 0x217c54c8835174e 0x343a3f9cc4314aa 0x372447983c900da) (w 0x27341d682130fe6 0x125c3a882c10f52 0x279c52a85fd0932 0x310c4938a2300de)) (q (w 0x1ea224ccaab126a 0x37fc52d47519bde 0x38a411744998932 0xccc04d83dd0ec6) (w 0x4843898715066a 0xeb458947159886 0x1bc4f3813d0fa2 0xf2475d89348ec7))))))) (q (q (q (q (q (q (w 0x19c02c80711d9e 0x36ec5ec8b128f53 0x2a643d481331882 0x1d8c03382410ff6) (w 0x37fc52d82c10e0e 0x2954109806f13ce 0x2e9a3b1ca5d1886 0xeb45ec87a995ca)) (q (w 0x31dc49a8dbb0fa3 0x1bc4f387630236 0x297c3838dff14b6 0x310c52a82130ede) (w 0x1ea442f476394ba 0x101c3b147a98746 0x288c6ff8a5b0bfa 0x1b2c36c8715139a))) (q (q (w 0x29746218a550932 0x158425387648ec7 0x23ca3fec5930236 0x4cc03684ab1712) (w 0x269470582410eca 0x209c24b879d0b1e 0x24d41d68bd90fe6 0x84c3b18c030ffa)) (q (w 0x273438381910582 0x37fc52d85fd0e2a 0x126436886cb0db2 0x29545118407124e) (w 0x297403789e71886 0x414153449784e6 0x1c7431d884f1056 0xd8c373873b015a)))) (q (q (q (w 0x161d28004820b 0x84c1d6808b1789 0x29147d18a348117 0x25b224bc497054f) (w 0x145ad44998dc6 0x1e741928cf51ab2 0x1c1c40a881b1532 0x772002c21305de)) (q (w 0x1262255ca351886 0x12661b080e90a8a 0x3ac449a8b3d166d 0x296c75c819b033e) (w 0x374452f85451bfe 0xd8451a80e912ce 0x101c03789e71226 0x28d424b8fa3148a))) (q (q (w 0x1db22c7c27314ba 0x332432d86c119de 0x1c1c54c887f1dba 0x8c0fa471d8426) (w 0xd745ad82410756 0x230c3fd8897015a 0x1b44217871d106a 0x2aac2c98ecf0426)) (q (w 0xda43a989351062 0xd7403441f58582 0x2a743ff88a30566 0x20ec081845100d6) (w 0x2a4468788371072 0x84c1d68a8b17e6 0xace0cf82c106d2 0xacc4e682f90e29))))) (q (q (q (q (w 0x288c7d18a4503ea 0x279c2558a5514ae 0x17e46ff8a5b00de 0x322c2a286e517de) (w 0x9cc52e858f0dde 0x64451a84971226 0x9da0eeca3503ba 0x23220fac9e700de)) (q (w 0x66463a855f0416 0x66632e887f155a 0x13e413bc631032d 0x93c17f878c8567) (w 0x328c479435d9096 0x3b540e284978766 0x7d40ee8a611226 0x3b541b089708957))) (q (q (w 0x21722c7c6e30336 0x1bbe5568d9f19fe 0x2d4a3b1c1031f19 0x1d961398a5d0bf2) (w 0x9023f9c0fb17e1 0x58c38484510ff6 0x58e16083af0426 0x39e41aa84b70c31)) (q (w 0x1a5c2228c4f06ca 0x20d444e819b0956 0x1bfc0908199027a 0x58c4e682c10cba) (w 0x7d452a8a2314b6 0x297c6c781dd14c2 0x9cc52e8c430eca 0x29740c88a5f0896)))) (q (q (q (w 0x128474f416384e6 0x9cc5a98a5c86cb 0x112c30f83a68897 0x29740fa83ef03ba) (w 0x58e0b1873304e6 0x7ee07d81fb0629 0xee10581eb0075 0x20d2139cb0d0eb1)) (q (w 0x8943ab43a78dde 0x2ab47008a5e8897 0x90452d87fb1b1e 0x77453082130a32) (w 0x18140b1806703ea 0x11465118c4314aa 0x29742288e5f1399 0x288c479850b057e))) (q (q (w 0x38cc2af807500e2 0x114651a816303ea 0xccc19b8229045d 0x36446cb8b228453) (w 0x8a41d18d0f0416 0x310c09081390336 0x2a643658d4c8453 0xf243fd811b07ee)) (q (w 0x2734109845d0482 0x23cc30282bf0452 0x1dc019803100f6 0x310c2038a550266) (w 0x2984511850b14ba 0x58c03381f503ba 0x8ba0b1c451146a 0x49450783330542)))))) (q (q (q (q (q (w 0x58c15341f58602 0x9447ae81288453 0xcd41a5824e8543 0x44c099424f866e) (w 0x12dc447411d823a 0x23e047818c854f 0x11520c6c35b1f81 0x29d431d849f0b4a)) (q (w 0x6160c289708697 0xfde11286171825 0x2b22228c659189d 0x93c094445d8136) (w 0xec43348ca8849f 0x17fc1098328893f 0x2df423d87668653 0x1c943258f810e8e))) (q (q (w 0x7dc128447b8de6 0x128610f805704ce 0x1914350857115d9 0x30741b284be8957) (w 0x1ec3ab813306cb 0x184c25545a580ea 0x88479844ab837e 0x84c5bc46a18c36)) (q (w 0x22c443f88bd1052 0x5c00d81328e8f 0x154c2a6801b8022 0x19cc2a9ca1b0a9b) (w 0x384c3e986dc8eaf 0xd14367878d0b8e 0x19140a58aed1bb6 0x282a1a2c6210de2)))) (q (q (q (w 0x1a9c1e045c78afa 0x1bec15180a68783 0x12b44908e0b1302 0x1a92053c57d087a) (w 0x92e3428fcf0496 0x397236ec59713c5 0x16cc00889f908fa 0x18546bb8d8707a2)) (q (w 0x2a9436582df0096 0x15fc0a58b750a9a 0x2b6420487468023 0x102645e8829077e) (w 0x8223b2cfd11c25 0x1d9e58080418082 0x20c632280190d45 0x3952427c4c51c29))) (q (q (w 0x3bb242dc57f18e6 0x219e30987311216 0x2002434c6131215 0x20063368cb5174a) (w 0x21ae6a4860f1331 0x312c1e383d3011d 0x183c30a899909a2 0x15fc0a58e8910e2)) (q (w 0x8142158cbe811f 0x3a2443542058caa 0xf4e0e98412878f 0x10ae74489270035) (w 0x1cac00d46558c1e 0x368a435ca490ed2 0x10bc32d81011542 0x84c5b187470646))))) (q (q (q (q (w 0x21c645e88290afe 0x6a250c4a10491 0xb842df8bfd098a 0x16fe3368b7b0c36) (w 0x17bc2fb805f1b45 0x375c367866d1542 0x193c35245ef8afe 0x10f400d85f78992)) (q (w 0x5409945ef8bde 0x1846d1400f801e 0x168c1028133025a 0x15e436886d3001e) (w 0x292400d857f183e 0x217a007c891079a 0x276449f8015877e 0x1792096ca8914d6))) (q (q (w 0x101400d420586de 0x10160e98c391876 0x1d42bcc07b0265 0x9e413f82508c9f) (w 0x9fe54681dc84f3 0x2eca439c3010c9d 0x31f43648b7d03ee 0x108a0fbc6f30242)) (q (w 0x1652079c11301e6 0x3cc2118e9701f6 0x13ca089c1210dea 0x1dac3688e271ac6) (w 0xdfc21a45958ed2 0x11ec00d858913f2 0x19cc0fb87710722 0x1f412840218042)))) (q (q (q (w 0xc1c53b41f785c6 0x12842bc82508723 0x3e47548ec10596 0x7f437a81690c42) (w 0xeb410c85ae8943 0x2d22d7c6f917b2 0x2d62c38bcb0232 0x9942ab849d0b71)) (q (w 0x16e62bf8773137a 0x26dc76988510b1d 0x9941d184a3180a 0x28bc3b989bd05be) (w 0x1404510814b0b36 0x278438688bd107e 0x289437c8e830dc2 0x14431d8ea68b1f))) (q (q (w 0x13846748d611d22 0x271c1778db51ab2 0x1fe40e4864f1a22 0x1eec1b1890d0a42) (w 0x1ed454e887f0b1e 0x22f445988b11052 0x28ac51086f90e1a 0x27dc4f08a27144a)) (q (w 0x9fc2808e830a16 0x4c416d40518dc2 0x26dc25184a703fa 0x21e43b989bd04ca) (w 0x15e409f41318afe 0xb6e07c81c90a46 0x2fc049809f1331 0x131c4cc409f80a6)))))))) (q (q (q (q (q (q (q (w 0x4ca04fc09f0996 0x46c6388c411c16 0x271c502892f037a 0x1fe416d8113121a) (w 0x15fc4f08e830296 0x140402886e11442 0x32c205fc50b04fe 0x27843fc813105b6)) (q (w 0x142c51080bf0afe 0x14613f850100a2 0x1b640cd895d0665 0x1b8c0908d871a22) (w 0xb7c53889b6817f 0x24c22bcc773137a 0x46c242858f875a 0x163c4b846c98202))) (q (q (w 0x1b2409b819b037a 0x2fc4e4895301ba 0x20a42bf87f90c9e 0x2fe371870d117a) (w 0x163e51b86f91d06 0x66c0e58a0111dd 0x243c16f85b90746 0x163c1b183611482)) (q (w 0x1be451e8e830dc6 0x10fc76d458f946e 0x26040de811b18e2 0x243c4e48a051262) (w 0x4c416d81130dbe 0x15fc741814b0ff2 0x9fc02889e30b1e 0x4c416d83488227)))) (q (q (q (w 0x163c089857f0ff2 0x44e02889e304fe 0x28ca05ac1bd0169 0x14450f81130a0a) (w 0x2a94682854c80a3 0x4c6325801a8227 0x142c5178d050aa5 0x10fe13f805105b7)) (q (w 0x19cc326854d0e99 0xd1c59245538efa 0x154c33a801b04ce 0xb7c1328673079e) (w 0x724694801a8aa7 0x15fc3be8927109e 0x1b641c484468b1f 0xe266c38e8f109e))) (q (q (w 0x3ab41d181a91745 0x163c2ca88ed121a 0x1b843be82ef1852 0xe244e3464d8afe) (w 0x1df42bf850b0c9a 0xd8c399827f00a2 0x21e21c4c7db087e 0x8fc00d40218042)) (q (w 0x14211fc77d1492 0x189a010c3890042 0x1b54264844f08fe 0x249c427885b0036) (w 0x15fc1c480510efa 0x1f6c010873304fe 0xe262a68aa48043 0x44e2bf877d0225))))) (q (q (q (q (w 0xd2448781a912e1 0xe8c62b8a410b1e 0x380c2ca88ef0226 0x1443be857f1242) (w 0x287c300895f04fe 0x1f6c0108a370df2 0x1e041e340218fbe 0x8432a827e80a3)) (q (w 0x44e36884f28043 0x288a1e3c1c716cd 0x843ed443f8c02 0x77628481dc8043) (w 0x1f12279c501148d 0xf060a5857f0782 0x942313c1c91431 0x18c15042cb8596))) (q (q (w 0x3e3c00d40638252 0x1be437e89ce8c9b 0x17cc22181808d93 0x93a0c0cbff0be2) (w 0x10b411281210896 0x17322f9c6170b86 0x31fc14786cb14fa 0x463b980108e9b)) (q (w 0x2da42dc3ad1275 0x23b4296808d055e 0x2a640cd81a3106a 0x1f5c2428b2b0f5e) (w 0x46c4978a110302 0x7fc084874d0202 0x193c01085c30c2e 0x271c17786fd0ff2)))) (q (q (q (w 0x18540088a2f06c6 0x9fc2bf80210a16 0x823a6c7db0d06 0x2c8a3a6c74d0be6) (w 0x1d3427948758242 0x21de264801a8e9b 0x375c36788010212 0x223e5bd877d0afe)) (q (w 0x7740a588918fb6 0x1d36010874d0c36 0x16fe3c085bf011d 0x843a681dd0fb6) (w 0x120472583148e9b 0x1bd42e485cd1936 0x12062e1861703fa 0x1dc423d8edf0035))) (q (q (w 0xbec18d447b8ce6 0x1bd43508c9b04ce 0x52c2e180d503fa 0xbec18b47718c36) (w 0x15fc3b98388862f 0x1bcc7a98388914b 0x821c4c57f0ee6 0x840a583890902)) (q (w 0x13cc0ee874d0de7 0x1d363a680210ee2 0x1d34453ca8d1469 0x23162bf88749183) (w 0x287c1b18607017d 0x1d3401085bf13c6 0x89446240bf9182 0x29022dfc7db0042)))))) (q (q (q (q (q (w 0x28f40108011017e 0x23042df89c90dfa 0x224205fc7db0e9a 0x52c46080bf0c36) (w 0xabc50e40bf8042 0x1bca2dfc6910d1e 0x1dc43ed88c1017e 0x1f2a010c021017e)) (q (w 0x2fe12c83dd0852 0xccc3b686811369 0x338a05fc0bf066e 0x1b4c05f43dd9d4e) (w 0x1b44217871c8853 0x8ba27ac4f509f2 0x1843b68339054a 0xcac08084f480c3))) (q (q (w 0x1a066838a6a854b 0x1844f483a3174e 0x48436886d9183e 0x1a3e2bf87c51b0e) (w 0xeb409c811b126d 0x29ac6da8ba701ba 0x3c4448a81c91a0e 0x1a3c02889cf13d2)) (q (w 0xa8c117468f94ce 0x1dcc4db89bc8de7 0xfe40cd8a2f0e3b 0x1841d187df0582) (w 0x1f1409086d10db2 0x15fc01089c71b0e 0x1b4436c80608e9b 0x271c6c387c50242)))) (q (q (q (w 0x1f7c2bf8ba70746 0x77428580210e9a 0x1be438688bd107e 0x14401086090dc2) (w 0x1460ee850b144a 0x20a43da82a50d1d 0x1c3445e88b1107e 0x1b8430480510dfa)) (q (w 0x28ac0ee857f0042 0x10da028c7db0a16 0xbb4180830d01ba 0x1d360e28d528d1f) (w 0x1dde09083cd0eed 0x834242876316e1 0x20a41978bd9075a 0x23a3b1c6fd05de))) (q (q (w 0x362c473408f8f02 0x1dec6994781920e 0x2e446ae87ae8ef7 0x1904090828f0036) (w 0x5fc160850b138e 0x1f2e3ef80210efe 0x2a741c887630fbd 0x1bf412a88bd1166)) (q (w 0x84370877f0f96 0x24fa1c8c01f13ba 0x2a7c494477f953e 0x2246285892e8f97) (w 0x1b4436c877b07be 0x2842460c57f1b0e 0x38c1d283ab00d2 0x2eac4a9880516e2))))) (q (q (q (q (w 0x9541608363117a 0x2a7c37e892b1272 0xe443bf88c10f96 0x4430a801f011e) (w 0x15fc02886e10296 0x146010860903ba 0xfa1c8ccb70041 0x3d62028c7db00a2)) (q (w 0x313c44b819b0746 0xeae1e08d6c874b 0x7723bfc0a505c9 0x1db23e5c0510756) (w 0x147433b872d068e 0x15fc1dd81751b56 0x6a0bac08d0016 0xeee368872b1802))) (q (q (w 0x2eec33c8b1b0ed9 0x15fc03b808d02ea 0x2e441dd80fb0ff2 0x14761c4871c82eb) (w 0xb0c4f485e313c1 0x36aa161c6091142 0x4046f584f9087a 0x292c44b873d06a2)) (q (w 0x13d22f1c01f075a 0x289450882131a96 0x1cf233cc6090fbe 0x1bf41d68ebd1496) (w 0x22f441486788e3b 0x1cae2bf817f1162 0x3f416385e30fbd 0x364285872b02ea)))) (q (q (q (w 0x342bf80f90a46 0x20a441f83c10ff2 0x1c3445c88a3117a 0x8430487cb0dfa) (w 0x147443c817f0dc2 0xb1e028814b03ba 0x1f7c3d78cb31409 0x147416385e38a16)) (q (w 0x8430486e10296 0x1f2c0ee8051001a 0xe8c3a388f4858f 0x99416f82c30cb6) (w 0x144006814b0712 0x1bf438688bd100a 0x1b8401086090f96 0xb0e0ee82c703a2))) (q (q (w 0x72430486e10bc5 0x3401082c70586 0xb0e3e581dd00a2 0x2894163c11b09e9) (w 0x22c42bf850b125e 0x18243e586fd0e1a 0xb0c370802103ba 0x2a8c6a08bba8bc7)) (q (w 0xcc0178dd9063a 0x1b4436586d9087a 0x31fc14784f9026e 0x15fc07c852301b2) (w 0x46c44840338ff2 0x52c16185e30066 0xe922f1c1dd00a2 0x31fc65789370da2))))))) (q (q (q (q (q (q (w 0x24aa395c57f09ea 0x19e2163c9e9058e 0xb1c395811b0a16 0x20a441f88b10afe) (w 0x182437e870d117a 0x38d447642c78dc2 0x1ebc497866b0236 0x1c3445e883f0a16)) (q (w 0x3ec37086090dfa 0x21e42f182c70c2a 0x1f2c161814b0a3a 0x15fc010800d0782) (w 0x36a233cc05103ba 0x1b4426b8e811a82 0x46c71a8633087a 0x19e449589811aee))) (q (q (w 0xb1c30a800b01f6 0x1fe4006857f0042 0x147416187cb0782 0x178c028814b03ba) (w 0x2fac1d182de858f 0x72476a892b195a 0x66c0e881bd1d92 0x22f441f82c3058e)) (q (w 0x343e586fd0e1a 0x166c30480510dc2 0x2b2a161c02103ba 0x326a163c6f5071e) (w 0x10f427c438f98be 0x3d607a873e8a3b 0x1822f1c2fb0e5d 0x15fc63f8c690da2)))) (q (q (q (w 0x1cae45088f68cf3 0x1cb602883c103b9 0x40408d885b0645 0x20a4109857f09ea) (w 0x180c38688bd1162 0x1cbe37e86e114ce 0x46c49d81750e55 0x1b840a581c90066)) (q (w 0x1cbc2bf86150722 0xb0c0ee872d13aa 0x38d20bac02100a2 0x281449d472b8236) (w 0xda433588f70e56 0x185407d81751232 0x52c1c48a810afe 0xe4438688bd107e))) (q (q (w 0x275437e80510e5e 0x840ee82c30e5a 0x3416189ef0dc2 0x22a2028c4f300a2) (w 0x229a0bac2f709aa 0x1ddc05f42c380a2 0x48475f86d3079a 0x99425388a4817f)) (q (w 0xe8c3bd86788723 0x1b641c88a41174e 0x361c4f186d10d96 0x52c1e08121017e) (w 0x173a253c57f147a 0x7ac3208d4f14fa 0x1ce41858a370c72 0xd8c35b86b30df2))))) (q (q (q (q (w 0x2a7458b8a4104aa 0x20dc41c83911606 0x1b8c14786cb0daa 0xf040908d87094e) (w 0x1444e48a3d0296 0xa3e161857f0042 0x15fc14780bf13c5 0x1440a589c90586)) (q (w 0xbbc63285ac817f 0x1b8c38688bd0f6a 0x33e4149428f8dfa 0x84c081800903e2) (w 0x1ed4402885f0656 0x20a417786fd065e 0x2a7c3b189308013 0x23c30a89e3003e))) (q (q (w 0x28e40a582a5146e 0x22c413f857f13f6 0x1b8c38688bd1052 0x840288a3d0c12) (w 0x2b6a149c0bf0dfa 0x2df4109870d1f22 0xe8c1548a370e8e 0xb7c1c482c10cb6)) (q (w 0x33ec3b986dd04ca 0x28f4304814b1482 0x8405f86fd00a2 0x243a132c29304fe) (w 0xcc07d872b10b2 0x46c27a8a370c2a 0x15fc51e814b037a 0x1c72019c00d13c6)))) (q (q (q (w 0x4cc00f841d0202 0x7444878aff0a46 0x22841d688ef0c3a 0x344f180331262) (w 0x9fc2bf86090ff2 0x20fc45886df0526 0x22e445188bd1052 0x2fc37e826504aa)) (q (w 0xce0108051147a 0x1bca02acc4100a9 0xcc4d440bf80b6 0x344e0403380a2) (w 0x9960908a8e80a3 0x188a149cc4d1a29 0xaa639d87390a82 0x1652149c0230525))) (q (q (w 0x1df42bf876b0cda 0xe8c01981dd0587 0xe266c389ce85bf 0x294216fc2df0fb5) (w 0x223c62a42c38586 0x17e401980210296 0x129e010860d1442 0x11da26ac0dd02ed)) (q (w 0x13a21c5c83d0716 0xb6c01944e985de 0x1acc7ab42db83ba 0x2a7458b870d0d6e) (w 0xfcc41b88391606 0x21aa2d6c6e106c6 0xe22335c57f0efa 0x1da43b586d10cda)))))) (q (q (q (q (q (w 0xeaa1c4c57f0efa 0xb7c0ee82db0b5a 0x2dec43343ab8fb6 0x1df44388a6b0cda) (w 0x20fc1f983510aa6 0xeac37e870d117a 0x52c16f80210dc2 0x24522d6c1dd0066)) (q (w 0x1dac335866d1b4e 0xeea335c57f0efa 0x245233cc57f1a52 0xda4335838b0b1e) (w 0x52c43885530b5a 0x66c19080330efa 0x20fc1f9835107f2 0xeac37e870d117a))) (q (q (w 0xb7c01081dd0dc2 0x183c40943ab8fb6 0xf0402845538afe 0x1a1c1d582c28b5b) (w 0x183e0ee85010066 0x213c2a9842b1025 0x223a215c57f0efa 0xf344f445538c26)) (q (w 0x2782335c6f90d92 0x183c28589c7079a 0x1a1c161460f8756 0x10aa161c0330a02) (w 0x27a40068a6b040a 0xe2a364c0330eae 0x1ed416186c90642 0x1b843868871117a)))) (q (q (q (w 0xb7c30780210dfa 0x140434383ab14a2 0xb0e01981dd0efa 0x7741618501094d) (w 0xb7e1ad8cda8587 0x10d423d867516f9 0xeae1b18b6a8717 0x1df43368b7b0bdd)) (q (w 0x30a4476443584b2 0xafc0ee850b0066 0xb0e3ed82c30042 0xe2637c866b0711) (w 0x1c3445987bb0855 0x1ccc37085ad0712 0x1a1c1618a5105b6 0xb6e0ee85010066))) (q (q (w 0x1df443883a30b29 0x1bf43868a250afe 0x84370850b05b6 0xcc34382c314a2) (w 0x346216dc1dd0a02 0x19b43b583cd086a 0x154a1c4c77d0afe 0xb0c52883cd8296)) (q (w 0x77428080330d0e 0x77462a82da83bb 0x21a400d41dd8042 0xb6e1b18b708587) (w 0xcc13f87570fb5 0x1f6c61480328857 0x9fc1b18ac711de 0x1c3445e883f1482))))) (q (q (q (q (w 0x1be4010842b18ae 0x9fa215c1dd146e 0x10ae3ed842b0782 0xf7c11f84c91659) (w 0x1df40ee842b1262 0x361a11fc03304fe 0x19b43be857f1542 0x9fc11f87db0066)) (q (w 0x10bc0898768847f 0x1c344388b630746 0x842bf875718ae 0x1f6c37e80330efa) (w 0x8fc4e4827f0227 0x72473243df83ba 0x290433c83a30336 0x1d5c6eb876b18ae))) (q (q (w 0x9fc3be83ef0afe 0x19b411f89c90dfa 0xcc0ee83df146e 0x2dec161423f8fb6) (w 0x287a161c66d0efa 0x8411f83df8c1a 0x180c089423f83ba 0x1f6a010c02104fe)) (q (w 0x28dc01089c9001e 0x77411f89e30066 0xe243ed400f84fe 0x278c13f800f18f6) (w 0x52c01981dd047e 0x18c41418446801f 0x52c21483328043 0x2de16a80b68227)))) (q (q (q (w 0x223a0eec0930999 0x2fb211fc14b0c36 0x684495427f86c6 0x35fa0d0c3ff1212) (w 0x3c5452142838c42 0x45407880da8713 0x283c32740db89b2 0xd7630d822506ba)) (q (w 0x18bc31589a70219 0x6540a6864e87ff 0x3fa42f989da832b 0x17cc49b4429801e) (w 0x10ae49786011252 0x172a21ac5f31d05 0x12f4444444783fe 0x9ec01c840c88f7))) (q (q (w 0x1d3c0be86cf1902 0x1a4c19c40398de2 0xf6c0cb82a30c62 0x53c5de427b8242) (w 0x2e144a1840f0036 0x53e0a581b5071a 0x6d61868257061d 0x100212bc2f10ab1)) (q (w 0x144c3b787251f1e 0x141c0c88a2c871b 0xf7652c83dc87b7 0x2fea1aec14b06b9) (w 0x141c515440d8da6 0xe360a5838c881f 0x28fa145c28b1135 0x194420043db87b6))))))))) (q (q (q (q (q (q (q (q (w 0xf6a253caa90a26 0x162409843db8322 0x52c3398aa90a26 0x1a6432b8eae8263) (w 0x144c562876f0802 0x52c3758c431552 0x342c5b441318262 0xbbc3f683ad0e0e)) (q (w 0xcca25ec6e706c6 0x52c1ea826705fe 0xf566ff840085ff 0x28f2200c1a70979) (w 0xe8c41a8dff112e 0x18c4302819709ea 0x46c7678c43143e 0x10044988d2f0366))) (q (q (w 0xae41798c9d1486 0xd8c51f87bd1b42 0xf6c39985370a7e 0x43e1f0810e8803) (w 0x310c51285071b41 0x1043d143e19cea 0x19146ed86cf1c26 0x1067c282590c3e)) (q (w 0x272225ec38d1485 0x144e19484cd8092 0x272225eca3d097a 0x4c41c483290572) (w 0x14a45208a3d097a 0x39d420083db07de 0x144c51e42b987c2 0x12f609087908713)))) (q (q (q (w 0x24ba289c38d1505 0x1d4229fc4bd0366 0x1bb409087150db2 0x3a9c2d08a028aa7) (w 0x3b341d1835307f2 0x205444e8f59074a 0x46c27a86d1106a 0x24fc6768aab0366)) (q (w 0x2a242a982f302a2 0x14d42958c43142e 0xbce2ff82c109c2 0x31221a9cdd11891) (w 0xbce29482f3071a 0x14a417985131501 0x141c29f89c685e7 0xbcc19482c112aa))) (q (q (w 0x141c48642f3881e 0xf6c15c853905e6 0xae61f08e750802 0x102179c213171d) (w 0xae2020c6eb0f06 0x10215cce751ce6 0x341c52a40418296 0x18946068a34871b)) (q (w 0x290a020c6eb0082 0x27240e4832915e6 0xe340248a3d146a 0x26c38743db9886) (w 0x1041ed8a3507c3 0x28d2020c2b90a52 0x9ac43b43db9842 0x39ac3c78f930803))))) (q (q (q (q (w 0x1b9c1b18d668a27 0x161401084f88a7f 0x269409385608ab3 0x1de422c857f0b66) (w 0x1e3bc8006824f 0x27240e484631486 0x1246d08a3d146a 0x14a40208a9707b6)) (q (w 0x3ecc37740418572 0x152a1edc3af1532 0x20d424b458588ea 0x12f40cc8ed5038a) (w 0x1bfc19489cd0242 0x58a24bc5ff02c2 0x16266b581638572 0x1686621801303e9))) (q (q (w 0x6a2d6caf507e9 0x49a2f7c4c70996 0x2fd463841279886 0x52c0e489810c1f) (w 0xbbc1d68e1c8c3f 0x24a232bc9d51276 0xb0425c8cb90766 0xadc46783c28cd7)) (q (w 0x36dc25d8b710ae6 0x275449d8657075a 0x1ba437f866b14de 0x1b1215bc71b06c6) (w 0x2dc46af821109be 0xecc17787030fa2 0x299c49b89cf0582 0x310c38d861f056e)))) (q (q (q (w 0x150429783630dd2 0x144c0e484bd13ba 0x84c3e842b78a52 0x2a0c4ed83c38e0e) (w 0x187c0038a6d1282 0x72425e8513056e 0x2a5c0208c430a52 0x1e0b182b90b12)) (q (w 0x4fc08f80f70265 0x724203864f027a 0x17da003c163000e 0x1ca4133868505a2) (w 0xf3c243875b0496 0x39ac00d864b0992 0x1e1409886eb1886 0x1002020c14b0b1a))) (q (q (w 0x15fc09385b3186e 0xca448341278ef2 0xecc1a641639232 0x16b437f8a36856f) (w 0x16f42af819b056e 0x9ac00d84c90b66 0x310c2728e6b0f1e 0x22fc51b871b0712)) (q (w 0x28d46218d6b152e 0xade51a81271486 0x290a1a6c7371479 0x368402489c908c6) (w 0xadc6b58a97069a 0x186215bca35024e 0x3b5c22283a90762 0x20d440a889d112e)))))) (q (q (q (q (q (w 0xca44e681210332 0x363c52d82c10bfe 0x1bfc54b836101d2 0x6446218a5514c2) (w 0x150c2a28a970262 0x4c61f785291226 0x66c76a86ff1681 0x16cc2de89150abe)) (q (w 0x22fc26485450e36 0x9ac020801b152e 0xfbc2948e6b0f1e 0x2b32020c1311886) (w 0x1521a6cf11075e 0xe8c1d985a11daa 0x24640b184b90242 0x35ac54b88bf0a8a))) (q (q (w 0x2a5a020c0410262 0x10448a854504da 0x35ac54b40419886 0x10448f854502c7) (w 0x6442948131024e 0xae42948007056e 0x2d24790801a800f 0x1063c48581036e)) (q (w 0xb042ff8a651edd 0x27c04681328263 0x32a204fc1cb1666 0x387c13d41cb955a) (w 0x4ac3cb874f0702 0x361c36886cb0db2 0x14b2095c14b0236 0x366c5428db515a2)))) (q (q (q (w 0x64c1d180dd02de 0x8456785231c4e 0x2a7c4eb87cd0c62 0x1f5453f82c50256) (w 0x3cd400d88f90992 0x16dc2da8bf51856 0xfbc2c089810236 0x4ba13dc14b0392)) (q (w 0x1e245d685b70992 0xb7426a853e856f 0x3e9a16ec3ef055e 0x24f404982dd00a6) (w 0x317403f42dd950a 0x4dc53486130b86 0x3e1c2d680dd0dfe 0xe1c16e88f90346))) (q (q (w 0x2e44264871b0766 0x157c2bf812f150e 0x28fc374827b127a 0x72415b8a8506c6) (w 0x2a6442f825285bb 0x328c6c3883513ae 0x234c47c83b309ae 0x131426484cf150e)) (q (w 0xb742db85b50efa 0x2a14343827b127a 0x77216ec1c9056e 0x37409c41dd80fa) (w 0x77447c81a31f0e 0x2a1c5c883b3070e 0x7242af857f025e 0x25821c4c363127a))))) (q (q (q (q (w 0x2ea42d6804d0ae6 0x1c0c7108b5d1c36 0x68c6c389d705de 0x23e438d83b309ae) (w 0x13242678a8711a6 0x16dc2da877d098a 0x2a141b182dd0712 0x284c51f86e9056e)) (q (w 0x297413d893d0392 0xe2600385290572 0xecc2af84e11785 0x1ba413d8a87127a) (w 0x29742bf8529147e 0xe2453f82c10572 0xb9402943a9800e 0x3e5c73f825d04c2))) (q (q (w 0xd440bd817d019a 0x9ec0e483ef0752 0x15dc79a83890a52 0xae452e812f0126) (w 0xe1c0e487c9000e 0x14a413d812f1722 0x33600382b914ba 0x152a0bdc6d11b35)) (q (w 0x2ab456e8721152a 0xfe43af88350cc6 0x68c16286c713ae 0x2e441d980cd11f2) (w 0x15fc0978a8708d2 0x5845098a730abe 0x297413d893d0392 0xe2453f85290572)))) (q (q (q (w 0x362c30a40cd800e 0x361c4eb832914d2 0x29fc0e48f3509ae 0xec632084d08753) (w 0xec44eb8fb31881 0x4c453486151722 0x20ec54c8aad1146 0xea447c8ca3106a)) (q (w 0x1d4c1d987970e66 0x24f40b08a1307de 0x16d41c48a7f04f6 0x29740e480cd0b6e) (w 0x4c629482b9000e 0x10cc30a8e7f1b11 0x7242da8f35124e 0x2e4430a82e68753))) (q (q (w 0x1b2c36a84d1169a 0x16d43e28d8717ea 0x1e455143b18392 0x29a409f8615005e) (w 0xeb46da885f01ba 0x2a6458183b113ae 0x23e45638835106e 0x2bcc54283630752)) (q (w 0x24f40988a870ff2 0x3342da838904f6 0xae40038a5d0392 0x1cc61641318a52) (w 0x17432e83db02da 0x29a41bb84f90272 0x29fc30a83870266 0x379c5c0407393ae))))))) (q (q (q (q (q (q (w 0x208c15e8b03100e 0xe047228dd3050a 0x1074480810106a2 0x5044eb8073003e) (w 0x1c9c5928d1102aa 0x3cd4265807d145a 0x12bc53f8a7319ce 0x1e5c51f86e90b6a)) (q (w 0x7242db83ef0ea6 0x15cc2c240738296 0x19747b786950a2a 0x18545c884d082ab) (w 0x13e45fa815514d2 0x2ab44518e450202 0xfe441a883b1532 0x1cc47c81a3058a))) (q (q (w 0x1d4c1d987970e66 0x5845098a7307de 0xe2453f827b127a 0x3342da84af0b6e) (w 0x4c425e89d70a52 0x1c15c8a5d0392 0xe6405580b682ab 0x1854480808d1d2a)) (q (w 0x149c493843302ae 0x16d46738f3509ae 0x1fe432781c915e6 0x170c08484d0816f) (w 0x2cac3838a690c2e 0x4dc09981011722 0x68c3f680dd0a46 0xd8c37380b711f2)))) (q (q (q (w 0x1fe4579864f150a 0x275c0aa83ad150e 0x3342da8131097a 0x72413d893d0712) (w 0x1c52e83ef0a52 0x304475740cd8572 0xf442e3801a8263 0x2a120aac789164e)) (q (w 0x1e241a241579d8e 0x2b540f5814882db 0x23e41f782bf0496 0x1a941578ad28497) (w 0x1ba4199868513ae 0x2b4c42589d6857b 0x1aa434f82af0bda 0x144404c82bd0c36))) (q (q (w 0x384204cc6e90c96 0x92a15ec1010242 0x28fc15e809901d2 0xf3c1d9875b0262) (w 0x7442d4893d0c96 0x15f42c0812f0336 0xfbc0aa82b70f12 0x2663a9891b06c2)) (q (w 0x3e1a0aac1d10f91 0x157c1b08a3f0dd2 0x160449e83b3033e 0xe060748a3e8497) (w 0xe260a581bd0c1d 0x29a40f6822510e9 0x12cc5e08309101e 0x15cc5568b031056))))) (q (q (q (q (w 0x20d441b86b70d7a 0x21445d18f8704ae 0x29cc1c4893d0766 0xd8471089d71426) (w 0x3cd212bc4f914fe 0x6a42da88f91856 0x150c15e82570336 0x92c51f86e90a62)) (q (w 0x246c29480990702 0xae40038a5d019a 0x1c066891b02ae 0x6c5bd892684af) (w 0xc26227894f0992 0x2a1c0ab814b0519 0x2974066891b04ae 0x1e29482b9000e))) (q (q (w 0x278c4f3853713e5 0x85c4a483dc819b 0x2a6443f8aad1146 0x85e32e88151036) (w 0x129a12bc36d0769 0x165c0ab428d8296 0x3d8a0abc00713e2 0x11c39a84dd0742)) (q (w 0x22044518257031a 0x236c46b88d90f6a 0x1bfc38d86e7180e 0x199423640478bfe) (w 0xae673a8a5c84af 0x258a1c0c07b070d 0x45432743898ad2 0x4f21ccc13f0272)))) (q (q (q (w 0x3dc73f838700ea 0xe6451f85451236 0xae40258a8503a6 0xae21d0c00713e2) (w 0x1e54202415782ae 0x13e4010893c8763 0x157c1d183bf1c16 0x2a1c32e80470286)) (q (w 0x29cc4ee865514d2 0x275c0258a8503a6 0x39fc06e8a3f0f26 0x28b430580f7070e) (w 0x55c48d83b114fe 0xe8400389f10572 0x13a40c68ef8808f 0x21f43da8cc3041a))) (q (q (w 0x1c6c38188db11aa 0x157c543893d152a 0x185404784d31302 0x11c2e98d270886) (w 0x12c54286e714e6 0xec43c989d70742 0x28fc00389f10572 0x246c73f80f701ba)) (q (w 0x148c3e6404782ae 0x24f42c089810b6a 0x2a1c32e8143077e 0x275c0e985290caa) (w 0x29a42ff80470f26 0x246c1d88a7f0742 0x1c4f882b902ae 0xf3e0a58a9e876b)))))) (q (q (q (q (q (w 0x27c415c80471be1 0x13840c64047800e 0x236c2748ca904ae 0xc9c41188291606) (w 0x29cc4ee80470202 0x28fc17783a10dce 0x12c5428a7f0e06 0x2a1c1e7893d077e)) (q (w 0x275c1d883b5011e 0xae40ab891b0f26 0x644023c00713e2 0x242429c89e282af) (w 0x11c037800713ce 0x22740908198831b 0x19741c486971382 0x27bc2ff89f50dfe))) (q (q (w 0x3f4261878700de 0x27bc57181c511d2 0x167477b425780de 0x278a10bc815042e) (w 0x6d21c4c06f09c2 0x50c1de8389042e 0x12f44e082ef0426 0xa344fa865d04ae)) (q (w 0x1e1c4ee89ef0bfe 0x1ba4399816113d6 0x14a44f185350a56 0x6340668d8f00de) (w 0x11c03789e702ae 0x381c0b140cd800e 0x1bc484806f0b36 0x26045fa802082af)))) (q (q (q (w 0xe8c1df892b0b02 0x27042ff865d0286 0x2c4428984bd13de 0x49c4fa819102ae) (w 0x1bc3c380cd0b36 0x14a400380471886 0xd6c1b6880a800f 0xd8c3738d208043)) (q (w 0x1b6405f8338808f 0x1f9a05fc6311346 0x52c13340cd8b02 0x55e0a58bba824f) (w 0x2df20b1c14b1615 0x52c210418d8296 0x85e0a5845e836b 0x353a12bc14b0bcd))) (q (q (w 0x52c68942678296 0xe260a586b486db 0x18fa1d0c14b1d51 0x52c2e243b58296) (w 0x48e0a58122877b 0x6fa1ecc14b07b1 0x52c66641bf8296 0x10060a58f4287bb)) (q (w 0xb42202c14b18e1 0x52c35342d18296 0x10ce0a586b08843 0x13ea227c14b0b45) (w 0x52c0d5445f8296 0x11b60a584a08357 0x2002243c14b0f19 0x52c25544a18296))))) (q (q (q (q (w 0xe460a58390894f 0x5b20a5c14b0715 0x11cc044416d8aae 0x59c0b5833d004e) (w 0xad441b87b307ea 0xa1c3dd88cd058a 0x29cc53f8a9111c6 0x9e54283610dd2)) (q (w 0x2272044c0bf032d 0x3c4451f40bf8332 0xe2e41b8b03067b 0x24f44c0811b04ed) (w 0x157c30889d7077e 0x2ab443289ed0746 0x2a1c38d873b1186 0x74c0038a690caa))) (q (q (w 0x9de0258a850dce 0x28fa1fac2cd147d 0xfd449e4473840a 0x1ed423989d7019a) (w 0x2a1c38d873b119e 0x1b9c1b78277011e 0x1c4f8804b150a 0xcf213bca2d14fe)) (q (w 0x29fc48d83db102a 0x10bc21380a0867b 0xdc43f782df0a42 0x24f45428981050e) (w 0x20dc4678a8b0af2 0x205458187b510fe 0x1c51f86e91e22 0x28b41bb83611426)))) (q (q (q (w 0x29a4383827714fe 0xae413b833d150e 0x28b41bb8a691236 0x2fc34b40a194fe) (w 0x391a05fc65d0dfe 0x1f7445183e30cc2 0x3a45f488371076 0x3a7c51f83a30916)) (q (w 0x1f144628113127a 0x2fc543857f016a 0xd845098a73000e 0xb140d4837714d2) (w 0x55447c84c104ee 0x275c53f8a2d0242 0x2d648d82b90142 0x4e479a829b0c29))) (q (q (w 0xabc47c824b00fa 0x357c615819b0352 0x1ba407482bd1c42 0x44e4eb8361147e) (w 0x109431c8617088d 0x1b9c51f82871ec2 0x15fc0088615150a 0xbbc0038113150e)) (q (w 0x91a089c27713ae 0x2544221813b019e 0xcdc19a8d910c9e 0x5544628a0f019f) (w 0x44c0908225079e 0xae413b83ef016a 0xe2c54540b59236 0x275c05083cf127a)))))))) (q (q (q (q (q (q (w 0x246c15c827706c2 0x6f474580888143 0x18c425f81211856 0x34ec1fd40899d1e) (w 0x22449e819f0766 0xb0448d8e8f085e 0x44e5348a2d0c16 0x157c2c08f2f1785)) (q (w 0x28fc37480e90226 0x9dc05a82c106c2 0x28453f891b0572 0xe440cf80268227) (w 0x28fc365893d01d2 0x1c2bf8c7f0112 0xae405a891b04ee 0x2a1a14dc0a10242))) (q (q (w 0x1c42089c29b0226 0x20dc581865114fa 0x1b5447c81a907f6 0x361c30a82890d96) (w 0xb041b0824b1eda 0x30ac320801b14fe 0x92e51f80e90242 0x66c0cf896b1279)) (q (w 0x3a41258797004e 0xfbc0038753147e 0x48461586410036 0x1dec0cf87be804f) (w 0x28fc36886d911c6 0x15fc0088c7f150a 0x4840898027150e 0x9dc05a82c10142)))) (q (q (q (w 0x9e15c8a7f1236 0xdbc4eb81e30bc9 0x2a1c38d8a3f1236 0xae40258a850caa) (w 0xb3449e40a193e2 0x308a05ac321019a 0x160408d81c316ca 0x34a2066c1d30096)) (q (w 0x196c00d87610abe 0x82c08085f11856 0x24f41df8325064e 0x2a1c38d8703019a) (w 0x2ab42e182c30c26 0xbbc2f288151532 0x28fc05a89d70142 0x1e545428c3906de))) (q (q (w 0x27c415c804b03a6 0x28651680271236 0xbbc06f80e51c49 0x20a43da8db5016b) (w 0x2d2c0cf88cf0432 0xd841d78853172e 0x336373870705de 0x6f447c83e31279)) (q (w 0x122c2be8c391242 0x1d5c54380991eda 0x284c53980070f12 0x39648d8361004e) (w 0x132456982af0505 0x23e42ae83a30352 0x30a449383090b2a 0x334543857f0efa))))) (q (q (q (q (w 0x1ecc6ac80e5150a 0x3c4440a881d1532 0x139451f86e901d2 0x246c5098a73000e) (w 0x297405082ef004e 0xa92066ca691cea 0x20545438a990afe 0x181451f8f11069a)) (q (w 0x1c1c73a8a5d019a 0x29a40508a2d1236 0xccc0988c58819b 0x37bc0de86d10db2) (w 0x2a1c04c8f6d1872 0xfbc01387890eae 0x275c15c81210142 0x7fc2e640e5819a))) (q (q (w 0x4cc36586d51cb6 0x15f47058def097e 0x51411a41138242 0x3ac431941318766) (w 0x4c449e8581037a 0x5ac0a08083010a 0x230c3f08aad02ce 0x284c0038b97119e)) (q (w 0x1b9c47c81a906c2 0x20e48d8a3f01d2 0x1f14462884f1d3d 0x20c543857f0efa) (w 0x9c0aa80e5150a 0x275c0908a690142 0x262041c2b9019a 0x82c54285f51eda)))) (q (q (q (w 0x2a644678b87172e 0x3c4437488150f6a 0x275c54382ef147e 0x20c1ae861b047e) (w 0x2841b08027000e 0x1f62041c2b91236 0x1ed443f84491f12 0x230c14381ed03e2)) (q (w 0x1c6c5cb8b3f119e 0x3a430283610dfe 0x18d45d040858dd2 0xe8c49e819d08fe) (w 0x165404488f90aba 0xc2436586d50c92 0x113c3be857f1852 0x2a140428a8718fe))) (q (q (w 0x4846158a3f01ca 0x29a4066860513ae 0x9c5398a13000e 0xae448d8361145a) (w 0x29a066c0a10106 0x2a1c04c8f6d0cde 0x28401387890eae 0x35f204cc0cd0572)) (q (w 0x2cfc21281eb0c26 0x28fc46980e9050e 0x275c09086411856 0x1a1c00382530e36) (w 0xae448d8361004e 0x3342e980a10106 0x20e04c8a850dce 0x33404183cd150d)))))) (q (q (w 0x129a013c0270572 0x3c432740838f16 0xf1a04cc13d0272 0x26408a83870c9e) (w 0x28601389f1038e 0x29e5a384d90865 0x33608381030f41 0xb2431c86f106d9)) (q (w 0x24c06085bf05aa 0x1cc63c812f0b4e 0x155c72388f900fa 0x118c1ed8a85113a) (w 0x12f44eb80a10cba 0x17f401382b90392 0x1ce5168a6914fe 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,4828255632321009331477151394882273417061793822),(2,6267544374017579297857590547357737),(3,118205553811509),(4,589389166230694606219403856973695744811039),(6,1581108),(7,2089081),(8,9408979020254495383767),(10,93696436957029485011869727),(11,119860593524871),(12,15503646772),(13,14631420108),(14,100609676443681),(16,14610384314609596538926),(18,299617157098853695484477120517),(19,1117010915557834805),(21,7647018130938571280943393435738153),(22,126033025614159698469126149),(25,17114726521),(28,5132034003920272091986988336848937),(29,8560081958505124519973),(31,131949516423253),(32,626470505961059945455249776797),(34,2576175539736011313440872974442549),(35,38388006873149807222235168),(36,16711606356),(37,139103322169537),(40,100059853537332),(41,7674638256168252833927),(42,855784545252982930),(48,42374213537564627163338301114913308713),(49,70126183936238790938525736),(50,138555177050236),(52,3300654586387551407578436753094382396029157380),(55,2040001),(57,614090803521196111753768247336),(58,9195020328),(60,131956093886608),(61,9195003944),(62,9731907624),(63,648593671881523241),(65,139104396042433),(66,1416267478904515298865220831344686481419870237),(68,569520428339950992607585468457),(69,279805581928377254618731978783),(71,9408920468511134507201),(75,68009641239055924328562821),(76,87971467542568),(77,16712015912),(78,130857387352104),(79,4868335443788174236634706569470088),(80,9150553400454815326248),(83,69521167448455134762401937),(84,314473646385417427662821318697),(86,1711436585126035516),(88,97019248719316160239206408),(90,421969742839352174943318755607417142288390),(91,190836309721697028840348415992218245804782073307111464),(92,515045321926098099812703469702),(93,4422080338314117699579800034803847),(95,4361171196178891807836527793930288),(98,631425893781194083677647396917),(99,126450683093077),(100,76775054655261157344133270),(101,11437526295343385714695),(102,14647012062339440762884),(103,2832521349671452811678481566352132465237295144),(104,626471412692340663122442764341),(105,428375616455404435738861903924),(106,132506654711860),(107,139104395993281),(108,131951194325124),(109,118210050629779),(112,4237311747681774469810101278292298413587349508),(117,1044824643581302722643082008311227800829831323131248569674759479156742),(118,14462751817976295047214),(119,628946386297930151885222052014),(121,1098983874476793908),(122,8855283918431186722868),(124,10537312308),(125,10000310324),(126,1080969473349263401),(127,702643465285042229),(130,2329486769000774954205589980249645365086154984430896513028),(132,9408884439714182652111),(134,7181353014),(135,77077876473534114012848285),(136,1080951331676626996),(137,8560302678328783331368),(139,87421107708039),(142,12282159236),(145,1040453574142976132),(147,12483674284),(148,1044926384022028328),(149,23478135668742534894132508612464969537397330256016),(150,6288175926842787762340842975961129),(151,9150598493086072537208),(153,9798992004),(154,136901479293001),(161,314470019275912664308439752745),(163,126450683093065),(164,139104396042404),(165,1148557009375387700),(167,626470505592003451394198839446),(168,279805582297312133344009723935),(170,123705125642280),(171,103915527053364),(172,111528092841408203002986534),(174,116010960257179),(177,140200551833772),(178,7708078258839841491549495354630173),(180,134151425646644),(182,1139543211976663080),(184,9298154414233064145051),(185,66800826099900788803485832),(186,1022575349041176426090508771347),(187,5111711971772292256281481385705525),(189,76473561164706486840426653),(192,70126220951342273057243279),(194,20106967047813608165472453767012278295),(196,38388006850631809420754975),(197,38388007003775639509983263),(198,139100905914420),(200,2039848),(202,549702807322814799190548357160),(204,8377167535838923441221850459078759),(208,864778000343506977),(210,1080954631016841362),(213,1148536114761793588),(218,116008275722372),(223,139104395731121),(224,123315119551120690450546719),(229,15237582630764162170942),(230,8301904128510815764552),(231,117655798030420),(234,4686031507602916499503),(236,1153045212618539184),(237,1153045214430617760),(238,8892253969423082332200),(239,11806488200064943783967),(240,1004420928095117408),(242,9335070434673411792948),(243,8302030241950000717958),(244,1062973770631782452),(249,11437553318590417354774),(250,8486470648441458442281),(251,1085495064552153128),(252,11611185192),(253,103363018915880),(254,11073388584),(256,16710942807),(257,11611185204),(258,11363757346091440709661),(259,11074052148),(260,774709854475821097),(266,7646782895130054670844387771473973),(267,113809252466820),(269,262464748901864310168371920935),(270,262474118076930293647676858374),(271,96218475716648),(272,127005338427432),(273,100616522227752),(274,127005875298344),(276,1835104),(278,819750800901324841),(279,1035923583015108649),(280,1035927981061619753),(281,1035927981531652233),(282,63473212974265539158703144723340951583),(283,4686036011203483729982),(285,419248647526212502388084480795719975976966),(286,257513593465923039463133675537),(287,9408924972110761877544),(290,70428415319082655842304150),(291,792724804889280552),(292,1044931881714614312),(294,33854018585813373099032620),(295,8560113500202573299752),(296,1044931881580167208),(297,314474553042879622396837797929),(298,13872514559911377379369),(299,77380587633869974691758132),(301,2211045119104011747347490360803356),(303,4259615217133325877717608864581077478777798686),(305,2031703),(306,118210252169268),(307,1040453574142902404),(308,93091568025197764837515309),(309,136904298946775),(310,139104931856480),(311,940927521831035346569444827156),(312,911220587149068666456068571181),(313,314473646569911869106960072736),(316,1067480666646577192),(317,5030594721222145581177583109152821),(318,123709487997087),(319,864776898751209525),(320,604184865207510754666625581204),(325,33854018585804027250221100),(326,9408979025202901647575),(327,20106723629176317131498320186482860038),(328,15237582629110666403887),(329,262462935697606835859867607049),(330,51177630760659505729110241412768743430),(331,37783433413493434687594525),(334,1135033558257049705),(335,9445746393866841620625),(336,70126183859667699789512744),(339,2515298598248234991777954761556012),(340,63140865403076392988588951559687487532),(341,314474553190408538990575878175),(345,69521425950588288814538902),(347,626472622171562600512659652728),(348,16644833400),(349,539068416266718458408634578121970246172713),(353,1148550411634614478),(355,801735851965055028),(357,8892375574859828232232),(359,131948912238665),(360,132503634845841),(361,628946084029563746231822835878),(363,132503030833192),(365,8782592879058586254662610188673065),(366,41210956487186388643897201277129891881),(367,14020088509750529450037),(368,132504104607784),(369,132503030603816),(370,8855301943827497320489),(371,1117024664621465641),(372,16643981399),(373,623995533130283231988527112356),(377,93696436957034982704324649),(380,12282388532),(381,12550823988),(382,12013690932),(383,824254400864444566),(385,1099010815733375172),(386,79172421296209),(387,1711473419906539573),(392,17046683769),(393,100061397295158),(394,103365100077108),(395,1098981675722113076),(396,124808999780502),(397,1098976176620339252),(398,9002857882567748780084),(399,115461677007078480159907902),(401,1396149973036613654),(404,38387564200831634094071849),(405,93696104915636158239940630),(406,139104932053076),(407,93696104699460626541699079),(408,855784546460819496),(413,9371648620261259255829),(415,130870721258093759498174490),(418,9445872508951267606568),(420,864776898751397949),(421,28135300469020532069232304747031250388287192449030),(422,314467902954580923272155963421),(423,3099219652964123844614),(425,1139547603378905173),(430,1085494518219202600),(434,1035946124077490323),(438,76473561164703735578198173),(441,1013429776952729684),(442,307041168527758110209454997532),(443,1117019159009239113),(444,14020088513050138124341),(445,1035947775090065607),(446,103916399468596),(447,139100906020916),(448,9150553417502145052712),(449,1153045214563803169),(450,118209782341684),(451,1117010915222388856),(452,8191322755906690662532),(454,139103656788064),(455,9003056046448911228980),(456,9408979022453115904150),(457,139100905775156),(459,16711860310),(460,118208238616616),(461,42540468473846978284891310307377643573),(462,1010196854899879905402200621122),(463,9298010295745312423989),(464,95668518756404),(466,3568466361322402275981464315872792101907824681),(467,794822490518613664198306881598),(468,42374172997505128188755122660511457400),(469,309521886338902306918628737060),(472,1085491219684401309),(474,1148557008301187124),(477,9408970008107035582668),(478,1148557009911996468),(480,1148541614467506228),(481,309519165776071225399040090143),(482,14020097521897116704797),(483,106113409286277),(484,1008893187613794337),(487,127008694263967),(488,1153060607929049303),(489,1153045212618522800),(490,1148554809144172748),(492,140200551743647),(493,8377167518912596803964546518016053),(494,12819341489),(495,66527500599337),(496,139104932864040),(498,5152281742740121736583994464714894),(499,1144019871287656606),(501,140204444647649),(502,9371806280889344049310),(507,127006882062376),(510,314473344264642967556124311583),(511,1720444883825246273),(512,896316943107244164),(513,38388006850631808145678353),(514,123709488218271),(515,16711868563),(516,62644372528648775822812339073657937951),(517,38388007003777839204311069),(518,1139540462862303411),(519,131948912320597),(522,262470492295739760873408970758),(523,13208949690512576405571),(524,765085332285368784425711026229),(525,7646782895130054670844387771531317),(526,86321730297989),(527,1013431975707648145),(528,109413689106484),(529,9002875899714097807412),(532,7932667471775656230952),(533,64985592520406893255262238),(534,8560329705974398378119),(536,32702415033070910310111986987623380248706257633324),(537,7785233146720233341073),(538,8855405529913904406568),(539,626459623230327427493937692812),(540,274848683283127074027672223748),(541,12027736550504854511622),(543,1008872844031746144),(544,67798335410198960808242130852264820780),(546,111225861386506744732450857),(549,8523364136588206456872),(552,6490975241709516969059638590119968),(554,15053020595190753755202),(556,1148554810285105371),(557,118211392823431),(558,140204713123880),(559,112710479159430),(561,38388006967746290789048373),(562,11437553313092724973609),(563,11602063207603230047492104238926142863872901759005),(565,933444573054567718107344601165),(566,132501687664680),(567,14020088513050675093573),(568,38387859380282902230523945),(571,860287595594170409),(573,7464241205069784993407111455580201),(576,1135039062995271720),(578,11437526295343385714710),(579,132503634845736),(582,13577312602189103489072),(583,14093884489946423287870),(584,113945944480637461352546351),(585,314474553079777614144354091056),(587,37222744988793989450258001342396538921),(588,309521584181288433747623321629),(591,115457101809206639930646575),(592,633902378396466153429483135184),(598,72846562295392469364818062),(601,115457101795695841719599151),(602,104465886863507),(604,314474553079777614144354091049),(605,4686022490505305563183),(606,118209782218909),(607,122060220588179),(614,16710795318),(621,38388006967746290788851729),(628,11363757329598632009769),(629,933445176853336177676560818217),(630,1153054010859290769),(631,139654957023358),(632,14966907031),(633,14362288213),(634,8377266582831491193191153260748841),(652,38387564200847577683779625),(653,1144053408674095230),(654,1040453574143369366),(655,968374535534575763),(656,1711436583985127484),(657,999917325514866823),(658,76776087803544670194516123),(662,11806479192865823432752),(670,139653412757623),(676,6287839156976330528628998995689493),(678,139103322218702),(680,1139542661952815261),(681,140204444410039),(684,4665511348961063143014308028604566),(688,77380661420850671200747726),(690,15938558905564990767164),(691,14093884496543895789647),(693,76473450434700799683182664),(695,557139516531424126707732455557),(696,139104396042461),(698,139103321989192),(701,68009604521225754697244822),(711,77078319244939728636272797),(714,9445881510103007027390),(715,16980385985),(716,1044962122311278799),(720,1121514516997365801),(722,1035946124077244456),(726,314473646569839811512922243104),(727,3568541233077613930657007818268912989440827410),(728,8620628266413514715358334032470057),(732,631425893449107672498221351069),(736,27381252195),(739,9445818456959310553295),(741,129757942939812),(744,421971238626495623837783361260723659489286),(748,123704789999668),(751,4464634542225271103526),(753,9003029041897000099892),(754,11363577188362450542621),(759,123709689569425),(761,127008022913064),(778,1080990919061856388),(779,15638257704),(781,132506789404712),(782,309521584181288422752305537053),(784,16175145000),(785,4132561606655657492524),(786,136905372803112),(787,123705595330612),(788,314474553079606475708776751124),(790,8486515702030119624841),(792,15436669071),(793,549710363109187388973622886534),(795,2576165632589140860415081416417321),(800,1040455223410811063),(801,118209782218887),(806,9445872513898600054941),(807,9799016488),(810,1148544363917926593),(812,9002812817429047550013),(815,7971749583082518255853570588246056),(829,3210026233041367851037),(830,633902378470266644921584967837),(831,33853944744784538091667500),(832,126458937704550),(833,105561237135424),(836,38388007003782237519675484),(838,38387859353240412939870237),(839,3434659160394219469698359974767199876209410101),(841,122060220711091),(845,945882908765635709908103430191),(848,1085494518957334568),(849,8892402629997193773108),(853,1396180210076278806),(855,314474553079813667132507963450),(863,314473344264683521396938883134),(867,968374535937302660),(875,73753035303663857673084969),(878,139103321096256),(887,1022603457747123634779745738814),(890,2007092),(893,8781690632659889864870),(900,124826276857169123924754470),(911,172884214037719771400932070998304895778876),(917,968361340992364677),(920,132506655056079),(923,136905372737576),(926,6287839163020111044943508718927876),(927,846758102799622196),(928,77682819061743789494739122),(929,72846082373759442292351016),(932,14362280022),(933,103366374359080),(934,8117490733720443977873),(938,8486515706432528638086),(942,11363716802699946532884),(945,589389166433523642832739108047851985559556),(946,9445872508951737106596),(947,5192923326320742487819635126607913),(952,132506653720616),(954,8227819882754733834302),(959,594273787852494545017615015977),(960,6715335491891803422736),(968,968374535937302678),(969,118210453495965),(973,25389471520405551241682965),(974,3481897),(975,1553778156534546436),(976,1787965337157812228),(978,4361032538129263103672664084357151),(979,2576175535806817837663254319800352),(980,472930878108306289330972172329),(981,16912449657),(982,940931148534693700615275003949),(983,10469974044),(984,15385147558008749203476),(986,3547445),(987,3137845),(988,314474553190408538990240464925),(989,1878069769794920477),(992,12282011700),(993,3481873),(995,11806425149670294986797),(998,126457864577158),(999,2311098319362081328184796555477713460535403047150168645662),(1001,9335137996365679403184),(1002,1067476821644779680),(1003,292173496529775496914805170198),(1005,1753209),(1007,12885893184),(1009,11806208975238779445265),(1010,4706091024657948227022560811335840),(1012,3318049),(1013,11437661435768269627445),(1014,287221736372633977464543240212),(1015,14020088513048594620445),(1016,13691822240),(1017,11946467380),(1018,14905541226988472623148),(1019,32702415023542671729326757736682564768141433520132),(1020,140202833797267),(1022,77380661420850671200690335),(1023,3449129),(1025,299616552525263421529078882321),(1026,3547433),(1027,15385156547615750807578),(1028,11363865452273706901540),(1029,1783483730447679532),(1030,14499618272979467206722),(1031,1819512527466643500),(1032,1842030525603495980),(1035,762626378090587292930887032852),(1036,3121461),(1039,933445177628180507861923258416),(1040,38388006895667805359087654),(1042,3137847),(1044,3547447),(1046,26643054691),(1047,72238003618342918676676640),(1048,1139543212849684532),(1049,14093884494345342033979),(1055,3547457),(1056,1071984270166999175),(1057,3318087),(1059,3449161),(1060,3514697),(1062,139102583701558),(1064,11806208975238309601309),(1065,314474552821352054828417941533),(1066,8892375598502147031173),(1067,3416405),(1070,124826276857169123924820030),(1071,11437445230550093045801),(1073,80273342496840),(1074,14093884498193834369086),(1078,1139543211976663092),(1079,115461787854193702896123988),(1081,100617327550504),(1082,122060220588198),(1083,1085491219885859022),(1084,2064508),(1085,100615448461398),(1087,3383655),(1089,292173496529775498564542390301),(1090,139652339056761),(1091,4686036011203080978492),(1093,119988322814690197361541124),(1094,1032478867289171909012273487901),(1097,14020088509750731038780),(1098,123160135065756),(1099,11806425149670295044137),(1100,314473646274736963220765335593),(1101,33854018585804027250196524),(1103,2535603292889062655211326757535792),(1104,299616552193046382318341840913),(1105,3481969),(1108,124826092412252981700476978),(1109,9408960997608909955229),(1110,76775645027646455489872070),(1111,1153060604707446836),(1114,76472859846120726573711412),(1115,279807697917532493240246542368),(1119,1134992872366907445),(1123,419247152002633912475140212974033521770502),(1129,1117012568181407864),(1136,9445872500153832145056),(1141,1116993323036344440),(1152,990895282651799685),(1163,314473344264642967556124303377),(1168,1153054010859307153),(1169,136353804714048),(1171,140203169374423),(1188,1720444884026351671),(1189,1148557009912430780),(1190,11843354688055209811990),(1194,38387564200849226951163935),(1196,1153060609002537147),(1197,314468810017930061362114166815),(1198,472929669367012683675196686368),(1204,1148557009912176828),(1205,9445746393866707402911),(1208,299617157098853693286393544736),(1210,63478344906699133715565043604680835127),(1212,9445867996554338762908),(1214,11806479219254303629329),(1215,945899833727092297571810943031),(1216,123709488152735),(1221,314473344264642967556929617951),(1234,1153061706769506511),(1235,14093884496544365289527),(1237,136904297742388),(1238,124826276857168573564903465),(1239,1711436585125765173),(1241,968380035039117471),(1245,13909417049207180025878),(1249,1491011),(1250,991319),(1257,594279229125681128751108456592),(1262,67),(1263,1040449725516660871),(1276,633902378470167539338148495518),(1278,1144014365272825887),(1280,2454463750954141672437497559515153),(1281,111225344864159681416273961),(1284,8892344050210917433480),(1287,118209782268051),(1300,4686036011203080994878),(1315,1753174),(1317,11806479219254303899693),(1342,119860593467525),(1349,11806208974138932191261),(1350,991329),(1351,104465886789684),(1352,37783212016539602115731488),(1353,14093884498194169839678),(1354,14093884498192558907423),(1355,138555176222816),(1356,3383607),(1358,3416445),(1361,544759509646406076895413289100),(1365,140202162667679),(1366,3383679),(1367,2576175539736011340463570250334263),(1368,314474553190408551085539557407),(1370,130300450308180),(1371,37783285587324972227100694),(1372,123705729663112),(1374,3121473),(1375,309519165960660268822827368477),(1376,106113677393950),(1377,675614717339238430),(1379,11806208974137992667153),(1383,1103508367442895054),(1390,14093884496543291547703),(1391,3137857),(1392,102763159193687218027266068),(1396,139646433157205),(1397,38388006841624609830600733),(1403,6510272596),(1404,3088693),(1405,1139538264241840292),(1407,81919253839900),(1409,3416373),(1412,139100503121972),(1415,633902378470167533839113682996),(1416,88521222914112),(1418,4686036011203685048382),(1424,138003139313814),(1428,4685909879623765975069),(1429,309520675531379683284700364822),(1430,1153061707440586911),(1436,1040445326731427912),(1437,93091752515155400356765716),(1441,16912449633),(1445,2576175539735826751410799137669158),(1446,1099005867595538637),(1447,12214607926),(1448,11400659830442998251558),(1449,2040040),(1451,105559626424384),(1452,12885696576),(1453,89464680079549716725309476),(1454,38385793119740276106379296),(1458,120410952949910),(1459,87971467427973),(1462,96718751479049958212427805),(1463,1035927977974374454),(1465,6004197427546102059795050794393638),(1467,38387896201690914952200230),(1472,11363716799950899028004),(1474,1139531116677685405),(1475,11437553318590417354790),(1476,936835043887792261),(1477,11437512784544503603238),(1479,11437553318590417379366),(1480,1013422626704695429),(1482,1035913684323213340),(1483,14020097521899197399100),(1484,1135039055815188585),(1486,9445602264932790042685),(1487,132506251624532),(1491,96718677764131257546350633),(1492,309521886338974364513270726688),(1494,5192923331156999191128259740041336),(1495,1080950780108546078),(1497,1098981675453677620),(1498,113945944534689999508381741),(1499,15033376840),(1503,1135012671898640540),(1508,8855148793948214386743),(1511,62870636653085369849487502),(1512,963883583311110295),(1513,7674566190327676371077),(1515,8191075032088595030158),(1517,287221736446443471758726299680),(1519,14020088513050473570349),(1520,14093884496545103724606),(1522,113260906021007),(1523,67101286662874168734933134),(1528,97866468073524),(1529,19647332212727234408218646),(1530,8302025743298712887456),(1535,113260906135695),(1536,1040455223410835663),(1537,17181909044),(1539,14093884496544566927454),(1541,9445746393866908729503),(1544,1144019871287582878),(1548,131948912320585),(1550,118210789040275),(1552,16712081633),(1554,2097401),(1556,1148550411231879313),(1557,123709756727446),(1561,292173496603562474858977927190),(1562,136904834941000),(1564,9445818456958974943392),(1565,9445746396066401747101),(1567,70428452356703584127434902),(1568,10738647173),(1569,2040039),(1571,139099228053556),(1575,11806425149670160670752),(1576,123705863176220),(1578,126451958226985),(1579,16912425077),(1580,1153060609606951100),(1581,1080990362929848404),(1582,1044962122310688903),(1583,124807187562548),(1584,124805576818740),(1585,1144032512986611838),(1587,17046683745),(1588,1148541614467629206),(1590,7748766872050815134043690043424806),(1596,77380107905922524633079953),(1598,100617059221556),(1599,1148541614467727510),(1600,1613965),(1602,1080943079768596521),(1603,1013429776952729672),(1606,93091900341310668878880788),(1607,1080982120351064196),(1613,1099005867595169941),(1615,1135011021691519029),(1617,11806208975237504294929),(1619,136904298184776),(1620,14093884498194169970750),(1621,9297978754048064987190),(1625,1134992872836702269),(1627,131949516365865),(1629,81918448533532),(1633,1032478869355378396349382189109),(1634,968361341596360756),(1635,139103657705574),(1636,108202698242201285109932073),(1637,85771907293237),(1639,136347495702613),(1642,14093884494344268242975),(1644,118211393142943),(1648,126451958202453),(1650,933445176853336168330711982121),(1651,8302025743298712567953),(1652,14020088509750529499195),(1653,314473344264642967556124303389),(1659,15436030054),(1660,10920940888539839766533),(1662,7932955736241568268447),(1664,118203875909655),(1668,1099010816069132452),(1670,11843278096073809510408),(1671,257511175503540295367743766536),(1672,118209782218888),(1677,72544072541029185182908548),(1679,123709756727443),(1680,314474553190408538990576066592),(1681,87970662096948),(1684,1153045214564819104),(1685,2109531549725444853037173026586632),(1687,1004420922860011550),(1688,1004420922859913246),(1689,968378385771675814),(1690,139650191532151),(1697,255035295425001063863829135382),(1698,8322211925),(1704,14093884498194371297374),(1706,15089999660526313381934),(1707,123707340349576),(1708,11437445232199360462895),(1709,7674638256168252850309),(1711,314471831225602389870454898708),(1716,9445872500154502996125),(1717,16980582625),(1719,16644751444),(1720,118209782218900),(1722,8486515702034146181257),(1723,123709488251039),(1724,16711950529),(1725,1148557009912447198),(1728,17114800353),(1731,122060220809399),(1735,16980582641),(1736,118210789040294),(1741,76473782561670216627486877),(1742,10671497351),(1743,14093884491596093440062),(1744,8053899348),(1746,10738630791),(1748,4503205020737253030085446568378502),(1750,11400659863432441069628),(1752,100617260753055),(1754,11363757335096324431892),(1755,2576175535806559587752570792615984),(1756,38388006967725399397015572),(1758,446504633550722663928413208842008329781254),(1763,124808395808902),(1764,7932807096558781210676),(1768,17114833145),(1770,314474553190377013793318502429),(1771,9445881521099398504670),(1772,1080987620459790493),(1775,77380587588825184271048849),(1777,38388006954214600514904086),(1778,118210453299348),(1780,9335178535359059959996),(1781,8117414157133615906949),(1785,8117414155483744403489),(1789,345766766337638051008532878608395730739206),(1790,114859316620756203868667949),(1791,17114800369),(1792,14093884498192558989367),(1793,9445881518349881163991),(1797,122060220784775),(1799,11806353092075787255839),(1801,1139543212446990500),(1804,9150242665829321703544),(1805,314474553264073912597447180310),(1807,8523220018653901873302),(1808,314471831225602389870454767636),(1811,138003609215111),(1812,122060220457095),(1815,118207835955252),(1817,122060220211335),(1819,123709488226439),(1821,11806488200064943972400),(1822,1153061706366836926),(1824,314474553374930038865783070751),(1825,8302034746649542385821),(1826,11437553318590417379350),(1827,111225344864159680946511889),(1828,1040455223410417811),(1831,34714098371530974360876913147404806476809793323014),(1833,11806353092076257116189),(1844,16913186940),(1849,2040049),(1851,1157562001754292308),(1855,1116979029250982008),(1856,981889732597473426),(1857,131956831363177),(1859,314473344338429959794820833318),(1861,4503234731599910820776388678795406),(1863,122060220711095),(1865,131957436235919),(1866,1135012671898640437),(1867,100616455241780),(1868,2031713),(1869,552159645380695914853813379110),(1870,633902378470167539337678536756),(1880,87971400310837),(1881,13691822217),(1882,1139540463667921060),(1884,2535581002713029497046704324870164),(1888,9002853371271070253108),(1889,869295345343234198),(1892,123705862897680),(1894,11363487112520941248532),(1895,140202162569375),(1896,68627683121558699099494753616242483238),(1897,1139532208202645532),(1898,88517128732700),(1902,108202919607636518030991401),(1904,9482765964655509372982),(1905,1099010816069132484),(1906,111225344855152482161532969),(1925,1008892638194090080),(1928,11363577191111229612061),(1929,123705862881296),(1937,1157557610485874752),(1944,8892375605650314879142),(1945,9150598491985956544632),(1948,9335137992517052792977),(1949,5152281742740121750094793346826382),(1951,136347495620693),(1952,16643711061),(1959,1013431426018943123),(1962,9187577558966287073376),(1965,589388334651804284785403324724320158236678),(1969,2535563671855448907461402672087084),(1971,136351656353846),(1975,115457101755155197461012511),(1976,128452537793670347789828144),(1977,1153061709319626942),(1991,1153060609606656157),(1995,1004404982089474194),(1996,11806488200064943915055),(1998,131956831232041),(2000,16979255381),(2001,15033098325),(2014,1139534415614607388),(2017,314471832996512338944708681748),(2018,72846082648514208632062006),(2021,5192923324204826885310747958026293),(2028,57430950143215849929097358),(2032,1144046255204147305),(2033,1080963974248079414),(2034,1080949680596918300),(2035,1035933475532513344),(2036,1144040757646008425),(2037,8855473088856117289024),(2038,21103948896836493291974489747940106281),(2039,1013431976714698897),(2040,70126220951312032729301127)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613318 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ccc09b845b1cfd 0x9c0e4827b0236 0x68c20f88f881cb 0x39fc3f68e0b002e) (w 0x12f44eb80a101ba 0x14b2098c0270392 0x23e441a809f055e 0x2e440d18a9911a6)) (q (w 0x4041c38b2b064e 0x24f41d68131026e 0x2a141b186e701ca 0x1fe42bf85b90c9e) (w 0xbbc0398a87124e 0x12f44eb87070142 0x29a401382b90392 0x18c45f3864e80e7))) (q (q (w 0x46c2c0898101ca 0xae405080270392 0xd8c6d68db481cb 0x38dc79982b7150a) (w 0x28fc06e8e7f0dd2 0x9c0e48007026e 0x5062ab82b68263 0x1f43a183870261)) (q (w 0x1c02381a311f2 0x2a1405084bd13ae 0x11e01381c90282 0x504023858f150d) (w 0x72403980e5127a 0xaca039c0270572 0xefc49e811b0b02 0x29fc32e81430746)))) (q (q (q (w 0x1e4c1d88a8713ae 0x9c15c81c90caa 0x28b453480730c0a 0xdec3cb8c0a81cb) (w 0x9ec4c085550aae 0x48461580270392 0x1cc543832913ae 0x3944f88a7f14d2)) (q (w 0x37ac36341318572 0x225c54283510aae 0xecc3778835174e 0x275c0908131127a) (w 0x9c0e48a870652 0x28b453486050572 0x1cc07289f114fe 0x1fc462086d68263))) (q (q (w 0x2aac2aa86cb0daa 0x4c4173827b0236 0x27c401382b90392 0x1ec20b3c07301ca) (w 0x57c41b828101ba 0xe8c1eb8163174e 0x1b2c36c86d500c2 0x15fc63f8c690da2)) (q (w 0xf0c4eb812106c6 0x16e45428167127a 0xb9c09889270ff2 0x724534800714fe) (w 0x27c403980270572 0x46c09c406181ca 0x3ccc2be8e0b1cfe 0x3944f8807305ba))))) (q (q (q (q (w 0x9c15c81c900c2 0x275c09080a68263 0xecc651885f11f2 0x20fc4148131127a) (w 0x2a1c73f8b97119e 0x15f470583630dce 0x5047998a850b1e 0x3944f8806105ba)) (q (w 0x724534800700e6 0x2a1a030c0270572 0x10f47994047808e 0x10f42be87e480e7) (w 0x2e441c38098814f 0x185c06880a711a6 0x72425e86f10b86 0x39603080270aae))) (q (q (w 0x20a47ad8107064d 0xbbc3818b97119e 0x274a098c363075a 0x18547998b91016e) (w 0x4c4543857f0212 0x284c00385c30c2e 0x24f44eb8a3f0dd2 0x1841f784bd079e)) (q (w 0x38c15c80270392 0x2a8c017813e816f 0x382c26c86151cfe 0xbe0e48c010afa) (w 0x357c4ef835102f5 0xe1c09c80dd1cfe 0xbc4698b910ca2 0xb040e4832101a2)))) (q (q (q (w 0x9c2ab827b14fe 0x170c3788011150e 0x1cc4c0410980c2 0x1ce030802704f6) (w 0xecc5cb8abd174d 0x12cc010414186c6 0x330c46d873b105a 0xc9c4118829153a)) (q (w 0x15f426984f90202 0x1b9c2e98c01087a 0x8638182ef0e36 0xc9c16f80eb0e75) (w 0x84441487b5153a 0x2a545bb88db11aa 0x1c0c177871b0dce 0x1dc1e340eb877e))) (q (q (w 0x18542da8b9109a2 0x8479980eb0abe 0x275c49e83bf147e 0x1e4c1e78a85150e) (w 0x27c4050804b011e 0x1845398a13000e 0x29fc01382b90392 0x8403980e48043)) (q (w 0x1e42da408f8572 0x29fc05b862880f3 0x12f44eb83ad147e 0x1cc49e80270392) (w 0x840478a850572 0x193c5b38614811f 0x23c54387f90afe 0xae401381c900c2)))))) (q (q (q (q (q (w 0x9c230802e811f 0x1ba4084402f80c2 0xae4010808f147e 0x1b541698d328143) (w 0x346c221822b0db2 0x1d0205bc0f11cfe 0x1a3c21b85bd09b2 0x173c5818c8108f2)) (q (w 0xe5444b8209106e 0x170c328803906a2 0x1ba453f81c90de2 0x24f454383b3147e) (w 0x30ac4698b91016e 0xbc05089d70242 0x84039808f0aae 0x9c03082b90022))) (q (q (w 0x1db423b86fa805f 0x15fc3208677087a 0x234c1d480788073 0x2e441dd80391e66) (w 0x2a1c2bf86150016 0x23c0178a850282 0x28fc03986e9127a 0x1840038a7f0042)) (q (w 0x8601382b90392 0x24f4030823f008d 0x841d889f100e6 0x8b2017c2b9004e) (w 0x382c25686fb0546 0x1904337843d0afa 0x27c401782dd1e66 0x9c15c80210762)))) (q (q (q (w 0x194c1ec402180c2 0x29b40a08936804f 0xaca017c6e713d2 0x1862c080478746) (w 0x2d5a039c1910041 0x310c0a3407980de 0xca42838a42811f 0x133203cc079011e)) (q (w 0x1e603c808f8a0e 0x225c0cd83a300a9 0x4840cc8835189e 0xca448989cd06c2) (w 0x279c53086ff092e 0x101c037807914aa 0xaca03ccc431f3a 0x28608d8581037a))) (q (q (w 0xe8c1df80b79256 0x12f2072c9e90286 0x1cec1b7827f18a2 0x19446186e70e36) (w 0x27040908d6b0332 0x27a432e86ff01ca 0xdea072c06f1886 0x3ae4c08c0b12d6)) (q (w 0x3e7403780e513e9 0xb6c2b240e59886 0x4261d7870306c6 0x29b451b86e90d02) (w 0x6f407541439886 0x57e6b5802081d7 0x16040de87a90565 0x1941e189410236))))) (q (q (q (q (w 0x310c0a1832902be 0x1c010807301ca 0x6f43c880888287 0x484017815f8b02) (w 0x310c13689cf00ca 0xfe2017c59b00de 0x1fa43fa4163874e 0x1114723863d0362)) (q (w 0x232c41f88a3189e 0x124c0428b97119e 0x35ac032814106c6 0x277432e84cd0dd2) (w 0xb042cd8c431f3a 0x57a042c4e5021a 0x3ae20afc1211886 0xd8c0cd81c90676))) (q (q (w 0x3ac462080d882cf 0x19426681670f22 0x2144ed81211ad6 0x3942038143005e) (w 0x1c010807300f2 0x1e61b08b6c805f 0x23da042cc1914b5 0xd3465189191bbe)) (q (w 0x1e140758a3d1276 0x2a6441a83af04d6 0x310c5338213170e 0x39603789ef05de) (w 0x194084c6e70211 0x1c03789ef01ca 0x3960108a8300e6 0x66c0cf87911231)))) (q (q (q (w 0x24ec37383630556 0x4846b5815f00ca 0x27bc04280e513aa 0x1bc003802f1506) (w 0x25a2017c0730042 0x1dbc621855b0736 0x1bc5ab89e681cb 0x13047b888268287)) (q (w 0x22dc52a88f310be 0x2e244a583c90c72 0x36432d8e930682 0x382c6bd89f90746) (w 0x15441ea8f73134a 0x1ff414680e51f1e 0x101c03787250ede 0xb0462189271f3a))) (q (q (w 0x51c52a40d98642 0xe941b18b4281cb 0x164c36884f5106a 0x51e7ce811b1556) (w 0x5440a385071261 0x310c06c80e50452 0x23e04780d98286 0x36404785531399)) (q (w 0x1de47018712811f 0x310c04780d98afe 0x310c01780d9010a 0x218a017c0730042) (w 0x24bc0dc8d9d1882 0x502042c955060a 0x287c517892f0dd2 0x2145118d6b02be))))))) (q (q (q (q (q (q (w 0xca44e38121017e 0x28947ce84071462 0x1bc4f082c11886 0xd8c51740859456) (w 0x20d43fe83a50ede 0x46c55584f50da2 0x3e740a8892f1a62 0x27845158c43144a)) (q (w 0x154c4e3875300de 0x23c06c8a22811f 0x1c039802f010a 0x812003c0211886) (w 0x3aca017c3c51032 0x7e412885cb01de 0x1ce12c82d70c92 0x216124823304a1))) (q (q (w 0x29aa047c25314d5 0x2fe5368a37008a 0x1e0108e73000d 0x8603880770369) (w 0x16b206cc11900a9 0xd8c38d8aaf0b3e 0x21cc12740e58dce 0x3be30d8225066a)) (q (w 0x28fa0a0c0771c31 0xba4527414389fe 0x65409b4147800e 0x2e42528bd282bf) (w 0x5ae310824e82cf 0x14c055417b8446 0x3a5413a8091179e 0x622029c17d02ee)))) (q (q (q (w 0x2b7c6544091833e 0x6a442940ab87e6 0x8a47d18af682ef 0x331a0c4c0070e92) (w 0x6560a38c43000e 0x1220ccc06f13e9 0x1bc4f1419d9a8a 0x2a0c3d389d48363)) (q (w 0x6440a341b594ce 0x70e03781468373 0x70c4f084ff13c5 0x15820e1c0070e92) (w 0x161c5968d7b093a 0xca449884ef0e4a 0xf840ca884d0cf6 0x51c54b8d450f0a))) (q (q (w 0x65600387490b36 0x78e23184ff1391 0x25e4694837309a1 0x1de422c8587165a) (w 0x13fc4988a43037a 0x28dc0f189c90cf6 0x310c0ca873309fe 0x1d240e18189028e)) (q (w 0x351450f4195800e 0x321c4bc84d083c7 0x161c59681bd1a52 0x28c4497877908b2) (w 0x78c39984630cf6 0x310c0ca8a25138e 0x1d240e18189028e 0x6743a44195800e))))) (q (q (q (q (w 0x1d220cec147000e 0x4d60a38007026a 0x24bc25a81bd01b1 0x28c425c80910746) (w 0x4d451286ed07d6 0x310c0ca819d0372 0x70c1b08189028e 0x28aa048c0070e92)) (q (w 0x1d240488135859e 0x13fc4874091800e 0x1c0488911121a 0xe5c6a281b08123) (w 0x123a0cac007028e 0xbbc1d781f3104a 0x1174277419d8cba 0x29046218cc7033a))) (q (q (w 0x1c1cb8d45099a 0x6cc04c419d828e 0x674080810b1262 0xe5c6a284cd0122) (w 0x312085c147000e 0x24c43b7867d004e 0x42c194815109de 0x331c51a86eb099a)) (q (w 0x35140488c431482 0xfbc0038147072e 0xe5c6a28a3d032a 0x1932013c007028e) (w 0xca427784590e4a 0x13340e481db07c2 0xe343c286dd147a 0x9c2cd80650aae)))) (q (q (q (w 0x310c00383971a8a 0x2782013c091028e 0x8040a3406580de 0x362037c0070e92) (w 0x271c49781c9096a 0xe8c1d984cd09fe 0x24403784630926 0xb040c4802706c6)) (q (w 0x1d240a381b90386 0xb6c46740c5800e 0x122c71e81050746 0x2cb401485291bb2) (w 0x13a46da8b811156 0x1de404580051262 0x1b9c51c8a43099a 0x1c144ee82c106c6))) (q (q (w 0x1427f8ca6800b 0x1c3a480c500de 0x6e40c48091028e 0x28aa002c1c3004e) (w 0x2d446da402789fe 0x2932037c2ef0426 0x160028007026a 0x29b2045c69b118d)) (q (w 0x1a1c0a38c43011e 0x1a1c73b408f800a 0x8a427e86250e2e 0x1d2400281470e6e) (w 0x70c1d780e5000e 0x51c39b82290ac6 0x1c3a48701000a 0x8a427e8c67099a)))))) (q (q (q (q (q (w 0x1d2400281470e6e 0x1c0e74091800e 0x3145cf8228818b 0x138403740c5800a) (w 0x3e840478d450212 0x70c0038749018a 0x31427f8a310122 0x912037c0070e92)) (q (w 0x310c0de81191b62 0x14a427688ec811f 0x23c4978ab10806 0x271c38987170d9a) (w 0x13fc37480910f1e 0x8a40e18d4506c6 0x1c3a480c509fa 0x28c40378005028e))) (q (q (w 0x1c3a480c509fe 0x160a380051bfe 0x872003c50d0451 0x2a34002406f8196) (w 0x2d342cc801a811f 0x1bc42e1861701a2 0x269c2cb89ea8123 0x18ac0868a7b14ee)) (q (w 0x60c19f40c58c5e 0xd6c1788cd50772 0x1bdc4588aad117a 0x2902068c71b000a) (w 0x2a3452a40d98dba 0x2e1402040e5800a 0x3c5468a608083 0x3c4ed4105800a)))) (q (q (q (w 0x42e0078a6c8213 0x4663c485710689 0x2a2209ac5770035 0x96c16f4147801e) (w 0x54600286e3135e 0x27d20c1c00f1281 0x3c5304189801e 0x14e0498052832b)) (q (w 0x5420cec6210ec9 0xd6c66a88930ae6 0x1d720a8c0050dc6 0x15220dcc0050dc6) (w 0xebc7228add030a 0x22c455688bd1052 0x1437b86e30e1a 0x1b8c1348e3a830b))) (q (q (w 0x11020e1c35f000a 0x6141a741cf8cce 0x5946da8b810196 0x1437183af1c8a) (w 0x1c320b2c3630e36 0x61600286e3176a 0x49609283011d85 0x1bc4771854d0ecd)) (q (w 0x170c30981490c8a 0x29aa0edc7890e62 0x36451a41e3871a 0x3c28d8a6083db) (w 0x1bc5c741f9828e 0x3ad2037c005075e 0x288a0ffc6170b86 0x2a0a06bc9e101ae))))) (q (q (q (q (w 0x5b45154201801e 0x8160078a5282db 0x8464f085751445 0x19a410781d518d9) (w 0x6220eac6030df2 0x5b448641f983f2 0x83e0078a4282db 0x247a10ec00f1461)) (q (w 0x14ec1ce422b801e 0x27840e689c68467 0x256c60341cd9446 0x21fc5568bdf082e) (w 0x22cc458846b153a 0x19742fd8b150e1a 0x1437b86e30d0e 0xd8c045423f8e36))) (q (q (w 0x22e00286f70dc6 0x2c0c54e826f0cfd 0x11d429784e10ae6 0x2ea415585ad106e) (w 0x1c6c37b86e303be 0x3b720efc3b3000a 0x9264d6832b1a02 0x128c5268bd101dd)) (q (w 0x27604e83f70be6 0x2882077c00519ee 0x1a1c3038e830be6 0x2822077c00501de) (w 0x37f414a424b85c6 0x20a43da8a9d0196 0x157c54988db11aa 0x1ec06181150712)))) (q (q (q (w 0xbbc4ee86e30c9e 0x93e38d80050dfa 0x1a7c15781a3105d 0x192c3e9855f11da) (w 0x6c2b584ed0992 0x96e3c483d10a9a 0x12134c4a11bad 0x142c002426d8fb6)) (q (w 0xfb41e9426f938e 0xf3c170879503b2 0x9be13789c883b3 0x6f4724864f026d) (w 0x1d412742778236 0x386a127c3af06c6 0x23bc0bb81a30f36 0x24ba0bbca391262))) (q (q (w 0x142c27080e30262 0x604127824b02ee 0xc345c080dd04ee 0x1b8c1b183af0832) (w 0x5de00282ef13ba 0x32a432f857301d9 0x34d40bb87de81db 0x1400786a103b2)) (q (w 0x27f40658f5a82ef 0x9bc0bb83108497 0x3c2e185f90e62 0x142c51e424f800a) (w 0x14127827b9456 0x93e077826d0452 0x46600281190f55 0x37ec2f8865b1291)))))))) (q (q (q (q (q (q (q (w 0x70c5c780cb0416 0x1408c827a8387 0x33dc12782290233 0x2524037424f800a) (w 0x2a6455682b50d16 0xd8440a8fc31abe 0x143718f1101d2 0x143038a2080df)) (q (w 0x38c098427b849e 0x27743718db909c2 0x13c404c4131800a 0x3b4c2da80a7115a) (w 0x2ebc0988a2f0122 0x1bc7f281c9079e 0x3c7f085c30bf2 0x288c50f8fe3144e))) (q (q (w 0x1be00286070d0e 0x47c32783c70265 0x3f94048c099022a 0x27845cc81d3005e) (w 0x288c50f806f0422 0x9ec0078fe11fc6 0x93c303868701de 0x93c3438e83000a)) (q (w 0x142c4e4406f800a 0x277410a80a7938e 0x2cea077c00506ba 0x1ed44ee868d016a) (w 0x20a41d780cb05de 0x14371870d117a 0x76464f83d28263 0x3c1d882e10f2a)))) (q (q (q (w 0x27020ecc35d000a 0x24ea10ac9d90096 0x1420d83b3079e 0x112c688424f93ba) (w 0x9f449b427b8c86 0x4841d183b30666 0x9f420d81e284fb 0x14f4371870d13ba)) (q (w 0x78a13ec005001e 0x2a7413e89cf02ca 0x22f445988290f6a 0x298c03786e30e1a) (w 0x14007853d0216 0x21ec03d8b6684fb 0x55406740998132 0x89409083cf141e))) (q (q (w 0x9ea067c005001e 0x332067c0cf03a6 0x160c1344225803e 0x3bc1274269898a) (w 0x1437b86e30e1a 0x2704398817681df 0x5de2e1861713de 0x2ab414880ed0315)) (q (w 0x1c3445e88b10f6a 0x1bdc0c2871b0dc6 0x275449d83bf000a 0x5dc0ec83cf14de) (w 0x27408c873301de 0xe7a076ca4700de 0x10441e9834100e6 0xb843ca804b03a6))))) (q (q (q (q (w 0x9f44f486210762 0x14523800f14ce 0x9dc125894080e7 0xd8c6da80dd01c6) (w 0x22f44fa88290f6a 0x1ccc38681d91486 0x42408c820105de 0x1cc04e80ed1a6a)) (q (w 0x143718a47001e 0x9ba039c06f13ba 0xebc0e1409d819e 0x1ed455683ff013a) (w 0x22f4458883f1052 0x1bdc00786e30e1a 0x2762e18617000a 0x32a076c7df0009))) (q (q (w 0x37c498823b077e 0xbc1b78c8d0816 0x1ed441482ef13ba 0x1bdc371870d117a) (w 0x2443d7402f800a 0x3b40e983cf005e 0x1434380cf04de 0x9b404e80ec805f)) (q (w 0x37e03780730d0e 0xdac0658dfb1715 0x24fc2f283bf06b2 0x74c04883cf123a) (w 0x31406c80df0096 0x20a43da8aad005e 0x9bc38688bd1162 0x185c06785c3013a)))) (q (q (q (w 0x1cc343806f0dc6 0x1437b826d001e 0x310431680fe805f 0x273c0908d711a22) (w 0x28da037c1d30122 0x1c6c48a806f052e 0x12c0e98a6b0122 0x14017827d13d2)) (q (w 0x14007831104da 0x9a4161402f8452 0x2714002406f8efa 0xd3c1864073805e) (w 0x27600286e30616 0x20d40268a990169 0x1e46198b5d1c42 0x1b8c0d683611652))) (q (q (w 0x1437e82ef13ba 0x71c048404d875e 0x174c546807280f3 0xec5a54073800a) (w 0x1438d86e30756 0x204201dc36305de 0x262c0e080d10f5a 0x1c6c4ee86e30766)) (q (w 0x22f441f8363000a 0xecc51488b3153a 0x1b8c1b1873b08ea 0x2a74002871b06f2) (w 0xf447e540919166 0x2d604e8a3d0f12 0x30e41e888770b79 0x2d42858a2b0f12)))))) (q (q (q (q (q (w 0x1ebc0e487ab0aae 0x1ed4458822907b6 0x4c4177808f005e 0xebc0658e4509ca) (w 0x1b8c38688bd1052 0x1cc136800f0a7a 0x5b451140b5800a 0x16f42e38fc4818b)) (q (w 0x27344ea8ee107a2 0x16d42578490819f 0x1f1c419855f0436 0x19747b7885d0e12) (w 0x241c2ab81c9019e 0x22f441f868d0766 0x22c455683ff005e 0x3c29e86e30e1a))) (q (q (w 0x273400284e500e6 0xf4407540cf84da 0xe8c3778ee101a3 0x46c0de85810566) (w 0x27644e680cf1252 0x1b8c38688b1016a 0x14039800f0a7a 0x9b4272808f005e)) (q (w 0x87205ac0050fbe 0x3c18840cf8a16 0x2d600280b501bf 0x46c2c083a30ab1) (w 0x14a44948ed504be 0x148404884750932 0xde44e489cd110e 0x27740b28363093e)))) (q (q (q (w 0x2a7445e87b51052 0x1c344588aad1166 0x1cc007853d0dc6 0x9b4272802f000a) (w 0xc1c04787df0e36 0x1c344598a9d016a 0x1cc007853d0dc6 0x20fc2d740ed800a)) (q (w 0x36d4071882906c6 0x1b8c38688bd0f6a 0x14039800f0a7a 0x16041d1815e81c7) (w 0x38c0c185490236 0x36d411580dd0392 0x4240c481951e22 0xbc05a80ed1486))) (q (q (w 0x22f441487b5011e 0x14f427286e30e1a 0x14039826d001e 0x18040628a2e816b) (w 0x1394047802f0bf6 0x31600280b504da 0x3a4014879f0a1d 0x2f6c10c81031c42)) (q (w 0xd8444187d7033e 0x14f44ee86e3018a 0xebc1778073001e 0x1394047802f0c02) (w 0xa600280b504da 0x288c497878901a1 0x18040148a2f1d06 0x1cc002808f005e))))) (q (q (q (q (w 0x2dbc05a826d09ca 0x3f9c05a8073000a 0xa605a800500e6 0x378c65487b70139) (w 0xbbc1b182190baa 0x208402680bf075e 0x14f427286e3008a 0x14039826d001e)) (q (w 0x1160148733016a 0x14a467381351fdd 0x1f426781dd0076 0xabc0ef81a311da) (w 0x288c0e48a1f1b6e 0x1cc4ee8b951d06 0x18042fd83630bf2 0x9b42728005005e))) (q (q (w 0x20d42ea81ca809b 0x14f402688511106 0xd8c0028073001e 0x9b4272802f075e) (w 0x1504297825e809b 0x193c001803b11b6 0x14f44ee814d143e 0xbc1d78005001e)) (q (w 0x18c40c98a2709ca 0x16040de80731302 0x9b4497811b1446 0x2e5414b8a1e8007) (w 0x18c479d80030077 0x260408d81bd0b02 0x12ec0268a23125e 0x1cc022802f0c02)))) (q (q (q (w 0x14136800f09ca 0xa438d80b50bf2 0x2d4002807316de 0x2d403980051fce) (w 0x3c03980b51fd2 0x1e41364003800a 0x244c025891c8053 0x3c8c1708412808b)) (q (w 0xfbc52f8a8103a6 0x296c3c5819c809b 0xc3c0f5804d0096 0x7b42f280e906a2) (w 0xbbc3da83ef0f4a 0x1c3445e84e5005e 0x1cc007853d0dc6 0x9b40148045000a))) (q (q (w 0x18c45eb864e809b 0x379408d85811572 0x1cc52f893f1302 0x8a203ccac104da) (w 0x9b402680790096 0xdbc01487ae809b 0x15cc31581031c9e 0x390411b83270196)) (q (w 0x2a743da89dd077e 0x22f441482ef1166 0x14f438d86e30e1a 0x1e60028073001e) (w 0x18c40188bd701fd 0x379408d85811572 0x1cc47f89131302 0x1f60148ac104da))))))) (q (q (q (q (q (q (w 0x1f464680dd0731 0x1e4560826d000a 0x1c3445e87b5009a 0x1cc007853d0dc6) (w 0x35c14e404d800a 0x17ec5158073000a 0xbc026860107de 0x1e613684e5000a)) (q (w 0x180401480730075 0x1394002802f009a 0xc4403c871b04da 0xc002800f011e) (w 0x12001c005014e 0x5ac52d40298d1a 0x23cc7858a010446 0x7240e2813b0766))) (q (q (w 0x2640cd85a51622 0x3c29e84e50dc6 0xc090800500e6 0x5ea01dc08f04da) (w 0x13613680030242 0x144f3868d1225 0x21d43aa8d9080f3 0x1884089885480fb)) (q (w 0x1f41b280ff007a 0x4ec6158073009a 0xf613680030242 0x484039862d0c9d) (w 0xf4026c26d0006 0xf6047803b00f2 0xff446e82c51231 0x1f7c00286e30052)))) (q (q (q (w 0x134688819b007a 0xc090800502aa 0x23c01d807904da 0x37440b89708077) (w 0x1b8c688813b0336 0x484039800f0a7a 0xf6002826d0006 0xf203cc08f0451)) (q (w 0x3b541b0870d15f2 0x1e40268d111586 0x1cc007853d0dc6 0x9b40018121000a) (w 0x26201dc03b011e 0x23c0ca807d8392 0xc13684e5000a 0xc04327803c8133))) (q (q (w 0x1c3445e87b50006 0x1cc007853d0dc6 0x23f201ec361000a 0x394c0d4819502aa) (w 0xf419983a312e2 0x20fc04c822b06c2 0xec0c4870d117a 0x1cc007853d0dc6)) (q (w 0x9b40018121000a 0x180403e8a228077 0x1394002808f005e 0xf601d800304da) (w 0x14047843f005d 0x1f601d826d09ca 0x67c12d81df145d 0x2661b089dd0766))))) (q (q (q (q (w 0x287c04c8d570855 0x10d45ca804d0226 0xbc30085fb1fce 0x1cc002807d0b36) (w 0x9b4001832109ca 0x10a401e803b0bf2 0xc19080050076 0x134688402f84da)) (q (w 0xbc001826d03a6 0xbcc48a400380f2 0xbe00189071212 0x3e6201dc7630305) (w 0xfa201ec0030562 0xcd41998729044e 0x231a026c40d0e9e 0x144ee86e3007a))) (q (q (w 0x245a039c0031d9a 0x39143c08929057e 0x1f600280030dc6 0x1f453d803b0211) (w 0x46c4148133003e 0x369445e8101022a 0x1b8c69a870d0272 0x14007800313ba)) (q (w 0xee03c81c902c2 0x724673874d0035 0x1224365836c80fb 0x5c27b825d04c2) (w 0x38dc29180591f2e 0x5e403e807f0026 0x1eac2ab8deb02fa 0xc002835106c6)))) (q (q (q (w 0x1f60e481371856 0x276497850b1261 0x2d64768f391455 0x142c4778f391479) (w 0x225c3d58557016a 0xf41d98ac70122 0x4340e4807d013a 0x22f441f84e50642)) (q (w 0xc37186f70e1a 0x1e401d8121000a 0x37ac2ab87aa80fb 0x724002835106c6) (w 0x6c2648796816b 0x1c2c5fa85b70b6a 0x16044c08005001e 0x23ec1d187e2817f))) (q (q (w 0x14a42aa8b970af6 0x1400186e3017e 0x26040908c2b0392 0x37ac3a2812a818b) (w 0x3142ab80411ad2 0x12fc0998433016a 0x26042c08d7700b2 0x22cc41f8a9d00fa)) (q (w 0x1c2c37b870d117a 0x48409b80050dc6 0xee03c81c90076 0xee01d80df0009) (w 0x276449f88a111f5 0x10600180050dc6 0x27743b1891711cd 0x1b8c37b870d117a)))))) (q (q (q (q (q (w 0x7c404e80050006 0x23843c48c850486 0x38cc2bb80170082 0x72409e806700e2) (w 0xd44402811f1c6e 0x13941ff808b00e6 0x3b34099804313ba 0x1ed44588aad107e)) (q (w 0x1b8c37b870d117a 0x3c407b80050006 0x1b1c03c803b01ba 0xec07b80790392) (w 0x290c06780048083 0x106002800f0082 0x1f540b78d9b017d 0x2b3c00b81930aaa))) (q (q (w 0x30ac221805d1c4e 0x47c02089810b02 0x3c407b81331c6e 0x5e03c81c90076) (w 0xf401480911239 0x1c3445e883f117e 0xee00286e30dee 0x23fc49f87bb1261)) (q (w 0xffc45980170076 0x1bdc38688b1155a 0xee00284e50dc6 0x3c4c0f888090271) (w 0xecc4838ca30ec6 0x1ed441f89dd0052 0x1b8c37b870d117a 0x24a201ec0050006)))) (q (q (q (w 0x1437b88ff0262 0xf43f589068083 0x20a402080290766 0x22c455683ff117a) (w 0x1437186f70e1a 0x17ac2f48afa807b 0x6c12e83390412 0x15f46ba815b068e)) (q (w 0x12fc18084d90a3e 0x1dc0388133183a 0x4846158003026e 0x15f46e386da8083) (w 0x307425f830109b2 0x59c2548e8e8087 0x3fc01b8bd30172 0xc7c66586f10086))) (q (q (w 0x30ac2f788b1155a 0x3c4c46e80410242 0x22f441f83b31946 0x1b8c37b870d0052) (w 0x2bea01bc0050006 0x17ac00d8c110412 0x283c2be8333187e 0x12fc0fa830109b2)) (q (w 0xc40388133183a 0x30ac002800f0006 0x237402080370242 0xa41d98ca31e26) (w 0x1bdc38688bd107e 0xec00280030dc6 0x139403c8017007a 0x3c1888005013a))))) (q (q (q (q (w 0x2e5c3d54029800a 0x22fc61580bf0a52 0xa40de811b002e 0x1c344598a9d00f2) (w 0xde00286e30dee 0x30c00086c10fed 0x6e47668b3b139e 0xd84098813300e6)) (q (w 0x3104017805901ba 0x27741e78ab90272 0x10bc0de811b002e 0x20fc03c80291302) (w 0x21fc45e87b51052 0x1c344588aad07fe 0x139400186e30dee 0x387c6d4402f800a))) (q (q (w 0x18cc0448e810c82 0xc09b85230042 0x46c61584bf037a 0xee2c08d870db2) (w 0x65c67e84a517c9 0xf625f86331d02 0x17bc0b980a30a99 0x3fc018803d0ade)) (q (w 0x30ac36c803b1996 0xdc01784bf1b0e 0x6f408d8981002e 0xc4403c80290b02) (w 0x1200bc005001e 0xa014c0170d06 0xbe090813700fe 0x5e00b802913c5)))) (q (q (q (w 0x101471980f1042d 0x160455c81391882 0xd6444640298236 0xa3c08185d10e46) (w 0xbbc1df832f064e 0x22f441488b313ba 0xc37186f70e1a 0x18345db4031800a)) (q (w 0x28ba01bc003000a 0x8744e381db04a6 0x183401b8cb718aa 0xc00286030c12) (w 0x14c0174037802e 0x7245c8855508be 0x287c2648099121a 0x288c61581db0036))) (q (q (w 0x484304892f011e 0x32dc398860d043a 0x31542fc85c3085a 0xdc00b8003000a) (w 0x1b2c53e8302805f 0x288c2c08d7704ce 0xbc5b2801b011e 0x183465b8c550e62)) (q (w 0x4840028003002e 0x5c30689e1006e 0x24d200bc003000a 0x65452a89cd002a) (w 0x92200ac003000a 0x22c443f88bd1052 0x1400186e30e1a 0x1eec48a402f8cba))))))))) (q (q (q (q (q (q (q (q (w 0x5201bca6b146e 0x5c096804b011e 0x34d438688bd1052 0x1400186e3001e) (w 0x297c030885e8077 0x46c001808f14d6 0x179201ec0170376 0x28d402281bf173a)) (q (w 0x217c1d1814f011e 0x12c0dd811b0f6a 0x22f4414803d0f16 0x1400186e30e1a) (w 0xf402580e5002e 0x1c3445e8829002e 0x34d401d80050dc6 0x27201dc005001e))) (q (q (w 0xec401b885f077e 0x22cc00b808f002a 0x34d438688bd1052 0x1400186e3001e) (w 0x188a00ac03b0e66 0x8cc00d868908d2 0xacc40885910b16 0x159c2ef83a3076e)) (q (w 0x2774371821310be 0x1427488b1155a 0x20a400184650f6a 0x6ec08d871b117a) (w 0x11a40e7403d802e 0x16040f08d51146a 0xedc15988110abe 0x84c42f85df0746)))) (q (q (q (w 0x22cc54e89dd0dc6 0x1427488b1155a 0x20a400184650f6a 0x5c0dd811b117a) (w 0x29541d880368083 0x22cc00b808f0082 0xec00a87330d0e 0x1b8c0078d350e1a)) (q (w 0x16040824015800a 0xde00b81bb0566 0x217c0c181010746 0x29ec53680090656) (w 0x139401d84e9002a 0x1c3445e87b51052 0xc371800f1a6a 0xbc5e44015800a))) (q (q (w 0x1c3445e882910be 0xee00280030dc6 0x2a04025808f14b5 0x1a021c017005e) (w 0x10c5128a6b0096 0x140078d35002e 0x3d8c51b4043802a 0x40c1a58689135e)) (q (w 0xcbc24285730ada 0x298c53383bf152a 0x2a744ee803b126e 0xbbc4588aad1166) (w 0x13a44148465002a 0x34d438688bd0f6a 0x1400186e3001e 0xf402040158086))))) (q (q (q (q (w 0x14371870d005e 0x34d4021801519ee 0x7e200ac005001e 0x139400484e90a1a) (w 0x29ec3da801707de 0xc002800f1462 0x2401b81828013 0xcac42f81010746)) (q (w 0x22f4414801514da 0x1b8c0078d350e1a 0x1a004c0050006 0x1400b83ef042a) (w 0x241a003c009138e 0x23c3dd89cd0762 0x1c3445980171392 0x14371800f1a6a))) (q (q (w 0x1c11f89d5002b 0x1400789db1252 0xbe00489cf13a2 0x27542c0804710c9) (w 0x1c0478015139a 0x34d438688b1155a 0x1400789db0dc6 0x6ec08d8009139e)) (q (w 0x3362003c017005e 0x12c3d54009887a 0x23c00b80050452 0xc41d887ae802b) (w 0x3c5218a39147a 0x28aa017c017000a 0x1eec28587af0762 0x5c002809d005e)))) (q (q (q (w 0x8a4371870d1166 0x3c69a808f002a 0x89415d402f800a 0x15b40a884850c2a) (w 0xc41df855f0ae6 0x28e450f893110de 0x22f441489dd1486 0x22c455688b3153a)) (q (w 0x1b8c38688b91146 0x5439980070006 0x140078d35011e 0x6a018c02f0d0e) (w 0x1bec6158b911672 0x82c080865b0c2a 0x2e2c2428ca90abe 0x142c10e83bf1c82))) (q (q (w 0x20a4272809d0f5e 0x1c4588aad117a 0xbc343808f0452 0x22cc00a80310f76) (w 0x1b8c0078d350e1a 0xf3c03c4015800a 0x1e1378015000e 0xf2c4d9830100a9)) (q (w 0x25405e40158376 0x10f416c8bff0036 0x30740fa8125141e 0x190c03f81330bde) (w 0x74c6158c41027a 0x48400b800300f2 0x1c0908015000e 0xec45db4007802e)))))) (q (q (q (q (q (w 0x28bc38d8297121a 0x5c65b8c550106 0x1c3068a1f043a 0x73200ac0050006) (w 0x182450f80150a12 0x5c1f780070c1a 0x4ca001c0050006 0xc136400580e2)) (q (w 0x1e2af802a8007 0x11ec1d7821302b1 0x243448c8907122a 0xc2f140159f3a) (w 0x26ec08086ee802f 0xbe32e83af1162 0xc61d7865d116d 0xde001837f12b1))) (q (q (w 0x226201dcc5f0b91 0x2a64768403d8cba 0x25f40368d0c8083 0x2892021c2c10c16) (w 0xc37a821d0b62 0x11e2178cc8808b 0x12e099807b0541 0x87c0c68317024d)) (q (w 0x1d41288129115e 0x8840c640538006 0x12c03d81fb0252 0xc0b480530266) (w 0x1c340038a2880a7 0xaa003c3af0c06 0xebc30182131d36 0x11617380448057)))) (q (q (q (w 0x177201ec5ff0079 0x1b0401185e10872 0x21fc3ff832516b6 0x20e408381031532) (w 0x383c6a18d0f106a 0x1c1c16081a7075a 0x4a2011c5ff0426 0xb2c0c64055843e)) (q (w 0x384c0258c5f00ea 0x1bd40b486210292 0xea02cc00303fa 0x94437a827504f2) (w 0x1d2201dc00303fa 0x39cc74c405d89fa 0x3694691813280c3 0x1c600180f9038a))) (q (q (w 0x186030840f1479 0x642039c38f0629 0xc63858da10062 0x1cfa03bca1f065a) (w 0x23bc4988393022e 0x6bc0d3890f15fe 0x6c443c8077035a 0xc450f40778006)) (q (w 0x1e60c88e988063 0x343c41a844d0081 0x84c38383ad1c1e 0x1b6441a84508083) (w 0x34bc08d8aab09ea 0x140c51980411262 0xb042fe8a430dea 0xc450f80790006))))) (q (q (q (q (w 0x1dc3858da10362 0x24c2018ce9900c2 0x69c57f88ef0222 0x6c401881ad035e) (w 0xc03086871d32 0xc37a80728063 0xebc10987088083 0x3e40d981a480e7)) (q (w 0x20d403980c680ef 0x6447ce82c107f2 0x1843438c43075e 0x311a03dce990062) (w 0xd4a03bc00300ee 0xc474c887900f6 0x1d4c3cc8c0280f7 0xc1f786870b36))) (q (q (w 0x2d6c149824080fb 0x13d441a87fb07f2 0x84c4978d310236 0x3e745138a250046) (w 0x1d2400182c10d0e 0x1f43858a3109fa 0x14dc3728a910e66 0x1ec03c8c430a0e)) (q (w 0xc40308e991386 0x6846e483c88047 0x1e600183ef0b36 0x1e403b8015123d) (w 0x310c0c88dd1080e 0x6b403086871d32 0x7f404d8040802b 0x543a440778006)))) (q (q (q (w 0x3a6438588791a8a 0x68200ac0230062 0x17c1d081271fb2 0x4a41ee829900b6) (w 0x12c03a82510076 0x7f404d807702d2 0x3a640cd8c430dea 0x38cc03f403b8006)) (q (w 0x2aac09e8c410042 0x1e43cc811b0b26 0x1a1c2cd8713080e 0xec02e819b07de) (w 0xfbc74c870b0dea 0x54399802300c2 0x19200ac0030062 0x3a6400a80310a0e))) (q (q (w 0x1c5194015969e 0x315c301870d09d6 0x1c1c436846d10f2 0xc00689e3041e) (w 0x1804273850e800f 0x25c45f985ad10c2 0x14cc2a381a9101a 0x2ac3dc88ef0cce)) (q (w 0x4a415782e30416 0x1d438d834904a2 0x5a4025887918ae 0x1bd40fe862100b2) (w 0x1c1c2e98a391386 0x344f1820f075e 0x5451a8007121e 0x3fb423340238006))))))) (q (q (q (q (q (q (w 0xebc38386df0c3a 0x253465140318c06 0x248404e810111de 0x1414523898109f2) (w 0xc443c8789143e 0x3a1c31b855f085e 0x243c01182130c06 0x270c10783af000e)) (q (w 0x278c00a8a351472 0x1e0018707001a 0x2ea40d481f711dd 0x243c1a486390e36) (w 0x11b42e4887918ae 0x278c37a81fd00b2 0x308451f820f001a 0x8e0018015146a))) (q (q (w 0xdc09386711061 0xc06a88790f12 0x8346408b728063 0xa2c44d817d100a) (w 0xd441ab8367117a 0x1c7c514870d092a 0x1bd450f860d046e 0x3c69a8a391386)) (q (w 0x344f1820f075e 0x28f451b86130b86 0x5451a81c90dbe 0x1f6a01dc00301f2) (w 0x15542a7801b0e62 0x28dc00a8a350076 0xf7c38f403b947a 0x8c018803b0692)))) (q (q (q (w 0xebc51b85c30c26 0x308451f820f000e 0x28f451a800d13c6 0xc00a89c31472) (w 0x8e001831a800f 0xc5201dc0030639 0xc07d405b8006 0x18600182fc80bb)) (q (w 0xbe2032c0030de9 0xc17d40778006 0x1ee001837c80f3 0x81a03ec0030405) (w 0xc1c940838006 0x22e0018afe8113 0x2a3a047c0031765 0xc0ab40918006))) (q (q (w 0x266001818c812b 0x2fc204dc00318f9 0xc63040a38006 0x2e60018cc4816b) (w 0xdd205fc00304ad 0xc71740c38006 0x31e001886c818b 0x2c22065c0030f81)) (q (w 0xc74e40d18006 0x3760018b0e81af 0xef206fc0030769 0xc65d40e38006) (w 0x3a6001842281cb 0x792076c00303d1 0xc00c40ef8006 0x3c600189aa8033))))) (q (q (q (q (w 0x22d207bc0030d45 0xc74b40fb8006 0x416001842081ff 0x372206ac00301a9) (w 0xc07c41078006 0x42600185d881f3 0x7f2086c0031d81 0xc00641118006)) (q (w 0x34e00180d2801b 0x6aa00ec0030039 0xc1c241138006 0x4660018168822f) (w 0x1d2a092c00308d9 0xc313412b8006 0x3ce00180f2825b 0x1202098c0030fe5))) (q (q (w 0xc0a5413b8006 0x3d600180f48293 0x1dc2028c00300a1 0xc163414b8006) (w 0x53e00183c0829b 0x152001c00304c9 0x104025809900ea 0x15608880650232)) (q (w 0x16401fc03f14fd 0x16600388790322 0x21e400a80c70451 0x180c015870c818f) (w 0x2eb2015c7070dc2 0x1e246c781d1099e 0x31642178b2082a3 0x40436083511992)))) (q (q (q (w 0x20ec191832507e2 0x1fec3ce8a9910fe 0x23e415f806d0482 0x24f4302819f02a2) (w 0x3ac015891b145a 0xebc114878907a2 0x31c10987070ba6 0x1c6a28a471b1e)) (q (w 0x31e02c8879002a 0x24ac1df8e9b0811 0x180c1e8870d01d6 0x27c44f38f230dc2) (w 0x345238d8f018e 0x21e438385d3002a 0x16410980071a8a 0xac6b58a7e818f))) (q (q (w 0x296c526859713de 0x21e400a8059018e 0x2a1a02cc0071a8a 0x291c6c78149019e) (w 0x16400388791a8a 0x2a0c6c08a7e818f 0x1640638a5b0402 0xc6464d4059802a)) (q (w 0x1d4094805f00c6 0x44403281190096 0x17c7a08a4680bf 0x1e401182290e6e) (w 0x12c03a8251090e 0x174c00a80650232 0x8e00386210222 0x12025c0150451)))))) (q (q (q (q (q (w 0x1607c8137083a 0x33a023c0471301 0x17e00686830056 0x302031c1a30479) (w 0x20c046810d05a2 0x1940a08005070e 0x1eb4154407981f2 0x235417a883f153a)) (q (w 0x2a545bb835111b6 0x13e47a7855f02fa 0xab431880b3014a 0x54c09b812705a2) (w 0x31408a8231029a 0x133c03c801300c2 0x5fc1f3806311f2 0x1c6c3a98a2d0dca))) (q (q (w 0x3461089f1075e 0x2e1a009c0f90392 0x1fec01d8a9905da 0xafc2da824102e2) (w 0x23e43e682590106 0xf940c9806700fe 0x18c409b80050a46 0x260408d85810172)) (q (w 0x72407c8013127a 0x30844f8873300ca 0x11a009c753001a 0x1b04461893d10fe) (w 0x34845a58b97033e 0x4c48d854506d2 0x1c6c44c865b0cd2 0x27c410986e50ba6)))) (q (q (q (w 0x17c5168605001a 0xda469540139842 0xe8c15f81a900da 0x163c2ca88f91236) (w 0x2a1c3be8c290afe 0x27c451686050026 0x1ccc2e98c2100be 0x2b82009c00d0426)) (q (w 0x8d43d0846f19f2 0x13c3e78f631016 0x1eb40ba86c305ea 0x2ab42eb8b870646) (w 0x20a44028857153a 0x33943348667107e 0x11c445e88b31162 0x248c386871b075e))) (q (q (w 0x180c2ef8501110a 0x1b94383870b001e 0x308479f40478426 0x34023804f8e92) (w 0x8c02580131386 0xfa009c00700b2 0x8e00980070322 0x3c023802b1505)) (q (w 0x343a015c00d13de 0x3f447b893b0346 0x4b4038802900ce 0x11e00689ef0392) (w 0x42449d8d9d0265 0x2bac0da8c85033e 0x11c48c854506d2 0x296c6c084071f3a))))) (q (q (q (q (w 0x540328f55075e 0x2932023c00d13de 0xac53f8047004e 0x16400980230426) (w 0x4e00389c30ba6 0x8e00a803103c5 0x29b404282af15d5 0x1040a58bbf122a)) (q (w 0x1ccc0888621024a 0xd9c1264027801a 0x1c7c514823706ae 0x3941a88df28057) (w 0xc0c23f84830f5e 0x6c57580ab04e6 0x8dc00b860d0472 0x17c4798865b024e))) (q (q (w 0xebc38d80650416 0x1cc430980d50b86 0xac142822c8063 0x196c31585f11082) (w 0x6a015c9c3046e 0x317404981331a3e 0x72450480bd1ab6 0x1cac0914047899e)) (q (w 0x23b402381810b02 0x16607c82af057e 0x30ac07b86470035 0x2fcc13981010cb6) (w 0x1cc41d7800f1a6a 0xc0c23f874c80bf 0xb4400b807b0036 0x24bc0d188ed008e)))) (q (q (q (w 0x184c2e180650302 0x215200bc0f90e62 0x16045b281230106 0x19e39886130236) (w 0x170c02c801700bd 0x5e03387310c26 0x151402cc19f1a41 0x24bc00b8cb3121a)) (q (w 0xc4015860d00ce 0xebc67085c30c26 0x34d437287330e36 0x12c011800f004e) (w 0x1200bc0070026 0x2e241688c6301b6 0x23f478984cf008e 0xeb430e88a10456))) (q (q (w 0x8740c181810c1a 0x170c309873100ce 0x1b9401380170216 0x3c69a80130046) (w 0x34341804b000e 0x1c2808a47000e 0x15141b48058802f 0xe1c7f840278dca)) (q (w 0x1a742da402b8266 0x342442a812f1876 0x184c03280831722 0x1cc479981c900ce) (w 0x136429240319842 0xc40158061018a 0x9c48d81c901f2 0x19c037893d150e)))))))) (q (q (q (w 0x29a44f885c30c26 0x3439980651842 0x4c0038023009e 0x10200bc0170096) (w 0x7fc30b80530e8a 0x1852011c0650222 0x3e4480874d026a 0x1c646f4402799ce)) (q (w 0x157c2bb8be10036 0x1cf2015c54d00ca 0xc630a801f019a 0x5c5338c43007d) (w 0xea003c0070026 0x29c4eb40138106 0x27344ea8c21002f 0xa9a003c007002a))) (q (q (w 0x1a443908271091a 0xf441a889d1406 0xebc039865d0a32 0x23ba01fc60b0582) (w 0x1aac723810102aa 0x236c46c88291146 0x287c017870d12fe 0x1a1c51b8e8318b6)) (q (w 0xebc003804b0e06 0x8c020c191147e 0x11e43c804b01b2 0x165c285802f13c1) (w 0x21e4741870d0096 0x1b8438180070d0e 0x8c0238ce1008e 0x2f90f2))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,14429962423),(2,720662262109585553),(3,1491056),(4,127008023109791),(6,193),(7,2089081),(8,9408979020254495383767),(9,1098981675118002309),(10,1491041),(11,16644489270),(12,1892535),(13,14631420108),(14,12281454625),(16,116008275812489),(17,139103724552232),(18,299617157098853695484477120517),(19,4868350301184745636526951700340881),(20,1013428124397068445),(21,63475768805499880029666481645019930686),(22,126033025614159698469126149),(23,64986477991154478934843432),(24,297098988081055818630941607637491603586717917863288863),(25,17114726521),(27,140754468872379),(28,631424986422679044703336316969),(29,1098981675118133396),(30,38387896287281848531738665),(31,2576173062949459680340995293503529),(32,569517404549266058938541334568),(33,309519164669266573278878867473),(34,70620267907936097918511274307222954025),(36,16711606356),(37,1835190),(38,345768926576532494330823942288094509842567),(40,12214337590),(42,1139538264510087208),(45,12617810068),(46,1220741),(49,257513593465923039463133667345),(50,245),(52,3300654586387551407578436753094382396029157380),(56,10537287825),(58,9195020328),(59,1499315),(62,1417381),(63,648593671881523241),(65,1351813),(68,16980091037),(69,9999908892),(71,134153036554404),(72,12752183446),(74,12685000861),(75,68009641239055924328562821),(76,16980091054),(77,12282355862),(78,10604191774),(79,4868335443788174236634706569470088),(80,1035951623783301279),(81,11946590341),(84,314473646385417427662821318697),(85,314474553264276580078841200688),(86,1711436585126035516),(88,97019248719316160239206408),(90,15235055764),(91,69521536631053832595963934),(93,4422080338314117699579800034803847),(95,9445872513900143394990),(97,37480611392548597035008028),(100,76775054655261157344133270),(101,1499269),(102,14647012062339440762884),(104,16980041885),(105,52291945368091361784529041),(107,77380661434346623454306462),(108,123703380312128),(110,77380661434346622783094932),(111,140204712927391),(112,4237311747681774469810101278292298413587349508),(113,140204713124023),(114,9999810588),(116,1098983874476818580),(118,129757540360325),(119,1139534965170094213),(120,16711950408),(121,134153304989843),(122,1080967275199119473),(124,1286293),(125,9335065899184659005580),(127,12282282134),(130,13356163221),(131,968360241279148097),(132,15100682373),(133,126452293902438),(135,77077876473534114012848285),(136,1351720),(137,140202162446508),(139,14429905071),(140,16375906451),(142,12282159236),(145,1040453574142976132),(149,12617965608),(150,15100780680),(152,1458309),(153,9798992004),(157,138554573119528),(160,1116972981668618360),(161,136347495620681),(163,138546921832569),(164,140204713058519),(167,140202833797303),(170,123705125642280),(174,116010960257179),(177,35726045062631087805130783762785108000),(196,105561572974656),(200,2039848),(202,123153759019104),(204,139654687866944),(210,1080954631016841362),(216,16710795328),(234,7748766872051036544511620233420841),(243,8302030241950000717958),(246,68176164061248),(249,11437553318590417354774),(256,131949852041328),(258,117656200880214),(263,8456708180),(264,139094663954496),(270,8456708168),(273,100616522227752),(276,1835104),(277,85770363674652),(279,1035923583015108649),(283,4686036011203483729982),(290,70428415319082655842304150),(291,792724804889280552),(298,13872514559911377379369),(305,2031703),(309,136904298946775),(312,911220587149068666456068571181),(335,9445746393866841620625),(345,69521425950588288814538902),(349,539068416266718458408634578121970246172713),(370,8855301943827497320489),(373,623995533130283231988527112356),(383,824254400864444566),(393,100061397295158),(401,1396149973036613654),(407,93696104699460626541699079),(408,855784546460819496),(443,1117019159009239113),(448,9150553417502145052712),(449,1153045214563803169),(451,1117010915222388856),(456,9408979022453115904150),(459,16711860310),(477,9408970008107035582668),(494,12819341489),(496,139104932864040),(510,314473344264642967556124311583),(512,896316943107244164),(515,16711868563),(522,262470492295739760873408970758),(536,32702415033070910310111986987623380248706257633324),(541,12027736550504854511622),(554,15053020595190753755202),(568,38387859380282902230523945),(601,115457101795695841719599151),(621,38388006967746290788851729),(633,14362288213),(654,1040453574143369366),(656,1711436583985127484),(657,999917325514866823),(670,139653412757623),(681,140204444410039),(715,16980385985),(720,1121514516997365801),(736,27381252195),(778,1080990919061856388),(792,15436669071),(793,549710363109187388973622886534),(812,9002812817429047550013),(841,122060220711091),(855,314474553079813667132507963450),(863,314473344264683521396938883134),(917,968361340992364677),(932,14362280022),(954,8227819882754733834302),(959,594273787852494545017615015977),(983,10469974044),(993,3481873),(1005,1753209),(1007,12885893184),(1015,14020088513048594620445),(1020,140202833797267),(1025,299616552525263421529078882321),(1026,3547433),(1027,15385156547615750807578),(1029,1783483730447679532),(1031,1819512527466643500),(1032,1842030525603495980),(1039,933445177628180507861923258416),(1049,14093884494345342033979),(1055,3547457),(1057,3318087),(1059,3449161),(1060,3514697),(1067,3416405),(1084,2064508),(1085,100615448461398),(1087,3383655),(1093,119988322814690197361541124),(1098,123160135065756),(1099,11806425149670295044137),(1103,2535603292889062655211326757535792),(1105,3481969),(1108,124826092412252981700476978),(1141,1116993323036344440),(1163,314473344264642967556124303377),(1171,140203169374423),(1190,11843354688055209811990),(1198,472929669367012683675196686368),(1208,299617157098853693286393544736),(1210,63478344906699133715565043604680835127),(1216,123709488152735),(1249,1491011),(1281,111225344864159681416273961),(1300,4686036011203080994878),(1315,1753174),(1317,11806479219254303899693),(1349,11806208974138932191261),(1352,37783212016539602115731488),(1355,138555176222816),(1356,3383607),(1358,3416445),(1365,140202162667679),(1366,3383679),(1370,130300450308180),(1371,37783285587324972227100694),(1375,309519165960660268822827368477),(1390,14093884496543291547703),(1396,139646433157205),(1397,38388006841624609830600733),(1418,4686036011203685048382),(1424,138003139313814),(1449,2040040),(1452,12885696576),(1458,120410952949910),(1475,11437553318590417354790),(1476,936835043887792261),(1480,1013422626704695429),(1544,1144019871287582878),(1554,2097401),(1557,123709756727446),(1562,136904834941000),(1569,2040039),(1578,126451958226985),(1579,16912425077),(1581,1080990362929848404),(1596,77380107905922524633079953),(1607,1080982120351064196),(1617,11806208975237504294929),(1620,14093884498194169970750),(1621,9297978754048064987190),(1635,139103657705574),(1639,136347495702613),(1652,14020088509750529499195),(1653,314473344264642967556124303389),(1690,139650191532151),(1698,8322211925),(1706,15089999660526313381934),(1708,11437445232199360462895),(1717,16980582625),(1719,16644751444),(1723,123709488251039),(1724,16711950529),(1728,17114800353),(1743,14093884491596093440062),(1744,8053899348),(1746,10738630791),(1758,446504633550722663928413208842008329781254),(1770,314474553190377013793318502429),(1772,1080987620459790493),(1792,14093884498192558989367),(1812,122060220457095),(1819,123709488226439),(1825,8302034746649542385821),(1827,111225344864159680946511889),(1844,16913186940),(1857,131956831363177),(1861,4503234731599910820776388678795406),(1863,122060220711095),(1892,123705862897680),(1895,140202162569375),(1897,1139532208202645532),(1906,111225344855152482161532969),(1945,9150598491985956544632),(1971,136351656353846),(2014,1139534415614607388),(2037,8855473088856117289024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613318 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1a4c08f81310265 0x1ae42ed842f09f2 0x19746cf87590abe 0x552023c87f155a) (w 0x391c47c8109070e 0x28b42fc8047113a 0x1940c880550232 0x29a4003865d0222)) (q (w 0x27c41d7802307c2 0x21e42cb802f07c2 0x2c52011c04b0e06 0x3e402d402f875e) (w 0x1fbc4ba891506a2 0x22c441f8a9d155a 0xbc38688bd1166 0x44438180070082))) (q (q (w 0x343ef86df0e36 0x8c00386871d06 0x246c03888f8805f 0x230c44e87ef1c8e) (w 0xebc32e8377008e 0x28fc4f88a69145a 0x19400681910232 0xbc38d81110e06)) (q (w 0x1ccc09d8023000e 0x8e00386870046 0xbe51b8c5b08e1 0x1c3445c850b0089) (w 0x1c0c343802f0dc2 0x8c00386090e16 0x12c43c85970fbe 0x1060788a2c805f)))) (q (q (q (w 0x102022cd6b14d1 0x12c00389c3007e 0x35ac4f840478046 0x21e42cb8045008e) (w 0x2a12017c02f0096 0x2d940774045952e 0x46c2c080090246 0x9c47640478b86)) (q (w 0x33ac401890d1da6 0xd440cd8047125e 0x22f441f889707f2 0x5450f86e10e1a) (w 0xebc343804b0e06 0x8c00386090582 0x328c0d180b0809f 0x14e160806d0982))) (q (q (w 0x204029802711dd 0x3ef40e4808902fa 0x142c343808b0f5e 0x185428e80ee80ab) (w 0x40456e8c2b0abe 0x1ab441a894d155a 0x1540cf8ceb07f2 0xb041d786870b86)) (q (w 0x8c003804b0c12 0x13e0178879009e 0x12c01780470139 0x23e2027c879009e) (w 0x3ec0408053004e 0x72407c85570112 0x201a029cc430d0e 0x1ac2294055828a))))) (q (q (q (q (w 0x33421d84b7084e 0x1c840f9832f08aa 0x16630587030d7a 0x16456e855f0061) (w 0x203c408880b1086 0x174c27287030d0e 0x21c0164031875e 0x105407381ef00d6)) (q (w 0xcbc15d8103019a 0x1c0c35e872103e6 0x228c41a8a99106e 0xebc0cf83f91076) (w 0xbdc445402d8582 0x7c06681f30646 0x157c2b686150576 0x1a1c018802d15ba))) (q (q (w 0x211c41a8aad1532 0xfe441d88a31072 0xb616083af033e 0x182c25886631405) (w 0x12cc35e8b868063 0x2a641d78703041a 0xd5402a4059955a 0x228c0188059005a)) (q (w 0xfe441a88371076 0x24f4029891b033e 0x28fc5398a2d008e 0x310c4e18879009e) (w 0xb041d7804b005e 0x28ba016c023000e 0x142c0f640318422 0xc600a802d0062)))) (q (q (q (w 0xc4022859713e1 0x540178c43005a 0x4c30a402d8096 0x1a1c512806501ca) (w 0x4e1a8855f000e 0x403580251b79 0xbb417b801300d2 0x3b9435785171152)) (q (w 0x35541c188450b82 0x292c1fc836906ae 0x201442488a3112e 0x18ac332855f107e) (w 0x22c445d88b9103e 0x8dc3cb8a29117a 0x1c2c30482550dbe 0x1c0c3a986871386))) (q (q (w 0xfbc399804b09ca 0x8c01e82c1075e 0x6003802d0e36 0xb438d803d1449) (w 0x28b2009c023000e 0x4e00080131886 0x3d405a8b9105d5 0x36940d2807f006a)) (q (w 0x101c0e48107027e 0x1a1c032817f01f2 0x368457589150e66 0x8c01e8a690582) (w 0x4003802d0e36 0x6dc01440258096 0x245401289370053 0xf40008da115d6)))))) (q (q (q (q (q (w 0x1c160802d0e36 0x227a012c04b0046 0x16dc35784af0a52 0x38042af856d0b76) (w 0xebc38d87031952 0xa7c7998c78805f 0x61c55b40318392 0x1f0c700802f015e)) (q (w 0x68c41a883b155a 0x23e403684c11946 0xebc38181c90062 0xfbc3cb860b0dca) (w 0x246c39986870ea6 0x79a017c2c115d6 0x260400485b70a46 0x24f40db858101f2))) (q (q (w 0x310c3cb891b005e 0x36845758013004a 0xfbc160803d0002 0x8c3a986871386) (w 0xb438d87330096 0x344f14001800e 0x400689e08013 0x142c00080088027)) (q (w 0x35e453440258026 0x344f8402f93d2 0xd600080250063 0xefc01a8d79016d) (w 0x12c01780a90746 0x94000802d0e36 0x8c00380130c16 0x4c62180308027)))) (q (q (q (w 0x287a000c001004a 0x12c020800109e6 0x50c00087da8027 0x8e0098001148e) (w 0xfc66340258322 0x270c7348d4501b2 0x9401183971886 0x1c02580010026)) (q (w 0x368401e81b0805b 0x8c1cb84ff0e16 0x1c6c0008013004a 0x28fa000c007005a) (w 0x65452e4013841e 0x410e8a2c8047 0xb61028a4e804b 0x4012850b0025))) (q (q (w 0x4b41c08138805f 0xe1a018c0f90392 0x1dcc1c880dd00ba 0x356421840358afe) (w 0x148435e86b90c76 0x2a743f780ad19d2 0x20dc5488a9910fe 0x1b94545819f106a)) (q (w 0xf638383690a8a 0x6f401fc6311d15 0x24f476780a10236 0x29cc5348927007a) (w 0x344f887f90afe 0x21e409d80459236 0x270c0328031006a 0x4c08880070d0e))))) (q (q (q (q (w 0x293c00a8023004a 0x8e000802f150e 0x8c018c4ff0049 0x8e0c880010026) (w 0x1dfa013c1d1004d 0x145c4809f01a6 0x6c47c84c70282 0x5fc1d6809700c6)) (q (w 0x160e480f907de 0x43c36c80950075 0x20c002893d1556 0x3e40e485230266) (w 0x84c3fc857f00ca 0xe1a002c5d3124e 0x37c1c880d70262 0x6e2bf80650ee6))) (q (q (w 0x1400d804510f1 0x4c34389c30ba6 0x182c1f780150452 0x45438023000e) (w 0x16d403884d0800b 0x1fe41dd80391bb2 0x7242bf86150016 0x3b423e8e428037)) (q (w 0x18542e1801b1722 0x834070401b8afe 0x1094197832509c6 0x173c35e86b30d76) (w 0x215c54e86390fde 0x20d441b8abf1532 0x1941d68a8b033e 0x1b9401180071386)))) (q (q (q (w 0x57201ac3690a8a 0x1b64319803b0686 0x2aac08d81bd0e56 0x6c48d8035127a) (w 0x2c00f805d0106 0x170c008861510f2 0x2a1c2bf800514d2 0x194012802f14e6)) (q (w 0x8a400980070d0e 0x1601180150002 0xb2005c18913e1 0x4006800b000a) (w 0x1600080130062 0x250447e83ad00c5 0x17fc1098029020e 0x4f2008cc4314da))) (q (q (w 0x3b2408d8d770042 0xf4021894111fa 0x1e1454b8011123e 0x309420380f10426) (w 0x6645218a7b14da 0x400380151386 0x1402580231886 0x46002804b1b02)) (q (w 0x1d240008ae91485 0x600880050e16 0x2008c4ff0081 0x1400a82291b02) (w 0x27240c88f668003 0x75406140058002 0x33ac58a889704e2 0x197430482c10766))))))) (q (q (q (q (q (q (w 0xa7a00dc65d1066 0x9c6ec85570f2e 0x225c1a8801b139e 0x20fc43f8aad1146) (w 0x22e40cd890711ce 0x33ac48b88bd1162 0x34d4370870d07fa 0x27341f789d113ae)) (q (w 0x276c1d986870582 0x32ac08388e68037 0x19744ec80ab09b6 0x310c4e78d6b0dfe) (w 0xb044e683b30036 0x5a00dc9db00a2 0xfc15940178002 0x310c13584070052))) (q (q (w 0x260408d81bd002e 0x272400d89290b02 0x271c3058015139a 0x1600280070002) (w 0x140198d8113ad 0x44e680070d0e 0xc4c4e54005802a 0x600080051392)) (q (w 0x4ca002c5090451 0x44403280cb0232 0xf7412340078002 0x1c03a82230662) (w 0x4095811100ee 0x13444a80c8800f 0x264047807d05fe 0x3cc08b81330802)))) (q (q (q (w 0x19406580d110f6 0x427283ef00ee 0x2c8405f40158292 0x21ec07981170802) (w 0x139403b80650196 0x5e3c480370002 0x28f455a83ef002a 0xe8c0b140159482)) (q (w 0x74065887b0006 0x17fc160800109ca 0x54009801b800e 0x1240008019146e) (w 0x19644ae40138002 0x7403b80650006 0x1ccc62b800f0a7a 0x28dc00386030026))) (q (q (w 0x4e51f80010032 0x1940518c8f01d1 0x4a00ac00100ee 0x23a009c0010092) (w 0x4a00fc09900fa 0x333c0094005800a 0x2a1a002c00514ba 0x8653f8a850292)) (q (w 0x8e1f7801710f1 0x2647478e370055 0x45c20083a30266 0x194065800301e6) (w 0x2ab400083ef00ee 0x2a04301870d1162 0x14f4370802314ce 0x1400980010032))))) (q (q (q (q (w 0x2a12011c753000e 0xfbc0118a7f002e 0x5c0a34023800a 0x8c00283ef0402) (w 0xa010c0230042 0x22f441f83f90746 0x14f437086090e1a 0x400e80190047)) (q (w 0x1d4c00382c10026 0x9400d8a68804b 0x6e01080010032 0x7400c800f0045) (w 0x8416080130002 0x7c0894021800e 0x2a1c0008065022e 0x6e0108a850036))) (q (q (w 0x1dc06584011d1d 0x6462a401f8002 0x7a010c001000e 0xc07983a30eea) (w 0x84011c00100ca 0xda4115402187de 0x3a41d180f912e2 0x194065887b0006)) (q (w 0x4c372801d07de 0x42c301800f0a7a 0x400c84e50042 0x246a007c01b000e) (w 0x3a41d180f91baa 0x19406588eb0006 0x4c372801d07de 0x6e000800f0036)))) (q (q (q (w 0x2a1c000814f0009 0x2ea002c00f0036 0x115c23082e50936 0x304427c805703ae) (w 0x4cc12280ff0192 0x3e0018117020a 0x8a45a985071869 0x912009c0050026)) (q (w 0x47408b801f0b56 0x400c80770196 0x19400dc71316a6 0x4c00080070b42) (w 0x3440074013800a 0x1dc5a980cb023a 0x5400385a10032 0x4c343800101c6))) (q (q (w 0x1e640c783ef000a 0x154c612813d1c52 0x3fc04d822f00ae 0x1a1c1f781210122) (w 0x1400c80070026 0x142d0801b0002 0x16000800700ca 0x104114400f948e)) (q (w 0x4e28084ff09fa 0x3c00980051add 0x4e0008049000b 0x13f438580110451) (w 0x160078013000a 0x14244f340098012 0x24002800d13e2 0x180c01189f2801f)))))) (q (q (q (w 0x27bc4f489f1002e 0x140008019001a 0x1afa007c00f000e 0xe8c00f86e10abe) (w 0x3cc4f489f11fd6 0x64032800d0006 0x3c3438001000a 0x2a001c009148e)) (q (w 0x98c0018005001a 0x260028b588007 0x194004801b13cd 0x1c00189e50b42) (w 0x2782000c001000a 0x144f1800109fe 0x1a 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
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
  intro h28 h44 h64 h76 h92 h100 h106 h114 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2613318 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3512,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z926,Z4084,Z926,Z926⟩,Z1642,Z2655⟩,⟨⟨Z247,Z3787,Z247,Z247⟩,⟨(R u85 Z1111 85),Z4163,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u101 Z1937 101),Z2855⟩,⟨⟨Z512,Z3941,Z512,Z512⟩,(R u121 Z1277 121),(R u44 Z2226 44),(R u57 Z3011 57)⟩,⟨⟨Z725,Z4016,Z725,Z725⟩,Z1536,Z2415,Z3300⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z969,(R Z4104 u100 100),Z969,Z969⟩,(R u101 (R u65 Z1703 65) 101),(R u114 Z2686 114)⟩,⟨⟨Z334,Z3828,Z334,Z334⟩,(R u85 Z1166 85),(R u101 Z1995 101),Z2907⟩,⟨⟨(R u76 Z548 76),Z3961,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1341,(R u101 Z2317 101),(R u57 Z3117 57)⟩,⟨⟨Z781,Z4033,Z781,Z781⟩,Z1552,Z2450,Z3321⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1014 u28 28),(R Z4122 u106 106),(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1810,(R Z2776 u50 50)⟩,⟨⟨Z405,Z3868,Z405,Z405⟩,Z1200,Z2030,(R u57 Z2927 57)⟩,⟨⟨Z618,Z3980,Z618,Z618⟩,(R u85 Z1475 85),Z2346,Z3188⟩,⟨⟨Z812,Z4050,Z812,Z812⟩,Z1573,(R Z2511 u50 50),Z3385⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3726,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1066 85),Z4140,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u101 Z1895 101),Z2813⟩,⟨⟨Z466,Z3898,Z466,Z466⟩,Z1226,(R u44 Z2130 44),(R u57 Z2949 57)⟩,⟨⟨Z671,Z3997,Z671,Z671⟩,Z1512,Z2385,Z3237⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4067 u100 100),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1599,Z2618,Z3458⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3519,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z930,Z4090,Z930,Z930⟩,(R Z1653 u92 92),Z2665⟩,⟨⟨(R Z270 u5 5),Z3797,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u21 Z1131 21),Z4167,(R u21 Z1131 21),(R u21 Z1131 21)⟩,(R u101 Z1941 101),Z2863⟩,⟨⟨Z530,Z3946,Z530,Z530⟩,(R Z1309 u28 28),(R u44 Z2235 44),(R u57 Z3015 57)⟩,⟨⟨Z747,Z4020,Z747,Z747⟩,Z1540,Z2420,Z3304⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3579,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z980,(R Z4109 u100 100),Z980,Z980⟩,Z1727,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z349 u69 69),Z3833,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1170 85),(R u101 Z1999 101),Z2911⟩,⟨⟨Z556,Z3965,Z556,Z556⟩,(R Z1365 u28 28),Z2329,(R u121 Z3138 121)⟩,⟨⟨Z791,Z4037,Z791,Z791⟩,Z1557,Z2470,Z3326⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3658,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1037 u92 92),Z4127,(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u44 Z1820 44),(R u114 Z2792 114)⟩,⟨⟨Z429,Z3876,Z429,Z429⟩,Z1214,Z2051,(R u121 Z2932 121)⟩,⟨⟨Z630,Z3984,Z630,Z630⟩,(R u85 Z1488 85),Z2351,Z3206⟩,⟨⟨(R u76 Z816 76),(R Z4054 u106 106),(R u76 Z816 76),(R u76 Z816 76)⟩,Z1584,(R u114 Z2589 114),Z3412⟩⟩,⟨⟨⟨Z151,Z3735,Z151,Z151⟩,⟨(R u21 Z1077 21),Z4151,(R u21 Z1077 21),(R u21 Z1077 21)⟩,Z1905,Z2824⟩,⟨⟨Z478,Z3903,Z478,Z478⟩,Z1231,(R u44 Z2179 44),(R u57 Z2956 57)⟩,⟨⟨Z695,Z4003,Z695,Z695⟩,Z1516,Z2392,(R Z3260 u123 123)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4072,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1603,Z2630,Z3473⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3525,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z944,Z4096,Z944,Z944⟩,(R Z1657 u92 92),(R Z2673 u50 50)⟩,⟨⟨Z287,Z3817,Z287,Z287⟩,(R u21 Z1142 21),(R u37 Z1969 37),(R Z2881 u64 64)⟩,⟨⟨(R u76 Z539 76),Z3951,(R u76 Z539 76),(R u76 Z539 76)⟩,(R Z1314 u28 28),(R u44 (R Z2247 u12 12) 44),(R (R Z3100 u92 92) u123 123)⟩,⟨⟨Z771,Z4024,Z771,Z771⟩,Z1544,Z2426,Z3308⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3602,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z986,(R Z4113 u100 100),Z986,Z986⟩,Z1771,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z379,Z3858,Z379,Z379⟩,Z1187,Z2017,(R u57 Z2918 57)⟩,⟨⟨(R u76 Z592 76),(R Z3970 u106 106),(R u76 Z592 76),(R u76 Z592 76)⟩,(R (R Z1389 u92 92) u123 123),Z2336,Z3155⟩,⟨⟨(R Z799 u12 12),Z4041,(R Z799 u12 12),(R Z799 u12 12)⟩,Z1562,Z2481,Z3331⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3666,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1041 u92 92),Z4131,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u44 Z1836 44),(R u114 Z2796 114)⟩,⟨⟨(R u65 Z441 65),Z3880,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1218,(R Z2060 u100 100),(R u121 Z2940 121)⟩,⟨⟨Z648,Z3988,Z648,Z648⟩,Z1500,Z2365,Z3210⟩,⟨⟨(R u76 Z821 76),Z4059,(R u76 Z821 76),(R u76 Z821 76)⟩,Z1588,(R u114 Z2593 114),Z3427⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3756,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u21 Z1085 21),Z4155,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u37 Z1911 37),Z2839⟩,⟨⟨(R u76 Z486 76),Z3908,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u57 Z1242 57),Z2214,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z707,Z4008,Z707,Z707⟩,Z1520,Z2401,Z3292⟩,⟨⟨Z897,Z4076,Z897,Z897⟩,(R Z1627 u28 28),(R Z2642 u123 123),Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3566,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z956,Z4100,Z956,Z956⟩,(R u37 (R u1 Z1677 1) 37),Z2678⟩,⟨⟨(R Z298 u69 69),Z3823,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1156 85),(R u101 Z1985 101),(R Z2885 u64 64)⟩,⟨⟨(R u76 Z544 76),Z3957,(R u76 Z544 76),(R u76 Z544 76)⟩,(R Z1337 u92 92),Z2299,Z3105⟩,⟨⟨Z776,Z4029,Z776,Z776⟩,Z1548,Z2434,Z3314⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3616,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z996,(R Z4118 u106 106),Z996,Z996⟩,Z1787,Z2753⟩,⟨⟨Z401,Z3862,Z401,Z401⟩,Z1194,Z2025,(R u57 Z2923 57)⟩,⟨⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z3975,(R (R (R u76 Z614 76) u92 92) u108 108),(R (R (R u76 Z614 76) u92 92) u108 108)⟩,(R Z1393 u123 123),Z2342,(R Z3180 u64 64)⟩,⟨⟨(R u76 Z808 76),Z4046,(R u76 Z808 76),(R u76 Z808 76)⟩,Z1569,Z2485,Z3351⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3713,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1060 85),Z4136,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u101 Z1890 101),Z2803⟩,⟨⟨(R u65 Z450 65),Z3884,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1222,(R u121 Z2106 121),(R u121 Z2944 121)⟩,⟨⟨(R Z666 u69 69),(R Z3993 u100 100),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1506,Z2375,(R Z3233 u64 64)⟩,⟨⟨Z830,Z4063,Z830,Z830⟩,Z1595,Z2613,Z3446⟩⟩,⟨⟨⟨Z179,Z3763,Z179,Z179⟩,⟨(R u85 Z1106 85),Z4159,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u101 Z1932 101),Z2850⟩,⟨⟨(R u76 Z497 76),Z3915,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u121 Z1265 121),(R (R Z2221 u108 108) u123 123),(R u57 Z3001 57)⟩,⟨⟨Z720,Z4012,Z720,Z720⟩,Z1529,Z2411,Z3296⟩,⟨⟨(R u114 Z922 114),(R Z4080 u100 100),(R u114 Z922 114),(R u114 Z922 114)⟩,(R (R Z1631 u28 28) u64 64),Z2647,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3514,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u114 Z927 114),Z4085,(R u114 Z927 114),(R u114 Z927 114)⟩,Z1647,Z2656⟩,⟨⟨Z261,Z3789,Z261,Z261⟩,⟨(R u85 Z1112 85),Z4164,(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u101 Z1938 101),Z2856⟩,⟨⟨Z524,Z3942,Z524,Z524⟩,(R u121 Z1280 121),(R u44 Z2228 44),(R u57 Z3012 57)⟩,⟨⟨Z728,Z4017,Z728,Z728⟩,Z1537,Z2416,Z3301⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3574,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z970,(R Z4105 u100 100),Z970,Z970⟩,(R u101 (R u65 Z1704 65) 101),(R u114 Z2688 114)⟩,⟨⟨Z335,Z3829,Z335,Z335⟩,(R u85 Z1167 85),(R u101 Z1996 101),Z2908⟩,⟨⟨Z551,Z3962,Z551,Z551⟩,(R Z1362 u28 28),(R u101 Z2320 101),(R u57 Z3118 57)⟩,⟨⟨Z785,Z4034,Z785,Z785⟩,Z1553,(R Z2459 u64 64),Z3322⟩⟩,⟨⟨⟨Z88,Z3649,Z88,Z88⟩,⟨(R Z1015 u28 28),(R Z4123 u106 106),(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z1811,(R Z2778 u50 50)⟩,⟨⟨Z406,Z3873,Z406,Z406⟩,Z1201,Z2031,(R u57 Z2928 57)⟩,⟨⟨Z619,Z3981,Z619,Z619⟩,(R u85 Z1481 85),Z2347,Z3193⟩,⟨⟨Z813,Z4051,Z813,Z813⟩,Z1580,(R u121 (R u114 Z2516 114) 121),Z3395⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3727,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1068 85),Z4148,(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R u101 Z1896 101),Z2814⟩,⟨⟨Z469,Z3899,Z469,Z469⟩,Z1227,Z2142,(R u57 Z2950 57)⟩,⟨⟨Z678,Z3998,Z678,Z678⟩,Z1513,Z2388,Z3247⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4068 u106 106),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1600,Z2619,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z936,Z4093,Z936,Z936⟩,(R Z1654 u92 92),Z2666⟩,⟨⟨(R Z272 u5 5),Z3799,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1133 21),Z1958,Z2866⟩,⟨⟨Z531,Z3948,Z531,Z531⟩,(R Z1310 u28 28),(R u44 Z2237 44),Z3052⟩,⟨⟨Z748,Z4021,Z748,Z748⟩,Z1541,Z2421,Z3305⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z982,(R Z4110 u100 100),Z982,Z982⟩,(R u114 Z1757 114),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z352 u69 69),Z3835,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1171 85),(R u101 Z2000 101),(R u57 Z2914 57)⟩,⟨⟨Z557,Z3966,Z557,Z557⟩,(R Z1366 u28 28),Z2330,(R u121 Z3143 121)⟩,⟨⟨Z792,(R Z4038 u100 100),Z792,Z792⟩,Z1558,Z2471,Z3327⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3661,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1038,Z4128,Z1038,Z1038⟩,(R u44 Z1823 44),Z2793⟩,⟨⟨(R u65 Z434 65),Z3877,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1215,Z2052,(R u121 Z2933 121)⟩,⟨⟨(R Z643 u5 5),Z3985,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u85 Z1490 85),Z2353,Z3207⟩,⟨⟨Z818,Z4055,Z818,Z818⟩,Z1585,(R u114 Z2590 114),Z3415⟩⟩,⟨⟨⟨Z157,Z3742,Z157,Z157⟩,⟨(R u21 Z1080 21),Z4152,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u37 Z1907 37),Z2829⟩,⟨⟨Z479,Z3905,Z479,Z479⟩,Z1232,Z2188,(R u121 Z2973 121)⟩,⟨⟨Z697,Z4004,Z697,Z697⟩,Z1517,Z2394,(R Z3262 u123 123)⟩,⟨⟨Z883,Z4073,Z883,Z883⟩,Z1604,Z2636,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z945,Z4097,Z945,Z945⟩,(R Z1658 u92 92),(R u114 Z2674 114)⟩,⟨⟨Z288,Z3818,Z288,Z288⟩,(R u21 Z1143 21),(R u37 Z1970 37),Z2882⟩,⟨⟨(R u76 Z541 76),Z3952,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1319,Z2276,(R (R (R Z3101 u92 92) u108 108) u123 123)⟩,⟨⟨Z772,Z4025,Z772,Z772⟩,Z1545,Z2427,Z3309⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z988,(R Z4114 u106 106),Z988,Z988⟩,Z1773,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z380,Z3859,Z380,Z380⟩,Z1189,Z2019,(R u57 Z2919 57)⟩,⟨⟨(R u76 Z593 76),Z3971,(R u76 Z593 76),(R u76 Z593 76)⟩,(R (R Z1390 u92 92) u123 123),Z2339,Z3158⟩,⟨⟨(R u76 Z804 76),Z4043,(R u76 Z804 76),(R u76 Z804 76)⟩,Z1563,(R Z2482 u108 108),Z3337⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3668,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1044 21),Z4132,(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z1841,(R u114 Z2797 114)⟩,⟨⟨(R u65 Z443 65),Z3881,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1219,Z2064,(R u121 Z2941 121)⟩,⟨⟨Z650,Z3990,Z650,Z650⟩,Z1501,Z2369,Z3211⟩,⟨⟨(R u76 Z822 76),Z4060,(R u76 Z822 76),(R u76 Z822 76)⟩,Z1589,Z2594,Z3428⟩⟩,⟨⟨⟨Z173,Z3758,Z173,Z173⟩,⟨(R u85 Z1103 85),Z4156,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u37 Z1912 37),Z2840⟩,⟨⟨(R u76 Z488 76),Z3909,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u57 Z1245 57),(R (R Z2217 u108 108) u123 123),(R u121 Z2979 121)⟩,⟨⟨Z715,Z4009,Z715,Z715⟩,Z1524,Z2402,Z3293⟩,⟨⟨(R Z906 u50 50),Z4077,(R Z906 u50 50),(R Z906 u50 50)⟩,(R (R Z1628 u28 28) u64 64),(R Z2644 u123 123),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3568,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z957,Z4101,Z957,Z957⟩,(R u37 (R u1 Z1678 1) 37),Z2680⟩,⟨⟨Z309,Z3825,Z309,Z309⟩,(R u85 Z1157 85),(R u101 Z1986 101),Z2887⟩,⟨⟨(R u76 Z545 76),Z3958,(R u76 Z545 76),(R u76 Z545 76)⟩,(R Z1338 u92 92),(R u101 Z2304 101),(R u57 Z3106 57)⟩,⟨⟨Z777,Z4030,Z777,Z777⟩,Z1549,Z2435,Z3317⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3617,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1010 u28 28),(R Z4119 u106 106),(R Z1010 u28 28),(R Z1010 u28 28)⟩,Z1791,Z2767⟩,⟨⟨Z402,Z3863,Z402,Z402⟩,Z1195,Z2026,(R u57 Z2924 57)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z3977,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,(R u21 Z1449 21),Z2343,(R Z3181 u64 64)⟩,⟨⟨(R u76 Z809 76),Z4047,(R u76 Z809 76),(R u76 Z809 76)⟩,Z1570,(R Z2486 u108 108),Z3352⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1061 85),Z4137,(R u85 Z1061 85),(R u85 Z1061 85)⟩,(R u101 Z1891 101),Z2806⟩,⟨⟨Z455,Z3886,Z455,Z455⟩,Z1223,(R u121 Z2109 121),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R Z668 u69 69),(R Z3994 u100 100),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1507,(R Z2377 u106 106),(R Z3234 u64 64)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4064,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1596,Z2615,Z3449⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3769,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u85 Z1107 85),Z4160,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u101 Z1933 101),Z2851⟩,⟨⟨(R u76 Z499 76),Z3916,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u121 Z1268 121),(R Z2222 u123 123),(R u57 Z3002 57)⟩,⟨⟨Z721,Z4013,Z721,Z721⟩,Z1530,Z2412,Z3297⟩,⟨⟨Z923,(R Z4081 u106 106),Z923,Z923⟩,(R (R Z1632 u28 28) u64 64),Z2652,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3515,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u114 Z928 114),Z4086,(R u114 Z928 114),(R u114 Z928 114)⟩,Z1648,Z2657⟩,⟨⟨Z262,Z3792,Z262,Z262⟩,⟨Z1129,Z4165,Z1129,Z1129⟩,(R u101 Z1939 101),Z2858⟩,⟨⟨Z528,Z3943,Z528,Z528⟩,Z1282,(R u44 Z2231 44),(R u57 Z3013 57)⟩,⟨⟨Z731,Z4018,Z731,Z731⟩,Z1538,Z2417,Z3302⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z971,(R Z4107 u100 100),Z971,Z971⟩,Z1712,Z2691⟩,⟨⟨Z336,Z3830,Z336,Z336⟩,(R u85 Z1168 85),(R u101 Z1997 101),Z2909⟩,⟨⟨Z554,Z3963,Z554,Z554⟩,(R Z1363 u28 28),(R u101 Z2322 101),(R u121 Z3132 121)⟩,⟨⟨Z786,Z4035,Z786,Z786⟩,Z1554,Z2464,Z3323⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3651,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1025,Z4124,Z1025,Z1025⟩,(R Z1813 u100 100),(R u114 Z2790 114)⟩,⟨⟨(R u1 Z408 1),Z3874,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1202,Z2045,(R u57 Z2929 57)⟩,⟨⟨Z621,Z3982,Z621,Z621⟩,(R u85 Z1482 85),Z2348,Z3199⟩,⟨⟨(R u76 Z814 76),Z4052,(R u76 Z814 76),(R u76 Z814 76)⟩,Z1582,(R u114 Z2580 114),Z3397⟩⟩,⟨⟨⟨Z139,Z3729,Z139,Z139⟩,⟨(R u85 Z1069 85),Z4149,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u101 Z1898 101),Z2815⟩,⟨⟨Z476,Z3900,Z476,Z476⟩,Z1229,Z2170,(R u57 Z2952 57)⟩,⟨⟨Z684,Z3999,Z684,Z684⟩,Z1514,Z2389,(R Z3258 u123 123)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4069,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1601,Z2620,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3522,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z941,Z4094,Z941,Z941⟩,(R Z1655 u92 92),Z2667⟩,⟨⟨Z284,Z3810,Z284,Z284⟩,(R u21 Z1140 21),(R u37 Z1960 37),Z2875⟩,⟨⟨Z532,(R Z3949 u100 100),Z532,Z532⟩,(R Z1311 u28 28),(R u44 Z2240 44),(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z749,(R Z4022 u100 100),Z749,Z749⟩,Z1542,Z2424,Z3306⟩⟩,⟨⟨⟨Z61,Z3591,Z61,Z61⟩,⟨Z983,(R Z4111 u100 100),Z983,Z983⟩,(R (R Z1760 u100 100) u106 106),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z353,Z3841,Z353,Z353⟩,Z1180,Z2009,(R u57 Z2915 57)⟩,⟨⟨Z558,Z3968,Z558,Z558⟩,Z1367,Z2332,(R u121 Z3144 121)⟩,⟨⟨Z793,(R Z4039 u106 106),Z793,Z793⟩,Z1559,Z2475,Z3328⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3663,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1039 u92 92),Z4129,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u44 Z1827 44),Z2794⟩,⟨⟨(R u65 Z437 65),Z3878,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1216,Z2053,(R u121 Z2934 121)⟩,⟨⟨Z645,Z3986,Z645,Z645⟩,(R u85 Z1493 85),Z2358,Z3208⟩,⟨⟨Z819,Z4056,Z819,Z819⟩,Z1586,(R u114 Z2591 114),Z3420⟩⟩,⟨⟨⟨Z160,Z3746,Z160,Z160⟩,⟨(R u21 Z1081 21),Z4153,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u37 Z1908 37),Z2837⟩,⟨⟨(R Z480 u12 12),(R Z3906 u100 100),(R Z480 u12 12),(R Z480 u12 12)⟩,Z1235,Z2196,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z702,Z4006,Z702,Z702⟩,Z1518,Z2398,(R Z3263 u123 123)⟩,⟨⟨Z894,Z4074,Z894,Z894⟩,Z1605,Z2639,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3563,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z946,Z4098,Z946,Z946⟩,(R u37 (R u1 Z1666 1) 37),(R u114 Z2675 114)⟩,⟨⟨Z289,Z3820,Z289,Z289⟩,(R u21 Z1145 21),(R u37 Z1972 37),(R Z2883 u64 64)⟩,⟨⟨(R u76 Z542 76),Z3954,(R u76 Z542 76),(R u76 Z542 76)⟩,(R Z1335 u92 92),(R u37 Z2278 37),(R (R (R Z3102 u92 92) u108 108) u123 123)⟩,⟨⟨Z773,Z4027,Z773,Z773⟩,Z1546,Z2428,Z3310⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z989,(R Z4115 u106 106),Z989,Z989⟩,Z1775,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z386,Z3860,Z386,Z386⟩,Z1191,Z2022,(R u57 Z2921 57)⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z3972,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,(R (R Z1391 u92 92) u123 123),Z2340,Z3178⟩,⟨⟨Z806,Z4044,Z806,Z806⟩,Z1565,(R Z2483 u108 108),Z3339⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3670,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1045 21),Z4134,(R u21 Z1045 21),(R u21 Z1045 21)⟩,(R u37 (R Z1888 u5 5) 37),(R u114 Z2798 114)⟩,⟨⟨(R u65 Z447 65),Z3882,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1220,(R u57 Z2074 57),(R u121 Z2942 121)⟩,⟨⟨Z651,Z3991,Z651,Z651⟩,Z1503,Z2370,Z3231⟩,⟨⟨Z823,Z4061,Z823,Z823⟩,Z1591,Z2601,Z3441⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3759,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u85 Z1104 85),Z4157,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u37 Z1913 37),Z2841⟩,⟨⟨Z491,Z3911,Z491,Z491⟩,(R u57 Z1248 57),(R (R Z2219 u108 108) u123 123),(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨Z718,Z4010,Z718,Z718⟩,Z1525,Z2404,Z3294⟩,⟨⟨(R Z908 u50 50),Z4078,(R Z908 u50 50),(R Z908 u50 50)⟩,(R (R Z1629 u28 28) u64 64),(R Z2645 u123 123),Z3500⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3569,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z959,Z4102,Z959,Z959⟩,(R u101 (R u65 Z1692 65) 101),Z2682⟩,⟨⟨(R Z323 u5 5),Z3826,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1158 85),(R u101 Z1987 101),Z2899⟩,⟨⟨(R u76 Z546 76),Z3959,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1339,(R u101 Z2311 101),(R u57 Z3111 57)⟩,⟨⟨Z779,Z4031,Z779,Z779⟩,Z1550,Z2437,Z3318⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3618,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1011 u28 28),(R Z4120 u106 106),(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z1808,Z2768⟩,⟨⟨Z403,Z3864,Z403,Z403⟩,Z1197,Z2028,(R u57 Z2925 57)⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z3978,(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,(R u21 Z1461 21),Z2344,(R Z3182 u64 64)⟩,⟨⟨(R u76 Z810 76),Z4048,(R u76 Z810 76),(R u76 Z810 76)⟩,Z1571,(R Z2487 u108 108),Z3375⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1062 85),Z4138,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u101 Z1892 101),Z2811⟩,⟨⟨Z459,Z3896,Z459,Z459⟩,Z1224,(R Z2112 u106 106),Z2946⟩,⟨⟨(R Z669 u69 69),(R Z3995 u106 106),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1510,(R Z2380 u106 106),(R Z3235 u64 64)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4065,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1597,Z2616,Z3452⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3774,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u85 Z1108 85),Z4161,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u101 Z1934 101),Z2852⟩,⟨⟨Z502,Z3917,Z502,Z502⟩,(R u121 Z1271 121),(R u44 Z2224 44),(R u57 Z3003 57)⟩,⟨⟨Z723,Z4014,Z723,Z723⟩,Z1532,Z2413,Z3298⟩,⟨⟨(R u114 Z924 114),(R Z4082 u106 106),(R u114 Z924 114),(R u114 Z924 114)⟩,Z1634,Z2653,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3517,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u114 Z929 114),Z4089,(R u114 Z929 114),(R u114 Z929 114)⟩,Z1652,Z2664⟩,⟨⟨Z264,Z3793,Z264,Z264⟩,⟨(R u21 Z1130 21),Z4166,(R u21 Z1130 21),(R u21 Z1130 21)⟩,(R u101 Z1940 101),Z2859⟩,⟨⟨Z529,Z3945,Z529,Z529⟩,Z1288,(R u44 Z2234 44),(R u57 Z3014 57)⟩,⟨⟨Z742,Z4019,Z742,Z742⟩,Z1539,Z2418,Z3303⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3577,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z979,(R Z4108 u100 100),Z979,Z979⟩,Z1723,(R Z2698 u100 100)⟩,⟨⟨(R Z347 u69 69),Z3832,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1169 85),(R u101 Z1998 101),Z2910⟩,⟨⟨Z555,Z3964,Z555,Z555⟩,(R Z1364 u28 28),Z2325,(R u121 Z3137 121)⟩,⟨⟨Z787,Z4036,Z787,Z787⟩,Z1556,Z2469,Z3325⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3654,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1036 u92 92),Z4126,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R Z1814 u100 100),(R u114 Z2791 114)⟩,⟨⟨(R u1 Z411 1),Z3875,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1213,Z2046,(R u121 Z2931 121)⟩,⟨⟨Z622,Z3983,Z622,Z622⟩,(R u85 Z1487 85),Z2349,Z3205⟩,⟨⟨(R u76 Z815 76),(R Z4053 u100 100),(R u76 Z815 76),(R u76 Z815 76)⟩,Z1583,(R u114 Z2588 114),Z3410⟩⟩,⟨⟨⟨Z141,Z3732,Z141,Z141⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4150,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u101 (R Z1904 u69 69) 101),Z2823⟩,⟨⟨Z477,Z3902,Z477,Z477⟩,Z1230,(R u44 Z2177 44),(R u57 Z2953 57)⟩,⟨⟨Z694,Z4000,Z694,Z694⟩,Z1515,Z2390,(R Z3259 u123 123)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4070,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1602,Z2627,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3524,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z943,Z4095,Z943,Z943⟩,Z1656,(R Z2668 u50 50)⟩,⟨⟨Z285,Z3816,Z285,Z285⟩,(R u21 Z1141 21),(R u37 Z1961 37),(R Z2880 u64 64)⟩,⟨⟨(R Z534 u12 12),(R Z3950 u106 106),(R Z534 u12 12),(R Z534 u12 12)⟩,(R Z1312 u28 28),(R u44 (R Z2245 u12 12) 44),(R (R Z3099 u108 108) u123 123)⟩,⟨⟨Z760,(R Z4023 u106 106),Z760,Z760⟩,Z1543,Z2425,Z3307⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3596,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z985,(R Z4112 u100 100),Z985,Z985⟩,Z1765,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z378,Z3854,Z378,Z378⟩,Z1182,Z2011,(R u57 Z2916 57)⟩,⟨⟨Z564,(R Z3969 u100 100),Z564,Z564⟩,Z1381,Z2335,(R u121 Z3150 121)⟩,⟨⟨Z797,Z4040,Z797,Z797⟩,Z1560,Z2477,Z3330⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3665,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1040 u92 92),Z4130,(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u44 Z1835 44),Z2795⟩,⟨⟨(R u65 Z440 65),Z3879,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1217,Z2057,(R u121 Z2939 121)⟩,⟨⟨Z647,Z3987,Z647,Z647⟩,Z1496,Z2359,Z3209⟩,⟨⟨(R u76 Z820 76),Z4058,(R u76 Z820 76),(R u76 Z820 76)⟩,Z1587,(R u114 Z2592 114),Z3425⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3752,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u21 Z1083 21),Z4154,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u37 Z1910 37),Z2838⟩,⟨⟨(R Z481 u12 12),(R Z3907 u106 106),(R Z481 u12 12),(R Z481 u12 12)⟩,(R u57 Z1239 57),Z2211,(R u121 Z2976 121)⟩,⟨⟨Z703,Z4007,Z703,Z703⟩,Z1519,Z2399,Z3291⟩,⟨⟨Z895,Z4075,Z895,Z895⟩,Z1606,(R Z2641 u123 123),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3564,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z954,Z4099,Z954,Z954⟩,(R u37 (R u1 Z1672 1) 37),(R u114 Z2677 114)⟩,⟨⟨Z291,Z3821,Z291,Z291⟩,Z1154,(R u37 Z1974 37),(R Z2884 u64 64)⟩,⟨⟨(R u76 Z543 76),Z3955,(R u76 Z543 76),(R u76 Z543 76)⟩,(R Z1336 u92 92),(R u37 Z2287 37),(R (R (R Z3103 u92 92) u108 108) u123 123)⟩,⟨⟨Z775,Z4028,Z775,Z775⟩,Z1547,Z2432,Z3312⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z990,(R Z4117 u106 106),Z990,Z990⟩,Z1785,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z400,Z3861,Z400,Z400⟩,Z1193,Z2023,(R u57 Z2922 57)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z3974,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,(R (R Z1392 u92 92) u123 123),Z2341,(R Z3179 u64 64)⟩,⟨⟨Z807,Z4045,Z807,Z807⟩,Z1566,(R Z2484 u108 108),Z3341⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3708,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4135,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u101 Z1889 101),Z2799⟩,⟨⟨(R u65 Z449 65),Z3883,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1221,(R u121 Z2102 121),(R u121 Z2943 121)⟩,⟨⟨Z654,Z3992,Z654,Z654⟩,Z1504,Z2371,(R Z3232 u64 64)⟩,⟨⟨Z827,Z4062,Z827,Z827⟩,Z1592,Z2606,Z3445⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3762,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u85 Z1105 85),Z4158,(R u85 Z1105 85),(R u85 Z1105 85)⟩,(R u37 Z1915 37),Z2849⟩,⟨⟨(R u76 Z496 76),Z3914,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u57 Z1251 57),(R (R Z2220 u108 108) u123 123),(R u57 Z3000 57)⟩,⟨⟨Z719,Z4011,Z719,Z719⟩,Z1527,Z2409,Z3295⟩,⟨⟨Z920,(R Z4079 u100 100),Z920,Z920⟩,(R Z1630 u64 64),(R Z2646 u123 123),Z3501⟩⟩⟩,⟨⟨⟨⟨Z35,Z3570,Z35,Z35⟩,⟨Z968,(R (R Z4103 u100 100) u106 106),Z968,Z968⟩,(R u101 (R u65 Z1698 65) 101),(R u114 Z2684 114)⟩,⟨⟨Z333,Z3827,Z333,Z333⟩,(R u85 Z1159 85),(R u101 Z1988 101),Z2906⟩,⟨⟨(R u76 Z547 76),Z3960,(R u76 Z547 76),(R u76 Z547 76)⟩,(R Z1340 u92 92),(R u101 Z2313 101),(R u57 Z3112 57)⟩,⟨⟨Z780,Z4032,Z780,Z780⟩,Z1551,(R u44 Z2448 44),Z3319⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1013 u28 28),(R Z4121 u106 106),(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1809,Z2769⟩,⟨⟨Z404,Z3866,Z404,Z404⟩,Z1199,Z2029,(R u57 Z2926 57)⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z3979,(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,Z1470,Z2345,(R Z3184 u64 64)⟩,⟨⟨Z811,Z4049,Z811,Z811⟩,Z1572,Z2488,Z3378⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3725,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u85 Z1065 85),Z4139,(R u85 Z1065 85),(R u85 Z1065 85)⟩,(R u101 Z1894 101),Z2812⟩,⟨⟨Z465,Z3897,Z465,Z465⟩,Z1225,Z2124,(R u57 Z2947 57)⟩,⟨⟨(R Z670 u69 69),(R Z3996 u106 106),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1511,Z2382,(R Z3236 u64 64)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4066,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1598,Z2617,Z3456⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3784,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u85 Z1109 85),Z4162,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u101 Z1936 101),Z2853⟩,⟨⟨(R Z510 u106 106),Z3940,(R Z510 u106 106),(R Z510 u106 106)⟩,(R u121 Z1274 121),(R u44 Z2225 44),(R u57 Z3010 57)⟩,⟨⟨Z724,Z4015,Z724,Z724⟩,Z1533,Z2414,Z3299⟩,⟨⟨(R u114 Z925 114),Z4083,(R u114 Z925 114),(R u114 Z925 114)⟩,Z1635,Z2654,Z3510⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
