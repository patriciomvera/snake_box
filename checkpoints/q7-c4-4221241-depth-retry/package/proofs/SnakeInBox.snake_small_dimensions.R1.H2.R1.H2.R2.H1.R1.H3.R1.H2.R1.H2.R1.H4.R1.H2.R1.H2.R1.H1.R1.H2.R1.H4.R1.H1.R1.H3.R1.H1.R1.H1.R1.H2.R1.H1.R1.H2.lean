import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2755172 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 138555109113976) (lf 286727) (lf 286727)) (lf 1515577) (lf 1843297) (lf 3359035)) (node (lf 14161191059) (lf 680003) (lf 68726792429645) (lf 3473785)) (node (lf 10551960982613777399822) (lf 8707854109071898083468) (lf 2023635) (lf 131951865233436)) (node (lf 1417261) (lf 991329) (lf 1148555360443678942) (lf 15033983072))) (node (node (lf 4630683653) (lf 94905178124558541550665754) (lf 13208364209366475784230) (lf 3375445)) (node (lf 99516071190661) (lf 56630151028807) (lf 69826572574767) (lf 3506559)) (node (lf 1843353) (lf 62128917192781) (lf 16577781975) (lf 136350046027806)) (node (lf 7449485359) (lf 8389369947) (lf 3162371) (lf 123158724870216))) (node (node (lf 10134610055) (lf 16980091067) (lf 62129454243913) (lf 3539297)) (node (lf 118208171532423) (lf 114912455614601) (lf 70926084202605) (lf 138548129792016)) (node (lf 99517413499013) (lf 8265082710607389065360) (lf 8523833403) (lf 15435874339)) (node (lf 11879702673) (lf 1135030266232520860) (lf 3473689) (lf 138552827412566))) (node (node (lf 684626317392527492) (lf 17114325179) (lf 136355549880550) (lf 3375473)) (node (lf 981871590655615122) (lf 1794243) (lf 1085498367919390896) (lf 131951596797976)) (node (lf 3825524745) (lf 122609976533143) (lf 1139548161054703836) (lf 109963242962996)) (node (lf 11363446580124630417428) (lf 123710025195735) (lf 3309867) (lf 17046683748)))) (node (node (node (lf 1335429) (lf 466969) (lf 123709958095056) (lf 3211591)) (node (lf 7748434236364146507923) (lf 1728707) (lf 139104396091597) (lf 3375485)) (node (lf 105014032031895) (lf 100949364644900102929432590) (lf 2056371) (lf 10603487262)) (node (lf 7315365933) (lf 991257) (lf 1148553160883421374) (lf 15436636262))) (node (node (lf 11074117765) (lf 16845856923) (lf 9076870068535266394310) (lf 3408215)) (node (lf 2080579607) (lf 118211393167559) (lf 110621361578709332567638062) (lf 10939924496)) (node (lf 417827) (lf 62128917192721) (lf 136905641238713) (lf 12080930868)) (node (lf 12819226791) (lf 6510321693) (lf 3293443) (lf 15772221512))) (node (node (lf 13356032135) (lf 16980091061) (lf 66528037642341) (lf 3457381)) (node (lf 13745439023113) (lf 8560226109437932765320) (lf 111225898279995991999184976) (lf 10200834072)) (node (lf 385063) (lf 679955) (lf 16980598971) (lf 1335403)) (node (lf 1080961229026328720) (lf 69825498701915) (lf 3522845) (lf 15033262176))) (node (node (lf 112710479093893) (lf 12819341497) (lf 909419) (lf 3482023)) (node (lf 1286173) (lf 6241787981) (lf 1007667) (lf 86871887822876)) (node (lf 10920940896786848202760) (lf 1108003719927611542) (lf 9335178535360133824700) (lf 126455917625396)) (node (lf 134702859460773) (lf 140202833862871) (lf 3375413) (lf 138553901154406)))) (node (node (node (lf 1597575) (lf 8120639541) (lf 13134568226422340206628) (lf 3408201)) (node (lf 1946361877) (lf 4899512325) (lf 1135039063399415980) (lf 3473789)) (node (lf 15100797081) (lf 14966972615) (lf 16980582645) (lf 13087522846)) (node (lf 12684992677) (lf 14967087323) (lf 70927023841377) (lf 16107724912))) (node (node (lf 7231862348606289805445) (lf 68723570860061) (lf 9076870068535266164902) (lf 3539287)) (node (lf 2080563207) (lf 127007083520135) (lf 140203907735759) (lf 109960827043856)) (node (lf 1466531) (lf 123709085573265) (lf 1121531563521933496) (lf 13422362659)) (node (lf 8781505959783715618958) (lf 8389369885) (lf 3449251) (lf 139651399532616))) (node (node (lf 1677795333) (lf 139100905971869) (lf 7047258185) (lf 3424615)) (node (lf 828746454143238280) (lf 12175328519692063703106) (lf 111225898279994892218925104) (lf 13087473688)) (node (lf 6912532487) (lf 761925) (lf 68727732019261) (lf 16643981347)) (node (lf 483379) (lf 69825498701855) (lf 3375401) (lf 138553498501216))) (node (node (lf 43432789811215) (lf 12685090993) (lf 1925347) (lf 3424627)) (node (lf 10478164998020038557708) (lf 14027432133) (lf 1666398938913718322) (lf 13087506460)) (node (lf 1433773) (lf 712777) (lf 14093889002893577404510) (lf 136351522422836)) (node (lf 9002839869819446395028) (lf 140202699612375) (lf 3506485) (lf 16643981419)))) (node (node (node (lf 1089541) (lf 16711622809) (lf 13208364209916567371846) (lf 3244363)) (node (lf 3557007381) (lf 112163609419970) (lf 69826572574823) (lf 3383707)) (node (lf 15100780697) (lf 8781650092566125265038) (lf 16712130791) (lf 10604019742)) (node (lf 8707709976289488437388) (lf 14698569883) (lf 70926889590897) (lf 16913031292))) (node (node (lf 4764917767) (lf 68723570745373) (lf 66527500755045) (lf 3408225)) (node (lf 118207768879251) (lf 8486430125394151096454) (lf 9372026984762366017742) (lf 126453501706256)) (node (lf 6778363941) (lf 123709085556881) (lf 8523849851) (lf 15033172003)) (node (lf 3288702993) (lf 139103322218701) (lf 3178761) (lf 14362173526))) (node (node (lf 79791760533807327459983364) (lf 8523341883) (lf 136905372803303) (lf 3178861)) (node (lf 50029859676187) (lf 1925325) (lf 132507192074417) (lf 10201366552)) (node (lf 126455045701766) (lf 5839052823) (lf 14020102025499227553852) (lf 17046683683)) (node (lf 837768498751226002) (lf 69825364418591) (lf 3162411) (lf 1925220))) (node (node (lf 10035389090457605734408) (lf 104466222612656) (lf 62129722662989) (lf 3375481)) (node (lf 121506572230805) (lf 14832738501) (lf 2007251) (lf 10469802012)) (node (lf 1925295) (lf 6510272537) (lf 14093884496544365527102) (lf 13423370312)) (node (lf 1396149973103820822) (lf 122609976598687) (lf 3424567) (lf 17047576702))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139654620758136) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 466997) (lf 53332690051153) (lf 3178813)) (node (lf 10403111059) (lf 811075) (lf 68726792429613) (lf 3539321)) (node (lf 10551960982613777367054) (lf 6376005711) (lf 2023603) (lf 136349911810076)) (node (lf 4094042157) (lf 794649) (lf 1148555360443678910) (lf 819267))) (node (node (lf 10000343173) (lf 12685107355) (lf 131407277777095) (lf 3391829)) (node (lf 702645114753925252) (lf 56630687899719) (lf 69826438291535) (lf 3539327)) (node (lf 1843345) (lf 53331750395921) (lf 2039929) (lf 138549069316126)) (node (lf 7449600047) (lf 68725718605853) (lf 3187075) (lf 13422592072))) (node (node (lf 13355835527) (lf 139100906021045) (lf 7584161895) (lf 3375461)) (node (lf 711652314142883974) (lf 128106595147913) (lf 62129856946225) (lf 139647641436176)) (node (lf 98967590576290) (lf 1728595) (lf 8255135803) (lf 15436374118)) (node (lf 16174686383) (lf 1135028616763637916) (lf 3490073) (lf 139652339056726))) (node (node (lf 1155085) (lf 17114325167) (lf 131957033582792) (lf 3408241)) (node (lf 981886983952629915) (lf 1925339) (lf 1085498367650955440) (lf 136349643374616)) (node (lf 3825606693) (lf 1108007568553951430) (lf 1139548161054703804) (lf 117659824472116)) (node (lf 11363464594523139899412) (lf 140202833862875) (lf 3326251) (lf 15772467302)))) (node (node (node (lf 1597573) (lf 991289) (lf 6913040483) (lf 3227975)) (node (lf 1220629) (lf 1859779) (lf 139104396091565) (lf 3391869)) (node (lf 1302685) (lf 14027448519) (lf 1859795) (lf 10940039198)) (node (lf 90673421238059478307602444) (lf 8120770585) (lf 9408965512754617893054) (lf 1925187))) (node (node (lf 11074183301) (lf 9224227824150620029082) (lf 9076870068535266394278) (lf 3424599)) (node (lf 1677910023) (lf 127007486189767) (lf 140203907735783) (lf 98965710602256)) (node (lf 811043) (lf 123709085573321) (lf 136905708437736) (lf 548899)) (node (lf 16040452263) (lf 68725987057741) (lf 3326211) (lf 131954818023496))) (node (node (lf 7305658333200028598407) (lf 16980091053) (lf 62129454227529) (lf 3539301)) (node (lf 10330428896601853558792) (lf 1044945627757707400) (lf 111225898279995991999184944) (lf 10939990040)) (node (lf 319495) (lf 5839151123) (lf 17114816731) (lf 1925283)) (node (lf 1466419) (lf 69825498701911) (lf 3440927) (lf 15772418144))) (node (node (lf 918828892453732493) (lf 1564861) (lf 876643) (lf 3539313)) (node (lf 51131384569883) (lf 6241755205) (lf 811091) (lf 10940022812)) (node (lf 10920940896786848186376) (lf 1108007568553853078) (lf 1139544861982818492) (lf 12080472116)) (node (lf 6936804533563976614036) (lf 123710025162911) (lf 3391797) (lf 139653412798566)))) (node (node (node (lf 1335443) (lf 12416622745) (lf 13134550210374361710628) (lf 3539273)) (node (lf 29138736029701) (lf 6778626117) (lf 1080994218401956012) (lf 3506557)) (node (lf 1302673) (lf 16040714439) (lf 16712114357) (lf 109961766567966)) (node (lf 15906218149) (lf 14832853147) (lf 70927023808625) (lf 16643981379))) (node (node (lf 4764803079) (lf 33538661785629) (lf 9076870067985174806694) (lf 3211615)) (node (lf 5838725143) (lf 127008023109831) (lf 140203907735727) (lf 117657408552976)) (node (lf 1859747) (lf 123709085556937) (lf 136905708339384) (lf 13423108168)) (node (lf 1450033) (lf 68725718491165) (lf 3514795) (lf 123159664394326))) (node (node (lf 1677860873) (lf 9298010295745849426076) (lf 8121098345) (lf 3457383)) (node (lf 1269787) (lf 1695949) (lf 132507192107241) (lf 109961363914776)) (node (lf 127005338427527) (lf 565269) (lf 70926889492541) (lf 16644333688)) (node (lf 417811) (lf 69825364451415) (lf 3408169) (lf 139653010145376))) (node (node (lf 927828394321764486) (lf 1548473) (lf 2056427) (lf 3506547)) (node (lf 10537361557) (lf 14832771277) (lf 2023669) (lf 109961632350236)) (node (lf 1532077) (lf 991319) (lf 14093889002893577404478) (lf 138550545711156)) (node (lf 9002857884217955877012) (lf 122610245099679) (lf 3522869) (lf 16644923512)))) (node (node (node (lf 1409359877) (lf 4228358203) (lf 13208364209916567371814) (lf 3293515)) (node (lf 3556941829) (lf 109964384813188) (lf 62129856897103) (lf 3408255)) (node (lf 15100780689) (lf 1712209) (lf 16712130775) (lf 126454441230366)) (node (lf 1433647) (lf 16846119067) (lf 70926889590881) (lf 17046683715))) (node (node (lf 10134560903) (lf 11658617006051033448476) (lf 57731273498697) (lf 3473761)) (node (lf 87421443301511) (lf 1646665) (lf 8855513644349823500462) (lf 15771762704)) (node (lf 3557072901) (lf 132506252353737) (lf 8389615707) (lf 15033720928)) (node (lf 7583703085) (lf 123709890863261) (lf 3522833) (lf 15772336214))) (node (node (lf 110510650499207) (lf 69823216705567) (lf 132506789404873) (lf 3309933)) (node (lf 87421711769747) (lf 1695939) (lf 132507057856721) (lf 126454038577176)) (node (lf 3288653861) (lf 47834326425623) (lf 14020102025499227422780) (lf 17046986878)) (node (lf 1482805) (lf 69825364353055) (lf 3195179) (lf 16107044964))) (node (node (lf 1543675923) (lf 1597507) (lf 62129722662957) (lf 3408249)) (node (lf 1302559) (lf 15906480325) (lf 2007219) (lf 126454307012636)) (node (lf 1532067) (lf 5839069209) (lf 140204578824415) (lf 14362001475)) (node (lf 1396146674166186006) (lf 140202699579551) (lf 3473719) (lf 136355548954736))))) (node (node (node (node (node (lf 1106053) (lf 139654889193596) (lf 1106053) (lf 1106053)) (lf 3825639449) (lf 12987084341976450695248) (lf 3277117)) (node (lf 12013756563) (lf 1614019) (lf 110016824881924623630434348) (lf 3187075)) (node (lf 10671579287) (lf 6375989319) (lf 2056419) (lf 138548935098396)) (node (lf 7315267629) (lf 991305) (lf 1148555360443547838) (lf 1597540))) (node (node (lf 11074084997) (lf 12819325083) (lf 128108608413863) (lf 3473749)) (node (lf 1237015) (lf 56630687883271) (lf 69826438291503) (lf 83572547584016)) (node (lf 303139) (lf 62128917192777) (lf 1693423836756508728) (lf 139648580960286)) (node (lf 11879702695) (lf 6510321741) (lf 3227907) (lf 126457259802696))) (node (node (lf 11208417415) (lf 12685058221) (lf 8121032807) (lf 3391845)) (node (lf 963857191810515078) (lf 1044949476249747652) (lf 70926084202545) (lf 85772107743256)) (node (lf 94569074278532) (lf 712787) (lf 17114833147) (lf 876579)) (node (lf 11879686289) (lf 1135030266232406172) (lf 3440925) (lf 15033204832))) (node (node (lf 24740957921293) (lf 17114325151) (lf 1925227) (lf 3441009)) (node (lf 981886983818403986) (lf 1053962173398220994) (lf 1085497268139327664) (lf 138548666662936)) (node (lf 10920940896786848202788) (lf 999917328870719638) (lf 1139548161054572732) (lf 123157382692916)) (node (lf 11363464596172608667668) (lf 123710025195679) (lf 3391789) (lf 131956831289446)))) (node (node (node (lf 1204359) (lf 8120639513) (lf 1053968771877191842) (lf 3293511)) (node (lf 3556941843) (lf 1613893) (lf 132507057627309) (lf 3416479)) (node (lf 15100797085) (lf 14966989007) (lf 1728691) (lf 98966650126366)) (node (lf 11879686309) (lf 1794139) (lf 70927023841401) (lf 1597547))) (node (node (lf 13221666949) (lf 1548349) (lf 8781695141208057757862) (lf 3473751)) (node (lf 5838675991) (lf 127008023060679) (lf 132507192058063) (lf 9664225296)) (node (lf 1351843) (lf 132505178595529) (lf 1121531563521933496) (lf 1335363)) (node (lf 16040583343) (lf 68725987057693) (lf 3350935) (lf 136352864600136))) (node (node (lf 1122313) (lf 16980091037) (lf 7584161893) (lf 3359079)) (node (lf 12416393367) (lf 1044949476249747592) (lf 111225344864161882050265136) (lf 98966247473176)) (node (lf 843815) (lf 14698602707) (lf 17114816699) (lf 16107044899)) (node (lf 434227) (lf 53332690001951) (lf 3490079) (lf 131956428636256))) (node (node (lf 17043571204103) (lf 1564857) (lf 1941739) (lf 3359091)) (node (lf 10478164998020038606868) (lf 7315497029) (lf 811059) (lf 98966515908636)) (node (lf 385059) (lf 9076798001593970114710) (lf 2089087) (lf 15772057652)) (node (lf 9002857885867424759972) (lf 140202833862863) (lf 3424565) (lf 16107044971)))) (node (node (node (lf 1597587) (lf 16711622837) (lf 13134568226422339960868) (lf 3162443)) (node (lf 3556974613) (lf 6778560517) (lf 1135037413930401964) (lf 3539325)) (node (lf 1843359) (lf 13893165199) (lf 16980549813) (lf 117658348077086)) (node (lf 15906349229) (lf 14967070931) (lf 70927023808609) (lf 16644595832))) (node (node (lf 1543626759) (lf 68723570810925) (lf 1908841) (lf 3318163)) (node (lf 5838659591) (lf 127008023044231) (lf 140203773452495) (lf 123154966773776)) (node (lf 1351717) (lf 132505178579145) (lf 136905574121656) (lf 14362001443)) (node (lf 3288719377) (lf 139103322218715) (lf 3547567) (lf 14362116182))) (node (node (lf 4899086345) (lf 1564735) (lf 7584161865) (lf 3506535)) (node (lf 17044376608787) (lf 1679555) (lf 132507192107217) (lf 117657945423896)) (node (lf 95668720124038) (lf 1531274456344330260) (lf 68726792364093) (lf 16912449571)) (node (lf 12550840499) (lf 69825364451359) (lf 3457321) (lf 15435874404))) (node (node (lf 927837191354318991) (lf 1548465) (lf 1941613) (lf 3539315)) (node (lf 12684861595) (lf 15906513101) (lf 2056437) (lf 117658213859356)) (node (lf 1925293) (lf 712729) (lf 14093889002893577273406) (lf 139650057355316)) (node (lf 9002857885867424645268) (lf 140202699612319) (lf 3359031) (lf 16912449643)))) (node (node (node (lf 4630585349) (lf 4094124083) (lf 13208337187768711561254) (lf 3342667)) (node (lf 99516071190675) (lf 112163408068740) (lf 62129856897071) (lf 3441023)) (node (lf 1843357) (lf 62128917192783) (lf 17114783975) (lf 15771877406)) (node (lf 3288719399) (lf 9224371956933029675162) (lf 70926889525345) (lf 17047249022))) (node (node (lf 11208302727) (lf 11658900734477227884572) (lf 7047274597) (lf 3490145)) (node (lf 118208171548823) (lf 99135754491495030974873608) (lf 9372026984762365821102) (lf 131951059927056)) (node (lf 6778429477) (lf 123709085524113) (lf 8389615675) (lf 819235)) (node (lf 7583703057) (lf 139103322218653) (lf 3375385) (lf 131955757547606))) (node (node (lf 110511187370119) (lf 8523341871) (lf 136904835915977) (lf 3211631)) (node (lf 102814874558611) (lf 1794255) (lf 1085498367919587536) (lf 10201423896)) (node (lf 3825606695) (lf 12617996332616565440534) (lf 14020088513050138345532) (lf 12080144436)) (node (lf 11363464596172608782372) (lf 105784551419033653416149022) (lf 3244331) (lf 16643981412))) (node (node (lf 10134659219) (lf 565315) (lf 68727060930637) (lf 3424633)) (node (lf 34636696870935) (lf 15906611405) (lf 2056439) (lf 10469859356)) (node (lf 1925307) (lf 8120885273) (lf 140204310388927) (lf 14362894422)) (node (lf 1396149973103722518) (lf 8265145767599913156766) (lf 3506487) (lf 138554572243056))))) (node (node (node (node (lf 1204357) (lf 8120639541) (lf 15101321437) (lf 3547567)) (node (lf 14161240211) (lf 1630403) (lf 110016824868412175078228012) (lf 3219847)) (node (lf 12819095703) (lf 7449731143) (lf 2056403) (lf 139648446742556)) (node (lf 4094009381) (lf 598041) (lf 1148555359906676926) (lf 15435874371))) (node (node (lf 13221568645) (lf 12550824091) (lf 131407143297191) (lf 3490133)) (node (lf 1677910035) (lf 98530627489893313900199942) (lf 110620845065368920025317422) (lf 9663963152)) (node (lf 319523) (lf 53331750363153) (lf 136905775456441) (lf 12080021539)) (node (lf 16040468655) (lf 8389402717) (lf 3252619) (lf 13422649416))) (node (node (lf 13355901063) (lf 12685058205) (lf 7047274569) (lf 3424613)) (node (lf 1253401) (lf 936859236700815496) (lf 70926084186161) (lf 86871619387416)) (node (lf 1368103) (lf 745555) (lf 16980599003) (lf 1925155)) (node (lf 16174686381) (lf 1826911) (lf 3490077) (lf 126458870415456))) (node (node (lf 42333143965709) (lf 1144019321196232862) (lf 893035) (lf 3457393)) (node (lf 981886983952621714) (lf 1679437) (lf 1007715) (lf 139648178307096)) (node (lf 10920940896786177097736) (lf 1108007568553951382) (lf 1139548160517701820) (lf 12080414772)) (node (lf 103915996995749) (lf 123710025162959) (lf 3178801) (lf 136354877866086)))) (node (node (node (lf 1335431) (lf 3825639449) (lf 13134568226422340206660) (lf 3375433)) (node (lf 29139004497941) (lf 6778593349) (lf 139104127393965) (lf 3441021)) (node (lf 1302681) (lf 16040730831) (lf 9224480056518695862450) (lf 10603749406)) (node (lf 15906250925) (lf 6376104027) (lf 70927023841393) (lf 16107044931))) (node (node (lf 13221798021) (lf 68723570860085) (lf 9076843046387410583718) (lf 3490135)) (node (lf 5838659603) (lf 118210990497927) (lf 132507192058031) (lf 13087408144)) (node (lf 1368227) (lf 132506252353743) (lf 136905708437688) (lf 1597603)) (node (lf 16040452239) (lf 8389369933) (lf 3416479) (lf 138551887888456))) (node (node (lf 4899020807) (lf 139100905971885) (lf 8121032805) (lf 3408231)) (node (lf 10268876937) (lf 1044949476249731208) (lf 111225898279995991730552880) (lf 10201096216)) (node (lf 6912598055) (lf 14430134419) (lf 2072701) (lf 16107462768)) (node (lf 3959857203) (lf 69825498701903) (lf 3522847) (lf 136354475212896))) (node (node (lf 25840603766799) (lf 1564849) (lf 1958123) (lf 3391859)) (node (lf 10478164998020038606860) (lf 7315628109) (lf 679987) (lf 10469531676)) (node (lf 10994736881380318609442) (lf 794711) (lf 69827243663423) (lf 131953475846196)) (node (lf 9002857885867424759956) (lf 140202833862815) (lf 3473717) (lf 16108052592)))) (node (node (node (lf 873787397950718084) (lf 136901614280857) (lf 1892455) (lf 3195211)) (node (lf 29139004465157) (lf 112713432342661) (lf 1957999) (lf 3359103)) (node (lf 1286297) (lf 16040845519) (lf 17114800375) (lf 123155906297886)) (node (lf 15906218125) (lf 14967070875) (lf 70927023743073) (lf 16912449603))) (node (node (lf 2617434119) (lf 68723570810909) (lf 62129454243941) (lf 3375457)) (node (lf 87421443301523) (lf 7896134315035445444742) (lf 140203773452463) (lf 9664495632)) (node (lf 3557138469) (lf 132506252353741) (lf 2056315) (lf 14362632278)) (node (lf 7583703087) (lf 123709890977949) (lf 3383707) (lf 126458199326806))) (node (node (lf 4899151881) (lf 4228341791) (lf 8121032777) (lf 3539303)) (node (lf 32437673631771) (lf 1794253) (lf 132507192107185) (lf 123155503644696)) (node (lf 126455515504802) (lf 1761367) (lf 14020102025499227553884) (lf 16912769148)) (node (lf 12148170899) (lf 69825364418639) (lf 3522857) (lf 876644))) (node (node (lf 26939175837705) (lf 1515697) (lf 68727060930661) (lf 3252619)) (node (lf 14832345243) (lf 14027432077) (lf 2007267) (lf 123155772080156)) (node (lf 1532079) (lf 6510272585) (lf 14093889002892771967038) (lf 13422362691)) (node (lf 1396149973103820838) (lf 140202699579599) (lf 3408183) (lf 16913358972)))) (node (node (node (lf 2483200005) (lf 8254906427) (lf 13208364209916567142438) (lf 3359055)) (node (lf 99516339658901) (lf 1630279) (lf 69826572574799) (lf 3473791)) (node (lf 1253521) (lf 53331750412305) (lf 17114783959) (lf 131951999451166)) (node (lf 4228259887) (lf 1810525) (lf 70926621089889) (lf 117661166649416))) (node (node (lf 13355786375) (lf 12685107381) (lf 66528037642343) (lf 3514795)) (node (lf 118207768879239) (lf 114912455614661) (lf 1974385) (lf 136349106503696)) (node (lf 6778298373) (lf 132506252353681) (lf 8523833435) (lf 1335396)) (node (lf 11216124826914795126800) (lf 1008927827197264028) (lf 3424537) (lf 136353804124246))) (node (node (lf 110511187370117) (lf 8523341855) (lf 136905372803273) (lf 3285391)) (node (lf 837756402579759250) (lf 1925327) (lf 1085498367919587504) (lf 15771828248)) (node (lf 3288653833) (lf 122609976631447) (lf 14020102025498287898684) (lf 13087703092)) (node (lf 11363464596172608782356) (lf 105785658228184424664121374) (lf 3260715) (lf 16912449636))) (node (node (lf 10403094675) (lf 581699) (lf 68727060930605) (lf 3449251)) (node (lf 10551960982613777399830) (lf 14832738445) (lf 2023651) (lf 15771861020)) (node (lf 1053944579064430754) (lf 794697) (lf 140203773386943) (lf 15033172035)) (node (lf 1396149972701069334) (lf 9371954918371161129118) (lf 3522871) (lf 139654083887216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe04403c3730f65 0x7ac27d81f49013 0x7d629c857483d7 0x98c0bf480b84be) (w 0x1a34322426184c2 0x159a406c6630c8b 0x77a2b3c56b09ea 0x7ba2b5c1cd012a)) (q (w 0xd8a407c2470426 0x17d2408c51f07ee 0x164440548138d32 0x1a34345481587a2) (w 0x9740a481f68d17 0x16942d385dd02de 0x12642b948178006 0x140428385809033))) (q (q (w 0x3cc03f80de9037 0x15d427481f881e7 0x16cc34e85fd103b 0x16c6315862f0b62) (w 0x2cc315c1cd03f1 0x208628f8366903f 0x1a6434b4823817a 0x15d4413c689104b)) (q (w 0x14e41ec88298ab6 0x2dc05d80169057 0xd94280836a816f 0xd961f382a90177) (w 0x13242ab868b0cc5 0x20b604781de86d7 0x2002417c5110ac1 0x1582418c5130a2a)))) (q (q (q (w 0x454391483389fa 0x19e241bc7d1106b 0x159241cc6970d32 0x454390483b8a8a) (w 0x19fc2e2483d8f9e 0x117c3ff483f8bda 0x14bc29a85170f62 0x14d427985329083)) (q (w 0x14d634386168a67 0x210e090810f0e2d 0x20ea422c33b0811 0x18da423c2490a2a) (w 0x13c2424c6970d32 0x14aa336c5b70cda 0x19fc2f6484b8a22 0x2136157804a8bdb))) (q (q (w 0x17a2427c2650b09 0x1a3431148519026 0x214e10381e08c47 0xda231ec63f0c79) (w 0x14442974855855a 0x21661f5836690af 0x2ea42dc5450ac5 0x1a64344485d855e)) (q (w 0x218622f853290bf 0x7da431c50303dd 0x73442948658bea 0x145c28d87c290a7) (w 0x21a634c866090cf 0x14443b9486b8c9a 0x16cc2e3486d8a26 0x178431a861a8b67))))) (q (q (q (q (w 0x14ba2e3c16f05a2 0x21c63cf886f8a36 0x14443b848738f5a 0x144c3b048758a2a) (w 0xabc00b48778f5a 0x1454124856490f3 0x5bc2d685e290f7 0x21f627c83688bc7)) (q (w 0x21fe2f5868d0cf5 0x202a411c3fb1045 0xb32424c4051092 0x17aa178c2cb05e2) (w 0x1e5400b48818d1a 0x12242b347958ea6 0x189c31f85f09107 0x1b8422486d8910b))) (q (q (w 0x22261cb83fe910f 0x222e0f184ef06a9 0x1b92313c63f0c4d 0x4843b2488d874e) (w 0x21e61438878911f 0x159a448c1210f65 0x19fc33e489388ea 0x225e1f580ba912b)) (q (w 0x190c44cc6990c99 0x14fe29f85749137 0x102244ec5470739 0x17840b7489f8772) (w 0x228628b852e8bc3 0x17da34bc8690d2d 0x7342f581f90b5e 0x214e42985af840e)))) (q (q (q (w 0x1c463858711002d 0x21a605e80bf0172 0x1cdc3be80b70e29 0x5dc0ec40b790d2) (w 0x766097821502aa 0x1a3a2f6c5ed0d1d 0x17b42ad48698cfe 0x22961d6855a9147)) (q (w 0x1b54453c2190a65 0x22a61c18425055a 0x1d82455c37f0f5d 0xdfc36948ad86fe) (w 0x22c60e681dc915f 0x22a42998219115d 0x174a454c4250706 0x22a22f5c5eb0d1a))) (q (q (w 0x16d431848a986de 0x772459c5ff06ba 0x228e11b83ad1146 0x197616885350cb9) (w 0x15142c044a7894e 0x1a7433f85f8916b 0x22de2ba81f70bf3 0x169245cc0550d49)) (q (w 0xc2ee88bb8cee 0x90c127817e917b 0xc45d8618917f 0x7340fb48bb85a2) (w 0x230e09e84129183 0x18ba2d5c5ad0b55 0x4f40b245ad8c7e 0x1b1a462c44d0c5f)))))) (q (q (q (q (q (w 0x85429648c78216 0x97c45b48c98a26 0x22de29c859107a2 0x104a465c5190a55) (w 0x552466c13d08a2 0x6a40aa48cf834a 0x234e097815491a3 0x63e271818f09b9)) (q (w 0x23562c184f50a55 0x125626e818f0929 0x1bb226ec54d02fd 0x1694001454d8122) (w 0x16dc43245a58b4e 0x16de09e87b48b4f 0x21960d481a504f1 0x235e3d184770f55))) (q (q (w 0x17fa2ebc5b50bad 0x7340f048d98b6a 0x17ca46dc095040a 0xa443d145b58b6a) (w 0x22f40b74291852a 0x17762ee816e917b 0x103a46ec4ed03ed 0x11443ed48df89ce)) (q (w 0x186630c82d091c3 0x199a471c23f02fd 0x239631d86678cd2 0x18420ecc1d90a1d) (w 0x19142e948e78c8a 0x6460c881ee91d3 0x1532475c09503c1 0x2a40fe454d812a)))) (q (q (q (w 0x23be274857491db 0x16862d185a10005 0x17522d1c25f11d9 0x17062e085d58cd2) (w 0x23aa26ec47309b9 0x16fa478c1250252 0x15142c145bf8cfe 0x233e09788ce91e7)) (q (w 0x1d8247ac1cd03f5 0x11440b348f7864a 0x13a42ad48f9827a 0x1a4c2f888fb83be) (w 0x23f61d487048d27 0x155a47fc6990ba1 0x8d42ac490188ee 0x14d4319490388fe))) (q (q (w 0x144c298453585a2 0x9144714905842e 0x15c434b84ca91c7 0x4bc46888d48d2f) (w 0xdd43b148d18092 0x146446848d58d9a 0x1f0a213c427084a 0x1ec2468c2ad06ea)) (q (w 0x109c37388d1070e 0x592212c425114e 0x1a6432144278bae 0x13b420845f58bea) (w 0x191c483c1e111a3 0x1a3c303867f0be6 0xbd426f45f38d2a 0x454133490989c6))))) (q (q (q (q (w 0x6340b8817304f2 0x7b40f7802b028a 0x242e24c8570831b 0x243606b80d90b8d) (w 0x6660e384d30331 0x14b2487c67f0d39 0x21ba488c51908b2 0x21a432349138a26)) (q (w 0x245e1f38362922b 0xd8a48cc11d04a5 0x1ac248dc34d07c2 0x238a48ec05700a6) (w 0x161248fc2490fee 0x217c326492187de 0x11dc20d855910bf 0x5140f649238816))) (q (q (w 0x14c2492c17303aa 0x19fc332492788ba 0x199620d86510996 0x14e424c858f1245) (w 0x11dc2c786649247 0x202a494c40b0932 0x13bc1ae492b87b2 0x13be2fd862d03fe)) (q (w 0x17ec2bc84e903fd 0x194c33f86690d3a 0x804299492d8ca2 0x8dc1d8888a925f) (w 0x80c366488b8132 0x1b62499c5131263 0x14ba49ac41d0816 0x24d2499c2011266)))) (q (q (q (w 0xf642774935886a 0x1b1a277c25f0166 0x19a42778937822a 0x53437389350ca6) (w 0x92449186e4926b 0x117c0c686e1045a 0x24d415186d30db2 0x1b540a682030d9a)) (q (w 0x140c28b851b0dce 0x804365893309e6 0x7fa0c6c92f086a 0x106c30384ed0bfe) (w 0xf64495892d0d46 0x106a2ffc25f0166 0x19fc323492d925a 0x157448a84108c8f))) (q (q (w 0x1fba48ac4830272 0x632497c7a908be 0x158a0c6c2090242 0x243c328493388ea) (w 0x194e3348652921f 0x245249ac14d0839 0x23fc32649158472 0x23fe101886c8c9b)) (q (w 0x22f249cc06f1219 0x35c06a806d00de 0x1562036c0ff0206 0x48436d40d788ee) (w 0x636104818d1277 0x222a49ec4970b01 0xd52445c6250bde 0x19a43244885910a))))))) (q (q (q (q (q (q (w 0x19a622c85328c93 0x24fe2b2850903dd 0x14644a0c5130a5d 0x8040c681211262) (w 0x21a433e418d8412 0x8c01281ea8cfb 0x82410586e28047 0x1140aa418d831a)) (q (w 0xfc21741558352 0x21a61b887be8353 0x1f724a1c3b10e05 0x21a43d64945889a) (w 0x97c2c7882a90d3 0x16ae2d580029057 0x3b407880651219 0x252628e842a928f))) (q (q (w 0x251a4a5c3e90175 0x1c4037890d0472 0x17142e5810301fe 0x12642c785fe80df) (w 0x172e1b8892e8b8b 0x156a2ffc0b30e3d 0x102c20d49478762 0x6460c881f0929b)) (q (w 0x3124a7c3e91041 0x124a062c007000a 0x158c2b281930772 0x14bc28181ed09fa) (w 0x102c20e49518a26 0x1b824aac2a312a7 0x160a4abc6a5037a 0x116c166495989ba)))) (q (q (q (w 0x4840c6495b8676 0x3400280a2831b 0x194633f865092bb 0x906125824102fd) (w 0x5de0b8817704a5 0x15ca129c6070b9d 0xac44ad45cf8a72 0x161425984dc92bf)) (q (w 0x13f42c449618b12 0xa3c3ef45878b0e 0x98c2c245898f5e 0x5524b1c4f509e6) (w 0x4bc0ac4155825e 0x55e097815682b3 0x12ea25cc46f0971 0xa1c15c44bb88de))) (q (q (w 0x1036145840c8573 0xa6215bc287056d 0xa1414e4299850a 0xa6e142829a853b) (w 0x124a25ec46f0979 0x11b4248449388da 0x51609681448923 0x203a0a1c12d0285)) (q (w 0x119c243480f813e 0x12162338484890f 0x12a2153c27f054d 0x8142b544a988d2) (w 0x249e28c89268ad7 0x249221dc43b12a9 0x10dc494492582f6 0x248e21b89229253))))) (q (q (q (q (w 0xa40bc125102d 0x17640b740038b52 0x17662ed816e8b53 0x62a0b7c5df02dd) (w 0x1804110418b8bca 0x176e30a82d08443 0xb422efc61705a1 0x187416845e58c36)) (q (w 0xc2630f830885a3 0x13c2300c66f09e1 0x19d427846158ce2 0x13c633984f08c2f) (w 0xc22110c6990441 0x1a340c543098d32 0x180634686008317 0x170a30ac67f0c29))) (q (q (w 0x18fc2e645c38c7e 0x172630385c88b9b 0x16a22ddc6070b75 0x1a142ed45a98d0a) (w 0x176634385d88bb7 0x182a2efc6870bbd 0x197c0b746078cee 0x182e31a860c82df)) (q (w 0x1792001c6350005 0xb6c00b45e58c6a 0xa26144801685b7 0x5a142c285002d) (w 0x9ec00b460d8f1a 0xa1e143801684f7 0x5a145c28b002d 0xb8400b42d585aa)))) (q (q (q (w 0x186e3c2801685c3 0x5a30ec779002d 0x1e7400b461f8f32 0x18fe3c880168c6b) (w 0x5a32fc77d002d 0x1b4400b466f8f12 0x19ce3c080168ce3 0x5a33ac75f002d)) (q (w 0x1bc400b46778d5e 0x5600a82e4802f 0xb9233fc72f05c9 0x44172400b8016) (w 0xb963a5867e8023 0x1832206c1330819 0x1cb413d460d8e92 0xa2e099828a84f7))) (q (q (w 0x187230dc73f0c35 0x1d5c30f461d8e66 0x18d63ad86348c3f 0x197a31fc74f0c7d) (w 0x1d0c337465f8e6e 0x19c636586708cdf 0x19d2339c73b0ce5 0x1aa433b46758e52)) (q (w 0x5e37580168cef 0x105233fc13d120d 0x1744af4685827a 0x64401281448d0f) (w 0x543ca468d83e2 0x1a663f9800b0022 0x16d432388d103b9 0x11dc2ac86950d1e)))))) (q (q (q (q (q (w 0x1592354c13d089a 0x155a357c493032a 0x1a2c07f80d701d6 0x24ac351869b04a6) (w 0x11dc29c83d904be 0x149443f81de81d7 0x171a368c207039a 0x104c233818505da)) (q (w 0x12643b446f18822 0x11243b3472d8ede 0x1abc2b0472f8ede 0x3fc49c81028d5f) (w 0x10423a4c10300e2 0x1d7e27385ef0c92 0x4f422686a903ba 0x1aa4274877988ee))) (q (q (w 0x10cc24b85728d53 0x7b23bec5050a6e 0x24940ea87818056 0x104427385568f0b) (w 0x22ea3c4c6450d16 0x124a3c6c349068e 0x7b43c8c2fd0326 0x13f428185630aca)) (q (w 0x1e762a285848f33 0x7bc01581930289 0x159c2b2850903da 0x7543c281ee8057) (w 0x7140e0817e83ab 0x71605385a48383 0x102c24c814d0835 0x21fe1e4853e8f0b)))) (q (q (q (w 0x22ee18e832105a1 0xda223cc4790991 0x5344a648d18a0e 0x49c0928164920f) (w 0x179432d8486924b 0x196e2ea8680890f 0x1e72495c4531289 0xfc434c49398a3e)) (q (w 0x23cc49c8317128b 0x15242b249558a3e 0xfec132893892bf 0x97c1e8857692cb) (w 0x25a617e856492cf 0x25562a2885b12aa 0x7da4b5c2a91021 0x52c0fd496d89d2))) (q (q (w 0x25c624c841892df 0x96c2ba49738816 0x4ac208873c84b7 0x2ac0e24975824a) (w 0x25de05481f8838b 0x20724bcc25301fd 0x190431b88d9104a 0x1e5c23b840e903b)) (q (w 0x25ee13e82830f06 0x1e2211dc6030475 0x1d54301c477074e 0x155a4bec1250e7a) (w 0x14f42ad497f874e 0x147c2c549818462 0x67c0d085729307 0x176c32c8484930b))))) (q (q (q (q (w 0x16a42f345db88ce 0x9640fb41bf837e 0x148415683628bcf 0x12160c28484930f) (w 0x10422f3c1d10bcd 0x13b420e446b88d6 0x262e0cf81f69313 0x2636093812502cd)) (q (w 0x25324c7c0390839 0x1a020cec1a1033a 0xdc4c741a18c92 0x20141fd8722806f) (w 0x264612a81f6931f 0x59a4c9c4ab09c5 0x14242b2499580ae 0x265e28a824903e6))) (q (q (w 0x10a24ccc4ab0b0d 0x12ac22d899b855a 0x11ae233846a933b 0x267e24181830ab1) (w 0xa122acc8df0ab1 0x122c0a248df805e 0x268e00f81669343 0x2c00a80110c35)) (q (w 0x196e32d816a934b 0x247e1248757123d 0x269e28f84ab0861 0x2ea46fc12d11bd) (w 0xf1c05d49a9814a 0x213a4d5c0a5053e 0x213e4028723131e 0x7ea4c7c5410ae5)))) (q (q (q (w 0x122c42d49ad8152 0xa1a127c515049e 0x4432f49af802a 0x26c63dd80150016) (w 0x12ac1b6850b0851 0x162a4d9c45b055a 0x26cc21481550a0a 0xab429084ab134e)) (q (w 0x26ce4878576934f 0x5a24b0c26112c1 0x139c2ae49b58c9a 0x9844ac49b78822) (w 0x59a4acc1c70386 0x102c0a6841311d2 0x26ee0a681669373 0x10724d3c45b134d))) (q (q (w 0x102c21e8907060e 0x12ac48449bd829a 0x2426255895908b6 0x116c4dfc2ad0599) (w 0xcb419a86989383 0x27162fc88149387 0x271e1b180470185 0x17924e4c8d90cad)) (q (w 0x17422f2c3cf0792 0x23a420945a78b4e 0x23a6092812b131a 0x272e3d883fb0e25) (w 0x102c0a689b50839 0x170c06549cd887a 0x23824e8c5fd139f 0x70c0bf48e188aa)))))))) (q (q (q (q (q (q (q (w 0x16043fc41c3838e 0x4b40f649d388e6 0x11bc4e949d58262 0x275e1d387e893a7) (w 0x7c2127c24f04c1 0x85429749d98a12 0xaa415789ae93b7 0x54008863e935f)) (q (w 0x239420249dd8fde 0xfe41b148e589a2 0xa7416549df8552 0x6ac46949e185e2) (w 0x27324f1c42f0852 0x11c420649e5837a 0xb3401382c4881b 0x279e14e82c4804f))) (q (q (w 0x12ea3c0c78103dd 0x24e445a89e9835a 0x25a64b4885a9273 0x155a4e3c9c71041) (w 0x24ca42fc78510be 0x27240fe4933845a 0x25340ad84ca93d7 0xa224f6c6670822)) (q (w 0xa7416349ef869e 0x27ce18d840493e3 0x14aa4fac5390ae1 0xa7c16649f78a2e) (w 0x27ee10a853293f3 0x7b24fec0a90e29 0x140c2b187811342 0x1e6429749a189fa)))) (q (q (q (w 0x5440fd49ff8492 0x17842ee8003038a 0x280e1f883629403 0x2816255845b0851) (w 0x10aa4cec51f1339 0x145c2b68429084a 0x281e18982b8884b 0x20c0734a098846)) (q (w 0xf1416b83c09417 0x126429c836a8783 0x180434d43c58b1e 0x163c29c8696941b) (w 0x163c07546978932 0x199c26740eb8166 0x189e3138354941f 0x284628e84ab12b1))) (q (q (w 0x216a0d4c03d0351 0x12cc120827909ae 0x167430144d791e6 0xc4c21184ba8c07) (w 0x13d41b189630b02 0x174144442389f2 0x126c150841892c7 0x284e24c85768543)) (q (w 0x14b24d0c9a10f31 0x22a4215452d8a32 0x93c26b48a98852 0x285619d84e4849f) (w 0x104250bc90f0ae5 0x7da50cc40b086e 0x19e250dc1270252 0x20c1b34a1d9026))))) (q (q (q (q (w 0x287e28d83970732 0x30a510c3830efd 0x287c1b38a23820a 0x146c1cb83990432) (w 0x289610a875c943f 0xd9c04180c71445 0x288e1cc851b072e 0x1a8c129825f01fd)) (q (w 0x2822513c81507a2 0x14cc2c0842308be 0x1e6a211c51b1142 0x1e5c2118a29944e) (w 0x1c3c090877f10ae 0x29451186cf017a 0xe6c069836706c6 0x287c28d83970732))) (q (q (w 0x7bc0eb88de8847 0x16c41ae48df83d6 0xdd43bd45b187b2 0x288e1b7877a943f) (w 0x4843bf4a2b8846 0x287c3678a2b145b 0xe0451644238846 0x28b621187931457)) (q (w 0x28b4517c3890d9d 0x10a2211c4230f26 0x12ac2c04a2d8556 0x25e43184a318a3a) (w 0x46408880e092f3 0x266e290899a9467 0x2cc140827f0b61 0x9fc4bc835c8b63)))) (q (q (q (w 0x2c13d49798502 0x28de1978a35802a 0x28e63bd83650eed 0x38251dc09903bd) (w 0xda251ec117021e 0x19ec2924a3f8a42 0x215629088549483 0x290e141827f1269)) (q (w 0x28ba51bc337146d 0x9c4f34a2b9456 0x291622e878693cf 0x291e141827d1185) (w 0x39a213c4270c95 0x3dc2b285490216 0x1e4c211824d0a22 0x4541df4a499456))) (q (q (w 0x16d43254a4b85fa 0x158a527c1e1149b 0x88c11485651496 0x108c52480e501c2) (w 0x292651587930a22 0xda2525c2a906d1 0x28e2528c3670622 0x1b3a51cc375070e)) (q (w 0xefc51c8a538242 0xbf400a808301ba 0x43c07140dd8f16 0x294252ac1171473) (w 0x1b3c1ba877b0a36 0xbf400a80dd14aa 0x14443c585650ac6 0x7ba06ec083010e)))))) (q (q (q (q (q (w 0x117c4fb4a51842e 0x77c41f80ec94ab 0x8641bc86ce907f 0x296610a81ee94af) (w 0x1dfc09083750d9d 0xe0c3674a5b86de 0x1dfc42b821914bb 0x296c3bd84fd10b2)) (q (w 0x1524041808701c6 0x2a410281f894b7 0x8644374a5f839a 0x298e30085f694c3) (w 0xa0453086cf14be 0x29960e685110506 0xf641ae86010c51 0x97c532877b0166))) (q (q (w 0x73452d80db0e1e 0x15143cd8a590eba 0xa0413f80dd0a6e 0x21403f85110506) (w 0x88c1268a38810b 0x37622e88ca81b7 0xa0404c888503bd 0x174c0b5488584fa)) (q (w 0x36e06d80849473 0x21643bf83a91109 0x8141ba877b0a36 0x1bbc071875d039a) (w 0x36c367824d0492 0x20c042822d0446 0x1e4c2118a49010e 0x23c41f40859456)))) (q (q (q (w 0x290a06dc1cd046e 0x734336483f888e 0x292641f878690b3 0x146c1bf8a4b0eed) (w 0x25ac514870e9497 0x2143cb80d313be 0x29451587930a36 0x28a61bf877693bf)) (q (w 0x1e4c3bf8a4b13be 0x7343ae49df9456 0x289c3874a4b8c02 0x297405280d3017a) (w 0x30c0848584944f 0x296e11285848213 0x1e6c08480bd01ce 0x1e5c211835f144e))) (q (q (w 0x1e4c28d877f010a 0x277c1a785071456 0x299613280e6944f 0x146c1fb8585044a) (w 0x1b3a533c34f0a0e 0xe0c045875d14a2 0x188c3008355039a 0x39c40a82230d36)) (q (w 0xa0c13e82810e1e 0x1dda073c539074e 0xfe41bf80bb0552 0x289c533879b01ce) (w 0x277c27c850d069e 0x1dfc51587930846 0x39e3bd80850f2e 0x13641fcc97b0f1d))))) (q (q (q (q (w 0x160c2998279086a 0x1082311c51b0432 0x45c0704421829a 0xb0c29949df800e) (w 0x21c1b4821901a2 0x146c4ef827b00fe 0x8a4112862280ff 0x1e6c03f8a0b0446)) (q (w 0x18944128649102a 0x1fe38787970c42 0x50c112c51314a1 0x17c03482970062) (w 0x5cc11382230016 0x20c505827b01c2 0x86406840698f16 0x26408b86ee8287))) (q (q (w 0xda416189050eba 0x50c02f827b010e 0x1fc1aa808b00d2 0xdfc3678777021e) (w 0x1dec28d80e70706 0x1e4c211827d0502 0x1e5c3bf83a71456 0x11344bd4069810a)) (q (w 0xdbc034407f8f06 0x1e2c51b40698efe 0x39e1148a5a810f 0x18a4430864507f1) (w 0x2cc1b8835d0eee 0xfbc1f4870f0ef6 0x50e140827f078e 0x25ec3ae88590c85)))) (q (q (q (w 0xa0c1408513044f 0xb0e1b887768453 0x1dea1f7c12100d1 0x168c387837b07d6) (w 0x290c0a6865711b2 0xfe622f8777031a 0xa0432782151495 0x14cc52185390506)) (q (w 0x190c52343f987f2 0x1d743c181cd0cda 0x146422c852b0a26 0xa0c14083f90f0e) (w 0xdec3bd43f98a72 0x1d74289862190de 0xe7c377818d01b6 0x21843bb840901ee))) (q (q (w 0x1164295462381a6 0x36c51248598a32 0x102407b839f0dde 0x188c06dc20101a6) (w 0x25e2311c08707f2 0x18824bcc25f07b2 0x18863cb85390452 0x97c4efc1150e1d)) (q (w 0x194c34f85731417 0x249c3c384990832 0xa0c13f86210eee 0x1e5c29c82290b1e) (w 0x289e321897a8c43 0xa0c1408215044d 0x1884113c7970a72 0xfbc36786230f1e))))))) (q (q (q (q (q (q (w 0x2143cb842300d2 0xd72310ca2b0f26 0x11343c14623815a 0xa0413f8622946f) (w 0x292e12f8a5e8c47 0x188c3bd83eb0e1e 0x13c430b85ad11b2 0x14e41418281039a)) (q (w 0x111c3c344f1878e 0x85443089110eee 0x1e3c278875d0a26 0x21c06d4623946e) (w 0x294451b878e94a3 0x188421a86230a66 0x1e5c51587930846 0xfbc3678069010a))) (q (q (w 0xfa404181088847 0x13d427c8a1f129e 0x145c1f786cf0a56 0x1e4c03484230f36) (w 0x226c52140699456 0x1e3c3c3810992f6 0xdec3bb845f08ba 0x14dc49e4621886a)) (q (w 0x9fc44c866d0832 0x289c311c2830502 0x1dec1f484350a2e 0x1b3c3ae81cd0c42) (w 0x291c09e8a4e8c43 0x10d404a8783127b 0x1d740e6820500d2 0x1dda034c3ef0d9e)))) (q (q (q (w 0x28de22e8a27870e 0x25ec3c7845f144d 0x1e1c521864f0c8a 0x145c2958435146e) (w 0x108c3cd80690a26 0x1e4c04283ef0d9e 0x29942c240699456 0x2160738507069a)) (q (w 0x2144a780c1138d 0x146c034800d07d2 0x11c1b34085818e 0xcbc008404786c6) (w 0x3063c580db066e 0x21bc06082270f1d 0x146c02384f9069a 0x21ba060c797086a))) (q (q (w 0xfe43c782270452 0x1e5c29c84350182 0x288403480850f36 0xdfc519877e810b) (w 0x2ec1a682af0eee 0x2fc28d800d008e 0xe5c0068a328183 0x117c084878e81b7)) (q (w 0x1dfc1bf87770213 0x36e060843501b6 0x1c3c114c58f1015 0x20941f483eb0f36) (w 0x25ec1bf86430efe 0x116422e878f0eee 0xf1c21a80db0f0e 0x21436787970182))))) (q (q (q (q (w 0xe1c367408580d2 0x1b3a06dc0bf0183 0x340708387022e 0xfbe22e877700d2) (w 0xfbc1f5837f0efd 0x5121f7c45d0eee 0x36c05d43f982e6 0x1ddc03482b507de)) (q (w 0xe5c02340db88ba 0x146c03480db0732 0x1444111856281b7 0x7cc07c85688733) (w 0xd341cc80e504a2 0x4d423a85070a1a 0x104c20780470eba 0xa0c13e8783148e))) (q (q (w 0x144421a851b001a 0x3e610c86ce81cb 0x215c3cd870f0b46 0x146c1f483eb031a) (w 0x86442b4251829a 0x29741f7c51b0733 0x191407282510efe 0x290c32b864f11b2)) (q (w 0x21406d8787086a 0x13e4295408580d2 0x39628d804701b7 0x24f2128c00d1479) (w 0x7343c18095087a 0x14cc10082150eba 0x3941cb82510d9e 0x12f2072c08500d2)))) (q (q (q (w 0x10bc2148153062e 0x94628d852a82a7 0x2ec186834d0021 0x146c16682f106d2) (w 0x94201ec03d008a 0x36c1b4442389ee 0xad4211842f008a 0x1a404280e50f0e)) (q (w 0x1141b440858a36 0x103c40684c881b7 0x108e1bd86ce81cb 0x14ac27b81a913c1) (w 0x1464002845d0562 0x1dec03482c30353 0x239c4bd4569810a 0xe5c08e80e0901b))) (q (q (w 0x27861b8877a91cf 0x27a62c089e90b09 0x25e43cd4a278a2e 0xcec008839b144e) (w 0x239c20483330656 0x1dfc00680d30f16 0x1c3c05989e10eee 0x144c52c439b8ef6)) (q (w 0xe4c07b80e091cf 0x108207bc00d0736 0x21844a843938932 0x3da1cdc2150492) (w 0x2142b4877f022a 0x10d4084406980d2 0x42652b853281ef 0x1a603480851445)))))) (q (q (q (q (q (w 0x21603483810f25 0x108627e8507008d 0x4840348a2f0f25 0x77a034c0850efe) (w 0x4845174085839a 0x21e00880868ad3 0x2740eb834f0111 0xfa420440898172)) (q (w 0x25e60088a3492a3 0x21e197878b010d 0x14924bcc78b12f1 0xf8444e4a238cf2) (w 0xf841f38978913b 0xf8c2a5839c945f 0x1bbc11b88849467 0xee41dd8797110b))) (q (q (w 0x17c1634a35873e 0x14841568430947b 0x297c02989d0949f 0x20ea528c0a9040a) (w 0x97c3cd88a104e6 0x1c3c377808f14a2 0x48c08a811d0d5a 0x48436785110772)) (q (w 0x287a528c5690f26 0x1e5c278879b07d2 0x8145288a350812 0x13c609086cf039a) (w 0xdd43bd821510dd 0x11645248776943f 0x144c50f4a3588be 0x48436784f10eba)))) (q (q (q (w 0x3e2278c5690f26 0x24f408e86ef011e 0x1e0c10a875d039a 0x80421a85690f26) (w 0x3e62b487930a5e 0x25cc3cd81430c45 0x50e3c1889904fe 0x26436781190ddd)) (q (w 0x1e1c0c6893d146e 0x1d743c181cd0286 0x3e428985110a52 0x3e621a85690f26) (w 0x14643cd89710f0d 0x9fc21a80f90a2e 0x22642b487930506 0x1e6c1c9878681f3))) (q (q (w 0xa0c13f85170a32 0x226421b8a428287 0xe7c1db88848727 0x12d44bc8a330a53) (w 0x14e43364623884a 0xe4c3c386230f36 0x1d743cb8783039a 0x13dc27c85130a22)) (q (w 0x14cc10081430a56 0xa0c140889901f2 0x13c42b4879300d2 0x14ac288807e81f3) (w 0x1fe2b487930a32 0x14444bd84370f05 0xe4c0a1852a8727 0x3e4321807f0f0e))))) (q (q (q (q (w 0x1b3a0a1c5690f26 0x5340fd8219015a 0x7340a1865711b2 0x146c3bd85330402) (w 0x15a43c983930a56 0x3e4321807f0f0e 0x15a43c98533144a 0x1514490870e80ff)) (q (w 0x8643678621135a 0x195c46c88c104aa 0x80428b814d1486 0x228410a875d039a) (w 0x1fc21a86430726 0x1e6c2b4879301f2 0x53450588c08287 0x126420c865711b2))) (q (q (w 0x9fc03f84350286 0x1e4c51282010506 0x13bc4ef46218ad2 0x21bc3bd827f029a) (w 0x126420c86530c42 0xa0c13f83930286 0x3e432185690f26 0x3020a1c07f086a)) (q (w 0x1d74289852f042e 0x11743bb8783119a 0x1fc0a187870a32 0xa0c13e80f90c86) (w 0x1c3a03fc5690f26 0xf1c1f2857904be 0x185434e85290812 0x12ac4bc879b0a72)))) (q (q (q (w 0x12540e68497095a 0x144c288875d0f2e 0x19a422c852b0402 0xa0c140878b0a32) (w 0x2cc459881e8183 0xf943cd870f04be 0xf1c140827f07c6 0x26b405489d081f3)) (q (w 0x1ab4387808f00a6 0x53409181150dde 0x1d740e68201023a 0x15a43c982190d9e) (w 0x1e3c0608787042a 0x15a43c984f100fe 0x1c3c08884228287 0x22843bd879b09de))) (q (q (w 0x23343ae851310de 0x53432786530c8a 0x21843bb8783107e 0x1e3c06087870286) (w 0xa0c13e827f00fe 0x1fe27885690f26 0x3063bb838714a5 0x14ac07bc0f71489)) (q (w 0x153c2b487930182 0x15440682bc8183 0x1e3c3bb86ad08aa 0x25e4043832b0662) (w 0x153c18d827d04fe 0x14cc22182268287 0xb0c19d80f70f1e 0x14643cd877b0f0e))))))))) (q (q (q (q (q (q (q (q (w 0x15a43c985170a36 0x14a2113c54f00fe 0x144c1ce875d039a 0x89c06084f509f2) (w 0x15a43c980690286 0x2782060c18d00fe 0x1e1c219850b06c6 0x22640b4883f028e)) (q (w 0xaf4309860f0bae 0x1ddc35681bd00aa 0xcc4187830b0f1e 0xed44bc80870656) (w 0x63418d827d04fe 0x50e288852b086a 0x1e1c21985050d5d 0x22640b4883f028e))) (q (q (w 0xaf4309860f0bae 0x1ddc35681bd00aa 0xcc4187830b0f1e 0x9fc4bc80870656) (w 0x14440c6831b04fa 0xb0e1398564844f 0x10d40a182270a8e 0x144403f88570a56)) (q (w 0x15a43c980c10f2e 0x20fc43584cc8287 0x1ab422a81bd0932 0xcac198878f0eee) (w 0xe7423a8979010e 0x144418d80690ac2 0x26d2034c5690f26 0x11540de883f00aa)))) (q (q (q (w 0xcc43c787770d5a 0xed44bc80870656 0x1e6c3c3814d00d2 0x13f428085170a32) (w 0x1e4c06087970286 0x1a60c6807f0ad2 0x28d420784c10f1d 0x14642958783086a)) (q (w 0x53427487870af2 0x194c35081fd03f2 0x18b42d688d90c8a 0xd742d886310c52) (w 0x1c3c28980b304be 0xf8c1f2875d0f36 0xc343bd897901f2 0x63403483c7145e))) (q (q (w 0xa0c13e828104fe 0x1a603f85690f26 0x9f43c188cd1449 0x14644bd88570506) (w 0x191444c883f0f0e 0x15415e86110c1e 0x1e4c13e827f08aa 0xccc3bb831b0ad2)) (q (w 0xce435683370f1e 0x2972034c07f00d2 0x1fe034877f042e 0x21e29782491341) (w 0x1914523875d00fe 0x1e0c52180f70c9e 0x1fe21a845d0f0e 0x28a2060c5190a5d))))) (q (q (q (q (w 0x1fe034877f00fe 0x1fc03481090efd 0x3e4128877a81f3 0x1a4510407f80fe) (w 0x1ddc07b88a681f3 0x144407c86cf06fe 0x1a603f80690efe 0x10ba03fc34f10a9)) (q (w 0xab428d89e3007a 0xcb4271403d88ba 0x17418682c681ef 0xd8a07cc0bf0176) (w 0x28ac3c941098572 0xd341b3406980d2 0x89e27c88548287 0x160213ec2d707fd))) (q (q (w 0xbec14e427f87d2 0x27ba141c2c5004e 0x148405d8367056a 0xb6016829c857b) (w 0x10c2198c51d0851 0x171a19cc4ab0a3a 0xa821aec25904ba 0x5433842a18882)) (q (w 0xe4e36f800b0022 0xe761da834d1139 0xf9619583330021 0x10663f7800b13b9) (w 0x108e28f834d1405 0x110629c82371149 0x25ba24ac2350ab5 0xa8c20e44cd816a)))) (q (q (q (w 0x1042277c12b024e 0xa3c20944f188ee 0x4ac09286450a03 0x15a624c841a8a53) (w 0x140609581250a01 0x19ea2d6c1bd1249 0x14844f145b18f12 0x1cc422f874c8c1f)) (q (w 0x49c20d84ef0932 0x7c2308c4350256 0x44438446138a1a 0xe2436446158166) (w 0x1d42311c1210c43 0x18a621a862313f6 0x188c3a887470735 0x18b605681fa8737))) (q (q (w 0x204c10a886f0e6a 0x1cc402b81670ba2 0x4a409382090736 0x4843648515024a) (w 0xe6e31486230ea2 0x188e1cd83790e71 0x85c28a89a10a5d 0x188e31186c90492)) (q (w 0x188c39a851510dd 0x14744794623842a 0x18c61c087388c53 0x188c356c3810ea1) (w 0x106a1cdc39b0e72 0x85c43746239366 0x17e42b946cf8a26 0x1c2628383668ddf)))))) (q (q (q (q (q (w 0x1c3e28d851313b5 0x4ac09483450cd9 0x10d429687408f07 0x1e0c32184111432) (w 0x14b6095812508ee 0x14e43c1c8a10eb1 0xe6c3aa873d0a5a 0x14b638787350a26)) (q (w 0x263402b81210d91 0x13bc32b818d0bae 0x1cc43a08533086a 0x14b43a688611222) (w 0x13be38787350a26 0x4ac09483450c01 0x13be10a84ee8a5b 0x190c44c86110f05))) (q (q (w 0x1cf410a84770822 0x117422f87410e9a 0xe6c3aa812b024a 0x10d438787350a26) (w 0x14a6294864e8c23 0x1ce438783770e69 0x13be308873109de 0x15a609581270ad1)) (q (w 0x15c2277c4ef13f5 0x1a9a308c5390796 0x48439c46a7823e 0x48431847838b36) (w 0x1b22318c4ef0ea2 0x13bc3a886310716 0x14940d089748717 0x166439e844908ee)))) (q (q (q (w 0x13bc3a8839b0eaa 0x18c4364820d0e9a 0x23a20d0c4ef0ea2 0xb144ad828d009a) (w 0xe0c22787390676 0xab40d0845b0e7a 0x1b24106838b0e62 0x68627787510c62)) (q (w 0x13bc106c3730ea1 0x25d20d0c1a10e6a 0x1d421c5c73d08ee 0x1492318c4ef0712) (w 0x10e41cd87550f06 0x1d440d087410e7a 0x82c31886c909de 0x1802318c4ef0ea2))) (q (q (w 0x18242ef853b068e 0x4a41ab828f054e 0x12043a2872b0002 0x19ec322841312ea) (w 0xc1c1cd8755024a 0x19e444c841d0836 0x1cf421c812b0c62 0x13bc3a881a10e82)) (q (w 0x19742544001824e 0x1cac0b685390a76 0x25d423b84810e8a 0xe6c3aa867b0c8a) (w 0x226420e841b060e 0x10e409586310cf2 0x1d440d087410e7a 0x1cd4296812709de))))) (q (q (q (q (w 0x6318867b0002 0x5b609281271329 0x149207bc4b101ed 0x1d020d0c59908a6) (w 0x145c28c87590ad2 0x49c102862c860f 0xe6e00087270252 0x10ea212c4ab0849)) (q (w 0x1cc439e87410a52 0x10d4093845f08b2 0x80c30a81fa8877 0x43938129024e) (w 0x6cc10c82788953 0x286c462822d04aa 0x25f42e982030ef2 0x153c09481270e7a))) (q (q (w 0x167421a80010e4e 0x10ec3a684a90e72 0x25d221dc20d114e 0x49409481dd0aa2) (w 0x191444080010e4e 0x439382030bee 0x10ee21d85f70a5a 0x83421d8435114d)) (q (w 0x236c428839a8877 0x1b240008727024a 0x8b4449439b8876 0x6cc11682788877) (w 0x286c49281dd04aa 0x4a446c85d70b6a 0x43938203024a 0x1d3418386570253)))) (q (q (q (w 0x14bc2998861086a 0xef61de8564860f 0x1b243988219060d 0x834288837506e2) (w 0x195a106c39b0eaa 0x12cc12043078b6a 0x109622c84248737 0xb2a254c4510a01)) (q (w 0x1074146804d053e 0x1d0421e841302ce 0x1cf42548731007a 0x1754324852b09ee) (w 0x236c2f485ef1132 0x14cc10082190d92 0x4ac0928747024e 0x1c9c10687350a36))) (q (q (w 0x5b436442cb8002 0x175c21a82010432 0x117c39884a90c96 0x23c2277c2cb0e7a) (w 0x14060008727041e 0x12a432584ef0251 0x10d422f873d0e62 0x11341c541298596)) (q (w 0x1d34288873d0eaa 0x12a62f786490252 0x12a410682510e69 0x1d04261841a89df) (w 0x594398845d12ea 0x14bc364820102da 0x4ac092812714c2 0x1d3410687350a36))))))) (q (q (q (q (q (q (w 0x17542f488990252 0x10d425485ef0c92 0x16b4353412589de 0xe2c32585d70406) (w 0x1cd428d83990eaa 0x1c9c094874d041a 0x1b22000c4350002 0xb2c09280010a02)) (q (w 0x1fa092c6ad0003 0x49439c407f8172 0x16d411681dc824b 0x18840908124824f) (w 0xb2000c0010ea2 0x144442d402d85f2 0x4a628b8856824b 0x22a2095c43912a5))) (q (q (w 0x145c2c2416d8a32 0xb2e2218784841b 0x25a21c5c43712e5 0x164430844398a8a) (w 0x13be27987988953 0x2422243c467090d 0x147c49c45018a3a 0x14b627989a08a53)) (q (w 0x1df2015c5150055 0x10f44dc455189fa 0x10b427f84308ad3 0x10c621e8906885b) (w 0x1402220c5910881 0x145412744ff85b2 0x111422787d4849f 0x16b620588c28a03)))) (q (q (q (w 0x184648e88b90da5 0x86c03d80371179 0x5940f081dd033e 0x175c2da88c103f6) (w 0x40a681cd11b2 0x5940c181dc833f 0x7342eb85b5033e 0x169c0b24183829a)) (q (w 0x53421e819d0346 0x1ec001419d8862 0x104c0fd8021006e 0x2204322881303c2) (w 0x1a40e685d30ba2 0x53421e813d0816 0x6c0f040218002 0x1a40e685b50306))) (q (q (w 0x14ec1a48616806f 0xbb426184850006 0x104c20886f1003a 0x59401980370c96) (w 0x16a432c802102ce 0x10744de80690bc2 0x674205814d087a 0x10c4234813d039a)) (q (w 0x1e3430b407b8002 0x417685db0a7a 0x150c1a386168307 0x130c0c2807b0306) (w 0xdc32584130822 0x10c423489bd00d2 0x10740b3803302ca 0xce205814d087a))))) (q (q (q (q (w 0x104a0c1c2fb0acd 0x7da0cfc1e1149a 0x106a0d1c21b043a 0x1f644d2421d91ba) (w 0xd9c1888888868f 0x18cc1ef431186d2 0xd341b643498bbe 0x74c0fd43df8a3e)) (q (w 0xf343e140af815e 0xf2c39243cd87a2 0x1ac21e6c3cd0e2a 0xc9419487a90382) (w 0x147c1f4836c8383 0x12161328920864b 0x121a261c6450cfd 0x121e26484cf030a))) (q (q (w 0x150e01d803f0175 0x202c2d3c8390a49 0x11ec2e345db840e 0x4209841105da) (w 0x1484156891a85db 0x97c05981fc8bbf 0x1402d89f08c2b 0xf4c1eb85c680b7)) (q (w 0x146c42543d38002 0x1b6000806c87af 0x1ba30bc0011219 0x42d0406f8002) (w 0x1886000878c8b43 0x16922d5c0010b55 0x400145a58002 0x178600085e08007)))) (q (q (q (w 0x178a316c0010e91 0x42ee45e38002 0x16a600085a88bbb 0x5ba2ecc0010bb1) (w 0x42e3416f8002 0x6fe00081be8b8f 0x28020e2c0010389 0x41ae46318002)) (q (w 0x3fc01a81008003 0xd761c883fe806b 0x188a319c0030bc1 0x188e2058499086e) (w 0x1faa2d0c5a10b71 0x19ca2dcc5170a32 0x1f2c00a800b0022 0xb462d582d08cb3))) (q (q (w 0x16ae1c883170725 0x1b8c32ec3730da9 0x1e72353c5170a3e 0x211c17e88f30b56) (w 0x16ae124851510b6 0x22640fd84ed0835 0x16ae35385aa8d5b 0x22d41c883f70725)) (q (w 0x145c4ed46a78a3e 0x1a9c36a83730dc6 0x145442d884705fa 0x14544ed46a78492) (w 0x1b241b986e28d93 0x1b262d586a70afa 0x271a378c36f0dad 0x1b540f6850d03ae)))))) (q (q (q (q (q (w 0x1a9c2be857f0d92 0x92428a885b0326 0x1b2c2d5826104ca 0x15f62d5826d0dbe) (w 0x129412e86ef1181 0xbe40c145ab829e 0xbe609e81e08307 0x23ca353c201039a)) (q (w 0xc0c264439b8736 0x209424f85710d93 0x1bbe34086670cf2 0x22041d8809911f5) (w 0x2b40fc47278d16 0x10ca395c1cd040a 0xe0432c473191a6 0x1ce609e816a8e6b))) (q (q (w 0x11bc21580490851 0xe241c9473d88e2 0x1d161b987ba8e83 0x1fe44e9826507f9) (w 0x158a1fec2e305be 0x53446047478a22 0x1d360a688ec8e93 0x130a3a8c5391031)) (q (w 0x25043b644c39102 0x11b423987468eab 0x1d6623f85c68e8f 0x1d123bcc5170b05) (w 0x1de43f985830a3e 0x1df6239846f04de 0xe043e581210e81 0x1d0616c82df05c6)))) (q (q (q (w 0x6740c4822f0bc1 0x22640ee84110042 0x174c2e888810c8a 0x7343fb813d02ca) (w 0x8543a3876d029a 0x11940d9820104e2 0x863ec843d0816 0x77412c818900f5)) (q (w 0x204c44081cd0e92 0x191420885d11132 0x10f4205813d0ba6 0x1f643be87f9033b) (w 0x11960a6816484e3 0x10f40d9813d04e2 0x109c20842718fb2 0xb8c48989b0884f))) (q (q (w 0x1db22e8c2d905be 0x1fcc01085d104e2 0x80c3aa42718e82 0x1fcc28d802104e2) (w 0xb7c16c89b10e82 0x24a42e5427185c6 0x17461df85610fee 0x14bc281880f0a66)) (q (w 0x11cc0c682090dbe 0x144c23682e305b2 0x11cc2e84741829a 0x48423682e305b2) (w 0x140c2998271101e 0x1fe40a685130a5e 0x17460d987d90efa 0x5e43fb891f0e8d))))) (q (q (q (q (w 0xa8c02b89cc8eab 0x14cc2e88393125e 0x1d0417182df05b2 0x1fe43aa892904e2) (w 0x1f640d9814d0efa 0x1fcc1b982708547 0x9341df42a38546 0x1d060ce81648ba3)) (q (w 0x1db409e814d0406 0x1f6421e81b30546 0x672151c77d0ff2 0x6cc09e84650402) (w 0x8043be87f9087a 0xe4a232c7d90546 0x11943b6821306fa 0x9c415180210fe6))) (q (q (w 0x8617182df05b2 0x6a422e88cf0855 0x1f8c28c847108de 0xe1c3d442718042) (w 0xe243f982710547 0x70409187ca84e3 0x6cc2eb866b09a2 0x72421a817d0e96)) (q (w 0x1fe42c7817902ea 0x11cc237826f0ef2 0xd1c22c87ef08ee 0xb6417180210fc6) (w 0x14742c141c185be 0xb8c138839284df 0x5a2138c2d905be 0x116c0e4416980a6)))) (q (q (q (w 0x14e42c685568393 0x19ae39e88d288cb 0x20ba39ec18d0f95 0x10aa3a5c46d08e6) (w 0x1174453466b8cd6 0x1f8c13883730fe6 0xb7c15b87bb0042 0x1df609087ca856f)) (q (w 0xadc15687a906fe 0xade01087e304e2 0x1ea415a83710f75 0x843f182b70562) (w 0xade02288d28563 0x146429087450fe5 0x9c41c0877c8e8b 0x1e0c4a087f28f07))) (q (q (w 0x1f8c3a282710426 0x1cf446247838042 0x1f643f7837f0382 0x215c22c87a90fee) (w 0x9c40d9845d0432 0x1d142148433028e 0x843f182b108de 0x7063c1876d08e2)) (q (w 0x72419e805b11a5 0xe141c087a90f96 0x10cc21481c10fe6 0x843f182b10e8a) (w 0xb640bc846f02ea 0x23bc0fb402188e2 0x1a0c33c88d9104a 0x61c0c4841080b7)))))))) (q (q (q (q (q (q (q (w 0x11cc28f827e8383 0x1d2c3fb41c988de 0x53409e874084e3 0x11c084427f887a) (w 0xac614785ac8213 0x9c202cc5a100b1 0x7da138c39f074e 0xcf646c88991312)) (q (w 0x7b22d0c0bd0175 0x36a39ec4f30a06 0x12742e340498092 0x18bc326894c81b7) (w 0x145c13485828c9b 0x1d06239874708de 0x1f8c335c5190cd5 0x7942f488990596))) (q (q (w 0x1bfc3ec808f027a 0x864126876d0dbe 0x1fbc23881790eaa 0x11b4237802109be) (w 0x1fe43a3822d0402 0x1ea3a0c7f70e82 0x1ee09e8a191136 0x11c40bc846f0cd5)) (q (w 0x8d4117807a82f3 0x10c203dc4770d52 0x109c26286431132 0x11dc205807b1432) (w 0x53422187d9027a 0x8543b681790fc6 0x137c3f787410402 0x14cc236846f0042)))) (q (q (q (w 0xddc165892e82f3 0x4f40ee85e91132 0x1f8c3be81cd02f2 0x1fe4288822d0182) (w 0x215c28d87bb0a2e 0x3063a382490eda 0x1f6406083750dbd 0x30642b851b0f76)) (q (w 0x5e422e837f0f51 0x131608b86fe88e3 0x11cc3fc83fd0ef1 0x56c20d43fd88de) (w 0x1a7432286511432 0x27b20adc6970d36 0x1a3c34888990c8e 0x1d2226fc40b0d12))) (q (q (w 0xa3c2d685f58bea 0x19ae0bc8435125e 0x954335859d00f5 0x11bc23987f90ef2) (w 0x144c3b684710fc6 0x19ae06087f70a5e 0x1a5e0bc837f125d 0x14e434b847710bd)) (q (w 0x11c43f1866b0b22 0x1fdc0bc843504e2 0x47437f42718182 0x11dc20a86491116) (w 0x1ea43f7813d051e 0x5e421a845d08b2 0x9c43e580c10fee 0x19ae29785130eda))))) (q (q (q (q (w 0x4f435d80550ad1 0x24bc270828f067e 0x84236846f0fde 0x246413c405582f2) (w 0x5d6010817d02ea 0x95409e85f51431 0x1f8c02a847702ea 0x14bc289876d0cd6)) (q (w 0x3043fb82710f96 0x5e41bb892e80ab 0x10c20bac51b0f76 0x1264485869d0ca2) (w 0x1f8c2c883cb02ea 0x14e428d87bb0a32 0x1fdc02a85170ff2 0x172c0bc41758182))) (q (q (w 0x171408a871c82fb 0x5d43e5817d029a 0x146c3fc87e30f76 0x10d402a85170a32) (w 0x1f6406087f702f2 0x63423887ca80ab 0x82436f40c180aa 0x1d1c2e8856082eb)) (q (w 0xb6423987f70a22 0x1540c6846d05c6 0x9c6101876c82fb 0x11bc270811f0681) (w 0x63416f802108da 0x5e422f82d900aa 0x8602a81750fde 0x145c1fe86cf04e1)))) (q (q (q (w 0xeb426242718ff2 0x167423b84df0aae 0x9c424c85390fb2 0x3043f18179086a) (w 0x1540c687cb0042 0x8602a817502fa 0x86436f83830f95 0xdd43dd40558042)) (q (w 0x86436f80550392 0x77202ac0210ff2 0x67447c40c1827a 0x80410a876d029a) (w 0x1f8c3ec80570042 0x5e43f7892f08b2 0x5f636f817580aa 0x1fdc32b81270e8d))) (q (q (w 0x154100807b0596 0x8543b6813d039a 0x117415140558042 0x5e402a87e3024f) (w 0x1563ec817d0dbe 0x152021c0430571 0x1b7a02ac0210432 0x5d601081750432)) (q (w 0x1eec22e837b0f51 0x1fdc2ce87cb0392 0x1540ba82690e8e 0x5e429387f90b06) (w 0x5f6010846f08e6 0x9c6205813d09e1 0x19140be87e30fb2 0x7243dd872b0bee)))))) (q (q (q (q (q (w 0x1d1c3fb859d0f96 0x1fe42c1825504d2 0x149c21a846f08e6 0x1db40ba805502f2) (w 0x5e20bec021042a 0xb2c3ec4127824e 0x17a444c81270fc6 0x1fdc3a3822d0ad6)) (q (w 0x8543b6817d0b1e 0x1b7c0ba80550042 0x1772010c0210432 0x73c0ee4055838a) (w 0xf3c2518570824f 0x4fc14a841282eb 0x1fcc1c486de82f3 0x52c2d2417d8042))) (q (q (w 0xe3c2ab41c98bba 0x14e448542698a76 0xb662d381f48547 0x5f63e5812102f9) (w 0x242c16fc4e70835 0x13cc2b142e38932 0x841c087f2867f 0xdc0b3402182fa)) (q (w 0x169201bc13d0816 0x14c0b5417d8136 0xd06124802a82d7 0x5be11e816f0c09) (w 0x8f622d833b0589 0x1b34372857d0dcd 0xff600d89a2871f 0x177219cc45b0671)))) (q (q (q (w 0x150412d41b5836a 0x73409b881684b7 0x6ec0db85dc8837 0xebc1d0861888db) (w 0x6d60dc81b488df 0x19b2093c22f024d 0x7aa10fc1f7043e 0x8cc0f244718426)) (q (w 0x12ac1374233826e 0x107e0a6841e88e7 0x5fa130c02104c1 0x84471417f8042) (w 0x9060108240898b 0x2a278c021117d 0x84008400b8042 0x5601080148023))) (q (q (w 0x25822b8c02112b1 0x8412745cb8042 0x135e01084d6849f 0x28420e1c0210385) (w 0x844d745d18042 0xf6010803c8beb 0xe6a1f2c02107c9 0x74433640218042)) (q (w 0x57c2f381b48737 0x16603485a500b2 0xe6a0afc1d1043d 0x24dc36b41b58a7a) (w 0x48437b421f9086 0x2c33a439b822e 0x8ee2d4823a8bcf 0x42e382570691))))) (q (q (q (q (w 0x95e00a861e8003 0xccc19583e50016 0x54008866e8693 0x442f345a98016) (w 0x102c20845e7802a 0x186627988628c0b 0x19ae36380950e19 0x95e005801104ad)) (q (w 0x19b636b80950ec9 0x1b3234bc40b0825 0x1aee2a686c50132 0x105236fc4970b0d) (w 0xc4c2c046ff88ee 0x1cae19182d08e3b 0x1d0628a8249127d 0x132a3a2c4a10ae5))) (q (q (w 0x26c31944cb8942 0x2443714633811a 0x24436b47478e06 0x261426540918dee) (w 0x744506898e8997 0x11f43ac45418a82 0xedc1dd80148e97 0x1d66132820c8eab)) (q (w 0x22d23b6c4e705d9 0xefa3bec4b50a3a 0x4a437343918722 0x163c3e6478386ea) (w 0x285c4a647858fa2 0xebc1d085c68f0f 0x139619a84e48f17 0x1b623c6c3b10d89)))) (q (q (q (w 0xca4267478f914e 0x86c0c3816e899f 0x1e5e04c87068437 0xa543ccc8990065) (w 0x6740f0819f0bd2 0x80c0e6813d0816 0x106e09d841a8f37 0x59c01989c900b1)) (q (w 0x73409e827f033a 0xef202cc203029a 0x175c3cc43bd849a 0x4f4208864b0c86) (w 0x20ea3ccc1cd0816 0x13642b847a9849a 0x57e409815e89b3 0x15142c183170f39))) (q (q (w 0x158c22f87908ae3 0x239c30c85091192 0x854124874103d6 0x1d0628886cd0da6) (w 0xe623ddc14d03fd 0x45438647cb8a2e 0xef628883bc8fb3 0x10ee0f2843b0cfd)) (q (w 0x1db2164c29d0591 0x15dc2ba84a1093e 0x113c3e2425b84b6 0x128625b8628893f) (w 0x175432981790065 0x102c2fb85fb0c8a 0x12ea314c1cd027a 0x209417141a7834e))))))) (q (q (q (q (q (q (w 0x984250467f9132 0x1872250c2410496 0x1db600a800b0022 0x1eb23f1c2070109) (w 0x28b23f7c45908b6 0x18a43a447f3895a 0x181621e86048fef 0x1e6a3fcc05d0095)) (q (w 0x17e4509480d887a 0xbd435748178e92 0x126c06d46af8ac2 0x77609b81dc81b7) (w 0xf7a21cc5110871 0x146c42b43df87e2 0x16b621e85ac9033 0x1fca151c58f0545))) (q (q (w 0xa0431047f388b6 0xac622882b08503 0x9fa310c2090e99 0x163416c427f8406) (w 0x9c621b827085b3 0x67203dc20300f5 0x119c3a5419d8406 0x18a61018628886f)) (q (w 0x193206dc46901b5 0x10f43cc4469887a 0x150612c85408c9b 0x137a019c13d0065) (w 0x80c20d44df8886 0xbb623582ec8837 0x1d223a5c58f0ea1 0x8dc39347498406)))) (q (q (q (w 0x18a621e86288e4f 0xca2edc58d0bb5 0x80c40b40338406 0x1d4628880dc8e9b) (w 0x1e6622f82170a65 0x115622a84470fc9 0x1f4c21a879b0f89 0x86445087c70a66)) (q (w 0x1e843b286d701ba 0x19240bc80328f37 0x17bc0e688990baa 0x1a9c21e840b0bd2) (w 0x153c1c787830db6 0x16e41cc478386ea 0x22642ea80328b73 0x17a42f78295102f))) (q (q (w 0x102c09e81e1033e 0x1f2c3ba481f839a 0x229c21a85b9103e 0xdbc3cd818d0f06) (w 0x16e6288837106ea 0x16e436c87cb0fc1 0x22822dcc3750ea2 0x16e436987b10432)) (q (w 0x16e61ba83710a22 0x193c0fd8359083d 0x1b623c1c14d0bee 0x1b4c3a886db101a) (w 0xdc41ba835711aa 0xdbc3cd81210b72 0x16e6288837106ea 0x193c0fe83590839))))) (q (q (q (q (w 0x272420f43598bee 0x2184277479b83fa 0x1b4c10a824910ae 0x1f2e2dc837506e2) (w 0x14443d0879913fd 0x1e6610b836f06e2 0x16e62dc87cb0242 0x2a3e5c04d13f1)) (q (w 0xb1a40fc3330656 0x484371402d805a 0x20be1b787cf06ea 0xdd437845b98b72) (w 0x5344f582ca8de3 0x26408b86f69073 0x16e41b787990eca 0xdc43d047998de2))) (q (q (w 0xdbc3e7483b86de 0x7523ccc799107f 0x312121c5150486 0x64406881450222) (w 0x215c281868d03e2 0x1fda062c511042e 0x1b6c335843d04be 0x1b3435d8751021a)) (q (w 0x63437386d30db2 0x16405a81fa821b 0xdc408c810c80b3 0x2643b040b586ea) (w 0x1e5c3ba41198de6 0x1da404c86fa8cd7 0x1e5e04c86f88d1b 0x864430485f8ece)))) (q (q (q (w 0x18a437e805890c7 0x264046809b039a 0x10f40a6837106ea 0x3743468401111e) (w 0x217c28883710232 0x16e408680b50cd6 0xdc41ba8799031a 0x2d62a283bc80b3)) (q (w 0x145c05a83990d75 0x1662dc879900b2 0x1640ed80c50e81 0xdd43cc808b06ae) (w 0x1e6202cc5b906e2 0x4843cc40b5823a 0x16e402c80b50e8e 0x2d628889f680b3))) (q (q (w 0x1b6a062c4450f8d 0x257c0bf410d888a 0x25221dec51509e2 0x4bc099875b0956) (w 0x141427b856489e3 0x16e61b980588a8b 0x4f444086450875 0x73e0e781de8877)) (q (w 0x1e8a335c401043d 0x1a3647087ab089a 0x1d0612e81491181 0x1dd23ccc1cd0181) (w 0x109a42fc76f0b2e 0x102c09e84690982 0x1fec2cb8802884f 0x16542cf87fe88d3)))))) (q (q (q (q (q (w 0x25c019446988d2 0x22042ea865305f2 0x80c0e685f70bf6 0x92c1308020812f) (w 0x98424581248043 0xbe2010c5170042 0x192c2eb85b507fa 0x10f409e864d0c0a)) (q (w 0x3021fec14d039a 0x3060e683fd1266 0x5341fe84c7084d 0x13064e48430884f) (w 0x28c2043c215010d 0x164c37044c787c6 0xcac204459f8dce 0x21ae17282888c9b))) (q (q (w 0x11543d584430f49 0x20e612f883888ab 0xda1f6c3ed0ef9 0x109a01bc5d7029a) (w 0x19fa213c44d0406 0x2754394467f829a 0x1b6c21f86e08efb 0xcb419a800a887f)) (q (w 0x5ae0de816a910b 0x24c2010c02109ad 0x14fc12d44d78412 0x14fe1f4836284b7) (w 0xd8a33ec67d0a49 0x9c142488989f2 0x226e22e84289127 0x8ae13c822b0385)))) (q (q (q (w 0x1e1a0e4c1490391 0x15720a7c25d029e 0x2641d881df0bda 0x113420a4787846e) (w 0x88c07a80de882b 0xc207ac1050106 0x5cc0cb819301e6 0x124c15f82c1050e)) (q (w 0x159c2798363008e 0x20c08280f50aca 0x65c0bd80de832f 0xe2436a417b8106) (w 0x1aba160c5b9057f 0xcec0bd836709e6 0xd341ce811d0812 0x151c16b81210582))) (q (q (w 0xae20bdc3b5022a 0x3d406f80bb001a 0x11c15c40f58446 0x159427981088447) (w 0xe1436940f581ea 0x30a160c3890213 0x14840a180470106 0xb741a6839d01ea)) (q (w 0xed408e81150a8e 0x227609082c081eb 0x9cc299417b82f6 0x14442b0856509b6) (w 0x6542498547076a 0x1efc28885650ac2 0x10242a382d701ea 0x3d60bd85b9076a))))) (q (q (q (q (w 0x65619d85110d5d 0x1dc452588510ad5 0x13cc2b2822d10f6 0x65c29483671006) (w 0x1efc1a6839d0bbe 0x6543a986e30e42 0xb5c16e80f50676 0x4541da84090a8e)) (q (w 0x3d6090817b0b72 0x1d8a0bdc24b0acd 0x1643df41958b72 0x65e154836280b3) (w 0x1eb2125c3e70c99 0x124e1c4839d870e 0x1cda0cbc3e7032d 0x16e44d844db8b72))) (q (q (w 0xd8c28584328a8f 0x142c1b1464d8a42 0x229628f88b48d5f 0xae22b4c13d0ad1) (w 0x20ca454c30b0022 0xf8407a483389e6 0x222627988889167 0x14fa45ac4970c99)) (q (w 0xfac061453f8a3e 0x148442a83631173 0x22fe1c48670917b 0x22e41b448c38242) (w 0x1a6428d83631173 0x17d409082db1186 0x150c4f848c59166 0xf9400883e71193)))) (q (q (w 0x22cc2fa88c5119f 0xd9408a80c2918b 0x1b9a469c00f05ca 0xa2246ec8030712) (w 0x234c2fa88c5119e 0x214a462c8b30242 0x1b3436c825f027a 0x47435d83890cd6)) (w 0xcd7 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17614218290707897049534109230584676396),(1,1823994134176776196),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(16,631425893781221133866136699042),(17,846777897163235461),(19,1044949476249747589),(21,1139531664621764789),(22,8154397739816322244744),(25,108209781791927237704302596),(26,10551960982613777399815),(27,1072164276793173001993076539445),(30,1121523315976626377),(33,1035941177416278159),(35,1108007568553951367),(36,1108003719927357575),(42,262463237744553761984097738756),(44,139104865665144),(45,113945981437170503245037606),(52,67),(54,389300641935207681905832873525591345864708),(55,38365811920806453636391324482660539411576364630033),(61,4722929494952386535477),(63,1040449724912705683),(66,1387141674337476628),(67,139104933019829),(68,968373436022988947),(72,1008892088639291413),(75,1400676115739484189),(87,1396163716999069715),(90,140204713124072),(91,689133764974657566),(93,122060220711062),(96,762647537982355846428642181173),(98,1035951067718557792),(107,114852675792889672457035836),(109,279808000370424893023302664236),(110,136905574113481),(114,2596428236965737314759492095311940),(115,1148553159809392795),(117,38388006967745192753618973),(121,102265185853589),(122,139103322226907),(123,9408924972659309617328),(124,64987400661665223802036359),(132,109961364316184),(134,1035911485299957784),(140,900818891990171669),(146,1148557009912430780),(147,11363757331797856657444),(148,140204713124024),(149,13208413748962578186278),(161,1108007568822427798),(162,11544076420),(167,316951037953331121976131756079),(169,5152341178370962201361577613508743),(170,12819161239),(171,15436464295),(172,15436406918),(173,521333690152891819720154550011300904976478),(175,15237452002731508564006),(180,89464347826477860477149201),(181,89464680084048367275155473),(182,9187550532977523703905),(183,37480611392548597035008028),(186,115457138711704185628008527),(187,1135011022027219100),(188,1603338648727339013),(189,139104060407981),(190,14647012061239258005510),(191,102266259734690),(193,139101979844796),(197,126034501461787381667758092),(198,1843257),(199,1085498367650955437),(200,9002839869819446468756),(202,139102583685172),(203,9076811512392852299977),(204,72846599224890719823233164),(206,1337638915230441525),(207,2109620692288900960889202582781972),(208,1693422187489140792),(209,1396149423549382694),(211,1080995317645164721),(212,136904701452423),(218,1860055372158091323),(223,33853833920188962826453008),(224,13134550210374361653293),(225,132503634845858),(226,1787965337627713540),(228,32038969451238373051219972),(231,11363464597822077575188),(234,1098981675722277045),(236,41543425797410182436457300083856261254),(238,11363464596172608782381),(245,846777897163456660),(250,14093889002893778599998),(262,1148555360644874430),(269,37480611401557445557133340),(270,886458763938104537795170598950),(271,6442696728),(272,124826092160020613624643610),(273,609136020754357694537387278535),(274,9187325324955051303060),(275,1103508916728832150),(276,14093884498193834295327),(277,619042864433931444763929886874),(281,11363446580124294815764),(285,32038784983802034472189980),(286,8892371098750475092164),(288,139100905914530),(289,139100771778741),(293,1013430876867518665),(295,77078356160951918754439330),(296,136905574121687),(297,3547423),(299,1135026966690889852),(301,34897321298166321273160507508449169626999627743263),(304,140200551743650),(308,14020102025498287923291),(311,1148555359906750654),(312,13134644792563942072373),(317,80273342496835),(318,9371954918370355814558),(319,572013784303312944),(320,3911083585281550499844),(321,1067480668995920070),(322,887298196832829572),(323,896305396087570564),(324,950348591616016516),(325,124804368744580),(328,13422338053),(332,13691846853),(333,13423386756),(334,13691822212),(336,13208377720165357969481),(337,14093884498193834369118),(339,12027664488512367419398),(344,1603338098971320373),(347,11678310551),(348,1035941177416278150),(350,8523395679379461947524),(351,117657945710678),(352,13423018105),(353,1139548161054572729),(356,70125372302027993497272452),(357,1612358493171146853),(360,262470492037476332790507159556),(362,923326993851793540),(364,38388007003775639510040632),(365,932334193106534532),(367,13208422760010325221414),(368,986377388634980484),(369,7748766872353378643851472991404070),(370,119860593524899),(374,484580867950477526198262923972349360717860),(376,1044947826982305928),(380,11363649243757330972692),(387,2941237),(388,124825649582289029129879566),(392,628947897159989213744088703126),(402,9408852905719624155286),(408,9408911461862038323398),(412,9408924972109151125670),(414,1072180899449401205105204068390),(415,1139548161256030396),(416,139102986371253),(419,119860593524836),(420,9298172442926567202940),(428,1029997548557217048855180673062),(430,9371954918371362455710),(434,1013428127551529110),(437,2596457951153642117196160751599696),(453,13208440776058035019846),(455,684616420914790424),(456,1008928926910218396),(457,981897982155882520),(460,139104933036185),(461,10268442652),(462,136352864600089),(478,9335043392732535292066),(480,138553499295900),(482,314474553079800153585719410768),(486,1144031963700273247),(489,2576128491667288936085707345477676),(491,139104932921559),(495,1148538315932745878),(498,1013429776953188487),(502,1148557008704381135),(503,139104932782233),(508,12550709380),(510,486445391383298101),(518,1884387),(522,13134590746619500068900),(524,1080983771162443888),(525,6287861445940965769256792995545094),(527,1612349146718330950),(528,138003609215111),(529,140202431144134),(530,1148554810352263394),(531,581026481250803765),(534,1071984270166769830),(536,196819964190821),(539,309519165997544756919495245870),(540,1148557009912176828),(541,1032518465439133596883714744340),(543,8855473066865884733464),(544,14020097521897922011165),(554,131956832010345),(562,14020097521899533074524),(564,1144050660901134433),(565,1603340298196131876),(566,1783487581959700529),(567,14610384314611744227394),(568,846776246755074196),(569,1148555360108077246),(572,911162558709727164258098741325),(578,1148555360443572383),(579,4103511361706824297865518482581042586588905538),(584,138554573168812),(585,16644636697),(586,114852675792889671047356461),(591,123153423343712),(592,1148557008704086178),(595,2271904730338006202848682145497134),(596,14093884498193632993367),(604,1144046262788341966),(605,1080995317645164718),(606,1144046262788145326),(608,170981440938085),(609,126034501659974903068532756),(610,103915996954786),(611,9408965510005369086171),(613,7748791631154164391994315758174255),(614,1396163716999168007),(615,911162558709727164257830043665),(619,12080840761),(620,9408947495606993428642),(621,16980295843),(622,1148555905367113890),(623,115154907193743536816971877),(626,8892393620597171101872),(631,9335165022359006937269),(632,1085495069048594558),(639,9408924972109419585698),(640,15436030057),(660,77078356133924276226678990),(662,1139546508028739765),(665,16712007864),(666,12950091770787864870978),(671,1148541614467727558),(672,4722938500502038134843),(673,122060220211335),(674,139103456428220),(675,1139530566855147724),(678,98966515687445),(680,945862058632498914051732004926),(684,7708197101385844351988185782845500),(691,139104060407996),(692,3800484180133685927944),(693,169328817643545),(696,1148557009710866622),(702,1148557005348339736),(707,140203706269886),(708,138551887888453),(719,9372026936926562885656),(720,999917328065093785),(721,11437553313641474023449),(722,1787965337157812228),(723,1724949034148102200),(724,1035947774888738918),(725,38690312250158638963269679),(726,1603338098971279413),(727,1391678809472147478),(728,933445479859576859776057573412),(729,3514653),(730,3547445),(731,117653515968549),(732,2072663),(733,3547409),(735,3449113),(736,2433305),(737,3514649),(738,314474553079782138636379930655),(739,262470492037476332793191841836),(740,3547421),(741,9408947495606255190178),(742,3514655),(743,14093889002893778731070),(744,1148550411634221218),(746,3481897),(747,3547433),(748,1769972931565568044),(749,38388007003775639509966879),(750,1783483730447679532),(751,1040455223679312073),(752,1819512527466643500),(753,1842030525603495980),(754,122408425186410819356295234),(755,981897982156111924),(757,2531625),(758,3121461),(761,943342954769967026144683524116),(762,65894390187793823386845316),(764,3137847),(767,1080950779504418839),(768,1878068121400131634),(769,126035128889807458127323172),(770,1603340847884836900),(771,3252551),(773,3318087),(774,80273342496875),(775,8560329705974398500998),(776,109961364504585),(777,9002961468658854166676),(778,11437553330685112270879),(779,2150128559605231334346751075393563),(780,1112492474403037332),(781,80273342496868),(782,900800198816596040),(783,1134987379439861884),(784,1396172513494687769),(785,316951037621258201802096492582),(787,1932094823180304404),(788,170980971159605),(789,1396149973103845398),(790,389300641935232441916208542080267184160785),(791,89464348029144242762154022),(792,3456759802610970293229149040438857364335116292),(793,262463237744585288282276012038),(794,1143994578694602878),(798,3514721),(799,1080944183911415920),(802,3416421),(803,3449189),(804,3481957),(806,8781690632659889864870),(808,3449191),(809,3481959),(812,1008926177124515936),(813,13909313436727795548168),(814,117657945710616),(815,963850593599782998),(818,2596428236965737314760591606677542),(819,3481969),(820,136905372786872),(821,8301845564673632444438),(822,1008905282778824725),(823,1035908187637710950),(824,684627416702812184),(825,1008886589873487968),(826,810728206269186100),(827,657604719426961424),(830,1715941834893361208),(831,124826313813712613996814430),(834,13134568226422339960885),(835,8892371098750474723463),(837,3416445),(838,16107765865),(841,1059715363866613566029454286868),(843,13134550211474074664996),(844,1117012568181407864),(851,1387210396834111508),(852,38690238422648848235561013),(854,1022632168259496368033671462934),(855,1108010317802823878),(861,98966516727829),(868,911162558709727166457323446351),(871,136903627546777),(872,4722911475603188654100),(879,140202632265839),(887,933445479933426891413951152207),(888,15033630807),(895,107599010140684363212816420),(900,1130538761300140182),(903,16711868597),(904,711649014467035166),(910,9408965512753544028359),(915,15385161086949304737821),(917,17614238560735380225211535125561524228),(918,8855473082259450224692),(919,1080962874736451636),(920,74357719596934552016502918),(922,1008926177124515961),(924,89464348029144242762153992),(926,1112492474403037348),(928,1396185707231748143),(930,115457138711704186298810415),(931,1116978479696379925),(932,170431215026229),(933,14093884498193834369086),(934,38690312209626244867145781),(936,139104932913353),(938,1013431426018943123),(940,1148555360644874399),(943,11400641839687277518884),(950,981897982156275784),(956,1148555360645005502),(958,1098981675520778292),(960,9002857885867424759941),(961,125732343992048642205089842),(962,9298240000214143328352),(963,37783433354930696478933021),(964,1032480683002407281767987511332),(965,309517049787010571166598676524),(966,702645113142878232),(967,136904767733784),(968,131957301944485),(970,1116972980930379896),(971,85768618287125),(972,1387164214594306101),(973,272378244514438206083052126230),(974,1148557009710989502),(980,1148557009576755357),(989,1396172513494843414),(997,1044949476248707081),(1004,123707138146334),(1009,1387175209710559252),(1015,1085495618804056136),(1017,9076883578784056991945),(1019,3837386693622704308277),(1020,60755828093969965861945479),(1027,123159664599136),(1028,15034138745),(1029,14093889002893778599967),(1030,572013784303312916),(1031,1098977826827378841),(1032,1148536116574019782),(1033,3383607),(1034,1720444885033295903),(1035,128463605808585524415709188),(1036,139104932782264),(1037,140203706269907),(1038,106692426519482728196800534),(1039,1013429776953188485),(1040,1148539965200285846),(1041,1148536116573626521),(1042,3383679),(1043,3137917),(1044,316951038064065624115620855868),(1045,38388006967740244951531551),(1046,93089501971846011145134105),(1047,16643981399),(1048,134702322122872),(1049,139104798736604),(1050,138553565610014),(1051,138546787385374),(1052,38387564200851425370300438),(1053,15034024023),(1054,136347495694366),(1055,136354475212887),(1056,9187577528179961495624),(1057,10268442654),(1058,1085491220154384585),(1059,140204712886453),(1060,316951038063953034124936740895),(1061,139104933036264),(1062,64987179143083960426365063),(1063,76171551115762207072157726),(1064,2548021),(1066,1040449725517078678),(1067,139104933036216),(1068,136905574195431),(1069,1148557009576886460),(1070,999917328266346631),(1071,9372026952319725477940),(1072,136905372541112),(1073,136905372541081),(1074,103366442475687),(1075,136905774579798),(1076,136353804779640),(1077,65894242622850078675615876),(1078,136905640345652),(1079,136905573982392),(1080,9187577536979946618952),(1081,9002911929058858811464),(1082,139104663568436),(1083,1103491867922202676),(1084,7933005284632488460420),(1085,139104999932085),(1086,1108020212937572502),(1087,14093889002891899527230),(1088,3416373),(1089,1139543211641512124),(1090,1085487370991116421),(1091,1080947481573662744),(1092,134705074331846),(1093,15643401961846073491485),(1094,1134990675491397656),(1095,98966314942516),(1096,117658012614742),(1097,574467049787519346940505636998),(1098,3449209),(1099,1013428126947205270),(1100,3383655),(1101,75264709141078651300290758),(1102,15101132921),(1103,1139534415682732237),(1104,140204444647608),(1105,2596457951153051578161181973839901),(1106,1148557009174118615),(1107,16712007833),(1108,8486484173537817460935),(1109,138551887888481),(1110,109963243167796),(1111,109961364119576),(1112,1387141674337476644),(1113,139103322202327),(1114,8523395679381877997679),(1115,38388006895662857221095455),(1116,4990029902921536834746783620022406),(1117,123314603042287727034376258),(1118,4685793756448725631185182759469190),(1119,684627416702812281),(1120,1396149973103845414),(1121,1013390189500858489),(1122,76472860093844548159160452),(1123,86321863573528),(1124,549710364880277507874715918468),(1125,136905574121703),(1126,13134536697924534435893),(1128,1130538760830238870),(1130,117659825012788),(1131,1080973870121197640),(1132,3547447),(1133,169328347742233),(1134,139654620971134),(1135,73751743860435318383739014),(1138,2596428236361126799470541746602032),(1139,1121499673456427156),(1141,11363446580124630417433),(1146,1396146674367512598),(1147,7379508339545664528436),(1148,89464237222579010938388488),(1150,1134992876326625373),(1151,136905640345657),(1152,114852675792889672457035868),(1153,114852675792889672456642605),(1154,1121531562716209305),(1157,115457138711704186299146334),(1159,3137895),(1160,1121530463808970936),(1161,136903627571381),(1162,309521885896220999690804895773),(1163,9076811512392852299974),(1165,1108009218089869510),(1169,38388006967746293205008422),(1171,1121530463137636536),(1172,38388006967746293204910118),(1173,16643924073),(1174,2576138397908276708165766120521750),(1178,1612345848116297798),(1179,123705258917912),(1181,126458937524248),(1185,1116978477884440669),(1186,77078171589914098054824056),(1187,14020102025499227160605),(1189,1148541614467629206),(1191,1148541614467727510),(1192,1148541614803312848),(1194,631425893744318622573121732728),(1195,1080947483116707864),(1198,85772108734599),(1201,63778253305456582278062212),(1202,140204712845471),(1203,14093889002892771991583),(1205,1148536116574019785),(1206,1396183508611170342),(1211,11437260579666500247577),(1215,14020102025499227553889),(1216,14020102025497213886493),(1217,9408965508355497582782),(1219,1040453574143393993),(1221,11437233554770134163494),(1224,1396220891603812390),(1225,9408924972660920287408),(1227,1139531664151838868),(1228,1148550411634589886),(1229,8781695141208057897161),(1230,9408924972110828986569),(1231,114852675792889671651303469),(1235,9408924972110560551113),(1236,122060220710935),(1237,118203875909655),(1238,11437233554769395834905),(1240,981902380337037398),(1243,7708197100478522779962659396091940),(1245,10920940922625908310024),(1247,8560329699926614810760),(1248,8892371093253386739848),(1249,9150670547930928717944),(1250,1400689311489990687),(1252,2941239),(1253,8228216240753963761694),(1255,15827558630567299940360),(1259,1135033556780458077),(1260,9261364504478491115668),(1261,136905708437685),(1265,9076843046387410583686),(1266,34155954888294507382710280),(1267,1044949476451098822),(1268,77078245480486929828659406),(1273,12987449150588899278940),(1274,14093889002893778731102),(1275,140204444647656),(1278,963857187447447575),(1282,77078097884011393944461510),(1283,1076486768202145926),(1284,1076488417469587590),(1287,128453091209504457470115888),(1289,115457138711699237825658942),(1290,8892393620598513279152),(1291,13245338775502938030142),(1292,13134590746619634556964),(1294,3088695),(1297,1855553423341846584),(1299,77078245493997728710770894),(1304,1148555360108077278),(1305,9408852908469007302810),(1308,15348159474477140574216),(1309,11363464596172608782365),(1310,7674750867053080682629),(1311,1040449725517054102),(1312,1873567821851328568),(1317,1396185707030241305),(1318,2924853),(1319,8781695141207319584934),(1322,1148554810553671881),(1327,1396149972902338585),(1328,136905573982361),(1329,1400686560898859058)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755172,get4 s2755172 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755172 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f74525843b0bed 0x214e37187210ee2 0x63446e86bb0cd6 0x60c13982491032) (w 0xec17882c7086a 0xccc1dc8121014a 0x19ae157811d022a 0x21bc1b485070585)) (q (w 0x48442985110a36 0x1aec0c681150772 0xb0e157811d0242 0xb0a429c4fd11a1) (w 0xee4157885310f6 0x20cc43e85608587 0x167c368456190a6 0x159411683890d9a))) (q (q (w 0x118442a86bb09f2 0x47409082c30a46 0x10d4244885310f6 0xccc1dc85610506) (w 0x4f451c42c3855e 0x1f842a681bd0986 0x1ffc37387750d86 0x10d4026818d0586)) (q (w 0xbec2448283058e 0x214c43d856108ea 0xee409082af0cd6 0xb0e08e81230666) (w 0x23ac2b581870c59 0x17dc2fe88810b9a 0x19d410281cd1496 0x4b4054825f132e)))) (q (q (q (w 0x18d43888677002e 0xb0c16a86710c1a 0x48c08e83c70146 0xee41998409022a) (w 0x48403488c505ce 0x28e00a800b002f 0x5c0c3c0050185 0xda41ca83fe8587)) (q (w 0xacc19843ff8176 0xfa43ce466b896a 0x12640ad46778a3e 0x56e23b840b0546) (w 0xd8a0eec23503b9 0x1b4628186c38a1a 0x1e76143828906c5 0x290243ec8950a49))) (q (q (w 0x21f434785590c8a 0xc8619084788ab3 0x26042ad853b086d 0x4cc2174479875a) (w 0x1cdc29082ad025e 0xfdc1f885e690fb 0xb1402488928bcf 0x224e156852100fe)) (q (w 0x177226dc81909b5 0x17622eec2a70c0e 0xa9c140860902be 0x14e42d3857282bf) (w 0xf7629a83dc8503 0x5f229ac3e91149 0xdc430e417d811a 0x4841c0873a8b4f))))) (q (q (q (q (w 0x48436545d98d96 0x18261b987368c0f 0x73445b810f0e15 0x181c39d814d0406) (w 0x302385c6cb0eb6 0x13f430d87831102 0x14441f783990e6e 0x1264221870b0eae)) (q (w 0x1ccc10188630e9e 0x1d6c303873b06fe 0x73400780090026 0x109c03d40c18d96) (w 0x864430874f0e17 0x48439d47838d96 0x186c3c1861d06fe 0x86406081290eae))) (q (q (w 0x2400985d90ea6 0x56a060c6cb001e 0xe1430e4783887a 0x92428a877c912b) (w 0x248c30d48c58e52 0x8b43ab88630e9e 0x144c450875b0efa 0x23142ec8753029a)) (q (w 0x1b2c06087290426 0x169c009800f0012 0x2400986cf0e6e 0x1ca42ec8753001e) (w 0x1aa2060c6cb0182 0xdcc3ca45a7846e 0x18ae103862a8bb3 0x1d0c39bc45d0a65)))) (q (q (q (w 0x1df636580c10432 0xe043ca48cf8706 0x3c0048013119e 0x2312467c37f0e66) (w 0x59a462c1db042a 0x205c2f748d18bd6 0x21f240bc1cd0bd2 0x236a469c45d0b72)) (q (w 0x19bc39f813d102e 0x4c462867511a6 0x21f239fc00f0012 0x6740b348c586ea) (w 0x1cfc05a80510eb6 0x109c03d814d0eae 0x11343be88c50cde 0x85433a813d031a))) (q (q (w 0x3c00488cf0e76 0x14446840b58026 0x5343ab873f11b6 0x1174337842700f6) (w 0x85433a813d016a 0x3c004844d0efa 0x233c39d818d0026 0x11dc0c683fc816b)) (q (w 0x117433784db0eae 0x233c39d80b50a66 0x1cfe00780090026 0x8b43ad814d1245) (w 0x1ca428981ed1142 0x1d5c22e866f0e7e 0x4c05a84db0a66 0x4b400780090262)))))) (q (q (q (q (q (w 0x105c2318532816b 0x222c08e86ea825b 0x19d409e86850c92 0x1464147852f0a26) (w 0x112c25f812d0e86 0x1d5c23b80b50c3a 0x186c467873b09b6 0x4b600780090026)) (q (w 0x864098c3870ce1 0x186c05a861d025a 0x2d600780090026 0x1e52096c25f0e99) (w 0x3c05a844b8712 0x1cec30380090026 0xab445e40b5919e 0x11dc147855888c7))) (q (q (w 0x176c38844db8b32 0xd8a2acc3c707d6 0x2f444b45db8a36 0xd5c12f80b68c0f) (w 0x1c443038734816f 0xda428d879504be 0xb8416d8289050e 0x2de05b80b505aa)) (q (w 0x22fa375c901068d 0x1cfe28d8795016e 0x10bc21481ab0979 0x1d361c18670897b) (w 0x230c3ca4757816e 0xa1c45c85da8eb7 0x196439f80b70512 0xb8416a82db0eae)))) (q (q (q (w 0x1d5c32c875b016a 0x2d416a82e105b6 0x19fe221867e816f 0x236432986a305c5) (w 0x6340fc42e38bf6 0x7d40e686a311b2 0x1b3c30f86750b1e 0xda405280c307de)) (q (w 0xa1c2ed83c707d6 0x146c05b80b50512 0x14440ec885687d7 0x125c30f85370866) (w 0x15dc0fa85750cde 0xa24143828b1426 0x73433a41d9816a 0x7d6100821503f2))) (q (q (w 0x187c29c83a70dd5 0x236434581f510ae 0x2940ec86a30d36 0x2dc144828706d2) (w 0xfac32c85970a36 0x2d417082d505b6 0x2dc1e3879c816f 0x1d6c05bc0b50a36)) (q (w 0xb5405b87950e6a 0x2de05a82e105b6 0x19ba0ecc3e90bb5 0xdfc3b6845d00f6) (w 0x14cc33a859d0c36 0x86409486cf0c3e 0x76432c83830726 0xb8416d8289050e))))) (q (q (q (q (w 0x2dc31a80b505aa 0x18d41f4873483eb 0xb8416a82db016e 0xd8c0fa8795016a) (w 0xa1c05b86350a3e 0x278a05bc0b50512 0xdd44d841f588ba 0xb8416a82db016e)) (q (w 0x26c21f5c671016a 0xb6c05b853786e2 0x15de05a82e105aa 0x11740c683fd0cdd) (w 0x19d423b85770eda 0x228445385130c36 0x1a6432c83eb0432 0x163c2cc859d0c6a))) (q (q (w 0x2dc4d885b90c3e 0x2d417082d505b6 0x19bc03d861a87d7 0x15de1f588a708ba) (w 0xb6c05b83731361 0x176e05a82e105aa 0xb842ed85770d31 0x15de05a82d505b6)) (q (w 0x26c42bb83750ce1 0xb8416a82db016e 0x151c30f4577816a 0xb6c05b85770dd7) (w 0x15de05a82e105aa 0x1cd619481bd09a1 0xb6c17085770ed9 0x10ba2bbc0b505aa)))) (q (q (q (w 0x51c0a6866f08ba 0xa4c06d442f8516 0x194c20781390862 0x17dc2fd86450f12) (w 0xa4e23b83eb04f6 0x2b41c982171141 0x26c42bb867503f6 0x1db428b842f016e)) (q (w 0xa1c16a82db05c2 0x804450440f816a 0x14f4149840f0e7f 0x186c27484e70a76) (w 0x1a6428b81f50cde 0xb6c170876d0bb6 0xa2c05a828705aa 0x6d41ad81fa8527))) (q (q (w 0x2bc00185e103a2 0xa9409c813f0e7e 0x191c24e841d0822 0x1a3c26f88d91132) (w 0x102c48086950d12 0x10bc0fa866f0526 0xa1c13d860d0a2e 0x1a6430d847707d6)) (q (w 0x26c4145876d0bb6 0xb8416a82db016e 0x14640fa413f816a 0x1a2444c82cb0cde) (w 0x4fc31a85391202 0x1a6430d83eb050e 0xb6c170876d0bb6 0x4fe14580b505aa))))))) (q (q (q (q (q (q (w 0x6d62bb89db0ce9 0x6dc0dd85410475 0x53449489230932 0x145c33786350816) (w 0xfac30681b50a32 0x26c41a2861b0aee 0xb6c17083b1016e 0x176409f80b505aa)) (q (w 0xb6c17080b71362 0x2dc37580b505aa 0x2d416a82db05c2 0x4fc28985d8827f) (w 0xb5416d80b71362 0x15dc33a80b505c2 0x4fc2268346827f 0x2d416a82db05c2))) (q (q (w 0xb5417080b70a6e 0x171a05bc0b505b6 0xe8c11882390996 0xf9c023413f8766) (w 0x7d61f08046836b 0x1194377813f01ad 0x1a2c23b85990a72 0x199c33c88250cf6)) (q (w 0x2c05b413f8d02 0xf9400a82318832 0xaac4f3427b8666 0x53447a429388ba) (w 0xd1e1f981428557 0xd6e18983170175 0x245a1d1c0571375 0x67a1f5c5210566)))) (q (q (q (w 0x8dc0f243f38816 0x11fc2af440f811e 0x196c29244198472 0xfce09e83f2885f) (w 0x102223fc3e10285 0xab411e432f865e 0xf5e22f83d6847b 0x2a265c48d09c9)) (q (w 0xa4a29bc5f50552 0x226c25e82d3061e 0x1dc443a82508527 0x10d425f81950e5e) (w 0x15060ad8768897b 0x24022bbca170861 0x14e42c78229104e 0x2bc1a58a628453))) (q (q (w 0xe0c36640af83a6 0x6541a5c3ef03a7 0x9b442b45d98ee6 0x1d922edc7730a2e) (w 0x6542ed86770696 0x20e43b4434b8ee6 0x80422e80a90ece 0x298442b852b0d9a)) (q (w 0x146c1a5877510da 0x176e3b983d70ede 0x23640a6896d0aed 0x19922bbc4310cae) (w 0x714318846d08f6 0x53420581fb014e 0x716218865711b2 0xf242e3813905d9))))) (q (q (q (q (w 0x71427481751216 0xc842bb825d04b2 0x1914330869f02f2 0x10c432788990ca6) (w 0x1d9c3b4872d0816 0x14ac366820108ba 0x1d7442f8a6110ae 0xd2c3ba886d0ed6)) (q (w 0xf5c3b784bd0a36 0x5d63b08773032a 0x5d43b285db0fb1 0x5d63b08773032a) (w 0x8720cac2bb1159 0x1b320e2c8d90ca2 0x5d4176c121070e 0x14ba0bac5d90eca))) (q (q (w 0x161c2c084f504da 0x13dc212432187d2 0x13dc295434b90b2 0x12fc22e82ad0526) (w 0x1b32149c51b0ec2 0x1a8c46c81210c42 0x97c3b481750e96 0xa4e1768292884b)) (q (w 0x10963ec856d084a 0x188225ec2ed0ec1 0x95438687690982 0x13dc2c28485007a) (w 0xfa409086cd09ea 0x1d9c28d8321092e 0x18843864485897a 0x2792260c25504ca)))) (q (q (q (w 0xa7c09186ab00a6 0x1304106850703b2 0x1da4218865711b2 0x121452a80dd0ede) (w 0x1b343b384bd031a 0xc8424b83e90242 0x117c25e420d8a36 0x32a190c4250ede)) (q (w 0x194c2e1841d0f96 0x168c05485fb0bfa 0x1d8419d81150e1a 0x1dbc08e82ed0d76) (w 0x804212814d087a 0x1d9c20583210a66 0xbb609086cd0ed2 0xbb6176812111a9))) (q (q (w 0x6340cac1950ec9 0x10961b787628643 0x249a0adc15b0ecd 0x1c341e88541044e) (w 0x1dbc2268175021e 0x89e3b0876710c6 0x1c341e883a70451 0x5d43b38227017a)) (q (w 0x10943b088630ede 0x1096430876e844f 0x6343b2822703a5 0x89e3b882010642) (w 0xa7c156838b0ed1 0x1da439684de8717 0x22641c58889124e 0x1d9c3b784770d12)))))) (q (q (q (q (q (w 0x47c26b438b82ea 0x58c26883290d56 0x1a4432386671432 0x121623b859d0d1e) (w 0x36c2c1818104c1 0x69c13c40db892e 0x58c30141818b06 0x10c40a6864f0cca)) (q (w 0x240429d853d01b6 0x102c2f382e7090a 0xe9c4b58769144e 0x13e423b843508ba) (w 0x21bc3b3853309ea 0x145c10087290eba 0x6343b2859d097e 0x1d920b1c1750ec2))) (q (q (w 0x1d8c0c681a786de 0xc84113877502c6 0xc843b084250ee2 0x69a0b1c7710402) (w 0x69e3b188d50242 0x69c10683830ec9 0x1b32190c771044f 0x89e3b88117044e)) (q (w 0x652190c3210d99 0x10120cac771041a 0x6dc31e85c7063a 0x137c33286550832) (w 0x14ec29e80db0862 0x102c2ce8477075a 0x95401a40db829a 0x5e42c1861702be)))) (q (q (q (w 0x125c24d849d083a 0x137c12988990c8e 0x245434a86890d1e 0xb9c0a680db1202) (w 0xf1c1fd85e70e1a 0x16743b48a270816 0x10d422e896b08ee 0x13d427c87670ede)) (q (w 0x1d8443788610a66 0x1ca43b5875d032a 0xeb41ab851702c6 0x89c376820d0eca) (w 0x74a01ac77102ea 0x1d9401a80db8432 0x5a201ac771041a 0x484190415f837a))) (q (q (w 0x117445641698eca 0x1d8c1b78168832b 0x97411d4035806a 0x36c3b8416984b2) (w 0x6de1d3817481b7 0x15cc35181c50d39 0x74e1c588f6838b 0xf3c21b8557078a)) (q (w 0x9643ae83c70792 0x14e42c881c504ba 0x5d40ad876f02ea 0x5d41d3876f029a) (w 0x1d8c1e5815a844f 0x5d40b1876f044e 0xd43ba80db0ee2 0x58e43088ac82b7))))) (q (q (q (q (w 0x56e06d877102b6 0x105c0ad81630e59 0xd43ba80db0ee2 0x5b427b853082b7) (w 0x36c24b81950a32 0x58e3b8815b0ed2 0x5d423b86690edd 0x1a2c4bf416d8ece)) (q (w 0x1dd42c885390d36 0x36c0b68175006a 0x74c1b541958ee2 0x19a43b781b71202) (w 0x12a44fa8763078e 0x1d9c0b1816d032a 0x164429c815b0ed2 0x1dc40ba80350eea))) (q (q (w 0x10d4299415b81b6 0x36e06d877102b6 0x216427b803d0979 0x1dd406d876505da) (w 0x1dba0adc771006a 0x1d94176815b0526 0x1dc401a877501b6 0xe044474035834e)) (q (w 0x56e1e8884881b7 0xc2c0b1c81b1021 0xca4202416d861e 0x69e02e82c6832b) (w 0x258a0dbc3e90a51 0x74411041d380be 0x89e169827c8443 0x8ee25883f71149)))) (q (q (q (w 0x8a213ec57f09c1 0x147c2e5429387b2 0xc2e15a8a3e85db 0x30a187c54b13d1) (w 0xd8c4a58321869e 0x1bd21b5c51f07d2 0x26b21c5c6d5011e 0x1b940a68097039a)) (q (w 0x100441b8121031a 0x109605b863e8833 0x1b5221bc0b50e9d 0x123c0bd44858b72) (w 0x149450e81fc82f7 0x1d0a247c58d04be 0xe14060861d133a 0x3c00480130712))) (q (q (w 0x4ce05a874f0266 0x2d43a7845b09e1 0x9840998608816b 0x126e15c83688267) (w 0x216224ec51100b1 0x146c48244a98a22 0x3d61f180f4897b 0x7d21fec20307f9)) (q (w 0xfdc0b641f5869a 0x21e288808682db 0xa02260c2030e81 0xfdc0b142818b1a) (w 0xce0e6803282c7 0x224a010c5110041 0x112426d412f825e 0xe8e22383a289af)))))))) (q (q (q (q (q (q (q (w 0x56a1f9c43d07e5 0x10f401b415b8b22 0x4fe224813e806f 0x96a223c59d08f1) (w 0xcec4c9425b88d6 0x11ae2a584c68893 0x3de37380f70725 0x10aa23cc5d11325)) (q (w 0x147428284dd034a 0x14e42c780d6834b 0x3ae07587d481af 0x10ae0e6820503bd) (w 0x131e29c858f1201 0x20b226dc98b02c9 0x2fc33944f1846e 0x28423845318172))) (q (q (w 0x7400d819e8a77 0x6744588167102e 0x4f420581cd029a 0x11bc48a86f28037) (w 0xc2d2880f0bc2 0x5e40e8841d054a 0x129432286010ca6 0x24b42fb85fb0946)) (q (w 0x97c05983d90c2a 0x14e408880af0e26 0x102c2dc83450f5e 0x1e8c0a68503086a) (w 0x63429788730a66 0x1ec429187770f4e 0x1e9410b85131142 0x144c10b852f0a32)))) (q (q (q (w 0xfa402340038ec2 0x1fdc3f2401d8a3e 0xccc15c40478fb6 0xb4c204842106c6) (w 0x14ba057c50709fa 0x4843724111842e 0x67e4e785f082f3 0x1b043ef82f900a6)) (q (w 0x25410281cd0152 0x85e1c387ae83a3 0x5d20e8c12303a1 0x47406f42a58e1e) (w 0x28cc08280e70106 0x146c12b8143069a 0x20e1f4840902da 0x141c06fc26d0b09))) (q (q (w 0x146c44481d91142 0x9b443040e787d2 0x161410b82ad144e 0x39c0bc83e90a36) (w 0x744152410585a6 0x106415241d982f2 0x10243f483bb0e0a 0xb5c1a482ad0fbe)) (q (w 0x1c8a12bc0e707d2 0x28242c3810703b2 0x10844fb894f04ae 0x39c08284f50a0e) (w 0x4741e140e787d2 0x213c0e8820c820b 0x5e42b6851b0e1e 0x39c04181050a96))))) (q (q (q (q (w 0x39e11188888107 0x1372082c4510e71 0x13ac3134179896e 0x53424c81c483a3) (w 0x4841c386e483b3 0x1443298032841b 0x6740fd81670bf6 0x1f7c0e6843d027a)) (q (w 0x20c38788050ee6 0x53409086e5031a 0xbe404980328107 0x194c2ea85f71102) (w 0x21b44ed40938bf6 0x24c0fd417582ea 0x1f7c0ba81cd0447 0x53409086e5031a))) (q (q (w 0x63430a883682eb 0x20c3e0814d0802 0x20e0ba8517100a 0x21843fe82cb0fbd) (w 0x145c402820d0f5e 0x20c2fd865302ea 0x73404987de82eb 0x20c0ba82150ee6)) (q (w 0x20e09086e5031a 0x1b9404180a91069 0xdd43e040838242 0x1b9406e84f7007a) (w 0x85c04187e90242 0x2002041c1210dca 0x1f420bac08306e6 0x205a0bac17506de)))) (q (q (q (w 0xfd42c2420d852a 0x13d44ec42178a96 0xa5627c861284af 0x1f42152c39701c5) (w 0x1b3c40042d78702 0xb5a1a2c1750f82 0xfca16bc3450242 0xd1604c81cd0406)) (q (w 0xd2636683890069 0xd61a480db0069 0x266a06dc4f901cd 0xb7418740e78d5e) (w 0x10e18a8042861f 0x70a18ac2e50a6d 0x70e124851503aa 0x1ecc1c080870f7d))) (q (q (w 0x14e445141d58242 0x23642eb84da8693 0x11d41fe43f58292 0x26411b87e28833) (w 0x9943108714883b 0x131401a446f84aa 0xafe09082be8947 0x116c23c44c59012)) (q (w 0x1940c544798676 0x120c0e081390372 0xe1c3cf41398c8a 0x6e612480348317) (w 0x6d60fa81b50021 0x70628e854b0b09 0x39e29082ad01cd 0x1ec2241c3f71289)))))) (q (q (q (q (q (w 0x136e10c87ff10c2 0x86438f88610e25 0x230404b86f289bb 0x8b413c8255022e) (w 0x9fc10181b30036 0x20ec43944eb829a 0x148c09084eb10ee 0x1e8c21a86690f4a)) (q (w 0x205a275c2190a66 0x8dc1a281e30522 0x73409e86f30232 0x144c43b81170f5e) (w 0x13ac26d88410252 0x1eac33487a50f46 0x5da08cc2190a46 0xc5c0c084bb022e))) (q (q (w 0x11c12a87790b0a 0x10d422e80350406 0x228429984f50a26 0x218c10c85170252) (w 0x25c46040478232 0x9e408b82550e02 0x6c13f822d0366 0x1f6c10187e5029a)) (q (w 0x864299843508ba 0x46402384db10c6 0x215c12484ee82ef 0x18b411c855a8303) (w 0xf442c8853900d2 0xeb40ad832304be 0x1a6c34586a304a6 0x177449a41b3902a)))) (q (q (q (w 0x102c2528981122a 0x12f421a87db0862 0x6cc2ff80b10f7a 0x1a7418f868b0ca2) (w 0xeb440a815b0d36 0x1af426e87010b22 0x47c08781170f9a 0x6043fe85390242)) (q (w 0xd428989270fca 0x218c3f6821902ee 0x11e02384db0232 0x148c369837510e5) (w 0x1f02058c2150a26 0x2184058411982ea 0xdd43de40b1842a 0x1b8401a870f02b7))) (q (q (w 0x2c602380350162 0x278a0bbc3750dc1 0x6a406e82ad09ee 0xfca0d9c51b08ba) (w 0x78e0e682f9041a 0x2941fd87090eb1 0x24c4d681fb0e3e 0x146c10281cd029a)) (q (w 0x6fe02981be841b 0x68c0c481670982 0x6c0ce827f0126 0x1ffc0e6814d07fa) (w 0x4f43f6843d041a 0x8360f187b48313 0x88a148c5b711b5 0x68c0df4223829a))))) (q (q (q (q (w 0x59c23381850982 0x9fc0ce80930036 0x73409e843d07fa 0x17cc2ab4185829a) (w 0x6fe04a81e28347 0xfec3ac427f8fc2 0x1e940c287a2862f 0x1eda1a2c20508b2)) (q (w 0x12521f9c52b0a36 0x1eca233c1dd0bda 0x4f4207449586ea 0x272c38444bb841e) (w 0x294056879f062e 0x24c4d681fb0e26 0x1e943d187b1029a 0x83c2938459068a))) (q (q (w 0xe0c3d04459839a 0x24c4d68713022a 0x12f63d181cd029a 0x42c38989c51495) (w 0x7342c883490de6 0x12ec4288a4a89b7 0x47408a86f30e26 0xd2c3d884db0f42)) (q (w 0x1e8c09e84bd0f4a 0x2a40cf44bb841e 0x1c4c308808f09e2 0x47408a81230de6) (w 0x9443cf44bd839a 0x1ec2128c51106ea 0x9441a284590042 0x1ccc1ba879f0a36)))) (q (q (q (w 0x1eda010c4bb0f5e 0x16e43da81e30952 0x9461eb820f012a 0x1eca1a2c4750f0d) (w 0x42c08a86f50882 0x1f0a085ca4b0e2a 0x1a543db810b0696 0x17a42da81e31026)) (q (w 0x1ed40e688eb012a 0x4641ba820f0b6e 0x273a085c02104a2 0x1ae42f880a900a6) (w 0x45409182f90e36 0x83c3ea87c7012a 0xc5c38b4119839a 0x11d413f89ad142a))) (q (q (w 0x13d41fe81850126 0x73422f851b0a56 0x21444d64185829a 0x45437c871909e2) (w 0x5340c287c5023a 0x9dc10783830232 0x14ac27b803d10c2 0x4660e6845f0a36)) (q (w 0x4643ef81bf0fd1 0x146c29584f7007a 0x944107845f0216 0x13dc01e40218042) (w 0x46643086d28217 0x285436c84190db5 0x61622f86f10696 0xfc423a84e501ed))))))) (q (q (q (q (q (q (w 0x1b6436d858507fa 0x145c52a834b09ea 0x1b5207bc45f0dce 0x3de37380f7030a) (w 0x47450a83450d89 0x73422f86f1030b 0x9dc13680f70a72 0x8436981190402)) (q (w 0x12143724251808e 0x11c010835704a2 0x1b1445b88c684a3 0x1b6c2c88349029a) (w 0x61409e803d0dae 0x1b9436c84f70a72 0x1b5428d83d70a56 0x9b40e680f704a2))) (q (q (w 0x117c08c820104ee 0x8602380210da6 0x218201ec2150231 0x32a07bc035042a) (w 0x17340368167003e 0x17f409c85d50b86 0x97c30a83590bf6 0x1c4c358861107b2)) (q (w 0x47408a81230de6 0x1ebc20583790f42 0x21c3d18209029a 0xf42998435015a) (w 0x24443d287a70eee 0x3dc42082150a26 0xd410a8513008e 0x144c438401f8042)))) (q (q (q (w 0x85400f8861042a 0x5dc00fc021006a 0x1c3c3de4021808e 0x88a01ec01f0042) (w 0x37207bc1cd040a 0x6243f2411989ee 0x843de87db0366 0x1b8401e8035040a)) (q (w 0x86023801f0f56 0x1fea01ec0c902cd 0x202a064c0210712 0x1fea09cca4b0bf2) (w 0x10920bbc0210702 0x61603f82ad034e 0x50e28f83f10285 0x5dc3e681210dc1))) (q (q (w 0x53424741778192 0x69e1c486e08313 0x216c423879103d5 0xab401342238492) (w 0xf0c125424988b6 0xaa41f383188497 0x163433e846484a3 0xc5e1c486c484ff)) (q (w 0x92a18cc3890dc9 0x132a125c2d305ba 0xf844224345838e 0xd2e22d887c8693) (w 0x1b921acc3730f6d 0x50429d437985ae 0x10662dc87b687c3 0x249a220c0830fa1))))) (q (q (q (q (w 0x1924445410b8216 0x157222cc13d0d0a 0x62c242445f8ebe 0x11961c386f28317) (w 0x8dc20783b108bd 0x17c40e888cc881f 0x26444581e50c92 0x7461d8813d046e)) (q (w 0x79625682b30859 0x4f417c8a4d0dfd 0x11dc11b89b6885b 0xd422c839a88bf) (w 0x1f3414784770d9e 0x19a408587c50f42 0x2fc21244598432 0x10d40908458895b))) (q (q (w 0x5f42364459914e 0x72447c862f009e 0x175c2da81dd024e 0x1054046809b0c96) (w 0x7340348477085a 0x13e228813d051e 0x744046c11d0d89 0xd436986d9051e)) (q (w 0x1b5c0c6870f0366 0x80c027417d88b2 0x144c22e80350f42 0x1f143e6852f0a66) (w 0x1b5c3e482190cd2 0x49c31941c98a32 0x16d41fa84cd03ba 0x1a14216864b11b2)))) (q (q (q (w 0x4f40e6847700d2 0x1b7402786d2824f 0x14bc28980350242 0x7240c685190e6e) (w 0x192422f808c809f 0xd4417c85f30bde 0x4f409381cd06a6 0x1b7436a8035089a)) (q (w 0x11dc0278219042a 0x13e0e4818d02fa 0x8410c83710da9 0x19a41b887bc824f) (w 0x5f40278021024e 0x11741b887a2809f 0x13c0be87b50f1e 0x4142f586a6809f))) (q (q (w 0x47430889570d76 0xd4369818d0246 0x21bc38788590db2 0x1b5c3a88511090a) (w 0x146402784410732 0x4162898110809f 0x96a088c4ad0579 0x2e415e41278c92)) (q (w 0xdfc01041118222 0x7261bf804e82fb 0x1aa411b81170de5 0x42c0e4859d0f46) (w 0x41401a820302fa 0x22ac02782190a32 0x86402783ef0216 0x1e7c1b7804e8217)))))) (q (q (q (q (q (w 0x72410c87370216 0x6cc1b786d48217 0x13c08581c90da6 0x42e1128034809f) (w 0x27f2013c81f004d 0x2c43540ad815a 0x77600882308393 0x8961dd8755076e)) (q (w 0x1e820eec01503b9 0x14644ed4231870e 0x72212dc0350a26 0xe0c02741c98022) (w 0xbe42f5816a86a3 0x3243d186b1027a 0x8140e68123070e 0xe1c3d140c9812a))) (q (q (w 0x10d4064823087eb 0x1444027825b1196 0x144406e83510952 0x14640d489e28193) (w 0xe0c24a40dd88ba 0x46402780dd055a 0x11dc2f9840e81bb 0x1ed42db86f5089a)) (q (w 0x76c08e854d06ea 0x20c027825b040a 0xaec01081b30192 0x4f422f40dd81ba) (w 0x8425f87a30d1a 0x192406e83b1070e 0x13c42da86950bde 0x73406483510882)))) (q (q (q (w 0x466027825b040a 0x174c0b5811b0d61 0x235c3d1813d0986 0x1bcc01084bf0d1a) (w 0x13c12d82050f42 0x326064844101ba 0x2540648387009d 0x4641a8825b009e)) (q (w 0x14d4083835a809f 0x1c7406d40c9836e 0xf7206dc4f51112 0x1a8c3a540dd860a) (w 0x41e525825f11b2 0x1fa428885b907e5 0x146c48d4119809e 0x5ae12380348237))) (q (q (w 0x5620d4c2150069 0xf8c18741b3808a 0xd210ac04f0a2e 0x116c52742478f02) (w 0x3e615480f884b7 0x1122013c5df004d 0xb4204430588b6 0x7d4157854307ca)) (q (w 0x27e04f8034805b 0xd20ebc1d70069 0x1f44a742138426 0x50401a40818102) (w 0x7b60f680348283 0xd20f8c1f10069 0x8fc01a41ef83de 0x9161228034847f))))) (q (q (q (q (w 0xd20f9c1f30069 0x27401a41eb83d6 0x2860508034813b 0xd21a8c5130069) (w 0x79c01a435b8a2a 0x7a60f4803483cf 0xd21eec8310069 0x64401a40238046)) (q (w 0xf8e42380348323 0xd2127c24f0069 0xac01a43e58a5a 0xfce47380348057) (w 0xd220ac8df0069 0x22401a442d90f6 0x112636780348113 0xd2228c9130069))) (q (q (w 0x1cf401a44598afa 0xd061a0803488bb 0x1aea22fc1db0cd9 0x186401a41db83b6) (w 0x90e121803488db 0xd2043c0870069 0x11c401a43bd877a 0x1256387803488e3)) (q (w 0xd216bc2d70069 0xa5401a425784ae 0x12a629d8034852b 0xd21bcc3790069) (w 0xf8401a41d583aa 0x70e0e1803487c3 0xd2111c2230069 0x41401a41818302)))) (q (q (q (w 0x4160e68a3a806b 0x7340fd84c100a9 0xa4614881a880ab 0x59c0dd805100a9) (w 0x9cc21c405182ca 0x1c542b882171362 0x73410089ad08de 0x13c3db814d0352)) (q (w 0x1ed210bc7c310ce 0x80410b84398126 0x13c3db81a9039a 0x7341008438842f) (w 0x10e602787b70352 0xe8c010844300a1 0x106c14885ef0baa 0x7ec12c80a70156))) (q (q (w 0x1ee410b84391182 0x6a40e682010ef6 0x14602787b7029a 0xe8c01082710f69) (w 0x19242ea80510f82 0x1edc10081a90bde 0x1460d485b7009e 0x16dc02888db0351)) (q (w 0x96402a40518352 0x4ec09b82051182 0x4741c5820c80ab 0x81402787b7018e) (w 0xdac00288c8814f 0xcac16980c907d2 0x19dc29a81b70626 0x326195827a8157))))))))) (q (q (q (q (q (q (q (q (w 0x6c209bc11d0e05 0xb1209dc26304ea 0x6de3d687ef1386 0x6161568a3d0309) (w 0x83617982f50acd 0x20040b684a10d32 0x1fec3a9859d08d2 0x20042508566842f)) (q (w 0x239423b82718ea6 0x12a4088427b837a 0xe0c371827b078e 0x157c09a813d045a) (w 0x1344331868b0f12 0x12fc3a9827108ee 0x162a148c1bd089a 0x2ec25a864d02aa))) (q (q (w 0xab429083630a0e 0x11fc18a836882ab 0x65e0cb81b50186 0x6d61da83b90a6d) (w 0xb16341833d0cf1 0xfac1b2834f0585 0x1602161c12107da 0xc4e28f854b07e2)) (q (w 0xc560e6820703f5 0x140c28681d7032d 0x5d62dc8174832f 0x1b4405d80cd03e1) (w 0x140c0f840cd9112 0x8dc4a3433d89e6 0xf4412f86228717 0xb160a682c48747)))) (q (q (q (w 0x226412a86df083d 0x1c0a1dac679058a 0x3f446043eb822e 0x1b5207ec1cd03f6) (w 0x2242028c0510432 0x194c16f41fb8802 0x1ed20e2c5fb038a 0x1edc0ea8749012e)) (q (w 0x45c37a87bf009e 0x219c1cc409784be 0x25e3e080970f7e 0x75625f837f003d) (w 0x167401a807b0f69 0x13c3db81d50f7a 0x1efc28b81fb0f66 0x7c3de41d5812e))) (q (q (w 0xeb40ca8405064e 0x45c08f86f50d66 0x164407d83cd0f7e 0x25c40a86a10c7a) (w 0x7ec3d981d50f86 0x25c0878714812f 0x5340e28748812f 0x7562628096838b)) (q (w 0x7a0fdc1d703dd 0x13143df8327870e 0xe663de81d50daa 0x1f4a193c3270f79) (w 0x20121f6c7d10b1a 0xfb61f685950b36 0xae220dc0c90811 0x46e28d811b03ea))))) (q (q (q (q (w 0xd8c20480af1151 0xb7408d40af8a0e 0x12c40b1411b809e 0x3d420d41638a6e) (w 0x12d40ee40f587d2 0x3d429a80ab0772 0x7761c4880281eb 0x2c3ce41f587ae)) (q (w 0x227c00a82e50022 0x7d428f83e90476 0x1f820fac8b30676 0xe24401849501ee) (w 0x13c0ee42b98152 0x45439282b90fd6 0x31c45981f501ea 0x7742dc87c283bb))) (q (q (w 0x22842dc805083eb 0xafa028c49d00b2 0x7d402882b98b72 0x227c1c9405183ba) (w 0x22cc07a833b0476 0x121207ac12107d2 0x3d607a81dd8242 0x14407a81210dcd)) (q (w 0x6340f186d880a3 0x3d6090811d03b6 0x10240fc81b51351 0x284c2b983c709d2) (w 0x1a0c33c88d9104a 0x10fc10584990a4a 0x3d424a86e30b3e 0x32408a86c704be)))) (q (q (q (w 0x1442b682bb02ee 0x77409088b30d96 0x6d444140f5882e 0xd8a0dac8b30a6e) (w 0x159c27e8507080e 0x5140f941f58ac6 0x104061800700fa 0x65c269836504a2)) (q (w 0x122c24482830726 0x6e41ad81b503ea 0x1b64086820b0fee 0x3d41eb833b0dc6) (w 0x45445986cb082e 0x774090821f04be 0x60a020c0510802 0x8f42448a1504ea))) (q (q (w 0x16bc082407d88b6 0x8b40dc80a5040e 0x10b207ac5670ac2 0x4f441281470aa2) (w 0x1494217867900b6 0xb1c0c6804d12ae 0x3d417d88870db2 0x10241e3807d0b3e)) (q (w 0x1b8c1c983330772 0x1b6c02782ad0586 0x87c08a825f0082 0x22cc08e81230d8a) (w 0x15b420081dd0242 0x1c030404180a2 0x141c429803b08c6 0x130c2fb405b855a)))))) (q (q (q (q (q (w 0xe2441e87dd1496 0x10d402d842d012a 0xab414182c7031a 0x31c0288401009e) (w 0xee419984750082 0x6c202dc12305f6 0x5fc0d9803b00e6 0x9b42b2854910a6)) (q (w 0x2064288827304ee 0xb1c21b812308c2 0xbec0bd81150506 0xb4c25c83330772) (w 0x16c24480510ada 0x1adc119862c80fb 0x10ec2e687d70df2 0x25dc2fb85fd1102))) (q (q (w 0x73403480a904be 0x1c6c1fe871881eb 0x24aa07ac09501ea 0x43621a84430232) (w 0xd0413b826d0361 0x56408680f5077a 0x1f41578073031a 0x5dc1e3805b0972)) (q (w 0x102408e8123086e 0x4541dc817b0912 0x153c16982e70666 0x104028856d0576) (w 0x22cc051405b88ea 0x3403082c680fb 0xaa40918017053a 0x61a00bc07d0656)))) (q (q (q (w 0xd9408a8017000e 0x1442b6805b00fa 0x25da003c041018e 0x20f42b5825f10a2) (w 0x5e1c481cd040a 0x8b40dc82731032 0xaa41f3888903ea 0x1c02080510802)) (q (w 0x9cc42b801680b7 0x159c419822d0372 0x1c02d807d0772 0x104028856d0802) (w 0x29a00bc2b9000f 0x5c02c80410b72 0x5c02c8087000e 0x4840848007800e))) (q (q (w 0x1b641478568802f 0x1b6c09182010c22 0x1214371804f1032 0x48400b80070da6) (w 0x5c00383f4802f 0x14602787d48083 0x16600b80070739 0x13c10281bf0f49)) (q (w 0x1c0208059070e 0x5e00b8389002e 0x10616084930dc5 0x5c24a80070242) (w 0x4842dc818b002f 0x21743d64007800e 0x116c0734059817e 0x1a944ab84ce80b7))))) (q (q (q (q (w 0xea436240618dc2 0x21e1d388fc80fb 0x22c2051c2ad0a7d 0xb741df40a7902e) (w 0xe0c36a40e785a6 0x1ecc291809701eb 0x1c4080410d800e 0x97c16c410187b6)) (q (w 0xa644b586588233 0x1f3426b87a082f7 0xfc40bd84b3052e 0xf1c08c87d30b06) (w 0x5ee105849f0f8a 0x12041ed83d5094d 0xa04162818788ee 0x97c13f81190a4a))) (q (q (w 0x161414f87d307da 0x127c105817b019a 0x1f143e480a100d2 0x1f3c0cd82d7005e) (w 0x9ac16b83b10892 0xcf411681b90946 0xbc0f5829504ae 0xe6c08787170012)) (q (w 0xb420bdc0a10426 0x35406c83db02a2 0x1f1c077880b0256 0xab42e48899104a) (w 0x156c3d086950d12 0x3342c6829f070a 0x14e417382270f9e 0xb5c03584490762)))) (q (q (q (w 0x8b40dc824500c6 0x6403481eb0062 0x45c08787170f92 0x84c2b6839b023e) (w 0x5240c340638142 0x9fc08c8281029a 0x1f2424f820b091e 0x1f3a066c25f0f8a)) (q (w 0xec4066812b8892 0xab436140cd80d2 0x11d41ae86050f8e 0x1e84015856301ce) (w 0x7e42fb8645070a 0x1f3c0e585090416 0x6e41f781ef08da 0x4d406682d706b6))) (q (q (w 0x1c5c2b6825f00c6 0x2941cd8117021e 0x1f14050821301a2 0x93c111406382f6) (w 0x16c40d040cd86b6 0xb1a0a4c4770b32 0xe143d04151910a 0xd841f88151030f)) (q (w 0x82c0a487cd05da 0x5043e28009093e 0xb1c0c34141826a 0xbdc28f858506c2) (w 0xc4122826b00d6 0x1f3c0a081eb04ae 0x33416b83b10892 0x5ec03187d30a3e))))))) (q (q (q (q (q (q (w 0xe6c08f81170012 0xc6050821301a2 0x1f3a031c3850255 0x18c3d0406b870a) (w 0x4840ea803100be 0xd6c0dc81ee8063 0xbb40e0830e80c7 0x8842e340cd8a3e)) (q (w 0x404077806700ca 0x1a5434482530b92 0xfb429c825f0ab6 0xe341cb80cd0fa6) (w 0x128c13580e30336 0x1cec1168245047e 0xc42033c0d30f92 0x19c236834f0ada))) (q (q (w 0xe6c08f86b50762 0xb5c08b810f1086 0x1a4298808900c6 0x84c339809d03ae) (w 0x3360ea80310242 0x38a069c14508e1 0x1f4c06981730286 0x1ad41d88067019a)) (q (w 0x43c421811f0736 0x2242988069022e 0x2740eb806305ae 0xc40ea81210ce6) (w 0x754090812b0426 0x1a2c26387c48063 0x2ec1e382a30d36 0x2fc1c287a1055e)))) (q (q (q (w 0x11243e7839b0762 0x10d410582d880cf 0xf1c285815304be 0x148415e830b056a) (w 0x3c25f80670f8e 0x11243e780bf000a 0x61a033c56d1086 0xad41ff850b0fe6)) (q (w 0x3362b685210616 0x34e002829d01f1 0xf1c062820b0231 0x1f3406688430176) (w 0x11243e7810f00ce 0xabc0c34067817e 0x11243e78067019b 0x89c1c8842c80cf))) (q (q (w 0x1f3a077c0bb10a6 0xabc07740f9830e 0x15b403382d701f2 0x43c08b8449017e) (w 0xf8c17e885a80cf 0xbd416340ef8372 0x5243e2410185f6 0xb1c19a87cd0416)) (q (w 0xbc421a84490f9e 0x26743e6412b80ba 0x192434b86ff0f8e 0xa341aa87c50c4a) (w 0x142c1a181350256 0x22c27c80ef05ae 0xbc421a821301a2 0x2ec1fb81c900ba))))) (q (q (q (q (w 0x147c1b48143001a 0x6bc025412b817e 0x128c13585830356 0x17409581ed0283) (w 0x1434429800f0426 0x72407782d70762 0x50c00680bb07ee 0x2fc28f836909f2)) (q (w 0x19e1cd80670fa6 0xa540f680cf0281 0x143427c800f0426 0x1f3c03381868257) (w 0xd6c07740678892 0x1f3c066806681df 0x4840ea80310892 0x13e428681ee8063))) (q (q (w 0x306060874280cf 0xf82066c3810061 0x75c0314141848a 0x4420a4c213013a) (w 0x272449a41118282 0xa7c0bdc1ff02a7 0x3440e586d1014a 0x91c21e840b029a)) (q (w 0x1e743f380a100be 0xdfc3d6805904b6 0xf941338865035a 0x9540a483dd0486) (w 0xac073835d04f2 0x1d4c0e18117021e 0xb5c0dc821308d2 0x75401884010b22)))) (q (q (q (w 0x3343ee80cd1006 0x52604e81fa8057 0x61e08788150e41 0x62e2ad8689104a) (w 0x8b40b58703075a 0x8e431641978a72 0x1afc2ad832304be 0x94c345863d080a)) (q (w 0x1a8408f8703014a 0x45c06886a30d36 0xe9c39083d1030e 0x14e40cb8023021e) (w 0x1fc4018821300d2 0x1caa0c3c0a1019a 0x52c06a80d900e2 0x7fc07f8103080a))) (q (q (w 0x1a8446c82530c7a 0x5340bd40d58d46 0xb3c253829f086a 0xc7c1918329058e) (w 0x19403c40d98636 0x7fc036815d02c2 0x207446c82530b76 0x139c06c84050c82)) (q (w 0x3544b3857510fe 0x1c0c05286bf0752 0x1a408b80d1023e 0xf4403181cb0fe2) (w 0x84c087872104be 0x1961bf87ac80c7 0x8c0bf819b00c6 0xf740dc8243082a)))))) (q (q (q (q (q (w 0x2840a0818705ae 0xc410980050032 0xda200cc0cd0ea6 0x2fc3a987ad10f2) (w 0x14340f640638f2a 0x2741bf806309f2 0xc4109845d03d6 0x55a036c0cd03aa)) (q (w 0x1d41ff884d0a42 0x21e4087822701a6 0x2fc1bf87ad00b2 0xc4200809d0f2a) (w 0x5140b881d50ea6 0x334401802b0032 0x2e405f879480f3 0x84c03c80d08173))) (q (q (w 0x6403681d50172 0x1e601580cd1006 0xd9a069c3a907d5 0x84c236810f054a) (w 0x35408780f281ab 0x45c3ca834f0112 0x1e41bf87ad00ba 0x2e4036814502e6)) (q (w 0x754401802b0032 0x62a00cc0cd0062 0x8b40dc82d70a72 0x200c01580d30032) (w 0x112408f8031019a 0x95c2c2401983aa 0x1a3c3238a19026a 0x2843ee84770abe)))) (q (q (q (w 0xb5c116851f0426 0x1fec3f382610372 0x1124122875305da 0x208428385848057) (w 0x1fec2ce802b0172 0x914130851f05da 0x5ac38183ad0ea6 0xae0dc82d70892)) (q (w 0xa8414f87f90f59 0x139c22380710612 0x1a2c44c855b0abe 0xca40ca86390c6e) (w 0x1b61d680690b3a 0x1afc03684b30ff5 0x125c0d581af023e 0x10c09d406d8336))) (q (q (w 0x141c429804910f2 0x2e416a806d0b06 0xb5c251822d0a3e 0x91413087030372) (w 0x120c1e387e70ea6 0x38c04484490e42 0xfc411f816b07f6 0xa5424d40438056)) (q (w 0x14068802500be 0x6f450740498142 0xca40ca863b0886 0x125c25987fb0b3a) (w 0x1b61d682570b06 0x1034287857b0275 0x1b40f481e702b2 0xd7c08f86bf00e6))))) (q (q (q (q (w 0x10c00280a10092 0xac1e383fb07ee 0x128c28f82130fce 0x5ac38181b905ae) (w 0x11243a9824504c2 0xc6c10b827a8057 0x6dc08082c70ff6 0x10d43ee837f0f5a)) (q (w 0x95c19883c1005e 0x47c35f826f0a0a 0x91413084010426 0xb5c0b58703075a) (w 0x128c01584b70372 0x120c1f883c70ea6 0x192021c0a10892 0x11241b0804300be))) (q (q (w 0x9412b826e8087 0x84c050804301a2 0xac25b824504c2 0x9622487530946) (w 0xb54185850704dd 0x38c04480250172 0x5ac1fd83f10906 0x12dc1228261047e)) (q (w 0x11243a984a30056 0x128c01584b70b0e 0x11243a9824504c2 0x3340ea80190062) (w 0xae1fc80e2804b 0xf8c16b40438112 0x14a2024c39f074e 0x39c24182610222)))) (q (q (q (w 0xf8c077824f12aa 0x147c10982d707ba 0x17e08b84490ea6 0x12c0ab82910fb9) (w 0x40435f80750652 0x1eb402e811f10f2 0x12e1fb848306fe 0x1b63ca837f00b1)) (q (w 0x1c610981490282 0x1e5403883fb0095 0x1d4c0b881410172 0x167408b854f0782) (w 0x1124024805f0ff6 0x75420080cd0032 0x84c01281490062 0x18e430187dc8097))) (q (q (w 0x1afc21a8135032a 0x21e417885070256 0x1eb4031805d023e 0x17c2ce87530a3e) (w 0x84c0a483c70802 0x120c01880250092 0x1400c8449019a 0x1fec1bf81d5017e)) (q (w 0x3340ea84490062 0xc0431c89f280bb 0x124409a844d0c06 0x12a4014802f0fba) (w 0xf1c241805d05aa 0x45c2a783c10ea6 0x12402f87fb0b3a 0x100406680190892)))))))) (q (q (q (q (q (q (w 0x940a4803103aa 0x1afa014c04b0426 0x180c08f86630e6a 0x1f7409a844d08ee) (w 0x1b2024c59d0952 0x12410981490052 0x94200805f0ff6 0x33400c84490062)) (q (w 0xac238402983aa 0xdfc031809d0112 0x50c01484f91046 0x147c3fd80490172) (w 0x94224805f022e 0xc420080cd0032 0x50c021402983aa 0x43c08b80b90f2a))) (q (q (w 0xd840a8402b8892 0xbb406887ad07e2 0x504011802f06fe 0x1d4c10984710056) (w 0x2743ca40238892 0x8e22480230142 0x8ac08084d904f9 0x270c2838483059a)) (q (w 0x1eb4031805910f2 0x1400687530a3e 0x18c28680bf0286 0x147c10980cf06fe) (w 0x2fc0a180e1000a 0x94011800d022e 0x1124014810f0062 0xae06681d50032)))) (q (q (q (w 0x34401f806706d1 0xa401180bf0056 0x33400c851f004a 0x6610981d50062) (w 0xdcc00c402386de 0x9401187ce804b 0xa61ab88088047 0x42c00c8121107d)) (q (w 0x13ec450883e8057 0x48410980190056 0x5d400c402b804a 0x1f341bb8176805f) (w 0x1c6c07586fa8063 0x5342e2403f809e 0x1e0c22187190087 0x20fc00c83cb007e))) (q (q (w 0x23643dd403f8032 0x97c3e381cb0d46 0xfcc05983d91016 0xfc3e78717009e) (w 0x1f4a01fc0190b1e 0xc401f804986de 0xa4017802b0032 0x21a2014c1170032)) (q (w 0xae00c835706e6 0xa608781210051 0x84c23680350055 0xac43180228057) (w 0x2282014c1210052 0x20fa015c21306a2 0xbe00c802b06e6 0xba01ac0b50181))))) (q (q (q (q (w 0x20ac10f402f8242 0x31c3e986f70762 0xbc0b5822d0032 0xa40dc82d70242) (w 0x10a01fc01906de 0x164441440438886 0x14e41ab83a7079a 0x1c843e7880304be)) (q (w 0xb5c1168019004a 0xbc09080290372 0xdc400f4025821e 0x6401f8031004a) (w 0xdbc38b401f8242 0xb5c08780490086 0x84c00c802b0302 0x8a012c4bf0242))) (q (q (w 0x9601280238242 0x48415d8047107d 0x9400c83730032 0x9609080191076) (w 0x43c38d82930fa9 0xaec01580b10fd6 0xd5c20c82d70762 0x13c04f86fb0032)) (q (w 0x7e012801f0046 0x13c00f83710f49 0x6600c80250046 0x6200fc1210f89) (w 0x3f407640238406 0x1a4c2fb80258b66 0x1be43cb82370e4e 0x1ec3e28719074e)))) (q (q (q (w 0x169c3ea4029829a 0x1f1a014c0290df6 0xa42ce87c50e16 0x243c20f4029822e) (w 0xae24c84430546 0x13c00c810f0051 0xe2a011c023008e 0x8a014c5390b1e)) (q (w 0x80c0f140238242 0x26c44c8032805f 0xac4406819d0c86 0x80c0e8839a8063) (w 0x7c011828f0032 0x1c8a00fc02306fe 0x5d404b83ef021e 0x62011c01f0a46))) (q (q (w 0x165c02787e9025a 0xfbc220802307a2 0x7c2918175012e 0x6447f81e28047) (w 0x22843ef804f0fd2 0x5d404b83ef0432 0x1c1404c801f0a46 0x8c4028019022e)) (q (w 0x148c0ba809707de 0x226401b4023803e 0x16b447f864b0c86 0xaec2c48a610fbe) (w 0x1fa43fa8023008e 0x7c0ba809707de 0x7e291804f0032 0x17a42f888130049)))))) (q (q (q (w 0x96027806a8047 0x14141b682b70865 0x2664518881b04c6 0x147425583f70566) (w 0x13fc01287a08067 0x12ac18980330cb2 0x13c3e788070e76 0x1fcc1788658804b)) (q (w 0x1cec285839503a6 0xeac1e2403388b6 0x13c3db403788fa 0x10e18e82a6807f) (w 0xcfa023c45b0c1d 0x29c1b48853045a 0xc5423a809b014a 0x53431483fd03c6))) (q (q (w 0xe143b680470b52 0x16e432f828b084a 0xb8416d8289050e 0x84430d813d05aa) (w 0xf5c3ca8019008f 0x1c3394049884a 0x16633883830097 0xaec1c480210ea5)) (w 0x30414d8285016e 0xa141ab84250696 0x5d8536 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17614218290707897049534109230584676396),(1,9187491968584946090036),(3,2072801),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,16980386007),(12,1253428),(13,38387232159458098867011637),(14,1148541614467727495),(15,2039961),(16,16711024712),(17,6267492366631548239237648228786196),(18,1148550411634606176),(19,70126220946838673094656133),(20,14020097521898995752989),(21,4686036006804967374918),(22,74357239941050191808995463),(23,56631627259924),(24,572013784303476789),(25,334877896729367751625167434042589662298208),(26,110511858368536),(27,314474553079782138637051363405),(30,732891937394461595933020971029),(31,136903559790678),(32,16644636824),(33,807171061347527756911074664454),(35,76470535493304398929403957),(36,626462647057527490310409601156),(37,1139490979067232352),(39,2040039),(40,16710942820),(42,767561211662715545255193911321),(44,1139494278407438468),(45,8892402627247810994377),(46,968382231578984580),(48,7464520991307166082714909465649176),(50,136352864600161),(52,67),(55,38365811920806453636391324482660539411576364630033),(61,4722929494952386535477),(62,702645111263830040),(63,1040449724912705683),(64,1148541614467227795),(65,138555177050236),(66,1387141674337476628),(67,138548934877277),(70,123705258901528),(72,1008892088639291413),(73,93997782959210954748215321),(75,117658012811350),(81,9408879932815282159817),(85,631425893449107672498221686936),(86,117658347577367),(87,5091493946537434346100435472539848),(91,80273342496881),(93,122060220711062),(96,15436374040),(98,1035951067718557792),(100,1080987620258488521),(105,1116976828281266269),(107,14020097521898996146236),(109,77078097902025242429808840),(110,2150173131189928875083254047719454),(111,1148555360443547833),(114,2596428236965737314759492095311940),(122,117657945514070),(123,463926290513338390),(124,136354475868256),(130,1387141674337476637),(131,38388006967746289983545369),(132,109961364316184),(134,139104932773974),(140,38388007003775639509991455),(141,1121520016971981000),(146,1148557009912430780),(147,4739428327414636689932714574414286855338229791),(148,140204713124024),(151,574474001627545014367587459225),(152,684627416702812233),(153,140200551743609),(155,136354542321692),(156,38690312263664489841549337),(159,7646782895130054720405976321114141),(161,140202431144086),(162,11544076420),(167,316951037953331121976131756079),(169,1400676665629884486),(170,9408879931166014693577),(173,131955757547545),(175,89464680084048367409373201),(177,631422265859924525476723892386),(180,38387305766268417840873500),(182,140202162659535),(183,37480611392548597035008028),(186,1015895),(187,16107044936),(188,9408970012505484394658),(190,16711024737),(193,139101979844796),(194,72544072541028086879649945),(196,314474553374930043813652324374),(198,1843257),(199,1085498367650955437),(200,9002839868169843277876),(204,72846599224890719823233164),(206,1337638915230441525),(207,11400340052877007552520),(208,1693422187489140792),(209,174245343525676030733549321496528544890900),(210,631425288912419899384035377314),(211,131951596871792),(212,16711622708),(226,316951037510582242056830648373),(231,11363464597822077575188),(233,7785431311701242953865),(234,14362550358),(236,316951037953344632775013548088),(237,85772107948053),(242,8892375605649576943782),(245,846777896022474804),(246,9002857885867223318580),(248,9002839868169239298100),(262,139102248345788),(266,1148554810285105371),(269,37480611401557445557133340),(270,886458763938104537795170598950),(271,6442696728),(274,1080987620459790493),(276,38388006967745193223880735),(280,123158724870169),(286,8892371098751414640836),(288,139100905914530),(290,12684992564),(292,8892371093253386739845),(293,9298172441277165543580),(308,14020102025498287923291),(312,77078171648469690242531448),(320,38388007003778938716012600),(322,887298196832829572),(323,896305396087570564),(333,13423386756),(341,1396172513092214806),(350,8523395679379461947524),(351,123709420413014),(352,13423018105),(354,13909313462567795408952),(356,70125372302027993497272452),(357,1612358493171146853),(362,923326993851793540),(365,932334193106534532),(367,13208422760010325221414),(368,986377388634980484),(369,770037394747716157782482468902),(374,9408924967162288111778),(380,11363649243757330972692),(386,9408924972110761762992),(387,2941237),(393,140203706245335),(395,85772108505116),(396,138548666663033),(400,7933050298088102748294),(402,9408852905719624155286),(403,1121513962476322841),(407,1085491220154384591),(412,9408924972109151125670),(418,1085495067304075437),(419,1108005919286091926),(420,8892344074405139898569),(421,1085494517279514710),(424,16712114228),(428,126458199482470),(430,9371954918371362455710),(437,77077323003648561325998214),(444,138546787024920),(455,684616420914790424),(460,14362214486),(462,136352864600089),(465,316951037621258201802297622559),(474,113950667338012690381062200),(489,2576128491667288936085707345477676),(495,1148538315932745878),(502,1144052858850648185),(503,139104932782233),(510,59380540940341),(511,628947897159989211547749826710),(519,63140865368410444705180482114416779289),(526,1387177412827455517),(527,1612349146718330950),(528,138003609215111),(529,140202431144134),(530,131951194325124),(531,581026481250803765),(533,1387141674135920660),(536,196819964190821),(544,138555176222816),(549,1116972980930379801),(552,136903627571252),(554,131956832010345),(556,1148557003401363480),(559,1008889885857587221),(562,109961631989785),(563,316950433490340223476616806445),(565,1148550411634614491),(569,1148555360108077246),(572,9408924972110761762978),(575,1108009218089869462),(579,4103511361706824297865518482581042586588905538),(586,16711868468),(591,123153423343712),(592,1148557008704086178),(606,557133469577775043110643343385),(610,14362288214),(611,14020097521898996146268),(623,115154907193743536816971877),(640,15436030057),(664,8265109703064537825376),(671,1148541614467727558),(673,122060220211335),(674,139103456428220),(675,1139530566855147724),(684,306291186820306705427460282050743223779381),(691,139104060407996),(693,169328817643545),(707,140203706269886),(720,999917328065093785),(721,11437553313641474023449),(723,38690238422648847967100957),(725,38690312250158638963269679),(730,3547445),(735,3449113),(736,2433305),(737,3514649),(739,262470492037476332793191841836),(740,3547421),(743,14093889002893778731070),(744,1148550411634221218),(746,3481897),(747,3547433),(751,1040455223679312073),(752,1819512527466643500),(753,1842030525603495980),(754,122408425186410819356295234),(758,3121461),(761,943342954769967026144683524116),(771,1013428126947205273),(773,3318087),(781,80273342496868),(783,1134987379439861884),(784,1396172513494687769),(789,1396182409099517974),(794,1143994578694602878),(802,3416421),(812,1008926177124515936),(814,117657945710616),(815,963850593599782998),(819,3481969),(821,9408884439714182652111),(823,1035908187637710950),(824,684627416702812184),(825,1008886589873487968),(831,15237587135462965567582),(835,8892371098750474723463),(843,13134550211474074664996),(844,1117012568181407864),(854,1022632168259496368033671462934),(868,911162558709727166457323446351),(872,122060220711091),(888,15033630807),(901,563012082741321781),(904,711649014467035166),(915,15385161086949304737821),(920,74357719596934552016502918),(930,115457138711704186298810415),(931,1116978479696379925),(934,684627416702812257),(943,11400641839687277518884),(950,981897982156275784),(961,4686036006804967432286),(962,9298240000214143328352),(965,309517049787010571166598676524),(966,702645113142878232),(970,1116972980930379896),(972,1387164214594306101),(973,272378244514438206083052126230),(974,74357129229031411410845828),(980,1148557009576755357),(1015,1085495618804056136),(1019,3837386693622704308277),(1028,15034138745),(1030,572013784303312916),(1033,3383607),(1037,140203706269907),(1042,3383679),(1047,16643981399),(1054,136347495694366),(1057,10268442654),(1058,1085491220154384585),(1061,139104933036264),(1064,2548021),(1066,1040449725517078678),(1079,136905573982392),(1084,7933005284632488460420),(1088,3416373),(1090,1085487370991116421),(1092,134705074331846),(1094,1134990675491397656),(1098,900800198816596089),(1100,3383655),(1102,15101132921),(1104,140204444647608),(1111,109961364119576),(1114,8523395679381877997679),(1117,123314603042287727034376258),(1119,684627416702812281),(1132,3547447),(1134,139654620971134),(1141,11363446580124630417433),(1153,114852675792889672456642605),(1172,38388006967746293204910118),(1173,16643924073),(1178,1612345848116297798),(1179,123705258917912),(1181,126458937524248),(1185,1116978477884440669),(1191,1148541614467727510),(1192,1148541614803312848),(1198,85772108734599),(1202,140204712845471),(1217,9408965508355497582782),(1219,1040453574143393993),(1224,1396220891603812390),(1225,9408924972660920287408),(1231,114852675792889671651303469),(1235,9408924972110560551113),(1237,118203875909655),(1238,11437233554769395834905),(1247,8560329699926614810760),(1248,8892371093253386739848),(1249,9150670547930928717944),(1259,1135033556780458077),(1267,1044949476451098822),(1268,77078245480486929828659406),(1282,77078097884011393944461510),(1283,1076486768202145926),(1290,8892393620598513279152),(1297,1855553423341846584),(1299,77078245493997728710770894),(1304,1148555360108077278),(1317,1396185707030241305),(1327,1396149972902338585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755172 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xa6c02fc2bb0041 0x17432f83730ea6 0x225202ec285016e 0x7c06087950696) (w 0x82031c425018e 0x18c3a64067870e 0x187c003867302ea 0xb84024854680c7)) (q (w 0x187c03182db05aa 0x12402c861e8093 0xb8416a82db0eda 0x11c30f404980c6) (w 0xfbc098404780c6 0x151c02480470d32 0xb6c16a861f05c2 0xcec064404780c6))) (q (q (w 0x1661c188ae8093 0xe3a031c01908b1 0x80c3cc406b8032 0x1c61fb815480db) (w 0x1fda039c04f144d 0x12940a740758406 0x226101809280f3 0xe8a049c4f301b5)) (q (w 0x10f400d409b8b2e 0x27610181c48037 0x11a04fc4fd015d 0x12f436940a18ab2) (w 0x1d340238018814f 0x2812023c61f0096 0x8f444a404b8a3a 0x31c02e84250182)))) (q (q (q (w 0x18d202ec3730cbe 0x19ba050c0a107d2 0x148405286350312 0x2843ce80bb0a3e) (w 0x17414386070e22 0x113c00c8211008e 0x11e30d83730cbe 0x11e02383810ce5)) (q (w 0x1e5202ec25f0c55 0xba023c047003e 0x186c0238671012a 0x19bc027844a8143) (w 0x28602386710142 0x84023837b0ce1 0x197a057c795016e 0x2843ca80af092a))) (q (q (w 0x2bc02388be815f 0x2be19d89be808f 0x28c425585050e61 0x13c00f86da8163) (w 0x161c0bc85848167 0x2de1b982be816b 0x2ec1e3825f0ae9 0x29402e40b9855a)) (q (w 0x204c1038a2280bb 0x139c05c40bf80ba 0x19e432288250826 0x84409e85250cf6) (w 0xffc1868185051a 0x114c3e280bf0176 0x3ec2b687cd0b26 0x1b205cc2ad0a42))))) (q (q (q (q (w 0x1b62148545045a 0x15d42bc83ed092e 0x116c15685210ada 0xab4290806c817f) (w 0x9042b3406d88b6 0x1cec03684af09aa 0x1a8c05f85390fa2 0xf1c1ae825f1102)) (q (w 0xd8c3e285f711b2 0x22141ff834d00ba 0x3ec2b68249065a 0x17605c82ad0a42) (w 0x14c442a80330579 0xab403f80b900ba 0x1f32019c73b0a42 0x1b5a02ec599004a))) (q (q (w 0x1e6a036c389022e 0xc4c2c2849704aa 0x1f1c222820b029a 0x152c14f82ad014a) (w 0x147c211814307e2 0x1b400f87ce8173 0x11dc1fe8450817f 0x4a43e287d10042)) (q (w 0x30615d804f0f8e 0x11dc38b89650881 0x53404483fd135a 0x840d481cd0f8a) (w 0x80415d804f0f8e 0x1b43e780c10113 0x1b5c11880bf0dae 0x1bc43d940bf817e)))) (q (q (q (w 0x1b43e7801f017e 0x13c24f87ce80db 0x19ec3938018817f 0x1f3c02e820b0a4a) (w 0x61202ec0bf009e 0x942508183041a 0x1c432c805d0fa2 0x20241c287a10172)) (q (w 0x1bdc39d804f0f9e 0xbc3e2402580da 0x1f1c00c809900bb 0x96012806d0dee) (w 0x125c27689911305 0x204c44c841f126a 0x6a445040b9829a 0xe243e78351017f))) (q (q (w 0x1f1c02e80250dae 0xe2404887cf009e 0x9603680250dae 0x176027802f0f8d) (w 0x226433f80dd083d 0x110c24c87c90efe 0x132418182e280db 0x23ac3c5855500aa)) (q (w 0x17a433089030ad6 0xebc1d0806d0d12 0x7340a687c90efe 0x83c29c85ab020e) (w 0x110c24c809d04b2 0x17602e87c480ab 0x1b604a83890f9e 0x1b41a881a90a5d)))))) (q (q (q (q (q (w 0x1bc43e787b30a36 0x3e2036c0c70712 0x24603686d7003e 0x6404880331085) (w 0x7c3e780250fa6 0x1d2019c06d0dae 0x1f14062884304be 0x1f3c00c80250fa6)) (q (w 0x1f1c03686d7003e 0x7c3e788090066 0x73a019c06d0dae 0x109c3e2406d845e) (w 0x2461c0803280eb 0x441ef803b0591 0x134c006800510f2 0x53410e400d89aa))) (q (q (w 0x19e444c868311b2 0x4400a80468077 0x1c048400b8016 0x154c03b80f08023) (w 0x56208816702ca 0x264c03bc18f0349 0xdcc26240c18956 0x32644e8090818b)) (q (w 0x244372841d0119 0x206c192408d8022 0x7f414f8497014a 0xfa40a683b50076) (w 0xee34188d9031a 0x2c421980450649 0x1414255881b0a3a 0x1382022c3e91462)))) (q (q (q (w 0xacc0058337091a 0x3c0504045808a 0x412050c0130012 0x163437340b1846e) (w 0xc62066c0110dca 0xaec00881770b32 0x33e04881210192 0x76c11b814d0045)) (q (w 0x1b1c36286db011a 0x48418c818d023a 0xe240088091022a 0x11e419d8951073e) (w 0x33c04880c90142 0x13141be865c8047 0x8e04881210046 0x484046c3890199))) (q (q (w 0x642011c0230122 0x13e4286858504da 0xfa4016801d0842 0xbfc005401d8a3e) (w 0x161c2c281990a96 0x7b427c894e805b 0x7dc0fe81cb014a 0xfa4016825504da)) (q (w 0x52016c2450a3e 0xb409a869706a6 0x23642eb85c90c8a 0xa7c49a86570c9e) (w 0x1b64205801d06d6 0x25441cf8115031a 0x474362806b0676 0xd417681230d4a))))) (q (q (q (q (w 0x269c36d814d0ada 0x7aa00ac01907d2 0x1614061826d0102 0x340c9854b08fe) (w 0x138c1a28a150786 0x11140e38245002a 0x15b401a86db05da 0x92c19d8951022a)) (q (w 0x269c08e80110a3e 0x24406480cf07d2 0x3141c480230032 0x360118019011a) (w 0x141c2108a0706c5 0x4628f85850b0e 0x4c004800f008d 0x3e1c080248013))) (q (q (w 0xeec1db81630015 0x4e1f488450012 0x19ac005c3370015 0xfa451885050182) (w 0xa7c05c401588d6 0x147c1b380bb0a0e 0x24ec011c2ab014a 0x1494341867911b2)) (q (w 0xe24108800d08a6 0x8a012c00f07d2 0x1494341867911b2 0xfa401287e5088a) (w 0x2dc0078211001a 0x4840074023801e 0xc64003800e804b 0x894204402d804a)))) (q (q (q (w 0xc5c2ef80710092 0x68433d87270582 0x8c108800d005a 0x8e012800f07d2) (w 0x8e0118025034d 0x8e01180b7001d 0x141c29f40258032 0x4cc05a402d853e)) (q (w 0x11e01282c0806b 0x1b6c4f4802d0769 0xb61f4818d0a3e 0xab401a801d06d5) (w 0x18c1258525005a 0x147c0118009001a 0x941f4818d08a6 0x3c08a811d008e))) (q (q (w 0x640d3401d8712 0x3d200ec023003a 0xdcc00e87b303aa 0x1da00ec01d016e) (w 0x12ac239830508b6 0xe2436d40238676 0x22642188121004b 0x63400685250cf2)) (q (w 0xfa42c384ab092e 0x741b984bf0732 0x4841c486d8805b 0xd612a800f005a) (w 0x7400480150a01 0x8c3cf4047886a 0x111422b804706b2 0xdcc01a801d0012))))))) (q (q (q (q (q (q (w 0x1f52011c255001e 0xfa42c384ab005a 0x63400685250076 0x741b984bf0732) (w 0xd652f893a805b 0x1c6c01a80190049 0x98c022402584ca 0x12ac23581330ba2)) (q (w 0xec46c802d004a 0x6341cc85250d06 0x240068373001e 0x8e011801d097e) (w 0x6436c40258a02 0x9400a87b4805b 0x10d4227800f06e6 0x3e00e80090046))) (q (q (w 0x560ef821b03c1 0x46a00ec02f0fb9 0x1ca005c00b0692 0x1024024816d013e) (w 0x8e027821507d2 0x8c204832f0015 0xe1c36c400b87d2 0xe1c01886da8047)) (q (w 0xe1c36b4025809e 0x840128022806b 0x203437d4023897e 0xff436d40258df2) (w 0x11d401dc6d9009e 0xea4362824d0ace 0x1f12022c39f0706 0x117c02787c7101a)))) (q (q (q (w 0xe9c3fe4045808a 0x1fd404a8014808f 0x19fc2f483a7002b 0x734107808701d2) (w 0x110c2cb809d04ba 0x203424340498932 0xe9404a85ef0cce 0x100c1e783a7002a)) (q (w 0x27412e80490792 0x3a41078069039a 0x110c24c8597010e 0x171a00ac04f13ae) (w 0x814215806d046a 0x11c00a888c8093 0x1f1c1ab8054802b 0x11043e68785009e))) (q (q (w 0x8c02280150dae 0x1f843d486f8802b 0x1fac3d486fa8047 0xea404a8023005e) (w 0x8e288804f073e 0x8c37387a900f9 0x1f7a011c39f0a22 0x275c04a83a7005e)) (q (w 0x54011888d009e 0x1b5c04a805c802b 0xe0c3714015802a 0x5600a80238f9e) (w 0x220435187450091 0x97c1ed85f711b2 0x163c29c81391496 0x1c4a18800808b))))) (q (q (q (q (w 0x11e00a811d002a 0x1ba2024c3b1026d 0x1bf402240558762 0xe841d787010e0e) (w 0x15403480950762 0x20c3c6800b022a 0x54023839f000e 0x1192005c015023a)) (q (w 0x1c041878d0762 0x12fc010811d0576 0x2e00a80470016 0x2a00ac7cf01a6) (w 0x2c00f80150242 0x8140cf80848017 0xaf200ac237011e 0x2425040458012))) (q (q (w 0x15600481d2808f 0x32a004c00908f1 0x2a400a405d80a6 0x48c38186bf00a6) (w 0x1b8c08a8721023a 0x5601180071002 0x2a405888510555 0x9e156802680a7)) (q (w 0xbe2031c0650f9d 0x743f34065860e 0x1c8200ec7030132 0x1ae1e383d10b42) (w 0x1b60e6820305f1 0x17a42f78825024d 0x43c390825f00da 0x1f74495813d00d6)))) (q (q (q (w 0x2643fd87930b2e 0x7415687030f9e 0x9c2035c01500c6 0x60c0c282f505e6) (w 0x1c402384230d32 0x74156806b1006 0x11e00a80630a9e 0x1c0c3ee82030b4d)) (q (w 0x11c40087fb0b3a 0x48400a40478f9e 0x18a023c04700d7 0x2702031c0150242) (w 0xd1c42a89c300aa 0x15603f8521017a 0x51c05281e507fd 0x17a440981f703f2))) (q (q (w 0x97c04c87dd00da 0x116c3818203039a 0x200c02a87210a42 0x11c031801d055a) (w 0x270c0974055802a 0x12c19c84230a16 0x7422d82ad00aa 0x12e00a8063008e)) (q (w 0x1fc34382490f29 0x18c025833b003a 0x5408b8015008e 0x68c3af806c802b) (w 0xc436c401d827a 0x87a018c04f0db6 0x11042c7809d04be 0x126436b8455002e)))))) (q (q (q (q (q (w 0x1b9c02786db0dc2 0x11e00a8059070e 0x83c00b80a70f5d 0x16402387a10da6) (w 0x12e02c8032808f 0x24c008826d10dd 0x12c008c04f07d2 0x5400f8015008e)) (q (w 0xa42f680b0808f 0x73403284308053 0x2640b7404b8406 0xec00d847b0096) (w 0x27436c825904ba 0x1b6c37384430932 0x5402783830dba 0x80c02382bb02ee))) (q (q (w 0x3dc01e804a8037 0x53424c813d033a 0x1b5c3e387d30f8a 0x11044258435002e) (w 0x5428d804f0036 0x80c02382bb02ee 0x179445d80368037 0xe402140378792)) (q (w 0xb8c31b82ab080a 0x182c01b867f0056 0x16ac12c85e10bc6 0x126429c809d08ce) (w 0x1b6c373814d0886 0x2c1ab83830dba 0xaec0bb8015009e 0x1a410181cd008e)))) (q (q (q (w 0x11dc00e402b8036 0x13c04a87d5089a 0x474012401d8406 0x80c02780290066) (w 0x7403d87e1012a 0x1b6200ec2bb02ee 0xac00e86db00f6 0x54027800b0036)) (q (w 0x2e02382bb02ee 0x6e3f584270fc1 0x110400b80750f8d 0x2c00d85970b1e) (w 0xaec0bb8015009e 0x76c017400b808e 0x11d43728125049a 0x1b641fe842700f6))) (q (q (w 0xaec0bb804f0db6 0x4a40558088802f 0x14c37c401b809e 0x1f1408a811d0e32) (w 0x1bea00ec20f0faa 0x25408e85f3081e 0x4f410783fd0f8e 0x110400e8477089a)) (q (w 0xaec0bb804f0036 0x2c00b8383002e 0x5400f8015008e 0x5e25f80668017) (w 0x8400b80310dcd 0x5e00584bf002a 0x8402c80110069 0x5c00584bf002a))))) (q (q (q (q (w 0x2c25f801500be 0x392005c015003e 0x4617782eb05d2 0x56005836f0f7d) (w 0x1f3a00bc0071001 0x1ec200ac01500d6 0x7c370401b86f6 0x7e00f86d8803b)) (q (w 0x1ed2012c0970da9 0x13c00587b70e16 0x1c2c00f4029802a 0x5401483750166) (w 0x5d408687c0803f 0x7e00f80150016 0x7c00e800b02b6 0x12fc193401d802a))) (q (q (w 0xdd40058015003a 0x12fc1b88020803f 0x540058025003a 0x561c0800b803e) (w 0x1b9200ec0070f81 0x3c3e9401f800e 0xa61c4800a804b 0x76a015c00f0f85)) (q (w 0x1a0c2da806d023a 0x3436c844f0a4a 0x1b5c014800b0422 0x2e00583810052) (w 0x5400581210065 0x5640986ac8017 0x13a416f856f03ed 0x2c00c86d48053)))) (q (q (q (w 0xc600581f0805f 0xd4201ac00b0351 0x2c0c840378016 0xee00581688073) (w 0xa01ec00b0929 0x2c1bc40038016 0x6600580188087 0xb2023c00b017d)) (q (w 0x26ac162400b8016 0xa4412857503fa 0x226434188d9029a 0xc3d640298cf2) (w 0x110440040038da6 0x12e01e86e2805b 0x1efa027c03d0fcd 0x943e7403f807e))) (q (q (w 0xae01587be804b 0x14e371800f0dcd 0x1afc0af85c100b9 0x31c08e81230e8e) (w 0x8a02ac2090152 0x7f2011c0190122 0xd8c052829f02a6 0x8a02cc14d06ce)) (q (w 0x182031c03302fa 0x26c33086c70226 0xb2c24c814d1132 0xe0c00580b3087a) (w 0x8c00c8597097e 0x6ec01d406180c6 0x53410481d91252 0x137c06b8539087a)))))))) (q (q (q (q (q (q (w 0x51201dc49908ee 0x18401940398072 0x1861c4800a8067 0x184031c03d0fb9) (w 0xdec01040658f6a 0x1843ee80650016 0x16c01486da80cb 0xa041e384970212)) (q (w 0x34292825f0232 0xcc00f86e1089e 0x24dc032802f0032 0x12a006c0190066) (w 0x36017800d0032 0x1c016401f8712 0xa60198401003e 0x261c02285430641))) (q (q (w 0x17409186be805b 0x1d1c31085fd0b86 0x1c8405480c7023a 0x16fc0374045822a) (w 0x48c06583c70d7e 0x279c026802d05ce 0x1fbc01382ad015e 0x2a412f8045009e)) (q (w 0x1c0c3a387210762 0xaec19d811d022a 0x1fc403480c70066 0x7c0068029073a) (w 0x4740194027807a 0x4d404580308053 0x17542e181670196 0x15c28185fb0bfa)))) (q (q (q (w 0x84297814d0c42 0x1c54056825f006a 0x7c3df803f006e 0xcc08a8027001a) (w 0x194013803f087a 0xf43fd400d803e 0x63400687bd003e 0x64362400d8066)) (q (w 0x9e00c86dc803f 0x1b8a016c3730019 0xb601680458032 0xb4025c3750019) (w 0xc601c8030805b 0xcc02f83710005 0x12c0168523001a 0xcc00380428007))) (q (q (w 0xf400b40078712 0x1e019801d000e 0x9c09f8029003d 0x1c0d0806100d2) (w 0x2006c3890006 0x267c33083b30d92 0x24a41348899098e 0xb2c03c803b09be)) (q (w 0x12640ec814d0f06 0x163c29c80330802 0x6001844d08ee 0x5e019803d0091) (w 0x168c2e781471169 0x76001858f04be 0x18c20082291079 0x20f200fc0030066))))) (q (q (q (q (w 0x209400f83c7003a 0x131c34a868911b2 0xc20082ad002e 0x1143f88001009e) (w 0xcc0348063007a 0x3401e8045073a 0x401f4017800e 0x1ed43dc802f001a)) (q (w 0x63400380170ef6 0x1e1b980018066 0x2006c1750001 0xf4a003c007105e) (w 0x964263899f0022 0x102c03c84df1252 0x12640a6878303b2 0x9c059844d08ee))) (q (q (w 0x63403480010016 0x342c785390066 0x2001c0070006 0x1b9a000c00306ea) (w 0x142001c0010032 0x1e495844d0886 0x92005c0190da5 0x162006c0010706)) (q (w 0x462c3881b04aa 0x43f0800f0fb9 0x841c48052802f 0x6400082bb097e) (w 0x542de805c803b 0x48c05484970d7e 0xfa43a387210022 0x3428f8013022a)))) (q (q (q (w 0x53402982090f7e 0x200c00b840b087a 0xaec25f8021003a 0x14c1ba80010032) (w 0x415d84bf0042 0x8446e40118032 0x6400082bb097e 0x1f9c004800c8027)) (q (w 0x14c0088013001e 0x6415d84bf0042 0x446e40098002 0x15441e400d8032) (w 0xaec0048177000e 0x8c200814d00a6 0x64000800d001e 0x261ba802a800f))) (q (q (w 0x144ae80df0061 0xdac44486d10a0e 0x28c08e82ad022a 0x2400c851d07d2) (w 0x3c00387e70046 0x640008053001a 0x401e87c2800b 0xd401b88a1000f)) (q (w 0xdd40014009800a 0xd401b88a10012 0xdc40174003800a 0xc029800b007a) (w 0x102002c0010032 0x1a004c0190006 0x2400280030036 0x2401b80470002)))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h27 h32 h42 h44 h58 h59 h80 h96 h106 h114 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755172 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4165,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1394,Z2435,Z3589⟩,⟨(R u65 Z441 65),(R u37 (R u1 Z1677 1) 37),Z2770,Z3862⟩,⟨(R Z748 u16 16),Z1957,(R u121 Z2937 121),Z3957⟩,⟨Z1076,(R u44 (R u42 Z2235 42) 44),(R Z3258 u128 128),Z4086⟩⟩,⟨⟨(R u1 Z44 1),Z1470,(R Z2620 u59 59),Z3707⟩,⟨Z499,Z1771,Z2815,Z3885⟩,⟨(R u96 (R u80 Z822 80) 96),Z2025,(R u121 Z3039 121),Z3978⟩,⟨(R u21 Z1133 21),(R u42 Z2335 42),Z3317,Z4105⟩⟩,⟨⟨(R u65 Z125 65),(R u96 Z1530 96),Z2653,Z3764⟩,⟨Z556,Z1851,Z2861,Z3916⟩,⟨Z926,Z2059,(R u57 Z3118 57),Z4003⟩,⟨(R u96 Z1216 96),(R Z2378 u106 106),Z3436,Z4131⟩⟩,⟨⟨(R Z188 u84 84),(R u96 Z1583 96),(R (R Z2695 u84 84) u114 114),Z3826⟩,⟨(R Z666 u69 69),(R u101 Z1898 101),(R Z2909 u128 128),Z3936⟩,⟨(R u20 Z997 20),Z2214,(R Z3205 u128 128),Z4038⟩,⟨(R Z1312 u58 58),Z2409,Z3524,(R Z4147 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u27 (R u20 Z1402 20) 27),(R (R Z2482 u108 108) u128 128),Z3644⟩,⟨Z455,(R u101 (R u65 Z1703 65) 101),Z2793,Z3873⟩,⟨Z762,Z1983,(R u121 Z2941 121),Z3961⟩,⟨(R u21 Z1085 21),(R u44 (R u42 Z2239 42) 44),(R Z3262 u128 128),Z4090⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1493 85),Z2641,Z3718⟩,⟨(R u27 Z518 27),Z1796,Z2830,Z3899⟩,⟨(R u21 (R u1 Z847 1) 21),Z2031,Z3093,Z3984⟩,⟨(R u85 Z1166 85),(R u42 Z2342 42),Z3325,Z4109⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1539 96),Z2658,Z3780⟩,⟨Z567,Z1867,Z2880,Z3920⟩,⟨(R u27 (R u20 Z941 20) 27),(R u57 (R u42 Z2074 42) 57),(R u121 Z3138 121),Z4007⟩,⟨(R Z1231 u84 84),Z2385,Z3458,Z4135⟩⟩,⟨⟨Z291,(R u96 Z1633 96),(R u37 (R u21 Z2716 21) 37),Z3830⟩,⟨Z671,(R u37 Z1907 37),(R u57 Z2925 57),Z3940⟩,⟨(R u20 Z1014 20),(R Z2220 u108 108),Z3209,Z4043⟩,⟨Z1332,Z2414,Z3563,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u20 Z1409 20),(R Z2563 u58 58),Z3653⟩,⟨(R u42 Z472 42),(R u42 Z1727 42),(R Z2801 u114 114),Z3877⟩,⟨(R u80 Z810 80),(R u101 Z1995 101),(R u121 Z2973 121),Z3968⟩,⟨(R u85 Z1107 85),(R u101 Z2304 101),Z3267,Z4096⟩⟩,⟨⟨Z87,Z1510,Z2645,Z3724⟩,⟨(R u27 Z529 27),Z1801,Z2840,Z3906⟩,⟨(R u85 (R u65 Z873 65) 85),Z2046,(R Z3102 u108 108),Z3993⟩,⟨Z1180,(R u42 Z2348 42),Z3333,Z4113⟩⟩,⟨⟨(R u20 Z155 20),Z1545,(R u20 Z2663 20),Z3787⟩,⟨(R Z615 u108 108),(R u37 (R Z1888 u5 5) 37),Z2885,Z3927⟩,⟨(R u27 Z956 27),(R u44 (R u42 Z2128 42) 44),Z3167,Z4011⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2392,Z3508,Z4139⟩⟩,⟨⟨Z309,(R u96 Z1643 96),(R u101 (R u85 Z2745 85) 101),Z3837⟩,⟨(R Z697 u16 16),(R u101 Z1932 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3948⟩,⟨(R u85 Z1060 85),(R u44 (R u42 Z2225 42) 44),(R Z3232 u59 59),Z4047⟩,⟨Z1338,Z2420,Z3569,Z4156⟩⟩⟩,⟨⟨⟨Z35,(R u96 Z1439 96),(R Z2615 u59 59),Z3665⟩,⟨(R u42 Z478 42),(R (R Z1759 u106 106) u114 114),Z2811,Z3881⟩,⟨(R u80 Z816 80),Z2009,(R u121 Z3027 121),(R Z3973 u114 114)⟩,⟨Z1128,(R u101 Z2320 101),Z3275,Z4100⟩⟩,⟨⟨(R u1 Z103 1),Z1520,Z2649,Z3759⟩,⟨Z542,Z1814,Z2853,Z3911⟩,⟨(R u20 Z896 20),Z2052,(R u57 Z3106 57),Z3999⟩,⟨(R u20 Z1194 20),Z2369,Z3351,Z4127⟩⟩,⟨⟨Z163,(R u27 Z1566 27),Z2678,Z3810⟩,⟨Z622,(R u101 Z1892 101),Z2892,(R Z3932 u114 114)⟩,⟨(R (R Z986 u84 84) u91 91),(R u44 Z2179 44),(R Z3180 u58 58),Z4015⟩,⟨(R Z1282 u91 91),Z2401,Z3517,(R Z4143 u114 114)⟩⟩,⟨⟨(R Z379 u16 16),(R (R u96 Z1654 96) u128 128),Z2765,Z3858⟩,⟨Z704,(R u101 Z1936 101),(R u121 Z2933 121),(R Z3953 u114 114)⟩,⟨(R u85 Z1068 85),(R u44 Z2230 44),(R Z3237 u59 59),Z4080⟩,⟨(R (R u27 Z1364 27) u59 59),Z2426,Z3575,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4166,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u27 (R u20 Z1396 20) 27),Z2437,Z3598⟩,⟨(R u65 Z443 65),(R u37 (R u1 Z1678 1) 37),Z2771,Z3864⟩,⟨(R Z749 u16 16),(R u37 Z1960 37),(R u121 Z2938 121),Z3958⟩,⟨(R u21 Z1078 21),(R u44 (R u42 Z2236 42) 44),(R Z3259 u128 128),(R Z4087 u114 114)⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1481 85),Z2626,Z3708⟩,⟨(R Z507 u106 106),Z1773,Z2823,Z3886⟩,⟨(R u96 (R u80 Z823 80) 96),Z2026,Z3052,Z3979⟩,⟨(R u21 Z1144 21),Z2339,Z3318,(R Z4106 u114 114)⟩⟩,⟨⟨(R u65 Z127 65),Z1533,(R u20 Z2654 20),Z3775⟩,⟨(R Z559 u91 91),Z1854,Z2863,Z3917⟩,⟨(R (R Z931 u84 84) u114 114),Z2064,(R u57 Z3124 57),Z4004⟩,⟨(R u96 Z1217 96),(R Z2380 u106 106),Z3437,Z4132⟩⟩,⟨⟨Z247,(R u96 Z1588 96),(R (R Z2696 u84 84) u114 114),Z3827⟩,⟨(R Z668 u69 69),(R u101 Z1901 101),(R Z2910 u128 128),Z3937⟩,⟨(R u20 Z1000 20),(R Z2217 u108 108),(R Z3206 u128 128),Z4040⟩,⟨(R Z1313 u58 58),Z2411,Z3525,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u27 (R u20 Z1403 20) 27),(R u57 Z2490 57),Z3645⟩,⟨Z459,(R u101 (R u65 Z1704 65) 101),Z2794,Z3874⟩,⟨(R u96 (R u80 Z806 80) 96),(R u101 Z1985 101),(R u121 Z2942 121),Z3962⟩,⟨Z1102,(R u44 Z2243 44),Z3263,Z4092⟩⟩,⟨⟨(R u65 Z69 65),Z1496,Z2642,Z3719⟩,⟨(R u27 Z520 27),Z1797,Z2837,Z3901⟩,⟨(R u21 (R u1 Z849 1) 21),Z2042,(R (R Z3099 u108 108) u128 128),Z3989⟩,⟨(R u85 Z1168 85),Z2343,Z3327,Z4110⟩⟩,⟨⟨Z139,(R u96 Z1541 96),Z2659,Z3783⟩,⟨(R Z586 u16 16),(R Z1868 u108 108),Z2881,Z3921⟩,⟨(R u27 (R u20 Z944 20) 27),(R u57 Z2080 57),(R u121 Z3143 121),Z4008⟩,⟨Z1235,Z2388,Z3463,Z4136⟩⟩,⟨⟨(R Z297 u69 69),(R u96 (R u80 Z1635 80) 96),(R u37 (R u21 Z2719 21) 37),Z3832⟩,⟨Z681,(R u37 Z1910 37),(R u57 Z2926 57),Z3942⟩,⟨(R u20 Z1015 20),(R Z2221 u108 108),(R Z3210 u128 128),Z4044⟩,⟨Z1335,Z2415,Z3564,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1432 96),(R Z2565 u58 58),Z3660⟩,⟨Z473,(R u42 Z1729 42),(R Z2802 u114 114),Z3878⟩,⟨(R u96 (R u80 Z811 80) 96),(R u101 Z1996 101),(R u121 Z2976 121),Z3969⟩,⟨(R u85 Z1109 85),(R u101 Z2311 101),Z3269,Z4097⟩⟩,⟨⟨(R u1 Z92 1),Z1517,Z2646,Z3752⟩,⟨(R u27 Z531 27),Z1808,Z2841,Z3908⟩,⟨(R u85 (R u65 Z875 65) 85),Z2048,(R (R Z3103 u108 108) u128 128),Z3994⟩,⟨Z1182,Z2349,Z3337,Z4124⟩⟩,⟨⟨(R u20 Z158 20),Z1551,(R u20 Z2665 20),Z3789⟩,⟨Z618,(R u101 Z1889 101),Z2886,Z3928⟩,⟨Z981,(R u44 (R u42 Z2132 42) 44),Z3173,Z4012⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2394,Z3509,Z4140⟩⟩,⟨⟨(R Z348 u69 69),(R u96 (R u80 Z1644 80) 96),(R u101 (R u85 Z2746 85) 101),Z3840⟩,⟨(R u80 Z698 80),(R u101 Z1933 101),(R u121 Z2930 121),Z3949⟩,⟨(R u85 Z1062 85),(R u44 (R u42 Z2226 42) 44),(R Z3233 u59 59),Z4048⟩,⟨Z1339,Z2421,Z3570,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1449 21),(R Z2616 u59 59),Z3668⟩,⟨(R u42 Z479 42),(R (R Z1762 u106 106) u114 114),Z2812,Z3882⟩,⟨(R u80 Z818 80),Z2011,(R u121 Z3028 121),Z3974⟩,⟨Z1129,(R u101 Z2322 101),Z3276,Z4101⟩⟩,⟨⟨(R u65 Z116 65),(R Z1521 u32 32),Z2650,Z3761⟩,⟨Z543,Z1818,Z2855,Z3913⟩,⟨(R u20 Z897 20),Z2054,(R u57 Z3111 57),Z4000⟩,⟨(R u20 Z1195 20),Z2370,Z3399,Z4128⟩⟩,⟨⟨Z174,Z1569,Z2679,Z3816⟩,⟨Z645,(R u101 Z1894 101),Z2897,Z3933⟩,⟨(R u20 Z990 20),Z2185,(R Z3181 u58 58),Z4016⟩,⟨Z1288,Z2402,Z3519,(R Z4144 u114 114)⟩⟩,⟨⟨(R u1 Z408 1),Z1659,Z2766,Z3859⟩,⟨Z724,(R u101 Z1937 101),(R u121 Z2934 121),Z3954⟩,⟨(R u85 Z1069 85),(R u44 Z2232 44),Z3251,Z4083⟩,⟨(R (R u27 Z1365 27) u59 59),Z2427,Z3577,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4167,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z1397 27),(R Z2459 u16 16),Z3602⟩,⟨(R u65 Z449 65),(R u101 (R u65 Z1692 65) 101),Z2777,Z3866⟩,⟨(R u80 Z751 80),(R u37 Z1969 37),(R u121 Z2939 121),Z3959⟩,⟨(R u21 Z1080 21),(R u44 (R u42 Z2237 42) 44),(R Z3260 u128 128),(R Z4088 u114 114)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1487 85),Z2630,Z3712⟩,⟨Z512,Z1785,Z2824,Z3895⟩,⟨(R u21 (R u1 Z836 1) 21),Z2028,(R (R Z3074 u58 58) u59 59),Z3980⟩,⟨(R u85 Z1156 85),(R u42 Z2340 42),Z3321,Z4107⟩⟩,⟨⟨(R u65 Z128 65),(R u96 Z1537 96),(R u20 Z2656 20),Z3776⟩,⟨(R Z564 u91 91),(R Z1865 u108 108),Z2868,Z3918⟩,⟨(R (R Z932 u84 84) u114 114),(R u57 (R u42 Z2067 42) 57),(R u121 Z3132 121),Z4005⟩,⟨(R u96 Z1222 96),(R Z2381 u106 106),Z3454,(R Z4133 u114 114)⟩⟩,⟨⟨Z261,(R u96 Z1589 96),Z2700,Z3828⟩,⟨(R Z669 u69 69),(R u101 (R Z1904 u69 69) 101),(R Z2911 u128 128),Z3938⟩,⟨(R u20 Z1011 20),(R Z2218 u108 108),(R Z3207 u128 128),Z4041⟩,⟨(R Z1314 u58 58),Z2412,Z3528,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u27 Z1404 27),(R Z2537 u114 114),Z3649⟩,⟨(R u42 Z469 42),Z1712,Z2795,Z3875⟩,⟨(R u80 Z807 80),(R u101 Z1986 101),(R u121 Z2944 121),Z3964⟩,⟨(R u85 Z1103 85),Z2276,Z3265,Z4093⟩⟩,⟨⟨(R u65 Z70 65),Z1500,Z2643,Z3721⟩,⟨(R u27 Z522 27),Z1799,Z2838,Z3904⟩,⟨(R u85 (R u65 Z862 65) 85),Z2043,(R Z3100 u128 128),Z3991⟩,⟨(R u85 Z1170 85),Z2345,Z3328,Z4111⟩⟩,⟨⟨Z141,(R u96 Z1542 96),(R u20 Z2660 20),Z3784⟩,⟨(R u80 Z597 80),(R Z1869 u108 108),Z2882,Z3923⟩,⟨(R u27 (R u20 Z945 20) 27),(R u121 Z2102 121),(R u121 Z3144 121),Z4009⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2389,Z3465,Z4137⟩⟩,⟨⟨Z305,(R u96 (R u80 Z1638 80) 96),(R u101 (R u85 Z2736 85) 101),Z3833⟩,⟨(R Z694 u16 16),(R u37 Z1911 37),(R u57 Z2927 57),Z3944⟩,⟨(R u21 Z1049 21),Z2222,Z3211,Z4045⟩,⟨Z1336,Z2416,Z3566,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1433 96),(R Z2567 u58 58),Z3661⟩,⟨(R u42 Z475 42),(R u42 Z1732 42),(R Z2804 u114 114),Z3879⟩,⟨(R u96 (R u80 Z813 80) 96),(R u101 Z1997 101),(R u121 Z2979 121),Z3971⟩,⟨(R u85 Z1111 85),(R u101 Z2313 101),Z3270,Z4098⟩⟩,⟨⟨(R u1 Z99 1),Z1518,Z2647,Z3756⟩,⟨(R u27 Z532 27),Z1811,Z2849,Z3909⟩,⟨Z883,Z2049,(R (R Z3104 u108 108) u128 128),Z3997⟩,⟨(R u20 Z1188 20),Z2358,Z3339,(R Z4125 u114 114)⟩⟩,⟨⟨(R u20 Z160 20),Z1553,(R u20 Z2666 20),Z3791⟩,⟨Z619,(R u101 Z1890 101),Z2888,Z3930⟩,⟨(R (R Z983 u84 84) u91 91),(R (R u42 Z2142 42) u58 58),Z3178,Z4013⟩,⟨(R u121 Z1268 121),Z2398,Z3512,(R Z4141 u114 114)⟩⟩,⟨⟨(R Z350 u69 69),(R u96 (R u80 Z1646 80) 96),Z2753,Z3841⟩,⟨(R u80 Z700 80),(R u101 Z1934 101),(R u121 Z2931 121),Z3951⟩,⟨(R u85 Z1064 85),(R u44 (R u42 Z2227 42) 44),(R Z3234 u59 59),Z4049⟩,⟨Z1340,Z2424,Z3572,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1452 21),(R Z2618 u59 59),Z3670⟩,⟨Z488,(R (R Z1763 u106 106) u114 114),Z2813,Z3883⟩,⟨(R u96 (R u80 Z819 80) 96),Z2019,(R u121 Z3036 121),Z3976⟩,⟨(R u21 Z1130 21),Z2325,Z3278,Z4102⟩⟩,⟨⟨(R u65 Z117 65),(R Z1524 u32 32),(R u20 Z2651 20),Z3762⟩,⟨Z545,Z1841,Z2856,Z3914⟩,⟨(R u20 Z898 20),Z2055,(R u57 Z3112 57),(R Z4001 u114 114)⟩,⟨(R u20 Z1201 20),Z2371,Z3432,Z4129⟩⟩,⟨⟨Z176,(R u27 Z1571 27),Z2681,Z3820⟩,⟨Z650,(R u101 Z1895 101),(R Z2906 u128 128),Z3934⟩,⟨(R u20 Z994 20),(R Z2196 u59 59),(R Z3183 u58 58),Z4036⟩,⟨(R Z1310 u58 58),Z2404,Z3521,(R Z4145 u114 114)⟩⟩,⟨⟨(R u65 Z434 65),(R u37 (R u1 Z1666 1) 37),Z2767,Z3860⟩,⟨Z736,(R u101 Z1939 101),(R u121 Z2935 121),Z3955⟩,⟨(R u85 Z1073 85),(R u44 Z2233 44),Z3255,Z4084⟩,⟨(R (R u27 Z1366 27) u59 59),Z2430,Z3578,Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u27 Z1398 27),(R u80 Z2465 80),Z3620⟩,⟨(R u65 Z450 65),(R u101 (R u65 Z1698 65) 101),Z2778,Z3868⟩,⟨(R u80 Z756 80),(R u37 Z1970 37),(R u121 Z2940 121),Z3960⟩,⟨(R u21 Z1081 21),(R u44 (R u42 Z2238 42) 44),(R Z3261 u128 128),Z4089⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1490 85),Z2639,Z3713⟩,⟨(R u27 Z515 27),Z1787,Z2829,Z3898⟩,⟨(R u21 (R u1 Z842 1) 21),Z2029,Z3087,Z3983⟩,⟨(R u85 Z1159 85),(R u42 Z2341 42),Z3322,Z4108⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1538 96),(R u20 Z2657 20),Z3778⟩,⟨Z565,(R Z1866 u108 108),Z2874,Z3919⟩,⟨Z936,(R u57 (R u42 Z2070 42) 57),(R u121 Z3137 121),Z4006⟩,⟨(R u96 Z1223 96),Z2382,Z3456,Z4134⟩⟩,⟨⟨Z262,(R Z1605 u91 91),(R u37 (R u21 Z2710 21) 37),Z3829⟩,⟨(R Z670 u69 69),Z1905,(R u57 Z2923 57),Z3939⟩,⟨(R u20 Z1013 20),(R Z2219 u108 108),(R Z3208 u128 128),(R Z4042 u114 114)⟩,⟨Z1319,Z2413,Z3545,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u20 Z1408 20),(R Z2562 u58 58),Z3652⟩,⟨Z471,(R u42 Z1726 42),Z2799,Z3876⟩,⟨(R u96 (R u80 Z809 80) 96),(R u101 Z1987 101),(R u121 Z2945 121),Z3967⟩,⟨(R u85 Z1106 85),(R u37 Z2278 37),Z3266,Z4095⟩⟩,⟨⟨(R u65 Z71 65),Z1507,Z2644,Z3722⟩,⟨(R u27 Z528 27),Z1800,Z2839,Z3905⟩,⟨(R u85 (R u65 Z868 65) 85),Z2045,(R (R Z3101 u108 108) u128 128),Z3992⟩,⟨(R u85 Z1171 85),(R u42 Z2346 42),Z3331,Z4112⟩⟩,⟨⟨(R u20 Z151 20),Z1544,(R u20 Z2662 20),Z3786⟩,⟨(R u80 Z602 80),(R Z1870 u108 108),Z2884,Z3926⟩,⟨(R u27 Z954 27),(R u121 Z2106 121),Z3158,Z4010⟩,⟨(R u57 Z1242 57),Z2390,Z3467,Z4138⟩⟩,⟨⟨Z308,(R u96 (R u80 Z1640 80) 96),(R u101 (R u85 Z2742 85) 101),Z3835⟩,⟨(R Z695 u16 16),(R u37 Z1913 37),(R u57 Z2928 57),Z3947⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u44 (R u42 Z2224 42) 44),Z3226,Z4046⟩,⟨Z1337,Z2418,Z3568,Z4155⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1436,Z2594,Z3663⟩,⟨Z476,Z1751,Z2806,Z3880⟩,⟨(R u96 (R u80 Z815 80) 96),(R u101 Z1998 101),(R u121 Z3026 121),Z3972⟩,⟨(R u85 Z1112 85),(R u101 Z2317 101),Z3272,Z4099⟩⟩,⟨⟨(R u1 Z102 1),Z1519,Z2648,Z3758⟩,⟨Z539,Z1813,Z2850,(R Z3910 u114 114)⟩,⟨(R u20 Z894 20),Z2051,Z3105,Z3998⟩,⟨(R u20 Z1189 20),Z2359,Z3341,Z4126⟩⟩,⟨⟨(R u20 Z161 20),(R u27 Z1565 27),(R u20 Z2667 20),Z3792⟩,⟨Z621,(R u101 Z1891 101),Z2889,Z3931⟩,⟨(R (R Z984 u84 84) u91 91),Z2170,(R Z3179 u58 58),Z4014⟩,⟨(R u121 Z1271 121),Z2399,Z3515,(R Z4142 u114 114)⟩⟩,⟨⟨Z365,(R u96 (R u80 Z1649 80) 96),Z2764,Z3854⟩,⟨(R u80 Z701 80),(R u101 Z1935 101),(R u121 Z2932 121),Z3952⟩,⟨(R u85 Z1066 85),(R u44 Z2228 44),(R Z3236 u59 59),Z4079⟩,⟨(R (R u27 Z1363 27) u59 59),Z2425,Z3574,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1462 21),(R Z2619 u59 59),Z3680⟩,⟨Z497,Z1765,Z2814,Z3884⟩,⟨(R u96 (R u80 Z820 80) 96),Z2020,(R u121 Z3037 121),Z3977⟩,⟨(R u21 Z1131 21),Z2329,Z3281,Z4104⟩⟩,⟨⟨(R u65 Z118 65),(R u96 Z1527 96),Z2652,Z3763⟩,⟨Z547,Z1845,Z2859,Z3915⟩,⟨(R u20 Z899 20),Z2057,(R u57 Z3117 57),(R Z4002 u114 114)⟩,⟨(R Z1206 u32 32),(R Z2377 u106 106),Z3434,Z4130⟩⟩,⟨⟨Z182,(R u27 Z1572 27),Z2690,Z3823⟩,⟨(R Z665 u69 69),(R u101 Z1896 101),(R Z2907 u128 128),Z3935⟩,⟨(R u20 Z995 20),Z2209,(R Z3184 u58 58),Z4037⟩,⟨(R Z1311 u58 58),Z2406,Z3522,(R Z4146 u114 114)⟩⟩,⟨⟨(R u65 Z437 65),(R u37 (R u1 Z1672 1) 37),Z2768,Z3861⟩,⟨(R Z747 u16 16),(R u101 Z1940 101),(R u121 Z2936 121),Z3956⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u44 (R u42 Z2234 42) 44),Z3257,Z4085⟩,⟨(R (R u27 Z1367 27) u59 59),Z2432,Z3579,Z4164⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
