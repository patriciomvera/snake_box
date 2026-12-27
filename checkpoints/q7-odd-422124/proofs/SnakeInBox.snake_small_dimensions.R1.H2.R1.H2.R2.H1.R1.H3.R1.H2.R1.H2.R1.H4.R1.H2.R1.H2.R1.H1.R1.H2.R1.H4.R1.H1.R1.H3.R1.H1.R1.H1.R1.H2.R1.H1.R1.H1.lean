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
private def s2755172 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 9663963152) (lf 286727) (lf 286727)) (lf 4094042157) (lf 123709085556881) (lf 811091)) (node (node (lf 42333143965709) (lf 139648580960286) (lf 42333143965709) (lf 42333143965709)) (lf 9002839869819446395028) (lf 14698569883) (lf 1139548161054572732)) (node (node (lf 5838659591) (lf 123158724870216) (lf 5838659591) (lf 5838659591)) (lf 4228243487) (lf 15101313244) (lf 3490079)) (node (lf 18144022470673) (lf 1044945627757707400) (lf 1925347) (lf 3211615))) (node (node (node (lf 2483200005) (lf 10200834072) (lf 2483200005) (lf 2483200005)) (lf 7449485359) (lf 761939) (lf 1859795)) (node (node (lf 927837191354318991) (lf 15436374118) (lf 927837191354318991) (lf 927837191354318991)) (lf 8120639541) (lf 123709890977949) (lf 1148555360443678910)) (node (node (lf 828746454143238280) (lf 138552827412566) (lf 828746454143238280) (lf 828746454143238280)) (lf 12752224440) (lf 13208364209916567371846) (lf 3391797)) (node (lf 1351717) (lf 7315529805) (lf 1080994218401956012) (lf 3408231))) (node (node (node (lf 1543626759) (lf 86871887822876) (lf 1543626759) (lf 1543626759)) (lf 3288702993) (lf 999917328870719638) (lf 1693423836756508728)) (node (node (lf 12013756563) (lf 117659824472116) (lf 12013756563) (lf 12013756563)) (lf 12550824091) (lf 52232909938719) (lf 3187075)) (node (node (lf 981871590655615122) (lf 17046683748) (lf 981871590655615122) (lf 981871590655615122)) (lf 6778626117) (lf 66527500755045) (lf 3277117)) (node (lf 6912598055) (lf 6376005711) (lf 140203773452495) (lf 3359091))) (node (node (node (lf 1677795333) (lf 139648446742556) (lf 1677795333) (lf 1677795333)) (lf 12550840499) (lf 794649) (lf 16980599003)) (node (node (lf 99516339626131) (lf 819267) (lf 99516339626131) (lf 99516339626131)) (lf 103916399665309) (lf 140202833862815) (lf 3473683)) (node (node (lf 34636831121431) (lf 138554572243056) (lf 34636831121431) (lf 34636831121431)) (lf 127007083520135) (lf 8121032777) (lf 3342667)) (node (lf 10920940892388130586632) (lf 1712209) (lf 111225898279995991730552880) (lf 3391869)))) (node (node (node (node (lf 1335429) (lf 13087408144) (lf 1335429) (lf 1335429)) (lf 11879686309) (lf 132505178546321) (lf 2023669)) (node (node (lf 112710479126669) (lf 1597475) (lf 112710479126669) (lf 112710479126669)) (lf 1396149973103820822) (lf 68725987057755) (lf 2089087)) (node (node (lf 87421443301511) (lf 15772221512) (lf 87421443301511) (lf 87421443301511)) (lf 12819325087) (lf 1859683) (lf 3408169)) (node (lf 18143888220177) (lf 1695949) (lf 62129722662989) (lf 3490145))) (node (node (node (lf 10000343173) (lf 13087473688) (lf 10000343173) (lf 10000343173)) (lf 11879702671) (lf 565269) (lf 16980582645)) (node (node (lf 97316511015049) (lf 1925283) (lf 97316511015049) (lf 97316511015049)) (lf 136901614280857) (lf 139103322218653) (lf 9408965512754617893054)) (node (node (lf 101165338640520) (lf 15033262176) (lf 101165338640520) (lf 101165338640520)) (lf 1597507) (lf 13208364209366475784230) (lf 3522869)) (node (lf 6778429477) (lf 7315628109) (lf 62129856897103) (lf 3539303))) (node (node (node (lf 9597689991) (lf 10469531676) (lf 9597689991) (lf 9597689991)) (lf 11879702673) (lf 9076798001593970114710) (lf 136905708437688)) (node (node (lf 29139004465171) (lf 12080472116) (lf 29139004465171) (lf 29139004465171)) (lf 33539064504349) (lf 69825364418591) (lf 3293443)) (node (node (lf 1286173) (lf 136354877866086) (lf 1286173) (lf 1286173)) (lf 112163408068740) (lf 7584161895) (lf 3227975)) (node (lf 126455515504802) (lf 100949364644900102929432590) (lf 9372022478413690945710) (lf 3506547))) (node (node (node (lf 79791760533807327459983364) (lf 10603749406) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1482805) (lf 8120967241) (lf 2072701)) (node (node (lf 99516339626117) (lf 1925187) (lf 99516339626117) (lf 99516339626117)) (lf 16980091061) (lf 140202699579599) (lf 3424537)) (node (node (lf 86441664369572614550798358) (lf 139654889193596) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 127008023044231) (lf 136905372803273) (lf 3424597)) (node (lf 385059) (lf 62128917192777) (lf 132507192074417) (lf 3506557)))) (node (node (node (node (lf 1597575) (lf 9664495632) (lf 1597575) (lf 1597575)) (lf 11611185293) (lf 712787) (lf 2007219)) (node (node (lf 918828892453707908) (lf 13423108168) (lf 918828892453707908) (lf 918828892453707908)) (lf 1515577) (lf 8389402717) (lf 14093889002893577404510)) (node (node (lf 118208171532423) (lf 139651399532616) (lf 118208171532423) (lf 118208171532423)) (lf 17114325151) (lf 59930430972003) (lf 3162411)) (node (lf 303139) (lf 1695939) (lf 68726792429645) (lf 3342691))) (node (node (node (lf 13221601413) (lf 10201366552) (lf 13221601413) (lf 13221601413)) (lf 16040452263) (lf 5839052823) (lf 16712130791)) (node (node (lf 936845489248256136) (lf 16644333688) (lf 936845489248256136) (lf 936845489248256136)) (lf 4228358203) (lf 1135028616763637916) (lf 70927023808625)) (node (node (lf 32437673631771) (lf 138553498501216) (lf 32437673631771) (lf 32437673631771)) (lf 811075) (lf 9076870068535266394310) (lf 3473719)) (node (lf 98967590576290) (lf 14027432077) (lf 69826438291535) (lf 3211631))) (node (node (node (lf 10134610055) (lf 123155772080156) (lf 10134610055) (lf 10134610055)) (lf 16174686353) (lf 712729) (lf 2056315)) (node (node (lf 1946361877) (lf 138550545711156) (lf 1946361877) (lf 1946361877)) (lf 68723570810925) (lf 123710025195735) (lf 3449251)) (node (node (lf 121506572230805) (lf 16108052592) (lf 121506572230805) (lf 121506572230805)) (lf 56629748359175) (lf 62129454227529) (lf 3424585)) (node (lf 3825524773) (lf 14027448463) (lf 62129856946225) (lf 3408249))) (node (node (node (lf 84122371432581) (lf 123155906297886) (lf 84122371432581) (lf 84122371432581)) (lf 11363446580124630417428) (lf 6376104027) (lf 68726792364093)) (node (node (lf 1677910035) (lf 16107724912) (lf 1677910035) (lf 1677910035)) (lf 139100905971885) (lf 9371954918371161129118) (lf 3391773)) (node (lf 122606218076311) (lf 1646665) (lf 136355080093896) (lf 3408215)) (node (lf 1925293) (lf 123709085573321) (lf 1085498367919587504) (lf 3408255)))) (node (node (node (node (lf 1089541) (lf 138548129792016) (lf 1089541) (lf 1089541)) (lf 15906218125) (lf 5839151123) (lf 2023603)) (node (node (lf 87420906365063) (lf 15033720928) (lf 87420906365063) (lf 87420906365063)) (lf 466969) (lf 8389369933) (lf 14093884496544365527102)) (node (node (lf 13745439023113) (lf 14362173526) (lf 13745439023113) (lf 13745439023113)) (lf 12819308721) (lf 13134550210374361710628) (lf 3309867)) (node (lf 1351843) (lf 1925339) (lf 110016824868412175078228012) (lf 3457381))) (node (node (node (lf 7231862348606289805445) (lf 131951596797976) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8781505959783715618958) (lf 122609976631447) (lf 16577781975)) (node (node (lf 82814444134824463330082835) (lf 17046986878) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 94905178124558541550665754) (lf 53332690001951) (lf 70926889590881)) (node (node (lf 120407194837147) (lf 1925220) (lf 120407194837147) (lf 120407194837147)) (lf 1859779) (lf 9076870068535266164902) (lf 3391803)) (node (lf 6912598055) (lf 15906611405) (lf 132507192058063) (lf 3441009))) (node (node (node (lf 13356032135) (lf 15771861020) (lf 13356032135) (lf 13356032135)) (lf 3959857203) (lf 5839069209) (lf 8523833435)) (node (node (lf 3557007381) (lf 14362001475) (lf 3557007381) (lf 3557007381)) (lf 11658900734477227884572) (lf 140202833862871) (lf 3178761)) (node (node (lf 990895282651873428) (lf 16913358972) (lf 990895282651873428) (lf 990895282651873428)) (lf 118211393167559) (lf 7047258185) (lf 3162443)) (node (lf 3825508361) (lf 16040845519) (lf 111225898279995991999184976) (lf 3539321))) (node (node (node (lf 684626317392527492) (lf 15771877406) (lf 684626317392527492) (lf 684626317392527492)) (lf 134702859460757) (lf 16846135515) (lf 14020088513050138345532)) (node (node (lf 2080563219) (lf 16913031292) (lf 2080563219) (lf 2080563219)) (lf 1564735) (lf 106390194929471084095471648) (lf 3359007)) (node (lf 999903581552459926) (lf 128106595147913) (lf 876643) (lf 3539287)) (node (lf 1532067) (lf 123709085556937) (lf 1085497268139327664) (lf 3539327))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10939924496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315267629) (lf 132505178579089) (lf 811059)) (node (node (lf 9887797121270329483268) (lf 12080021539) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 9002857884217955877012) (lf 16846119067) (lf 1139548160517701820)) (node (node (lf 84023517438318590189256710) (lf 13422592072) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8523341871) (lf 123709958095056) (lf 3522847)) (node (lf 53328528793629) (lf 1044949476249747592) (lf 2056427) (lf 3318163))) (node (node (node (lf 4630683653) (lf 10939990040) (lf 4630683653) (lf 4630683653)) (lf 7449600047) (lf 679957) (lf 1859763)) (node (node (lf 927837191354310790) (lf 876579) (lf 927837191354310790) (lf 927837191354310790)) (lf 66524279119897) (lf 139103053766813) (lf 1148555360443547838)) (node (node (lf 84122707067016) (lf 139652339056726) (lf 84122707067016) (lf 84122707067016)) (lf 12752224432) (lf 13208364209916567371814) (lf 3424565)) (node (lf 3557138469) (lf 6241755205) (lf 1135037413930401964) (lf 3424615))) (node (node (node (lf 2617434119) (lf 10469269532) (lf 2617434119) (lf 2617434119)) (lf 7583703085) (lf 1108007568553951382) (lf 136905775456441)) (node (node (lf 14161240211) (lf 123157382692916) (lf 14161240211) (lf 14161240211)) (lf 16845856923) (lf 69825364451359) (lf 3227907)) (node (node (lf 981886983952629915) (lf 15435915366) (lf 981886983952629915) (lf 981886983952629915)) (lf 6778560517) (lf 57731273498697) (lf 3277119)) (node (lf 6912532487) (lf 6375989319) (lf 140203773452463) (lf 3391859))) (node (node (node (lf 1677860873) (lf 10603487262) (lf 1677860873) (lf 1677860873)) (lf 12148170899) (lf 991305) (lf 16980598971)) (node (node (lf 86321931657349) (lf 1597540) (lf 86321931657349) (lf 86321931657349)) (lf 139100906021021) (lf 140202699612375) (lf 3490067)) (node (node (lf 52231030448159) (lf 139654083887216) (lf 52231030448159) (lf 52231030448159)) (lf 127008023109831) (lf 136905372803303) (lf 3490127)) (node (lf 10920940896786177097736) (lf 62127843434569) (lf 111225898279994892218925104) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 109960827043856) (lf 1597573) (lf 1597573)) (lf 12685025453) (lf 132506252353681) (lf 2056437)) (node (node (lf 112711552868493) (lf 1335363) (lf 112711552868493) (lf 112711552868493)) (lf 1396146674166186006) (lf 8389369947) (lf 70927023824959)) (node (node (lf 118208171548823) (lf 131954818023496) (lf 118208171548823) (lf 118208171548823)) (lf 17114325179) (lf 6913040483) (lf 3424553)) (node (lf 53328528777233) (lf 1679555) (lf 62129722662957) (lf 3514795))) (node (node (node (lf 11074084997) (lf 109961363914776) (lf 11074084997) (lf 11074084997)) (lf 16040468655) (lf 6241689621) (lf 16712114357)) (node (node (lf 792713258540826760) (lf 16107044899) (lf 792713258540826760) (lf 792713258540826760)) (lf 16711622809) (lf 139103053652125) (lf 70927023841401)) (node (node (lf 101165338624136) (lf 15772418144) (lf 101165338624136) (lf 101165338624136)) (lf 565315) (lf 131407277777095) (lf 3359031)) (node (lf 6778298373) (lf 14027432133) (lf 62129856897071) (lf 3178861))) (node (node (node (lf 10134560903) (lf 13087506460) (lf 10134560903) (lf 10134560903)) (lf 16174686383) (lf 794711) (lf 1121531563521933496)) (node (node (lf 1946329107) (lf 15772057652) (lf 1946329107) (lf 1946329107)) (lf 68723570860085) (lf 69825364353055) (lf 3326211)) (node (node (lf 85837127663781805736280084) (lf 138553901154406) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1630279) (lf 8121032807) (lf 3293511)) (node (lf 126455045701766) (lf 14027448519) (lf 1974385) (lf 3539315))) (node (node (node (lf 84122371432583) (lf 13087522846) (lf 84122371432583) (lf 84122371432583)) (lf 33538661720085) (lf 8120967193) (lf 70926889607229)) (node (node (lf 702645114753925252) (lf 1597547) (lf 702645114753925252) (lf 702645114753925252)) (lf 12684992669) (lf 122609976598687) (lf 3490073)) (node (lf 86441664369572614550798350) (lf 7896134315035445444742) (lf 1117024664621465800) (lf 3473749)) (node (lf 10994736881380318609442) (lf 53331750363153) (lf 132507057856721) (lf 3539325)))) (node (node (node (node (lf 1335443) (lf 15771762704) (lf 1335443) (lf 1335443)) (lf 15906218149) (lf 745555) (lf 2056439)) (node (node (lf 17043571204103) (lf 14362001443) (lf 17043571204103) (lf 17043571204103)) (lf 466997) (lf 6510321693) (lf 14093889002893577404478)) (node (node (lf 711652314142883974) (lf 123159664394326) (lf 711652314142883974) (lf 711652314142883974)) (lf 1144019321196232862) (lf 59930162520133) (lf 3195179)) (node (lf 319523) (lf 1794255) (lf 68726792429613) (lf 3375461))) (node (node (node (lf 11074183301) (lf 126454038577176) (lf 11074183301) (lf 11074183301)) (lf 12819226767) (lf 47834326425623) (lf 16712130775)) (node (node (lf 936845489248239752) (lf 16912449571) (lf 936845489248239752) (lf 936845489248239752)) (lf 4094124083) (lf 1826911) (lf 70927023808609)) (node (node (lf 50029859676187) (lf 139653010145376) (lf 50029859676187) (lf 50029859676187)) (lf 1614019) (lf 9076870068535266394278) (lf 3506487)) (node (lf 94569074278532) (lf 14832738501) (lf 69826438291503) (lf 3285391))) (node (node (node (lf 13355835527) (lf 10469802012) (lf 13355835527) (lf 13355835527)) (lf 1080961229026328720) (lf 6510272585) (lf 8523849851)) (node (node (lf 29138736029701) (lf 139650057355316) (lf 29138736029701) (lf 29138736029701)) (lf 68723570810909) (lf 140202833862875) (lf 3514795)) (node (node (lf 121508719730837) (lf 16643981419) (lf 121508719730837) (lf 121508719730837)) (lf 56630687948871) (lf 7584161893) (lf 3457353)) (node (lf 3825606695) (lf 14966972615) (lf 70926084202545) (lf 3424633))) (node (node (node (lf 110510650499205) (lf 10604019742) (lf 110510650499205) (lf 110510650499205)) (lf 11363464594523139899412) (lf 104576584825608357357961242) (lf 14020102025499227553884)) (node (node (lf 2080579607) (lf 16643981379) (lf 2080579607) (lf 2080579607)) (lf 139100905971869) (lf 9371950412022486253726) (lf 3440925)) (node (lf 105014031999119) (lf 4899512329) (lf 1925227) (lf 3424599)) (node (lf 1433763) (lf 132505178595529) (lf 8892402629997261095088) (lf 3441023)))) (node (node (node (node (lf 1409359877) (lf 139647641436176) (lf 1409359877) (lf 1409359877)) (lf 1433647) (lf 14698602707) (lf 2056419)) (node (node (lf 113809185431687) (lf 819235) (lf 113809185431687) (lf 113809185431687)) (lf 991289) (lf 8389369885) (lf 140204310388927)) (node (node (lf 84626873552489231146975240) (lf 15772336214) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12685090993) (lf 13134568226422339960868) (lf 3326251)) (node (lf 1368227) (lf 1053962173398220994) (lf 139104396091597) (lf 3506533))) (node (node (node (lf 1105927) (lf 136349643374616) (lf 1105927) (lf 1105927)) (lf 1450033) (lf 122609976533143) (lf 2039929)) (node (node (lf 10134659219) (lf 12080144436) (lf 10134659219) (lf 10134659219)) (lf 12819341499) (lf 69825498701903) (lf 70926889525345)) (node (node (lf 102814874558611) (lf 16107044964) (lf 102814874558611) (lf 102814874558611)) (lf 1613893) (lf 9076870067985174806694) (lf 3440955)) (node (lf 319495) (lf 14832738445) (lf 132507192058031) (lf 3457393))) (node (node (node (lf 7305658333200028598407) (lf 131951865233436) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3557187603) (lf 8120885273) (lf 8523833403)) (node (node (lf 3556941829) (lf 14362894422) (lf 3556941829) (lf 3556941829)) (lf 12685107381) (lf 123710025162911) (lf 3178765)) (node (node (lf 990895282651873420) (lf 17046683755) (lf 990895282651873420) (lf 990895282651873420)) (lf 127007486189767) (lf 66528037642313) (lf 3195211)) (node (lf 3825606665) (lf 14966972559) (lf 111225898279995991999184944) (lf 3187075))) (node (node (node (lf 900799099506311300) (lf 131951999451166) (lf 900799099506311300) (lf 900799099506311300)) (lf 6936804533563976614036) (lf 14832853147) (lf 14020102025498287898684)) (node (node (lf 5838659603) (lf 17046683715) (lf 5838659603) (lf 5838659603)) (lf 4228341791) (lf 123710025212113) (lf 3408159)) (node (lf 999903581552459918) (lf 128107132035209) (lf 1007723) (lf 3359067)) (node (lf 1925307) (lf 132505178579145) (lf 1007715) (lf 83572547584016))))) (node (node (node (node (node (lf 1106053) (lf 98965710602256) (lf 1106053) (lf 1106053)) (lf 4094009381) (lf 132506252353737) (lf 679987)) (node (node (lf 86321394720901) (lf 12080930868) (lf 86321394720901) (lf 86321394720901)) (lf 9002857885867424645268) (lf 9224371956933029675162) (lf 9335178535360133824700)) (node (node (lf 87421443301523) (lf 126457259802696) (lf 87421443301523) (lf 87421443301523)) (lf 8523341855) (lf 15101313232) (lf 3293473)) (node (lf 18144022437905) (lf 1044949476249731208) (lf 1941613) (lf 3375457))) (node (node (node (lf 4630814725) (lf 98966247473176) (lf 4630814725) (lf 4630814725)) (lf 11879702695) (lf 761925) (lf 1728691)) (node (node (lf 1187857) (lf 1925155) (lf 1187857) (lf 1187857)) (lf 12416622745) (lf 139103322218701) (lf 1148555359906676926)) (node (node (lf 101165338640532) (lf 15033204832) (lf 101165338640532) (lf 101165338640532)) (lf 12752191664) (lf 13208337187768711561254) (lf 3473717)) (node (lf 6778363941) (lf 7315497029) (lf 1957999) (lf 3457383))) (node (node (node (lf 4764917767) (lf 10940022812) (lf 4764917767) (lf 4764917767)) (lf 7583703057) (lf 1108003719927611542) (lf 136905708437736)) (node (node (lf 7748434236364146507923) (lf 12080414772) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9224227824150620029082) (lf 69825364418639) (lf 3252619)) (node (node (lf 981886983818403986) (lf 15772467302) (lf 981886983818403986) (lf 981886983818403986)) (lf 112713432342661) (lf 7047274597) (lf 3547567)) (node (lf 127005338427527) (lf 7449731143) (lf 8855513644349823500462) (lf 3424627))) (node (node (node (lf 4899086345) (lf 10940039198) (lf 4899086345) (lf 4899086345)) (lf 12550824083) (lf 598041) (lf 17114816731)) (node (node (lf 99516339658901) (lf 15435874371) (lf 99516339658901) (lf 99516339658901)) (lf 12685058221) (lf 122610245099679) (lf 3277079)) (node (node (lf 34636696870935) (lf 138555109113976) (lf 34636696870935) (lf 34636696870935)) (lf 118211393151111) (lf 132506789404873) (lf 3375445)) (node (lf 10920940896786848202760) (lf 62128917192783) (lf 132507192107217) (lf 3441021)))) (node (node (node (node (lf 1204359) (lf 117657408552976) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 8855378520966094717072) (lf 2007267)) (node (node (lf 95118293049477) (lf 1597603) (lf 95118293049477) (lf 95118293049477)) (lf 1396149973103722518) (lf 68725718605853) (lf 70927023726655)) (node (node (lf 118207768879239) (lf 136352864600136) (lf 118207768879239) (lf 118207768879239)) (lf 12819226783) (lf 106993846205060452603936802) (lf 3457321)) (node (lf 10625473221738958618640) (lf 1794253) (lf 68727060930637) (lf 3228003))) (node (node (node (lf 13221568645) (lf 117657945423896) (lf 13221568645) (lf 13221568645)) (lf 12819226791) (lf 1531274456344330260) (lf 16980549813)) (node (node (lf 936828446616682632) (lf 16107462768) (lf 936828446616682632) (lf 936828446616682632)) (lf 136351858458776) (lf 1135030266232520908) (lf 70927023841393)) (node (node (lf 1269787) (lf 131956428636256) (lf 1269787) (lf 1269787)) (lf 581699) (lf 128108608413863) (lf 3408183)) (node (lf 55528894275589) (lf 14832771277) (lf 69826572574799) (lf 3309933))) (node (node (node (lf 11208302727) (lf 109961632350236) (lf 11208302727) (lf 11208302727)) (lf 11879686289) (lf 712777) (lf 136905708339384)) (node (node (lf 3556941843) (lf 131953475846196) (lf 3556941843) (lf 3556941843)) (lf 68723570860061) (lf 105784551419033653416149022) (lf 3350935)) (node (node (lf 85837127663780156267462668) (lf 139653412798566) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 56630151028807) (lf 7047274569) (lf 3375433)) (node (lf 1035923583015338118) (lf 14966989007) (lf 70926084202605) (lf 3252619))) (node (node (node (lf 110510650499207) (lf 109961766567966) (lf 110510650499207) (lf 110510650499207)) (lf 11363464596172608782372) (lf 8120770585) (lf 68727732019261)) (node (node (lf 810733704834072708) (lf 1925315) (lf 810733704834072708) (lf 810733704834072708)) (lf 16980091053) (lf 140202699579551) (lf 3522841)) (node (lf 86441664369572614550765582) (lf 8486430125394151096454) (lf 136355549880550) (lf 3490133)) (node (lf 1433773) (lf 62127843385361) (lf 132506789224625) (lf 3359103)))) (node (node (node (node (lf 1597587) (lf 131951059927056) (lf 1597587) (lf 1597587)) (lf 12684992653) (lf 679955) (lf 2023651)) (node (node (lf 25840603766799) (lf 14362632278) (lf 25840603766799) (lf 25840603766799)) (lf 3825639449) (lf 68725987057741) (lf 14093889002893577273406)) (node (node (lf 963857191810515078) (lf 14362116182) (lf 963857191810515078) (lf 963857191810515078)) (lf 12819341497) (lf 13134568226422340206660) (lf 3244331)) (node (lf 417827) (lf 1925327) (lf 110016382146554406048989228) (lf 3391845))) (node (node (node (lf 13221666949) (lf 10201423896) (lf 13221666949) (lf 13221666949)) (lf 16040583343) (lf 12617996332616565440534) (lf 17114783975)) (node (node (lf 1204243) (lf 16912769148) (lf 1204243) (lf 1204243)) (lf 8254890043) (lf 69825498701915) (lf 70927023743073)) (node (node (lf 87421711769747) (lf 15435874404) (lf 87421711769747) (lf 87421711769747)) (lf 1630403) (lf 8781695141208057757862) (lf 3522871)) (node (lf 1368103) (lf 15906480325) (lf 110621361578709332567638062) (lf 3375473))) (node (node (node (lf 11208417415) (lf 126454307012636) (lf 11208417415) (lf 11208417415)) (lf 1466419) (lf 6510272537) (lf 8389615707)) (node (node (lf 3556974613) (lf 13422362691) (lf 3556974613) (lf 3556974613)) (lf 68723570745373) (lf 123710025195679) (lf 3547567)) (node (node (lf 846763051944411276) (lf 16644923512) (lf 846763051944411276) (lf 846763051944411276)) (lf 56630687883271) (lf 66527500738633) (lf 3490121)) (node (lf 3288653833) (lf 16040714439) (lf 70926084186193) (lf 3449251))) (node (node (node (lf 110511187370117) (lf 126454441230366) (lf 110511187370117) (lf 110511187370117)) (lf 11363464596172608667668) (lf 14967087323) (lf 14020102025499227553852)) (node (node (lf 1677910023) (lf 16644595832) (lf 1677910023) (lf 1677910023)) (lf 139100905906333) (lf 1843297) (lf 3490077)) (node (lf 855771350710796430) (lf 99135754491495030974873608) (lf 893035) (lf 3473751)) (node (lf 1532079) (lf 132506252353743) (lf 1085498367919390896) (lf 3473791)))) (node (node (node (node (lf 4630585349) (lf 85772107743256) (lf 4630585349) (lf 4630585349)) (lf 3288719399) (lf 14430134419) (lf 2056403)) (node (node (lf 96217938927759) (lf 1335396) (lf 96217938927759) (lf 96217938927759)) (lf 8120639513) (lf 68725718491165) (lf 140203773386943)) (node (node (lf 84122774184073) (lf 131955757547606) (lf 84122774184073) (lf 84122774184073)) (lf 104466222612656) (lf 1892455) (lf 3178801)) (node (lf 1466531) (lf 1679437) (lf 139104396091565) (lf 3539301))) (node (node (node (lf 1543577607) (lf 138548666662936) (lf 1543577607) (lf 1543577607)) (lf 3288719377) (lf 135804116066455) (lf 8658034793)) (node (node (lf 10403094675) (lf 13087703092) (lf 10403094675) (lf 10403094675)) (lf 12685107355) (lf 69825498701855) (lf 70926621089889)) (node (node (lf 120407060603027) (lf 16643981412) (lf 120407060603027) (lf 120407060603027)) (lf 6778593349) (lf 1908841) (lf 3506491)) (node (lf 843815) (lf 15906480269) (lf 140203907735759) (lf 3482023))) (node (node (node (lf 1122313) (lf 136349911810076) (lf 1122313) (lf 1122313)) (lf 483379) (lf 794697) (lf 8255135803)) (node (node (lf 86321931657363) (lf 15033172035) (lf 86321931657363) (lf 86321931657363)) (lf 12685107357) (lf 140202833862863) (lf 3440913)) (node (node (lf 990895282651824268) (lf 17047576702) (lf 990895282651824268) (lf 990895282651824268)) (lf 127008023060679) (lf 8121098345) (lf 3244363)) (node (lf 7046897713) (lf 16040714383) (lf 111225344864161882050265136) (lf 3219847))) (node (node (node (lf 15944059559941) (lf 136350046027806) (lf 15944059559941) (lf 15944059559941)) (lf 9002857885867424759972) (lf 14967070931) (lf 1139548161054703836)) (node (node (lf 2080563207) (lf 17047249022) (lf 2080563207) (lf 2080563207)) (lf 8523341883) (lf 123709958095056) (lf 3440927)) (node (lf 999903581552427150) (lf 1044949476249747652) (lf 1941739) (lf 3391835)) (node (lf 1053944579064430754) (lf 114912724066449) (lf 1007699) (lf 85771570872336))))) (node (node (node (node (node (lf 1204357) (lf 9664225296) (lf 1204357) (lf 1204357)) (lf 7315365933) (lf 123709085524113) (lf 1666398938913718322)) (node (node (lf 95117487743109) (lf 548899) (lf 95117487743109) (lf 95117487743109)) (lf 1396149973103820838) (lf 1810525) (lf 1139544861982818492)) (node (node (lf 118207768879251) (lf 13422649416) (lf 118207768879251) (lf 118207768879251)) (lf 11732696719070832476190) (lf 15101296848) (lf 3375401)) (node (lf 53328528793617) (lf 12175328519692063703106) (lf 68727060930661) (lf 3473761))) (node (node (node (lf 9463472261) (lf 10201096216) (lf 9463472261) (lf 9463472261)) (lf 12819243183) (lf 761877) (lf 9224480056518695862450)) (node (node (lf 82209907429036952849072136) (lf 1335403) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16711622837) (lf 123709890863261) (lf 1148553160883421374)) (node (node (lf 828746454143238280) (lf 126458870415456) (lf 828746454143238280) (lf 828746454143238280)) (lf 12617973936) (lf 13208364209916567142438) (lf 3506485)) (node (lf 3557072901) (lf 5167947789) (lf 69826572574823) (lf 3506535))) (node (node (node (lf 4765048839) (lf 98966515908636) (lf 4765048839) (lf 4765048839)) (lf 11216124826914795126800) (lf 1108007568553853078) (lf 1121531563521933496)) (node (node (lf 1220629) (lf 126455917625396) (lf 1220629) (lf 1220629)) (lf 1548349) (lf 52232641437727) (lf 3260675)) (node (node (lf 981886983952621714) (lf 131956831289446) (lf 981886983952621714) (lf 981886983952621714)) (lf 109964384813188) (lf 66528037642343) (lf 3211591)) (node (lf 95668720124038) (lf 7449862223) (lf 9372026984762365821102) (lf 3473779))) (node (node (node (lf 4899151881) (lf 98966650126366) (lf 4899151881) (lf 4899151881)) (lf 837768498751226002) (lf 991257) (lf 17114816699)) (node (node (lf 99516071190661) (lf 15436636262) (lf 99516071190661) (lf 99516071190661)) (lf 12685058205) (lf 140202699612319) (lf 3326231)) (node (node (lf 52231030431771) (lf 139654620758136) (lf 52231030431771) (lf 52231030431771)) (lf 127007486173319) (lf 136904835915977) (lf 3391829)) (node (lf 10920940896786848186376) (lf 62128917192781) (lf 132507192074449) (lf 3473789)))) (node (node (node (node (lf 1335431) (lf 123154966773776) (lf 1335431) (lf 1335431)) (lf 12684992677) (lf 1728595) (lf 2007251)) (node (node (lf 112710479093893) (lf 13422362659) (lf 112710479093893) (lf 112710479093893)) (lf 1396149972701069334) (lf 6510321741) (lf 69827243663423)) (node (node (lf 118208171532435) (lf 138551887888456) (lf 118208171532435) (lf 118208171532435)) (lf 17114325167) (lf 1053968771877191842) (lf 3522857)) (node (lf 1335331) (lf 1925325) (lf 68727060930605) (lf 3309923))) (node (node (node (lf 11074117765) (lf 123155503644696) (lf 11074117765) (lf 11074117765)) (lf 11745419407) (lf 1761367) (lf 17114800375)) (node (node (lf 936845489248256140) (lf 16643981347) (lf 936845489248256140) (lf 936845489248256140)) (lf 1531963) (lf 1008927827197264028) (lf 70927023841377)) (node (node (lf 17044376608787) (lf 136354475212896) (lf 17044376608787) (lf 17044376608787)) (lf 680003) (lf 131407143297191) (lf 3424567)) (node (lf 99517413499013) (lf 15906513101) (lf 69826572574767) (lf 3342701))) (node (node (node (lf 13355786375) (lf 117658213859356) (lf 13355786375) (lf 13355786375)) (lf 16174686381) (lf 991319) (lf 136905574121656)) (node (node (lf 29139004497941) (lf 136351522422836) (lf 29139004497941) (lf 29139004497941)) (lf 33538661785629) (lf 105785658228184424664121374) (lf 3416479)) (node (node (lf 85837127663781805736230924) (lf 16107044971) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 56630687899719) (lf 66528037642341) (lf 3408201)) (node (lf 3288653861) (lf 16040730831) (lf 62129856946257) (lf 3375481))) (node (node (node (lf 110511187370119) (lf 117658348077086) (lf 110511187370119) (lf 110511187370119)) (lf 11363464596172608782356) (lf 1794139) (lf 70926889492541)) (node (node (lf 1237015) (lf 16107044931) (lf 1237015) (lf 1237015)) (lf 16980091037) (lf 8265145767599913156766) (lf 3375389)) (node (lf 105014032031895) (lf 8486466157489704943750) (lf 131957033582792) (lf 3539285)) (node (lf 1532077) (lf 62128917192721) (lf 1085498367919587536) (lf 3383707)))) (node (node (node (node (lf 873787397950718084) (lf 136349106503696) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906349229) (lf 6107619411) (lf 2023635)) (node (node (lf 43432789811215) (lf 15033172003) (lf 43432789811215) (lf 43432789811215)) (lf 8120639541) (lf 68725987057693) (lf 14093889002892771967038)) (node (node (lf 1253401) (lf 126458199326806) (lf 1253401) (lf 1253401)) (lf 12819341489) (lf 13134568226422340206628) (lf 3260715)) (node (lf 811043) (lf 1794243) (lf 110016824881924623630434348) (lf 3424613))) (node (node (node (lf 13221798021) (lf 15771828248) (lf 13221798021) (lf 13221798021)) (lf 16040452239) (lf 122609976631495) (lf 17114783959)) (node (node (lf 1543675923) (lf 17046683683) (lf 1543675923) (lf 1543675923)) (lf 8254906427) (lf 69825498701911) (lf 70926889590897)) (node (node (lf 102815008792731) (lf 876644) (lf 102815008792731) (lf 102815008792731)) (lf 1728707) (lf 9076843046387410583718) (lf 3359035)) (node (lf 385063) (lf 13758931085) (lf 140203907735783) (lf 3408241))) (node (node (node (lf 13355901063) (lf 10469859356) (lf 13355901063) (lf 13355901063)) (lf 434227) (lf 8120885321) (lf 8389615675)) (node (node (lf 29139004465157) (lf 13423370312) (lf 29139004465157) (lf 29139004465157)) (lf 11658617006051033448476) (lf 123710025162959) (lf 3383707)) (node (node (lf 990878240020267148) (lf 16912449643) (lf 990878240020267148) (lf 990878240020267148)) (lf 98530627489893313900199942) (lf 8121032805) (lf 3539273)) (node (lf 3825606693) (lf 13893165199) (lf 70926084186161) (lf 3473785))) (node (node (node (lf 110511187435657) (lf 10604077086) (lf 110511187435657) (lf 110511187435657)) (lf 103915996995733) (lf 14832853203) (lf 14020102025499227422780)) (node (node (lf 5838675991) (lf 16912449603) (lf 5838675991) (lf 5838675991)) (lf 9298010295745849426076) (lf 53332690051153) (lf 3522845)) (node (lf 999886538786652302) (lf 128107132035271) (lf 909419) (lf 3490135)) (node (lf 1925295) (lf 123709085573265) (lf 1085498367650955440) (lf 3506559)))) (node (node (node (node (lf 4630618117) (lf 86871619387416) (lf 4630618117) (lf 4630618117)) (lf 4228259887) (lf 14698569875) (lf 2056371)) (node (node (lf 927837190414786694) (lf 15435874339) (lf 927837190414786694) (lf 927837190414786694)) (lf 3825639449) (lf 139103322218715) (lf 1148555360443678942)) (node (node (lf 101715094462613) (lf 136353804124246) (lf 101715094462613) (lf 101715094462613)) (lf 104466222612656) (lf 61029808365639) (lf 3375413)) (node (lf 1859747) (lf 6241787981) (lf 132507057627309) (lf 3359079))) (node (node (node (lf 4764803079) (lf 139648178307096) (lf 4764803079) (lf 4764803079)) (lf 7583703087) (lf 1108007568553951430) (lf 8658034745)) (node (node (lf 10403111059) (lf 109963242962996) (lf 10403111059) (lf 10403111059)) (lf 12819325083) (lf 69825364451415) (lf 3162371)) (node (node (lf 102815008776339) (lf 16912449636) (lf 102815008776339) (lf 102815008776339)) (lf 4899512325) (lf 62129454243941) (lf 3178813)) (node (lf 6912532487) (lf 1695823) (lf 140203907735727) (lf 3539313))) (node (node (node (lf 4899020807) (lf 138548935098396) (lf 4899020807) (lf 4899020807)) (lf 417811) (lf 991329) (lf 17114833147)) (node (node (lf 99516071190675) (lf 15033983072) (lf 99516071190675) (lf 99516071190675)) (lf 16980091067) (lf 123710025097375) (lf 3358995)) (node (node (lf 1302559) (lf 136355548954736) (lf 1302559) (lf 1302559)) (lf 118210990497927) (lf 7584161865) (lf 3293515)) (node (lf 10920940896786848202788) (lf 8781650092566125265038) (lf 111225898279995991998988336) (lf 3375485))) (node (node (node (lf 24740957921293) (lf 138549069316126) (lf 24740957921293) (lf 24740957921293)) (lf 9002857885867424759956) (lf 14967070875) (lf 1139548161054703804)) (node (node (lf 5838725143) (lf 117661166649416) (lf 5838725143) (lf 5838725143)) (lf 69823216705567) (lf 123709958095056) (lf 3473695)) (node (lf 18144022470681) (lf 936859236700815496) (lf 1958123) (lf 3440987)) (node (lf 1417261) (lf 132506252353741) (lf 1007667) (lf 86871082516496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x117c4b5c44f1225 0x1ac038801692db 0x9ec308828492df 0x25c6329869484f7) (w 0xc3c0fe4973860a 0x1d400b49758616 0x1f8c3ca497780de 0x1a0a4bdc7b712f3)) (q (w 0x9ba341c6870c16 0x9fa343c25701aa 0x10fa4bec2e7054a 0x1caa4bfc63709d2) (w 0x1abc4b949818fde 0x1f8c3f04983897a 0xc0c0db8286930b 0x1b0c362871503d6))) (q (q (w 0x169c34949878006 0x185c30e869e9313 0x57415e81469317 0x17fc144498d82ae) (w 0x1fcc399898f8d2a 0x1dcc3bb86d10da6 0x137c26a839a8da3 0x1374269839a8ee7)) (q (w 0x264e12b82889323 0x18dc221499581fe 0x37c0738016932f 0x266e3f787ec9333) (w 0x19dc34a899d8fbe 0x268632984c9133f 0x268e0828109002d 0x11062208617088d)))) (q (q (q (w 0x1eda4d2c4d706b2 0x176433989a7930a 0x26ae067826e9353 0x23444d6c6290cf9) (w 0x18b44b249af919e 0xc340fe49b18c56 0x142c29049b38612 0x1bc63f186f0936b)) (q (w 0x26de3f687ef0f9d 0x1bca4dcc65f0d01 0x258a4ddc7230faa 0x193c31789110ad2) (w 0x182432649bd8c92 0x1f743ad464d8c9e 0x26fe20284fc8c9f 0x2706174862d1371))) (q (q (w 0x270e36b87c10c0d 0x1c8a4e2c6290c89 0xd7c02d47238faa 0x272618886a2938f) (w 0xa1c4e5c9810e3d 0x1d9e3f18766939b 0x1e224e7c29704e1 0xd7422247898f16)) (q (w 0x274e314864893a3 0x110a4eac7d50ed1 0x197c33f49d789b6 0x13b41af844693b3) (w 0xd7c22044478c6e 0x27763f787de93b7 0x9fa4efc5690c99 0x1cac14349e18c32))))) (q (q (q (q (w 0x2796202850693c7 0x248a4e7c257139d 0x1ed24f3c62f0c66 0x27ae3cf89e98fde) (w 0x18a446849ed8bc2 0x1b4c37a49ef8c56 0x1bd63f187b68da7 0xe1c38c87830ebd)) (q (w 0x18cc32449f183d6 0x27d648688ff13e7 0x27de3168629119d 0x27e6486862b117d) (w 0x1c6a4fdc35f002d 0x273a38dc1eb0d9a 0x11124e6c297139a 0x1f8c3e849fd8c1e))) (q (q (w 0x95c4e649ff8e42 0x28063018518939b 0xe0a501c66303f9 0x1b9a1d5c3810756) (w 0x8240fe46e78d9a 0x281e3f18720940b 0x282645888f5002d 0x1a0a505c60f0d01)) (q (w 0x1c9a506c4ab0b36 0x1daa507c76d0f16 0x10b2508c7990f7a 0x1db2509c2730c0a) (w 0x124441e476d8f16 0x27ee19a89fa942b 0x1f4a50bc5850d05 0x13444ed4a198faa)))) (q (q (q (w 0x287610681fc9437 0x1102184c30d0612 0x1fbc3cf430d89b6 0x1a52510c793143f) (w 0x28842924a238cb2 0x289e38c81ea944b 0x48a514c62f0c91 0x13842824a2b81ba)) (q (w 0x27a64f487ec945b 0x1a4a517c47b0a01 0xecc1cd4a3193d2 0x141428383d308ea) (w 0x1a8c11a85c49467 0xe6c4c886650d3e 0x121251ac3f107f2 0x5a09ec41f027a))) (q (q (w 0x4aa20fc10d020e 0x21ac00b4a3781ca 0x434083886b90ca 0x268c4374a398216) (w 0x28ee51c889511b6 0x23fa51ec2ef064d 0x99a51fc36306b6 0x66c15381c703ea)) (q (w 0x290e39187e49483 0x19da522c7d50fc9 0x1dc0914a479486 0x292e0c584f89493) (w 0x1932526c0770251 0x29464168a4f8556 0x294e230852d06ba 0x22fa52ac45d121d)))))) (q (q (q (q (q (w 0x267433a4a5788ba 0x296e22e882a94b3 0x9b252ec4910ced 0xaac52d4a5f84ae) (w 0x14b42308a530c9a 0x1c843f1870894a7 0x4aa530c1df0e43 0x112c5294a6381c6)) (q (w 0x10d436a877894a7 0x291c1364a658e6a 0xe1c32787b094cf 0x29a632f869e8f63) (w 0x1fcc535c7d50e5d 0x29be34a828714db 0x1b0a538c0650ff5 0xc38a8a738f9a))) (q (q (w 0x1c2e3ea870a94eb 0x29cc3ae4a778f72 0x19da539c3870006 0x1212367c6cf0fc2) (w 0xa1a53cc1390946 0xbd40fe4a7b84ae 0x6a428c42e385c6 0x1b2e36686ca85eb)) (q (w 0x77a366c78b0eed 0x29f62a987778352 0x29fe31582a70c8d 0x12f4540c30514dd) (w 0x1912541c6530d5e 0x156428c4a858c62 0x8940e34a878352 0x2a2e11681c69513)))) (q (q (q (w 0xc8a546c19b038d 0x8342f74a8f858e 0x182c3224a918bee 0x2a442d14a938d42) (w 0x199c0fe4a958bde 0x1bb636a86ec8ccf 0xc9c19282eb1365 0x2a660688846952f)) (q (w 0xa54dc9d50fc9 0x1b163628a9d8d86 0x250236bc6d713c5 0x24524f1c911067a) (w 0x6a448a4a9f8b0e 0xc8a551c2711543 0x168a552c22d044a 0x2a9e2f885f7075e))) (q (q (w 0x2aa648185871215 0x2aae45f833d1189 0x1cd2387c6d50e1d 0x4dc0ad4aad8daa) (w 0xa5412b827082b7 0x1b543944aaf81aa 0xd0c19f89028dab 0x29d653a81ea867f)) (q (w 0xa1a558c71503d5 0x156449d4ab38c06 0x2ade3ae8386956b 0x1eea55cc2db03f9) (w 0x1e1e3c38abb8f7a 0x1d3a520ca410c4d 0x25e43844abd92f2 0x2b06107827e957f))))) (q (q (q (q (w 0x1d4a561c0d504e1 0x35454c47538f7a 0x99e06082669533 0x2b161f483ef1015) (w 0xa32563c08502b9 0x17fc34a4ac981e6 0x1b0435f80029597 0x1b061828ac88d7f)) (q (w 0x2b364f781a9127d 0x199a386c7bd0e19 0x65456146678b06 0x1f543744acf8322) (w 0x2b4632f86a08dd3 0xa2a544c19b1511 0xfa445f4ad384ae 0x2b5e182887a95ab))) (q (q (w 0x78a56cc3051341 0x19da56dc1a90ab2 0x1c9c56ec26f0bfe 0x124c42f4adf8fd2) (w 0x2b8e03880ac95c3 0x1cac572c7ef0e0d 0x2ba62c3867295cf 0x19d2575c2571505)) (q (w 0x1e02576c58f05a2 0x2b8a327c3870c9e 0x18ac3254aef810a 0x4140a24af18552) (w 0x2ae2579c17d02f6 0x27a42ed4ab985ca 0x16bc11f8af58d22 0x66c5458a9295ef)))) (q (q (q (w 0x11444604a8b80b2 0x272c1374a93904a 0x14b43188a8a95f3 0x1144491452f8a5e) (w 0x244257dc35d1517 0x20fc57d8afd88ca 0x14b62968a4f0a5e 0x77a297c4db09fd)) (q (w 0x1fbc3c94afb8e1e 0x180c28b4aff8e56 0x1e5c581c2711603 0x1f943a287d50e52) (w 0x10ac13847298fd6 0x19cc28b851b0c06 0x6a43ef871f0f26 0x17c2582c5870aa6))) (q (q (w 0x6ca583c5f7075e 0xc9c0748b098412 0x2c2e173827f04fa 0xcc0d98209064d) (w 0x28c42ed4b0d84fe 0xc841248ab89463 0x9344ba4b0f864a 0x9f2588c321064e)) (q (w 0x83433f861f0412 0x2c56586827c9627 0xdfa58bc5a70d21 0x4cc4f84b19880e) (w 0x27a42f04b1b8262 0xe04202856c963b 0x2c743484b1f86fe 0x1f543f94b218d5a))))))) (q (q (q (q (q (q (w 0x18c42b186469647 0x8ac1058252964b 0x27ca593c3250642 0x29143cb4b298c56) (w 0x2cb628d86751657 0x2302597c4d7087d 0x134421f4b3193e6 0x10742224b338836)) (q (w 0xc9c104827a966b 0x19c031880a966f 0xba44ac8ab89673 0xb7417581fc9677) (w 0x2cfe27086a2967b 0x19d44eec9dd0f3d 0x2d0628585870a46 0x7bc13081b304f9))) (q (q (w 0x16c42d989f09687 0x2d1e2b3864a968b 0x1e8c2ed87d50f71 0xc0c25f89f09693) (w 0xf041d0858f05fa 0x17842ed86930d22 0x1fbc3ea87b50fe6 0x6f4293879f0f46)) (q (w 0x148a1d0c5a70ca6 0x1340944b499692 0x169c3568b409697 0x1ab45a44b418ca6) (w 0x2d3628585a70b0e 0x39c095802b0501 0x2d462648972969f 0x10d25a9cb4f1345)))) (q (q (q (w 0x1cc43ba828f0c0a 0x2d5e2ff828e96ab 0x1ef43f987310d32 0x2d663d187a50faa) (w 0x2d6e28b897b0bb5 0x20f41d0c6ad0741 0x2d7e125832496bb 0x2c541728ab91366)) (q (w 0x2d8e148864c96c3 0x364169849b1425 0x2d9614988249427 0x173433c4b678c56) (w 0x142c4184b698cee 0x2d9c3244b6b8a4a 0xb9458a4b678522 0x14f45b54b6d9366))) (q (q (w 0x3fc2648b5496d7 0x2d7441c4b6f860a 0x207c58a8b6105d2 0x2dac3d287bd16de) (w 0x20d441388230a7a 0x6f441f8821106e 0xba45a0883c96bb 0x15a458a8839058e)) (q (w 0x2d741a7882b1062 0x20b40de8293104a 0x18643178633107e 0xa444118b670c12) (w 0x2d625aecb630a7a 0x21fc1828b678992 0x1bc09480ef16a6 0xa0428589990a46))))) (q (q (q (q (w 0x243c47c81b3127e 0x182430c8b4f0a7a 0x2d4c56c887296d7 0x266403781290936) (w 0x214c0d988e30502 0x182430c8b4f1206 0x180c39a828e95b3 0x2d643fc85230e8a)) (q (w 0xc1407f84c916a2 0x5d426a814496e3 0xc9406f822902fa 0x2d343568ad896e7) (w 0x2dd62d3853d16d6 0x2dd445a8b4d1139 0x14f417482e705ca 0xfe42834b75858e))) (q (q (w 0x2bca5bcc4a516ef 0x26cc19282290ee6 0x3fc5b3477383fa 0x1dcc4338af3860a) (w 0x2de42d089af093e 0x234417682ef05be 0x23142858b410a46 0x221445e88cb117e)) (q (w 0x14f431d82c716ea 0x1dce2d385cb0c26 0x19fc5bc820d0b41 0x22fc4628b4d11a2) (w 0x184c304853d1196 0x66458649af8b96 0xc9c4d78b0d84fa 0x1dce30c86090ee6)))) (q (q (q (w 0x2d124d7cb590a45 0x604237814b0262 0xfd41ff880b0736 0x16442c985f50816) (w 0x1f7c37786790b0a 0x194c483888f11ae 0x11ce099847296cf 0x2a6e2168a9b0cf1)) (q (w 0x1e5a5bac3410b22 0x2cac28b4b7b8faa 0x2df62c981a50cf2 0x9742398b75168a) (w 0x1fbc395877b051e 0x104424d89af16ce 0xa0419280c7046a 0x3fc26481b30496))) (q (q (w 0xb1c1728ab9060a 0x2c54436850b109a 0x2d8432989031616 0x22444478907121e) (w 0x2d3c0de853d1216 0x20a5b3c6090c32 0x52c216801f0302 0x1b6c3778765029a)) (q (w 0x1c443bd87db0fde 0x2d140f5813308e6 0x1cbc3ea873a803f 0x974098828f0572) (w 0x13244d78b7d003e 0x3bc5a9887b060a 0x104424d812916ea 0xa0406380df12ee)))))) (q (q (q (q (q (w 0xb9455c81b30436 0x2c54329885b058e 0x22ac4b0850b1616 0x24ec45688f1129e) (w 0x6f429e8b670ad2 0x20e3048619169e 0x536484856912a1 0x20c36dc2e91619)) (q (w 0x20e0a686190c12 0x20c45f85691199 0xcb41a787730107 0x102c406472f837a) (w 0x52c2c281810bea 0x1fbc3ef86ef0cf2 0x97409882b90e6e 0x16442098b448e6f))) (q (q (w 0x1f7c3b28679085a 0x2afc0f0473b8ca6 0x1740d585910a2e 0x104c0948003168a) (w 0xa3c30380ef01f2 0x194c182850b037a 0x2d14261801e83c3 0x1f040f0860516ea)) (q (w 0x1b0c39d87ef0e56 0x2df40f587150f9a 0x7e28586530936 0x10b42c88413070d) (w 0x1fbc3ef87650cf2 0x1d7c00f85230f3e 0x1cdc0f587190f06 0x8d424d833d16fa)))) (q (q (q (w 0x194c1408325018e 0x24840d9821b0496 0x2ae4427850b060a 0xd4416382e905ca) (w 0x2c2c48a886f069a 0x15a45b089f5162a 0x6f4196853d0c76 0x2464449891b112a)) (q (w 0x182430c8b4f0c66 0x14f45a6891483c3 0xba458a434d8c66 0x24741a689210e2b) (w 0x1cbc44a88c103c2 0x6f431986190c12 0x97c1a18a7483c3 0x1da4303842d04ba))) (q (q (w 0x1f943f787d50f82 0xd365be86790fbe 0x145c1a081a513e1 0x1cbe3b48797085a) (w 0x1c640a7807f03d5 0x1d7c40d87830302 0xd041bf8387080e 0x256c1a5832d0676)) (q (w 0x284428a4769916e 0x1f543798769085a 0xd3432a86570e5e 0x126c0948b531102) (w 0x31c06f89770822 0x6cc10d85870502 0xb9455c886112d2 0x2c2c28582c705d2))))) (q (q (q (q (w 0x24444de8941162a 0xd4c1a78355169e 0x22e44ad88b712ba 0x78449188d311fa) (w 0x2d8c29e82910526 0x1864304829916ba 0x78619686330c5e 0x1ab42c381d116b5)) (q (w 0x7462d3850b169a 0x1bba3b4c5850cfd 0x11cc0a5877b0fde 0x1e8a20bc4170266) (w 0x12cc282477b9646 0x1e5e2f0869107c2 0x15ba3e0c6531641 0x172c3b9c77306e2))) (q (q (w 0x225438a88c09423 0x18cc30c86091422 0x28443b989209423 0x25a23b9c5cb0c66) (w 0x1c5646988b90e2a 0x1b6e30c86090db5 0xc84193824f1365 0x26cc5af81fc9423)) (q (w 0x219c50882ed05be 0x14943d287bd16de 0x2cc446688c50a16 0x14f436d88851196) (w 0x1ef43d24b0d8c12 0x142c5b785251643 0x25645b0893f10fe 0x24844688961116a)))) (q (q (q (w 0x14f438a8773161a 0x18cc31786190c12 0x1dce22680828e2b 0x1ef43d285250662) (w 0x2c360de853d16de 0x164420984cb070d 0x1d7c33c842d0d32 0x1e0c3ef87650fe6)) (q (w 0x1e8c38c87ef0faa 0x14940f5801f0f3e 0x142c01d873716fa 0x24544cc849b067a) (w 0x246446d884f13ea 0x194c586889311b2 0x6f4319853d0c76 0x31c1638b0b0ad2))) (q (q (w 0x2c5417281b30502 0x86c30c8609169e 0x92c192823505f2 0x248c22689bc803f) (w 0x7c48d8ab88e33 0x18bc58a8719161a 0x7e30486190c66 0x180c3008a65051d)) (q (w 0xc143de87a50a4a 0x258c07f84c916de 0x18bc29e801f123a 0x2ae200fc1bd0c66) (w 0x49417382db16e6 0x2c2e5a98b1516da 0x2c8e4a888f110f6 0x2d6e437844d10d9)))))))) (q (q (q (q (q (q (q (w 0x2d8448d844d1211 0x7c591856916b6 0x7e30486190c66 0x23a448d83a112b9) (w 0x1e5a591c573114a 0x1fbc3ea87b50fe6 0x1ab4293879f0f46 0x6ca3cbc6530b4e)) (q (w 0x2d3c140827f041e 0x58c0b3814a841f 0x1cc43ba828f086a 0x17fc3f787bd0dde) (w 0x14941a6879f0f4a 0x2ae428585870436 0xec58a8941058e 0x266443084110936))) (q (q (w 0x3fc10780c701ca 0x23ec4918b0b1102 0x1e5c47e895b116e 0x182429e801f1646) (w 0x6f4319862f0c32 0x58e1d08772803f 0x222c45388b9112a 0x18bc29e801f031e)) (q (w 0x58c469401f8c66 0x220c45d88c91662 0x6f41498715003e 0xa44304862f03c2) (w 0xa645ae8b630a7a 0x58e26d8504803f 0xdd422683e11182 0x1d343c9851903b2)))) (q (q (q (w 0x2aac292879f0fde 0x59e462850b06e2 0xd3c46084db087d 0x6f40b341e18696) (w 0x1924315860f03c2 0x108c23941678522 0x7f4157873b168a 0x16942fa824b049e)) (q (w 0x129c34c866f108e 0xe6c329830512e6 0x134426b848711a6 0x141428384b309b2) (w 0xdd422683e11182 0x7640d285850b22 0x1dfc3f985190a2a 0x1fbc3ea874d0f26))) (q (q (w 0x22f4442879f0f46 0x232445d88831196 0x231428583711556 0x7860de852483b3) (w 0x766462850b03b2 0x1bea107c2d516f9 0x11cc0b4877d0fc6 0x83c5a284130266)) (q (w 0x7f440282af0302 0x211c125824f04a2 0x121c25383b90bea 0xffc4d785070b4a) (w 0xe6c3298305073a 0x135c07781bd11a6 0x111425984d909a2 0xd2c1a788c1087e))))) (q (q (q (q (w 0x142c0b3886703b2 0x232c44188bb1192 0x27bc4628885117a 0xa44324862b0c1e) (w 0x59e26b85048267 0x129c28341d987ea 0x13442508500869b 0x14f414981328cdf)) (q (w 0x1e7a099c3710ade 0x4cc5b146ef95ca 0xa4c4fc4715803e 0xa44324863b0ad2) (w 0x1cec14988cc8e77 0x1cee14886490c56 0x141bf843b06dd 0x3b41c4838b068a))) (q (q (w 0x11d405d81530962 0x141428381290256 0x298a0a9c40700ee 0xa4c469477380ea) (w 0x1e5e14989ee8eff 0x744531c2931189 0x1a843bf87971557 0x82c0a982530456)) (q (w 0x18a430583250642 0x172c14886490c56 0x974239872e95cb 0x145414784290bfe) (w 0x1f543c987330efa 0x1bf43f7878b0fc6 0x5a437c87010df6 0x142c2d585a91636)))) (q (q (q (w 0x11ce07f8411037a 0xd4c37cc0951635 0x1bf45aa816d02d2 0x1e8c3d287d50f7a) (w 0x211c0c084730a46 0x23041ce84a701fe 0x12cc26c8991090e 0x9342828507100a)) (q (w 0x219c4ba8a3503fe 0x232c44188bb1192 0x6f41498885117a 0xc4428582f90b96) (w 0x298c2c381d10efe 0xa44324862b0f2e 0x24c04a8a7483a3 0x5a40b68131025e))) (q (q (w 0x74457246fb8302 0xa443cb864883a3 0x1cc45ab86788e5f 0x1e943f787bd0fbe) (w 0x11cc07f85230f3e 0x6f42c3850b0302 0x11cc188886688e7 0x264424388c1073a)) (q (w 0x141c42384b309b2 0x28d459e81ff0a0a 0x22ec464880512ea 0x221445e88cb1106) (w 0x1dfc1878a630526 0xb1c0a9872f1556 0x18ac31481d1064e 0xbe42e582910c92)))))) (q (q (q (q (q (w 0x1cec2e5856f15ca 0x14f45ae801f0e2a 0x19d200fc29916c6 0x24d416381d18b0e) (w 0x1fb43f787df162a 0x231c585887516a2 0x245c32986ad0526 0x18643178633129a)) (q (w 0x239c4a288a10c12 0xa4c46344738522 0x1cbe324862b0e2b 0x1cba239c29108e6) (w 0x113448b472f8522 0x15a4482872f0c66 0xa443268473128e 0x192436d871488e7))) (q (q (w 0x20cc239894b0c52 0x7e14c8291003e 0x230236dc5a50d3d 0x1cbe26c8715889a) (w 0x10fc38a473b8a02 0x1df6397869f0a56 0xc8425982f912e1 0x19d424382c70a02)) (q (w 0x1ef43f387f50ce6 0x194c35685e30f76 0x14f4148877d0efe 0x219c26d87148efb) (w 0x1f843f187f112e6 0x161c32986ad0ce6 0x1cbc3bf479f8966 0x141428384870f3e)))) (q (q (q (w 0x27e42c3877d07c2 0x1e5c5318293119a 0x19342b385630c76 0x1924315860f0c16) (w 0x2cb23bec2910c62 0x21fa3cfc33d0b0e 0x1e9649089690992 0x19e237ac6f50bc5)) (q (w 0x284a3f6c51b1656 0x10b24c8c76b0e4a 0x27a42f14a0f941e 0x1e663de879893d3) (w 0x284e09480290249 0x1bd251ac5630c99 0x25ba37ac7e107da 0x1f86094812501be))) (q (q (w 0xc9200fc77d003d 0x2ae44d9877d844a 0x9344d94aab85ca 0x8e2572c321064e) (w 0x2aac4d98249013a 0x27657282e51572 0x25d455c824d064d 0x9fa11ccb0f061e)) (q (w 0x1922555c6810c3e 0x29143e94b0b8c56 0x4de09b82c48fa7 0x2916014802b04f5) (w 0x7c14c829b1075 0x2c8e14d8954962b 0x71a596c33d1279 0x28120e3c22d00aa))))) (q (q (q (q (w 0x13c29b4a05844e 0xa141308a0496ab 0x1f02142c32704fe 0x2d0c0fe4b578b4e) (w 0xc9c07382271626 0x25941748321050a 0x7c59182910536 0x19cc4d385e296b7)) (q (w 0x2d86226891e96bb 0x247c339899d16a1 0x268c20f849b10fa 0x28dc095885d01ce) (w 0x29625b1c65311ea 0x21f413d8b51058e 0x41452cc1b3123e 0x23d44bb8075020e))) (q (q (w 0x19d25a8c11d0ca6 0x1c416388170dea 0x107c52c46f5948a 0x2d4448686f51346) (w 0x24f42c3865311ea 0x154c49e46f5823a 0x17d41da834894b3 0x2d462b28405163e)) (q (w 0x2d445b3c44d1219 0x92c1928235154e 0x23d433486ad12be 0x14ec30d86a096a3) (w 0xeac1a44b6d8c6a 0x15b45b38b73963e 0xc94125822b16da 0x2ae45a8896712ea)))) (q (q (q (w 0x12c25a8c8f505ca 0x141c1bf84750766 0x2d9c5bec4050a0a 0x2dfe33486ad12be) (w 0xc12f812f0171 0xe1c3ae87cd0d86 0xd0c1a086fb098e 0x1dac37f86e1085a)) (q (w 0x12c43dd846f0f7a 0x14041f083f90bba 0x10442d2869d0a0a 0x15b45b944c785f2) (w 0x1834311827c8d87 0x1b0c31a853a8dc3 0x2d9c2a984c7898e 0x8244af85870dc2))) (q (q (w 0xc9c4ba81ff049e 0x19a449e8b510642 0x22bc47988f512a6 0x8e440b885d0936) (w 0x1bfe0638b7f12ce 0x2ae44ba85c316d9 0x1b8426347bb85ca 0xc9c4ba81ff0412)) (q (w 0x8e440b87bb0642 0x154c2c38b6312ce 0x19a45be86c312be 0x31c45788f312a6) (w 0x247c37f885d0936 0x15c4d1887d083e 0x23d44cc803b00aa 0x4ac09480ef01ce))))))) (q (q (q (q (q (q (w 0x243211cc93d146e 0x107c11c84c796c2 0x4ac09480e711ea 0x1b0e584827a8473) (w 0x7c59182910471 0x1f340658a9c8473 0xe1c58d875d0296 0x164c2c880970126)) (q (w 0x1b743798679014e 0x11bc3a887d50fca 0xf841ff84b106ea 0xd2c21d85050a02) (w 0xcf424d81810cd2 0x183431182808127 0x32e31c853a814f 0x2a9c32985710126))) (q (q (w 0x71c4ba823512ce 0x254c334824b064a 0x217449e88af11e6 0xc92049c90d0436) (w 0x13644ba86a70456 0x1ab437a46238c6e 0x259c049895f0dbb 0x174085887d0c46)) (q (w 0x2ae417282e7058e 0x1a9423c81448127 0x259c270850102f6 0x8ac114895f0dba) (w 0x4544d983250496 0x24342ac80a70126 0xac0388075102e 0x12c08e80070032)))) (q (q (q (w 0xb9416d82e7127a 0xee42d140939572 0x1ea2d1c5f50a0e 0x8d42d1840b080a) (w 0x1a82311c24b064a 0x259c4ba83250456 0x188c4af85530dba 0x98c14086090c16)) (q (w 0x2ae404980170366 0x47447a866905ca 0x1b0a049c93d0096 0x4740498327148a) (w 0x1b0e1d785068127 0x1b7618286ad1341 0x2c6a365c6cb0005 0x6040a5814f00fe))) (q (q (w 0x2c8c14880928dc3 0x1102049c239003e 0xe6c5b086f589a2 0x1bfe47a83f507fe) (w 0x92c19282350be9 0x13cc30489fc8ea3 0x93c0fe89751686 0x2ae419083271422)) (q (w 0x12c41c483b90ea2 0x1bfc282850708ea 0x194c3568b5c8dff 0x131c26c84408ebb) (w 0x161c1f6875d12ce 0x24f42ac86ff12be 0x243442e849b0cd2 0x2c6c16a86e08f77))))) (q (q (q (q (w 0x5b40b48097012a 0x2560c086f30dfa 0x205c4bb804f0f75 0x1f8407280df1332) (w 0xa4404981251426 0x8e400f88f51646 0xb1c17c83208127 0x24e14d80928473)) (q (w 0x24c5ad829b1361 0x15742ab893a8127 0x258c122881a8de7 0x1eee47e896f0dfb) (w 0x1ccc3cd8a01051d 0xd2c1ba87550f16 0xf84486853b067a 0x2a9c2d180750ae2))) (q (q (w 0x24f455c82350c46 0x1824306862b12aa 0xbe419382e505d2 0x12c19281c701de) (w 0x1fbc3a683748eab 0xa3c29d872b0696 0x24f42b883e1067a 0x29c486861904aa)) (q (w 0x1d45a78aa70b46 0x28244aa82350056 0x42c08389f30626 0x12c0e380ef05f2) (w 0x1c31140a78256 0xba455c89b3022a 0x2d4a2b8c04b05ca 0x255418986490c32)))) (q (q (q (w 0x29c2b881f711da 0xb9416d82e9064a 0x2552053c12b064e 0x29c2b8c9751452) (w 0xc9c17283250eaa 0x107c48f40a78256 0x21f440b86dd00e2 0x26cc24d824512ce)) (q (w 0x23d442e895f12ea 0x205a395c62b12aa 0x257c0388755848a 0x12c08389f31412) (w 0x126c4d0887c8f7b 0x259c48f89b30d5a 0xbe44aa885d12be 0x2474226890a92df))) (q (q (w 0x148c301828e9333 0x1d143ea87350f46 0x1ab434987f90fe6 0xa3e32989990b4e) (w 0x1cd62d386ad16e1 0x248c4ccc44d1221 0x2d3c0d982809347 0x1ef44b786490c32)) (q (w 0xb1c17382e50e56 0x74c0538325064e 0x8ec0ed81d703ba 0x15c414880930256) (w 0x76c09580a70e56 0xc940e981dd03ae 0xc9c17282e7058e 0x29e049823b0522)))))) (q (q (q (q (q (w 0x21f448f8b7f1341 0x107c24d805712ce 0x217450489751366 0x76e17c895511ea) (w 0x2d143f187a10a45 0x1fb428c85910f2a 0xcf428582410e6e 0x23fc48a880d0936)) (q (w 0x213c44988d91232 0x107e329823b10de 0x11342b8c8d50105 0xbe419382c7083e) (w 0x15a42e5823b064a 0x102c1cd846f083f 0x168c00883ff07ea 0x2ae44d98235022a))) (q (q (w 0xb9c174832504d2 0x193411d832705ca 0x23b45a983128e57 0x1cac4d1473783ee) (w 0x1cae317864d0ad2 0x1e5647780831239 0x1ab45a08ad91229 0x9a414783710f2a)) (q (w 0x268c20380b0851f 0x8cc395828f0dfa 0x1cdc3188ab908e6 0x19344f986490c5e) (w 0x47413b827903b6 0x29c06380e701be 0x74c0ee81d701de 0xb9416d82e7058e)))) (q (q (q (w 0x8ec19282f9064e 0x2432053c2910126 0x28244bb804f0dfe 0xb9c174895511ea) (w 0x49406f8a130252 0x11bc20f8718823b 0x1ac1ff83f50736 0x8d431185a30022)) (q (w 0xc941348ab91366 0x31c17282e705d2 0x18bc32689f30b96 0x8ec19382790c92) (w 0x9de226814c83b7 0x2c9423981db1236 0x172c08e864d13e6 0x4a40e981dd03ae))) (q (q (w 0x29c09282791426 0x24c11d8291064e 0x257c3f08754823b 0x91440441db91ea) (w 0xdc44bb80770f2a 0x11cc2b7862f0f76 0x19344f986490c62 0x37c13c811d03b6)) (q (w 0x9a405381250252 0xa44049823b064e 0x15c41a78b0c814f 0x47613485cb0ad2) (w 0x2dac5ac834f0a4d 0x3fc08e89610b4e 0x25a443f87a51296 0x25d44d989210c62))))) (q (q (q (q (w 0x256432689f30c92 0xbe405389651362 0xc9c19282e905ca 0x74c0ee823b0522) (w 0x26405840938126 0x24e14d8092814f 0x148a08ec49b0ced 0x2b0414041db8a16)) (q (w 0xa3e26c899684f3 0x107e00380050229 0x1a0410984a50b41 0x186413e86130cfe) (w 0x14922b8c62b0c92 0x188e1a785a38a16 0x20e237ec4c90f81 0x1a8237fc7fb048a))) (q (q (w 0x9144b047198cce 0x15941c1472b9032 0x9144054737880a 0x91440847559216) (w 0xa6441d47959276 0x1eee4d983248f4b 0xd3c3118b2116dd 0x19342b4882b1062)) (q (w 0x20fc41987351072 0x207c585862f0c62 0xba4172883d0f76 0x27cc41688370476) (w 0xa6411d83270c56 0x7740e9829b0f4a 0x24e0498291162a 0x22723d1c7d50f45)))) (q (q (q (w 0x193444580831682 0x11cc226862f1172 0xba444a8631116a 0x19240ee81d3058e) (w 0x18ac00f827d13e6 0x9a4148829b1162 0x20e0498199033a 0x24c04182991045)) (q (w 0x24e11586668107 0x74e17682df03f9 0xbde0f681f505ed 0x5860b081650295) (w 0x14ea239c33b06f9 0x113445f47a58b4a 0x194c356879e8f7b 0x1c0e3a287028f3f))) (q (q (w 0x1f86149829b119d 0x19343f6c5690f79 0x23d604182910fc2 0x54c058823303a5) (w 0xc942b38077080e 0x1ef40a9c64d064e 0x2014148823b1196 0x7c47a88cd048a)) (q (w 0x22fa47ac0830fc2 0x28d42b488c70266 0x4ce14880830c9a 0x10fc4b7c52b0d3d) (w 0x15bc3cf877f09b2 0x9144028153117e 0x1e5c5318133119a 0x2cc4319860b0c1e))))))))) (q (q (q (q (q (q (q (q (w 0x193416388f51182 0x8ec0eb81dd064e 0x1f8414888cb003e 0x194c349401f8106) (w 0x7e149801e8267 0x54e150829f1075 0x20c00f82991049 0xa4c442401f8526)) (q (w 0x1cda00fc083003e 0x16fc333408386c2 0xe6a0eec6a70d46 0x186c332853b11ce) (w 0x1a8a47ac69f0b06 0x17fc328828905f2 0x15842ae890a92ef 0xb9412783269347))) (q (q (w 0x187c2be867e9403 0xba4190827f050a 0x1adc3588968850b 0x1a9430986a6953b) (w 0x243c19e893e8d4b 0xbc10881b28d4f 0x182418786a2805f 0x66c0e342118c16)) (q (w 0xbe0cc802e838f 0x7220e5c19b0395 0x15fc2e441c98336 0xdbe19a836e8b93) (w 0xdb22e2c57f0b89 0xce4287436d866a 0xdae19a836a8a1f 0xd1a1a4c3330691)))) (q (q (q (w 0x66c0e643478666 0x171e2bf85c6839b 0x6ca2d0c57d0b41 0x6640d841b38332) (w 0x2b063148acc8363 0x2812133c2c104cd 0x3944be4a058332 0x16662ba859892fb)) (q (w 0x16522cbc5750b2d 0xcb41ab45958aea 0x16d62bb85b486af 0x1a1a286c5790a19) (w 0x4442234687852a 0x28de1528a36888f 0x188a566c631168d 0xbc458945438a86))) (q (q (w 0x28ce1998a328c47 0x2d320fcc1f91685 0x14fc5a04ad98a7e 0x1e7e2a8879e9613) (w 0x105a586c49916e9 0x15dc5a244178982 0xe862a483a08983 0xa4c3c191130d)) (q (w 0x1b1c00146c98d92 0x1b1e36f80b88007 0x7aa05cc6e30171 0x1c4c0f546df8e22) (w 0x7ae38b81ea8dc7 0xae2388c7390571 0x1d641c342b98e7a 0x1c5e3ad83868e27))))) (q (q (q (q (w 0xe1a39cc75f070d 0x1d8c1e443878ec2 0x1cf63c6850c8793 0x14323acc7910a19) (w 0x1f0c303450d8f1e 0x1d7e3e286068eb7 0x181a3b0c7cb0c0d 0x1f1c30347638f92)) (q (w 0x1b1e3f786c68c0f 0x1d6a388c7e30e21 0x1f543af475b8fc6 0x1bae3c586ea8ebf) (w 0x2e2380c78b0e01 0x1e2c1e440b98f16 0x1bde3a286f68793 0x1c4a36fc7db0dbd))) (q (q (w 0x1f7437147138fb6 0x1c5e3ee87168dc7 0x1cf23a2c7cd0e91 0x1ecc001473d8f9a) (w 0x7ae3d981ea8007 0x1d2a382c7830e09 0x1e0c36447498f06 0x1ce63c187388d93)) (q (w 0x5a3a5c8ed002d 0xcdc00b43918722 0xcce1998016866f 0x5a3c1c889002d) (w 0xca400b478b91d6 0xcd619a80168653 0x5a19cc339002d 0xe5c00b438b8716)))) (q (q (q (w 0x1e364718016872f 0x5a3c7c8d7002d 0x23f400b479191f2 0x1f0e47880168f67) (w 0x5a3e2c8db002d 0x20a400b47c791ce 0x1f2e46f80168f93 0x5a3e6c8bd002d)) (q (w 0x212c00b47d59012 0x5600a839a802f 0xe6a3edc88d0735 0x441cd400b8016) (w 0xe6e45487da8023 0x143a3a5c8a90e95 0x674133450f833e 0x1e0e0c7878284cf))) (q (q (w 0xca23c5c8a70f15 0x67c19c43299116 0x1d660cb87588673 0x1cf2286c1970a19) (w 0x22743c6473d832e 0x1e3e448878e8f1b 0x1eca3c8c8b50f21 0x22b43e147b39172)) (q (w 0x1f1644a87c48f87 0x1f223e3c8a10f8d 0x22643e547c99046 0x1f3644287cc8f97) (w 0x5a3eac8030fa9 0x18b43114017908a 0x1f6e0d48b028c47 0x20a3eec1a90a35)))))) (q (q (q (q (q (w 0x155c481408380de 0x96453a47e38ac2 0x9bc0d387ef84b6 0xac0d9480384ea) (w 0x2822404c28104f2 0x25540058011002a 0x2dec580826c9053 0x19d43f587e50daa)) (q (w 0x21160d485530b0e 0x212e3fc8aad0511 0x222626984dd0021 0x22362d082170d01) (w 0x95c32089ff04dd 0xe944f848bd852e 0x145c28c85750406 0x22fc1a788c691af))) (q (q (w 0x23342d388c691b7 0x23342a788c491bf 0x15042a7894691c7 0x2236446867c91cf) (w 0x155645f85551189 0x1b1e12d812f0d8d 0x25c0b486f902d9 0x2be44ca416d82da)) (q (w 0x29dc2f146f984ae 0x1a94105809291d7 0xc4419283210d46 0x145a049c63709da) (w 0x23b62fd87250f32 0x6a42a9884504da 0x3cc43e48f18b0e 0x23f6187832491f3)))) (q (q (q (w 0x211642285ff11e1 0x2aa478c0ef0889 0x9f24ffc2270466 0x7e413080338066) (w 0x188c11381fd14ef 0x2be614283270642 0x9ec017c02f02b9 0x145c2fd86729603)) (q (w 0x29ca581c979130a 0x1682539c4150826 0x9f4589c3b90426 0x184c30c867f0d02) (w 0x1a041068a02962b 0x6fc53a4a038d06 0x197c35141bf8372 0xba43168af89663))) (q (q (w 0x98453b827e9683 0x93412481fc94ef 0x2d1607886c49687 0x142c2d381bd0a45) (w 0xf941f38386968f 0x16262c485d8969b 0x76a5a8c61d0889 0x6440ef4b53837a)) (q (w 0x106c53c4b598326 0x166253cc66109ca 0xa225adc7390f5a 0x1f5a5b0c0f104be) (w 0x157452c4b638e1a 0x2dae31b8b3094b3 0x20a25b6c58513b1 0xc445b54b7189c6))))) (q (q (q (q (w 0x8240d94b7389da 0x2dd61db80908413 0x25fa5bec3b90d01 0x13944144b7f86b2) (w 0x27b45a34b8189d6 0x17fc14349ed8b4e 0x2e160dd828a9707 0x257400580110f65)) (q (w 0x21403980b2970f 0x29e03680a6810b 0x2e2628585a70a41 0x226a5c5c2ff0d29) (w 0x2e360c881970a2e 0x21525a2c0f51689 0xa225c7c84d06ba 0x4444ed4b9181e6))) (q (q (w 0x23dc2c3851493b7 0x2e4e195833111c2 0x1b7c16bc73f05ad 0x124458142b5856a) (w 0x1244339473f8b0e 0xc1c0f58742972b 0x15ec15a43078562 0x110215ac67b0ce6)) (q (w 0x195c33b474389d6 0x1aa25ccc2cd172f 0x29c5044b9b8c6e 0x88434940a7810a) (w 0x1eac2cb4b9d843e 0x2e72389c5750e26 0x2e7e10f821d1706 0x91e12386df0e39)))) (q (q (q (w 0x10fa38ec2fd050d 0x165a5d0c63906ba 0x97438e45978406 0x2e8e2bc85168e3b) (w 0xa1a5d2c6030a49 0x6440f14ba7843e 0x1142924ba98326 0x88410e81da9757)) (q (w 0x8863cc87d6843b 0x21fa5d5c0431755 0x17da5d6c96909da 0x142c28a4baf8b6e) (w 0x2ece03381e29763 0xba4141861f0d01 0x15dc3484bb58c5a 0x16dc3524bb78af6))) (q (q (w 0x2eee1ae85309773 0x2e8a5dec5b70aca 0x80433a4ba38aea 0x16740d94bbf8b26) (w 0x8601081e29783 0x2c00a80110f19 0x2d8e5b181e69787 0x2cee17488b51675)) (q (w 0x3bc5e2c4b30881 0x2f161a58bc4978f 0x2eb44e44bc981de 0x258a4e4c96910fe) (w 0x1a4a5d6c81b04a2 0x3cc1454bcb8cb6 0x14262848518979b 0x27625e7cb210fad))))))) (q (q (q (q (q (q (w 0x18b41788bd18b3a 0x2f4e00a833485e3 0x1eb639c87ad0b29 0x5400580110f89) (w 0x128c4144bd59236 0x1dec34b4bd78956 0x2f6e4ba81dc97b3 0x19e25eec6ef03c9)) (q (w 0x1c625efc5170bf6 0x1c66127824b12ea 0x6f428c8abf03c5 0x6f40f14be18a16) (w 0x2d4c1e2852497c7 0x2f960de850b0a8a 0x1c642b285b7160d 0xd741c14be78b6e))) (q (q (w 0x20a25f5c56517d3 0x44a5f6c3f307f6 0x1ea25f7c43f00ae 0x2fce1438bf1955a) (w 0x2fd625d84b50e71 0x2fde25d84b5156d 0x146236bc6d70e0d 0x6440cb8ba9157e)) (q (w 0x257400a8b8697f3 0x2fee1a588f0970f 0x2ff647d84ed10d1 0x142c0de8bdd0a49) (w 0x1bac08d4bff8a8a 0x2ad62af8ab49803 0x27458782351571 0x92c0fe409d95ca)))) (q (q (q (w 0x1a7c4ae4ae5849e 0x66413e4c038b06 0x15fc6014c05833a 0x301e248894a9807) (w 0xa02604c2f112e9 0x170c3524c0b8c3e 0x30361728ab912ea 0x1922607c2e704f5)) (q (w 0xd7c5e94c11854e 0x443e14bd386b2 0x13e2609c951002a 0x11023c3c5e30f0e) (w 0x13ac21f4c1586ba 0xd241c04c1786b2 0x8c45464c198756 0x2ffa60dc5370a62))) (q (q (w 0x16042874c1d848a 0xe0c016837c8a1f 0x307e1a4837c805b 0x1712019c03304fd) (w 0x2dac5348c21846a 0x2df65be89d89847 0xdfa5f7cbef132d 0x1ce039834507fa)) (q (w 0x27765a389dd0ce5 0xa323b4c2c70ed1 0x73c2ed4c2597e2 0x309e55d851703b6) (w 0xdfa614c41d066d 0x194c3484c2b8692 0x30be2df86a0985b 0xe0a618c62f0c89))))) (q (q (q (q (w 0xa9c3264c338696 0x30de079886e986b 0x19fc0198bc104f9 0x171a5e0c6130c32) (w 0x2c543244c39879e 0x11c1ab4c3b85d2 0x2d140e1828a808f 0x70e5138ab10d92)) (q (w 0x14c261ec4e3087d 0x2ef261fc5b70aca 0x14b42994bbd8c6e 0x14b631786890a62) (w 0x310629583d506d9 0x1412621c0bf028d 0x311e26f8c4587e2 0x1ab42d386531351))) (q (q (w 0x312e3ad87f09893 0x169c356865315e9 0x18bc2e286a095eb 0x313e1e9836e989b) (w 0x161c35686531461 0x3146073812a9463 0xb9459b4c5380ea 0x18b41424b3792ea)) (q (w 0x3b4006807a850b 0x315650981250252 0x2a6a62bcabb0bc1 0x10b254dc5fb0c02) (w 0x1e6e3cd8c598eda 0x2a6c33c85150bfa 0x18d42db87188bfb 0x316e620869e9537)))) (q (q (q (w 0x135c62ec04f06d9 0x275a62fc443088a 0x2c03d4c618216 0x318e20583ff0022) (w 0x1a5a5aac04d16a9 0x1b3c3f84c658f4a 0x319e038812a8d9f 0xbbc19083090cfd)) (q (w 0x1aec39f4309952e 0xf5429585c48e7f 0x182c21f82110d3e 0xfbc2f142118c1e) (w 0x31ae037833698d3 0xdb2636c3790889 0x1074222844307a6 0x4240944c6f8c66))) (q (q (w 0x1a5a639c06b18e3 0x25d41904c758b4e 0x2f0458a4c779402 0x494025812a9783) (w 0xa0413c81b298f3 0x191e318864684f3 0x294e2988a530a65 0xc84352822b1679)) (q (w 0x52a63dca970622 0xb4c4cf4c7d825a 0x1a4a4cfc6530936 0x14fc28b4c7f8ef6) (w 0x10142824c818a16 0x64c0ca82869907 0x321e4c087ce990b 0x1404644c46111b9)))))) (q (q (q (q (q (w 0x11fc15588271917 0xa9c45d4c8d88f6 0x11ec23f8c8a991f 0x11ec23f85009917) (w 0x1c0c18281689923 0x324e4c184bd0ff2 0x1a7c10885691881 0x8463198a290c9a)) (q (w 0x95c0388a371175 0x60c3ad88071092 0x194c64987f1030e 0x23dc10888fb1306) (w 0x21a464888dd13a6 0xca464588270216 0x110c21f80ef017e 0x120c0968331065e))) (q (q (w 0x3234319847f0902 0x132436884348423 0x1b4622888d88907 0x844645c44b11b1) (w 0x323628088dc8423 0x84623d847f0422 0x11ec23f845f1919 0x209a108c21111e6)) (q (w 0x88428a4c8d88ce 0xcac2a78c958c82 0x101446a4c978662 0x325e2c38c969933) (w 0x1a7a64dc35b0a61 0x263264ec6350b6e 0x5040058c9f811e 0x2a650c8e90652)))) (q (q (q (w 0x136c4d284ff07f2 0xfc427f4ca38216 0x38c6504ca589ae 0x23a41948ca30282) (w 0x18e45dd4ca1994a 0xcbc19684829777 0x1374352448381fe 0x13642824ca38b7a)) (q (w 0x32a622788d9194f 0x32ae00a800b0651 0x23a41d68cad87ea 0x14141e8817c995f) (w 0x2c19084df023e 0x9bc16988f7094a 0x1b5445d8257052e 0x1dbc07382bd057e))) (q (q (w 0xca40a081451092 0x31c05e8151085a 0x121c195832f11d2 0x32ce0d488e09963) (w 0x10b43b786d5139e 0x121c195832f01b2 0x32de522812a996b 0xaf465a88bb054a)) (q (w 0x311265ac849028a 0x236446a8cb989ae 0x129c005844f08c6 0x32c44748329196a) (w 0x32ee22788d8996b 0x32f646c89a511a9 0x5465fc44f08c6 0x9ba660c0bf11d2))))) (q (q (q (q (w 0x21241698cc381b2 0x330425284a711ee 0xa5c12b876f0daa 0x5425388489983) (w 0x33042168cbf01b2 0x121c195832f11d2 0xa940924cbf817e 0x32d405f8cbf1176)) (q (w 0xb9c0a24cb19962 0x117c46e4cb5857a 0x1112658ccb1197f 0x8446584cc18c72) (w 0x331617786829963 0x2742663c46311a9 0xcb40f049d18c72 0x2ddc00a4cc98662))) (q (q (w 0x237446a8ca1194a 0x844474845f08c6 0xffc6564ca19962 0x32346508cba995b) (w 0x307e0168c1e9943 0xbd2658c56711c9 0x1e72665c3310656 0x9c0914afb95f6)) (q (w 0x2a666c0e302ba 0x140428384df075e 0x32de1548cb6999f 0x274a668c2a70065) (w 0xafc0a383090c26 0x18a4474888b0642 0x23a4667430985de 0x322433181470652)))) (q (q (q (w 0xbbc31486830d02 0x333e18482ab104e 0x209c66784a91911 0x23cc10883090556) (w 0xfdc28243099942 0xa446598270999f 0x10b43b783210daa 0x2124195832f01b2)) (q (w 0x1e723b7c257090e 0x334e1388cb38daa 0x3344340876f1175 0xb0415e82c3057e) (w 0x8441948309028a 0xc2665088f30c52 0x11123b7c3590889 0x32f266ac44307a6))) (q (q (w 0xc8265ec45108ca 0x12bc65e88270556 0x5405f82bf0276 0x49265ec8e90772) (w 0x89c50e4cd78556 0x23a44458321064e 0x18cc66a4a1d8556 0x2874413845111b2)) (q (w 0x19fc1dc8015197a 0x30c31488e90d02 0xaa445d4a1d817e 0x3366154827e997b) (w 0x9ba66dc5691861 0x209a66ec9c30e3e 0x9fa66fc2ab08aa 0x11444134ce1854e)))))))) (q (q (q (q (q (q (q (w 0x11844134ce399ae 0x23744e982ab19cb 0x338c46c861313ae 0x198c05f80c30286) (w 0xa541444ce3817a 0x27ca673c25701e6 0x1d6c3964ce98556 0x33a44138ce719d7)) (q (w 0x95c3148331065e 0x10d43ad877099db 0x33b446c80ff0992 0x338c09a8869060a) (w 0x23ec67088bb04ae 0xcb450e86510cbe 0x2f43148331065e 0x159c54240c18182))) (q (q (w 0x364507826e943b 0x335a507c32b065e 0x33b605f8ce3817a 0x275c46e8493141d) (w 0xa5422888d90c66 0x21240a188bb04ae 0x33b441382ef05d2 0x2fc06082c7057a)) (q (w 0x23cc10883090186 0x153466440c19942 0xc2612b89c28287 0x2352676c14311c9) (w 0x1dbe319845d0ede 0x324c5778187100d 0x44c47d83db079a 0x2dfc21f88690282)))) (q (q (q (w 0x8440968359182e 0x23cc31980c111ee 0x2fc19480ef1942 0x305e3158cd095df) (w 0x2bbc649c45d11a9 0x328447988dd0ede 0x1d6c12b88ba8edf 0xaf43f88cb715df)) (q (w 0x5040a3898301c6 0xcc4197810b10d2 0x194c445841d066e 0x33461638cd0996f) (w 0xb265bccb719c9 0x5bc3514cef8a7a 0xafc351416f8226 0x5bc085814719e3))) (q (q (w 0x84421c8cb711f6 0x18cc46e80c111ee 0x107430e8ca111e6 0xc440a344398ede) (w 0x13a435182bf196f 0x33ce20e861d0c66 0x31c45d8cd9104d 0x1d6c216825708c2)) (q (w 0x260c15e87f10ece 0xcac1978869028e 0x33d632984910662 0x1174220835911a9) (w 0x33cc47d8cf509d6 0x183c312841d0872 0x328447982110ede 0x236406088f711ba))))) (q (q (q (q (w 0x1dbe3158cd08873 0x1dbc19480bd19c1 0x95c16388bb0c56 0x1abc4e1867704aa) (w 0x23dc198832f0ca6 0x1dbe3b687e90eca 0x17a4668cb9311dd 0x1a84326831f0a7a)) (q (w 0x14a2679c6330556 0x31c66b4529837a 0x2ff43b7842d19eb 0x23dc248832b065e) (w 0x2ff646c810b02be 0x10b467bc0c70245 0x1244195832f0ede 0x1dbe46c810b11ee))) (q (q (w 0x287c664853d1861 0x23ec67b842d0eca 0xd7403a88e50ede 0x1104307841d066e) (w 0x222c0858bfd0886 0x23dc248832b065e 0x335a3b7c8d90c66 0x2ff6003814101c6)) (q (w 0xaac09383790c99 0xca405e80c3088a 0x33ca05ec63317fa 0x310c15e82c3057e) (w 0x1e644c188fb017a 0x23dc3b2876b1336 0x18ac66c40bd90d2 0xd1401c81b1024f)))) (q (q (q (w 0xaf40058075011e 0xca40a081ef0582 0x335c47480bf1886 0x1dbc05e842d018e) (w 0x118422e882711aa 0xcac19788d90872 0x124465088f30422 0x2f606088f711ba)) (q (w 0x6c647085531725 0x2f646e844b0179 0x33c221cc8e91959 0x310c67147658586) (w 0x1dec290476b828e 0x277c4bc8cd08edf 0x113421a88d50ee2 0x136443488d901fe))) (q (q (w 0xcbc19684b309c2 0x1d94188876a97fb 0x28a43058bfd0d46 0x293c29e82ab0c5e) (w 0x22ec18487928ed7 0xcbc31583099726 0xbe41924bfd8662 0x17843498cad8476)) (q (w 0x287c59087b50fea 0x18c447285a70a42 0x23bc3568bfd0c92 0x140428283e1195e) (w 0x14f41558331065a 0x32be47b8653149e 0x1ab42d3876f162d 0x1dbe3298331065a)))))) (q (q (q (q (q (w 0x277c668c44d11a9 0x18c4472876f11de 0xaac674864911b2 0x332266cca4f0a7a) (w 0x28d43ad88e50f42 0x2ff445d88ef04ae 0x32bc2598cd90c56 0x14f43b588fb0ca6)) (q (w 0xcc419782ab149e 0x23dc65088f30422 0x23623b5c0bd0182 0x1b04434845909b6) (w 0x33240de87a9155a 0x32be2b488d5003e 0x2bba66cc2570eb5 0xcc419787a1054e))) (q (q (w 0x1934577ccc90ca6 0x1e4c6654caf995e 0x22ec47082571386 0x18c42b186450c56) (w 0xcc41978caf11ca 0x116446c4caf8ca6 0x158c3224ce393e6 0x32bc2824cf18c62)) (q (w 0x2ff46714cf38872 0x2382671c8f70ca6 0xc941f0823b13da 0x1fd434982f90a0a) (w 0x23942d385211642 0xcb467188d5159a 0x194c5fe86ad0662 0x1e4c5c949ed91ee)))) (q (q (q (w 0xcbc153830899c7 0xc2647b86530662 0x209c67988ef13da 0x23dc10880bd0ed6) (w 0x27b665088f30182 0x192267cc0f70869 0x1dbc47286310612 0x23bc5fe89ed0966)) (q (w 0x3284479821119e6 0x194c3b58827017a 0x23824f6c0c111ee 0xcb467c4cf38aa6) (w 0xc146734cf9865e 0x236426d886919f7 0x1d843668aad19f2 0xcc419782570ec6))) (q (q (w 0x239267cc4b30ca6 0x277c59288d50a9a 0x33e445d862b054e 0x1d8a67eccf311de) (w 0x194c198832f04ae 0x33fe21c85048ec7 0x33f467f8cf311dd 0x3284479821113da)) (q (w 0x209c05e80c111ee 0x2fc0b742118ed6 0x183c368828f09b2 0x1dac41386450c16) (w 0x2f410888fb0c5e 0x332205ecca111e6 0x239405fcb931442 0x23542b4856711de))))) (q (q (q (q (w 0x1b6a0b7c53d08b2 0x287c4e185210ca2 0x338c198832f065a 0x236426c853d0c5e) (w 0x209c45d825702de 0x332c0d48cd282df 0x14f406a88e10db7 0x22ec12b8295017a)) (q (w 0x235205ec76b104e 0x334e2b389ed88ca 0x2e4c477856913d9 0x239466487a112f2) (w 0x19144f6c53d19a6 0x23ec05e862b0c5e 0x3043b588270422 0x1a8a05ecca111e6))) (q (q (w 0x1d9430e841b196e 0xa3c0888bee8183 0x2f400684d90182 0x110a060c1170c66) (w 0x42108c43f00ae 0x23a428283ff07ea 0x1d9418488ee8ecb 0x844307841b13e6)) (q (w 0x27ca3b2c53d0c66 0x32bc477830917fa 0x23dc329853d0eca 0x322405e80c111f6) (w 0x3b425385008183 0x237409481230552 0xd9446a801108ba 0x110420d835f009e)))) (q (q (q (w 0x1400688e90422 0x141a3b2c10d0c66 0x4a4477806f18c6 0x44577876f094e) (w 0x136c26b88fb0282 0x43400688e909b2 0x23ba3b5c47f0966 0x235405fc569017e)) (q (w 0x14f43b588dd08ba 0x25ca3b5c8f70eca 0x23ec434876f8d5a 0x23744cd84d909b6) (w 0x23545c9845d0f26 0x23942b1856711de 0x1d94259853d0ed6 0x2f4060882711ee))) (q (q (w 0x1d9623288268183 0xaa40fc476b821a 0xa4c67a86da83f3 0x209c0fc88bb04ae) (w 0x51c15e876b08ca 0x14f405e8005001a 0x159c46a80c10c52 0x117446e41f991c2)) (q (w 0x159c46a81f909b6 0x7e43b5844083f3 0x159c46a80bd06d2 0x120423f821083f3) (w 0x7e631980bd03f2 0x1dae31482bd0cfd 0xbcc14181510d09 0x189420d876b028a))))))) (q (q (q (q (q (w 0x22ec0d085850c3a 0x332c28c85150422 0x34198832b11c2 0x1dae314853d0c66) (w 0x4441b2c3650881 0x12a425281410022 0xaac4134aef801a 0x274c47d88690d82)) (q (w 0x18cc26c84db003e 0xaac4e94bfd837a 0x3394657c6331943 0x25e43b58bfd11ba) (w 0x33243d487a1155a 0x3040fc88e50a7a 0x183c32240c1817a 0x1dae380873283f3))) (q (q (w 0x4a4307804f0889 0x18cc08682ab0c96 0x3542a286da97fb 0xa9c45d825711c2) (w 0x2ff4413864d0522 0x191236dc0c1017a 0x106c0084bfd8c66 0xeac2228441079a)) (q (w 0x13402a86330706 0x334e3068bfc996f 0x14dc02a81f90889 0x1b6c472836919a6) (w 0x30631980bd0182 0x17620fcc0550889 0x306236dc51512f6 0xd84322860d16aa)))) (q (q (q (w 0x25ee31880050ace 0x30446c80bd19a2 0x2af655e8b9296ab 0x42669c6510eb5) (w 0x141c23f83cd07fe 0xafc6264ce38a02 0x51c27981f50586 0x141c671847f079a)) (q (w 0x236215fc00d0a02 0x308435142c3889a 0x338e3178c4d8d3e 0xafe46e88e9057d) (w 0x22ec670c62b19c1 0x10d447d86cd0ec6 0xfc428284b31112 0x54425388f70022))) (q (q (w 0x50416082bd0952 0xcb415f847b028e 0x2374006832f11d2 0x21a407f82c311aa) (w 0x33e441342bf91b2 0x15a42028a4f0a0a 0x14a62d385288583 0x181c59082c111de)) (q (w 0xcc4197832d04ae 0x2b6447042c18ca6 0x201c47781bd048a 0x22ec153809d13be) (w 0xb06474888b0582 0xa9c17489df0ae1 0x2de464880108ae3 0x23a416088f7188e))))) (q (q (q (q (w 0x237416188d5057e 0x2f40608b5511ca 0x15a46238ce28583 0x18bc314865f0c8a) (w 0x14f405f460789c2 0x14142028ce2817f 0x2fc322860b188e 0x23ec31784e10c0e)) (q (w 0xb0c46a82bf0582 0x239406080bd11ba 0x337c32642bf96aa 0xafc0608c8a8583) (w 0x30422f88f28183 0x181e30e8a0a857f 0x1d8e060844f11e5 0x50623f84db0281))) (q (q (w 0x282e309861d0421 0x1dae0b4876b0511 0xaf45aac6c30d05 0x5040a380110952) (w 0x23a423f84db09ae 0x2bbc2804141801a 0x23640a08a2f11d2 0xafc46e80bd0ec6)) (q (w 0xaf626d89da8283 0x22223b1c25704dd 0x276e283850107f2 0x129c65483f10021) (w 0x276e4748c9113b6 0x26941d586f50021 0x236429e810d06be 0x1d6c3e8844f0c82)))) (q (q (w 0x276c47d86530d56 0x28dc45d8257052e 0x1bc198832f11d2 0x3b24edc46311aa) (w 0x28be0948123054a 0x276c517810d1975 0x3423188d500de 0x50447b8c8d000a)) (w 0x23cc05e82bf11ba 0xbd8182 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372529668),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(15,1843257),(16,89464347826472361778020357),(22,1044949476249747589),(23,990895283188768916),(25,9002857885867424759941),(35,12027664488512367419431),(57,923348437818286213),(65,8892371098750474723463),(66,7674750854955835465861),(73,1148536114828820639),(74,314292731255246468189317730161955249549109068986220561),(78,8633904988344181579921),(83,5030552625516973389041000359534712),(92,129660319644891343849947155),(94,1269827),(95,9298280537563423629379),(101,8781690634858913120422),(142,14020102025499227160605),(147,9187325324955051303060),(153,14093889002893778731070),(155,75564874335441879278280861),(158,9224371956933029240979),(161,196819494182979),(166,1121525515468800072),(169,136349642858549),(173,8117414171977157157004),(176,703177749932507118923143110676),(177,123709488234655),(179,123709488234703),(182,26125523834744210752942738446213621525698821931025),(183,42374254149428881464713178475643330627),(216,195729982103619),(217,11544076420),(223,2150190453584585897408795909439492),(225,28317776302989068642133188939275119533581544865796),(227,12819161239),(228,15436464295),(229,15436406918),(230,126455515504774),(232,114852675792889672457035836),(233,1139539361270186146),(236,132506252402895),(237,13208364209916567396390),(238,77078097884006443725979810),(240,1612345848116297798),(245,14794766160564486242338),(252,9076766473646993891463),(260,11879620740),(263,309521885896220999690804895773),(264,1108007568553951367),(270,13208337187768912715823),(272,3088741),(284,12348547133),(291,277330607474187983474303189008),(307,12081062043),(315,1121525515468800087),(316,9002839869819446263940),(317,846777897163456660),(322,1139511872942522516),(327,1148541614467727510),(346,63140926257730425589654886358880370716),(348,129359563983575473029791770),(350,1013428127148531847),(352,1121523857074348099),(353,14361894979),(363,14314948152665208881180),(369,9335106447525364908189),(376,1148557009375109293),(378,13134550210374361710645),(379,1135011022027219100),(387,311992928758700115104102629406),(388,76171513947506102999253059),(390,1013428126947205270),(404,80273342496835),(409,887298196832829572),(410,896305396087570564),(411,950348591616016516),(412,124804368744580),(415,13422338053),(419,13423386756),(420,13691822212),(422,123709018448029),(427,12027664488512367419398),(434,999917328668999815),(437,963883583378350214),(438,1035941177416278150),(439,1035945575865442438),(451,15053020595190753755202),(453,923326993851793540),(456,932334193106534532),(459,986377388634980484),(461,119860593524899),(464,21104030014092485154287791127778426914),(469,1044947826982305928),(484,129661352860747545828704270),(523,2474681780119004701627357191184404),(527,117658348609669),(540,8892344073304956518467),(544,122060220711062),(547,1148536115969646727),(569,1044949476249747525),(577,38690312092512861198680095),(608,2576140873485644109582156943425570),(611,136353804779640),(644,13135104154777997049892),(646,1819510331262394434),(647,1884387),(660,13208440776058034995270),(662,9408961004756541432034),(663,1013430876867526815),(673,13208332683068834390054),(682,900818889641631796),(696,9335174026262209962165),(708,911162558709727164258098741325),(714,13429734148748914294828),(715,13429788193594314162225),(716,13429788191944442740780),(720,131957301805228),(721,13208337187768912887846),(730,13503584177088541343790),(738,1080995317645164718),(739,1144046262788145326),(740,1144045712428351662),(766,7707625167042290613445144036737044),(771,139102986592444),(785,1139511872942645421),(803,1121530463204991160),(806,16712007864),(807,12950091770787864870978),(819,1148555905367113890),(823,123709756727453),(833,139104060407996),(835,169328817643545),(850,140203706269886),(851,138551887888453),(863,14351864145614343290884),(864,11437553313641474023449),(865,130307229188301),(866,14647012050793696116740),(867,1022563257384520706310814203923),(868,14942159955973048942596),(869,15089733908562725355524),(870,3514711),(871,14130782489941484732476),(872,14361845785),(873,3514653),(874,3547445),(875,1337603177948004390),(877,2596428236965737314759492095311940),(878,38388006967740244951531551),(879,14352044302795457003554),(880,25942836127355921462632720756362311845709443399697),(881,14499618255385133416482),(883,3350807),(884,3449113),(885,3514649),(886,3547417),(887,2941225),(888,3416349),(889,16107118697),(890,1013430327111630998),(891,3547421),(892,26296424243130092059090964),(893,3189150858733221330172583010611119795462086660),(894,2576175538829796645141711352627231),(895,1080947483116707864),(896,3514655),(897,3547423),(898,3318049),(901,3449129),(902,3481897),(903,3547433),(904,126035017979635242799349786),(905,307042983687519092713074475052),(906,117659824365620),(907,14499618272979467206722),(908,77078097884015242771832994),(909,15089914065743839068194),(910,1396185707433099302),(912,2531625),(913,3449141),(916,943342954769967026144683524116),(917,1135039057157390385),(919,9408852910115656376372),(922,314474553079782138636379930655),(923,8892371098750475092104),(924,14942340130748496445506),(925,9408852908466388934708),(926,1787985133870800962),(927,126035128889807458127323172),(929,968387732626989206),(930,3252551),(932,3318087),(933,129202415255684),(936,1085497266528518319),(937,3481929),(938,1080973871395962929),(940,1837524729771876418),(941,1878068121400131634),(942,314474553079800153584981114928),(943,1896082519909613618),(944,1945622115810689074),(945,1387141674337476628),(946,10201145411),(947,3416405),(948,1139548161053663293),(949,232751467802116052264348237846),(950,3514709),(951,14093884498193834295327),(953,905324690708570245),(955,89464348029144242762154022),(957,3137895),(958,104465954103463),(959,139650057355321),(961,80273342496803),(963,21269940112270350741262677988163846176),(964,3514721),(965,80273342496875),(966,80273342496868),(967,900800198816596040),(968,1134987379439861884),(970,131951059828785),(971,136905640345657),(972,3481957),(973,1607835650009628692),(975,38388006967745191814332452),(977,3449191),(978,9076838540037124833391),(982,2271899778577775274351287710793772),(984,13540387581146570522690),(985,1143994578694602878),(989,8633904985596073623711),(990,109963243085876),(992,314474553079809160784370073648),(993,1080944183911415920),(994,963850593599782998),(995,1035908187637710950),(996,684627416702812184),(997,1008886589873487968),(998,810728206269186100),(1001,3121529),(1002,657604719426961424),(1005,881506399244266231986234236948),(1006,13134568226422339960885),(1008,16644472889),(1009,13422764137),(1014,9187564044322737938484),(1015,2150098842092411620113824656441348),(1025,419245489656327940694835022079389685940230),(1028,9002839869819446263945),(1044,1117012568181407864),(1058,38690238422648848235561013),(1061,1724912745901867030),(1077,711649014467035166),(1092,9408893443614701092999),(1094,9335178535360402260172),(1118,4722911475603188654100),(1131,3969674219586581375372662935562599130225475618),(1133,8486403092793753395252),(1135,8855473082259450224692),(1137,1080962874736451636),(1139,1080990362527146085),(1141,89767464981835224367890480),(1142,11400641839687277518884),(1144,1108003719927611415),(1146,5172623587369781914494649096257638),(1148,1116979577059745815),(1150,140200082014383),(1205,123159664599136),(1206,15034138745),(1207,77078245480483081605071047),(1208,14093889002893778599998),(1209,14093889002893778599967),(1210,1148546560659128482),(1211,93701159967618915289726998),(1212,3416421),(1213,136904701452423),(1214,1098977826827378841),(1215,1148536116574019782),(1216,3383607),(1217,1720444885033295903),(1218,3416445),(1219,3456788386828252150479423416235798232454709252),(1220,115457138711704186299146302),(1221,140203706269907),(1222,66498963570875804693971084),(1223,945879886487989155487499616278),(1224,15643401961846073491485),(1225,1396149973103845398),(1226,11437373172956122226719),(1227,1148539965200285846),(1228,139651399532631),(1229,3383679),(1230,3137917),(1231,38690312263664490445709341),(1232,316951038063930512276495761439),(1233,131954818097257),(1234,1013428127551529110),(1235,3121521),(1236,2596457951153642117196160751599696),(1237,93089501971846011145134105),(1238,1139548161390248156),(1239,2576138397908276708165766120521750),(1240,134702322122872),(1241,1053947327709200543),(1242,13208364209916567396422),(1243,3137913),(1244,1148557009576755388),(1245,2531613),(1246,9187577528179961495624),(1247,1085491220154384585),(1248,140204712886453),(1249,1860053722890649650),(1250,139104933036264),(1251,64987179143083960426365063),(1252,76171551115762207072157726),(1253,2548021),(1254,4464391318154217029652),(1255,1387175209240657940),(1256,1040449725517078678),(1257,139104933036216),(1258,3449173),(1259,9076811512392851906710),(1260,1148557009576886460),(1262,21270224108100203956898675779640795228),(1263,136905372541112),(1264,9113790554088039424148),(1265,139651399532613),(1266,132506252443849),(1267,136905774579798),(1268,115759370103549751624073264),(1269,3023207),(1270,1135044010931937305),(1271,136905640345652),(1272,2150158270771006118241827568320546),(1273,136905573982392),(1274,9002911929058858811464),(1275,139104663568436),(1276,1103491867922202676),(1277,7933005284632488460420),(1278,1108020212937572502),(1279,860283745827127432),(1280,132503500660909),(1281,626471412987466033258678304930),(1282,1053947328648847525),(1283,3416373),(1284,1116972980930379896),(1285,138003609215111),(1286,1139543210634739869),(1287,27807765985089115623145501),(1288,8892384589207250944159),(1289,101165338640517),(1290,1134990675491397656),(1291,139102986403949),(1292,3449209),(1293,8302021239698682462343),(1294,136905574113481),(1295,3383655),(1296,2941285),(1297,14093889002891698200638),(1298,13171443699621292458022),(1299,14905446625006743552034),(1300,140204444647608),(1301,707149264204226696),(1302,140202833739935),(1303,5756073284213538881668),(1304,314474553079809160784839688240),(1305,1053966021823094981),(1306,136905372786872),(1307,99516339658888),(1308,968358042658701342),(1309,689133764974657566),(1310,139100570386589),(1311,1040445326731427912),(1312,41543425797410182436457300083856261254),(1313,3121461),(1314,846777897163235461),(1315,11400664367032471093308),(1316,905307647808536721),(1317,871548476862227120910103715857),(1318,905324690440110225),(1319,16712007833),(1320,1121523864926076952),(1321,75264709141079201391853665),(1322,138551887888481),(1323,109963243167796),(1324,16643924073),(1325,109961364119576),(1326,14020102025499227463740),(1327,1387141674337476644),(1328,11400556242703296544804),(1329,12080414777),(1330,11474298200046573240342),(1331,2596457951152867128736492856688676),(1332,1148557009711120606),(1333,3449143),(1334,3137847),(1335,316951037953259041289195110438),(1336,684626313096658953),(1337,262468376417292007190525165572),(1338,2150098843603384418178676142686212),(1339,1098981675722277045),(1340,1139531116677685405),(1341,1396149973103845414),(1342,89464680070537569534083110),(1343,136905708339381),(1344,316951037953259037990257475615),(1345,38388006895662857221095455),(1346,136905574121703),(1347,13134536697924534435893),(1348,11879637126),(1349,139652339056665),(1350,11678310534),(1351,12752126013),(1352,1085498367650955437),(1353,117659825012788),(1354,76171219038350535755956428),(1355,8633904985595402510493),(1356,98966515687445),(1357,9408924973760431661218),(1358,1144052852475240561),(1359,963839047318216790),(1360,117653515968549),(1361,93095183704130351977086996),(1362,12617900199),(1363,76171219038350535755694252),(1364,1080973870121197640),(1365,76473561092628550025388180),(1366,3547447),(1367,169328347742233),(1368,14610298719827390726178),(1369,1396170314471637030),(1370,16106987593),(1371,14610298737421724516418),(1372,1053946228801650850),(1373,3481969),(1374,1481822823454146627),(1375,2924841),(1376,136905640345637),(1377,11363446580124630417433),(1378,900799097895395409),(1379,8117414155483744444549),(1380,11437260579665694941209),(1381,14093889002891697963059),(1382,1121530463137636536),(1383,1387139475112747033),(1384,1148557009711120574),(1385,1396146674367512598),(1386,7379508339545664528436),(1387,1080950780511256639),(1388,38388006967746293204910118),(1389,89464237222579010938388488),(1390,7708078259142072883400009153159188),(1391,1059715363866613566029454286868),(1392,1134992876326625373),(1393,7674534665130284777605),(1394,1085496165540438178),(1395,2548009),(1396,114852675792889672457035868),(1397,38388006895662857422422047),(1398,114852675792889672456642605),(1400,1121531562716209305),(1401,13245334262555112423455),(1402,314474553079800153585719427120),(1403,316951037953344634974104174639),(1404,76473561155678944808575138),(1405,13171443673779413499940),(1406,139651399532569),(1407,2924855),(1408,8117414170329366110356),(1409,1032480683002407281767987511332),(1410,1020101282609616534361581486133),(1411,1085498367650930864),(1412,38388006967746293205008422),(1413,136905707946165),(1414,37783433323419794349195284),(1415,8633932011592488337553),(1416,9408893423271118389393),(1417,131957301944485),(1418,76473671881207970910372021),(1419,115457138711704186299146334),(1420,8301940165559205372040),(1421,17613853160286055090968586459025743899),(1422,115759370103550851135701040),(1423,74961887331801345591640200),(1424,3481959),(1425,16644923449),(1426,1121530463808970936),(1427,1080995314960629904),(1428,136903627571381),(1429,3121509),(1430,136347495505989),(1431,9076811512392852299974),(1432,1148557009710989502),(1433,1108009218089869510),(1434,1108003719121911955),(1435,77077654936947802003226772),(1436,109960826658825),(1437,103915996954748),(1438,1053946228331790493),(1439,9408965512753745215647),(1440,1139539360934699170),(1441,1053944579265675409),(1442,14647012050794166018052),(1443,13208440776058102145125),(1444,2596428236965737314760591606677542),(1445,828754150925975687),(1446,123314603042287727034376258),(1447,9002839869819446304901),(1448,1130538760830238870),(1449,1612349146718330981),(1450,1139534415548489916),(1451,314474553079782138636850036784),(1452,1333122668064800803),(1453,2515288693821595319438654726225964),(1454,2596457951153642108186761668198448),(1455,132503903338671),(1456,1396149973103616019),(1457,13909313436727795548168),(1458,98966247514136),(1459,136352864600151),(1460,114852565098909483380998204),(1461,1148557008100319422),(1462,1148557009576493165),(1463,15643410979491829563423),(1464,77078171589914098054824056),(1465,140204712845471),(1466,887303695062114436),(1467,123709823754441),(1468,139103322087625),(1469,3449189),(1470,9408979025752925774012),(1471,1148536116574019785),(1472,9150589481488032718968),(1473,1396183508611170342),(1474,1396146674166054919),(1475,1144034165945630846),(1476,108203546837467972772864070),(1477,115457138711704185023717407),(1478,195720318353443),(1479,7932996253789706584092),(1480,11437260579666500247577),(1481,1603420013393150019),(1482,14020102025499227553889),(1483,14020102025497213894715),(1484,14020102025497213886493),(1485,9408965508355497582782),(1486,14093889002893576904751),(1487,115463853331053361156726831),(1488,1040453574143393993),(1489,1603340298196131876),(1490,13208337187766832357414),(1491,11437233554770134163494),(1492,1333122668064694280),(1493,13208337187768711176199),(1494,1144011620587798544),(1495,9408924972660920287408),(1496,13134568226422474448964),(1497,89464347903043452189048857),(1498,1139531664151838868),(1499,1720445434923409502),(1500,1148550411634589886),(1501,8781695141208057897161),(1502,9408924972110828986569),(1503,114852675792889671651303469),(1504,9335165024558030192821),(1505,1053962173398220900),(1506,118207567093831),(1507,118210788319255),(1508,118203875909655),(1509,14093889002892771704891),(1510,11437233554769395834905),(1511,3088743),(1512,9408979022454189424813),(1513,579421832775745762476176982148),(1514,981902380337037398),(1515,9335169515514481582200),(1516,13245338775502132592702),(1517,77078097884013042943230114),(1518,13245230650074251706376),(1519,7708197100478522779962659396091940),(1520,31435871794160492228149256),(1521,10920940922625908310024),(1522,196819494412367),(1523,631423777865834852740958331042),(1524,8560329699926614810760),(1525,8892371093253386739848),(1526,9150670547930928717944),(1527,631423777164772997999048720530),(1528,2941239),(1529,1616826354844975142),(1530,122408425186410819356295234),(1531,119688342092277903713206338),(1532,3837377668281104883720),(1533,1108003719926571031),(1534,136905574121687),(1535,3800484181233197514760),(1536,129659360333134167904780296),(1537,135255702618238),(1538,1098981675520925859),(1539,1135033556780458077),(1540,77078356138430072796651682),(1541,9261364504478491115668),(1542,77077655117112678356000930),(1543,828761848245624980),(1544,136905708437685),(1545,8855419053362740494448),(1546,1040453574143320214),(1547,1121499673456427141),(1548,1044945627757215876),(1549,9076843046387410583686),(1550,34155954888294507382710280),(1551,1044949476451098822),(1552,1080995317645164735),(1553,631425893670513640128258957518),(1554,1616826354844876822),(1555,578539513939261528579314180530980699021410),(1556,968389929234120836),(1557,7674764379501364314244),(1558,14093889002893778731102),(1559,9408965512754818957487),(1560,140204444647656),(1561,1044949476249239623),(1562,16712007861),(1563,963857187447447575),(1564,1144046262788169902),(1565,9335174031760774594741),(1566,9408947483511157833926),(1567,77078097884011393944461510),(1568,1076488417469587590),(1569,981886983952621719),(1570,123709957988553),(1571,123708951306399),(1572,314474553079800153585719410768),(1573,1724945734069534770),(1574,77078245480486929828659406),(1575,1035950524204638342),(1576,828761847507255429),(1577,905324692319182981),(1578,60453080193284288952844432),(1579,128453091209504457470115888),(1580,1932094823180304404),(1581,631424986976117399559463297158),(1582,1035941177416278153),(1583,609136020865038158979241525385),(1584,9076811512392851906713),(1585,596757829398017481108954349705),(1586,63475626843488841006393312808362819646),(1587,828746454008995973),(1588,911162558709718157058575302673),(1589,63778253305456582278062212),(1590,74357535057427424991166601),(1591,75264118741668453634171014),(1592,828749752879349895),(1593,828749752879423623),(1594,115457138711699237825658942),(1595,77077913385021817138618530),(1596,101165338624135),(1597,77077655076559389176619165),(1598,85839452097665674579779604),(1599,13245338775502938030142),(1600,13134590746619634556964),(1601,132506252460233),(1602,170428463513635),(1603,3088695),(1604,15032934425),(1606,10201538627),(1607,136901613346868),(1608,15101288603),(1609,13422567491),(1610,316949224048065842721134772280),(1611,38690238458684245075845176),(1612,1085491219280756803),(1613,74357719601440902302261449),(1614,1148555360108077278),(1615,544759511306613043529272934533),(1616,139104933036185),(1617,1148550411231813822),(1618,1013430876867518665),(1619,140202833797328),(1621,8634058124478225891395),(1622,12348547121),(1623,139104932782233),(1624,1121524413809606723),(1625,2924853),(1626,981888634763567250),(1627,616564870284824467341808296071),(1628,123709488226505),(1630,1121498022309027892),(1631,15033376835),(1632,1040449725517054102),(1633,11363464596172608782365),(1634,139104060407965),(1635,13422764099),(1636,196819561537603),(1637,1603338648727085109),(1638,8117414155484080029829),(1639,123709957988497),(1640,13422485571),(1641,1878139039900123186),(1642,1108003719927685270),(1643,136899466543252),(1644,1878068121400131637),(1645,1148554810553671881),(1646,302086991293749620346058063892),(1648,1121499673456427156),(1649,77078245493997728710770894),(1650,10201342019),(1651,1396149972902338585),(1652,136905573982361),(1653,1400686560898859058),(1654,196828017008707),(1655,936859236700299369),(1656,136905574195431),(1659,84122706968597),(1660,68010305173205642186760217),(1661,1396185707030241305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755172,get4 s2755172 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755172 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x320a060c3f909fd 0x1aac47788fb09b2 0x4421c41418d6e 0x98c20e80c4857f) (w 0x235221cc10701be 0x424edc46313ca 0x32aa50dc9a51436 0x23a415f4aef8022)) (q (w 0x322e1d682bf87ea 0x236443480ff0869 0xcbc19681d909be 0x23a45774ca98966) (w 0x314c21c838a95df 0x235446c82a50106 0x119c231844f104e 0x32a428244399116))) (q (q (w 0x3262654cc8b15de 0x326623a850508c6 0x239446a85650bdd 0x145466484570b0a) (w 0xf644bc8b2111b2 0x2bbc3b8877503b2 0x155c198832b1952 0x115e64c8c8b0a0a)) (q (w 0x504645c7cf0c81 0x332446a88d9143e 0x23dc4728463089e 0x2f422b84a50872) (w 0x23842ab829b13b6 0xd9608683648283 0x190221cc3f906fd 0x137c27f4457979e)))) (q (q (q (w 0x30644e8856c93b7 0xd7c646806f021a 0x326601a81410c76 0x326419480df1919) (w 0x10e450d4c99806a 0xca4037810d06be 0x10e647480e701be 0x286e23388271932)) (q (w 0x32661da83b30cf9 0x10e450d83490c3a 0x39c316844f11b2 0x1e6a21cc467104e) (w 0x10e447b8b930936 0x119c41380e51092 0x153c195832f018e 0x10e60a088ef11c2))) (q (q (w 0xa123cdc6b7192d 0xa6c3cd88f7054a 0x23840a088ef1116 0x5066638c8d0872) (w 0x10e626884d715dd 0x1e6e26986650909 0x286e1e683cf0d49 0x323626f84d515dd)) (q (w 0x2124507c2d3141d 0x129425388f7192f 0x59c5774cab890e 0x283c42484a102cf) (w 0x121c22788d911ee 0x32ee12b82971956 0x32ac65d849f02cd 0xa5c12b844f11b2))))) (q (q (q (q (w 0x118c1f888d482cf 0x32ee1d6849f15de 0x21241f884a115dd 0x121c2318a0f11aa) (w 0x59c65d88f7075a 0xa220b3c29704ae 0x3bc3968cbb860a 0x3184221875b10d2)) (q (w 0x121447d86130ca2 0xcc4197841b0f36 0x59c14b8257017a 0x113c46c81411176) (w 0x2bba663c467104e 0x22ec0b38cc7194a 0x236423188d50282 0x113c46c8439089e))) (q (q (w 0x337e03a837e998f 0x118c46a8b77198d 0x5060a088bb02ce 0xdf4319806f06dd) (w 0x239405f8af1070a 0x59e31582a9159a 0x23dc12b801f141d 0x27cc16188d4941f)) (q (w 0x22ec31582a902ce 0x129c1d98849141e 0x141c1c48487094a 0x2bc6252850682cf) (w 0x33e447d84d90da1 0x2bc465584fd11ee 0x59c4138257052a 0x27ca368c14111e6)))) (q (q (q (w 0x114446c8b77854e 0x158c67688d49957 0x18ac6554cc78ad2 0x59c41386d11176) (w 0xb0a0b3c14111e6 0x23540b385050872 0x23cc66488e50ace 0x1b4629e8a1f0282)) (q (w 0x18c447d852911c9 0x14a6198832d0c5e 0x32ae50f853f1991 0x325e24384a1192d) (w 0x14b42e08aef0f36 0x23ec32989c28f37 0x95c65588e50f36 0x18a445d88f711c2))) (q (q (w 0x1914306860f0c56 0x1b4432682910a52 0x2f4198832f143e 0x1b460b3814111e6) (w 0x18c432286290361 0x23820d8c14111e6 0x1e6e3148b930a7e 0x23943cd85290c89)) (q (w 0x23cc36887930362 0x3dc41345298282 0x2ab40de828b0556 0xa4412b85290f52) (w 0x191431988d90c9a 0x23940a088f30f36 0x323c36887930362 0x6c60a088f30c9a)))))) (q (q (q (q (q (w 0x2f3432f8b3f10d1 0xbe4155882702de 0x33243d48aad14f6 0x95c148862f037a) (w 0x1e6c51482a71176 0x1b440d8853d0f26 0x5be47d814111e6 0x21a407b816311b1)) (q (w 0xa2c1558305104e 0x23cc12b81bd14f6 0x14843d48aad0282 0x6c429e816f0b4e) (w 0x323c1488331065a 0x1412294c14111e6 0x6f45b78869191a 0x14a44f988d9065a))) (q (q (w 0x5bc2d385211642 0x23cc198832d0f36 0x1b443c981670282 0x1d920b7c1b10a7a) (w 0x22ec31586490552 0x159c46a88e1150e 0x6c40b788e50c62 0xcc419586d10f26)) (q (w 0x21a20b7c14111e6 0x12cc26a8699060a 0x1d7c3f98c9709fa 0x16dc57788fb0ca6) (w 0x2a5412b85a50b72 0x18ac31488bb11ee 0x28d42b186450522 0xcc419788e90c62)))) (q (q (q (w 0x3fc53289948363 0x14a647d8869060a 0xcbc19684d309aa 0x137429446d18966) (w 0xcb43688aef09be 0x10e446c84b3065e 0x59c2828291191e 0x32a2294c14111e6)) (q (w 0x21a4282850709aa 0x28a446c88fb16de 0x2a1c45d862b13e6 0x1e9c59089790d9a) (w 0x23840a181bd0f42 0x239429489df11aa 0xcb40b788ef0362 0x50447983310656))) (q (q (w 0x106c108416782ce 0x19245078cbc82df 0x6c624384a11092 0x235423288270a02) (w 0x14a6334814111e6 0x191405fc0bf1961 0x19a40a088f30a52 0x6d429d88e48a53)) (q (w 0x1c3c50f81e50286 0x1941ba87570e9a 0x2354403855f048a 0xfdc1e783cb11de) (w 0x14a457782bf07e2 0x59c1f0832b065a 0x2af41ba4529803e 0x2354403855f00ca))))) (q (q (q (q (w 0xafc1f883f711de 0xf84195832d15de 0x27b4413475f8cd2 0x188424286450362) (w 0x19a405e85290c36 0x50447981670ebe 0x19342a483088363 0x334420280bf11de)) (q (w 0x18c447d88d911ca 0x504479862f0c66 0x325a184c66902ce 0x18ac24288bb04ae) (w 0xc240d8860b0c1e 0x50447980bd0ebe 0xb0a0d8c01f02ce 0x239429d8621087e))) (q (q (w 0x287c0f28143036a 0xdd43ab874d0e1e 0x2354403824500ca 0xfdc1e783cb11de) (w 0x127c57782bf07e2 0x7c1f0832b065a 0x140431486450a7a 0x23cc0d888f702ce)) (q (w 0x27ac2ee42c38282 0x157c12285a70286 0xfdc47788d5100e 0x161457782bf07e2) (w 0xf8405e867d090a 0x2f60a088f30c52 0x9140a1806517b9 0x23bc46a88070abe)))) (q (q (q (w 0x2bbc15f83f107ee 0x23940de80bd093e 0x185c317863111f6 0x6c447b82c30c26) (w 0x7c0b3814111e6 0x14542e688ee817b 0x1914470853d198e 0x17fc47286990c62)) (q (w 0x1fdc1468289037a 0x1b3455689791642 0x120c3bc87710eea 0x18ac07f8305086a) (w 0x135445d88fb10d2 0x236457786d109a6 0x2f42598439079a 0xcac197832d003e))) (q (q (w 0x59c0a088f30662 0x23845438c8e817b 0x2e4c4e983310656 0x287c0a188e50c62) (w 0xdd43a7874d12f2 0xcac196855f00ca 0x23541f0814111e6 0x201c1ff88ef07f2)) (q (w 0x2f60b380bd0802 0x2f446e82a919c9 0x19241748bc08283 0x25e466588bb0282) (w 0x238466480bf0f42 0x50629e856711ca 0x324a0a1c6310c91 0x50605e88dd0282))))))) (q (q (q (q (q (q (w 0x50405e82c111b9 0x59c5fe88d882cf 0x2f464441418282 0x235405f8a4e82cf) (w 0x18a40b3882708ba 0x2fe0a080bd11ba 0x14da0a0c41d13a1 0xd743198c1b196e)) (q (w 0x3bc14441678ace 0xafe04480b28363 0x110403783cd06fd 0x1bc09142c1821a) (w 0xc261b6843e8587 0x2744195c0ef0515 0x23cc05e8cbe865b 0x106c22140bd817e))) (q (q (w 0x10e62028384817f 0x13c2241c06f0251 0x136434f4529871a 0x243c22689208c2f) (w 0x110c1b48c288da3 0xd223a6c6390882 0x18d4298474f806a 0x16dc31a85388ebf)) (q (w 0xbf418189f08ecb 0x4400a87c88ee3 0x423bac8370016 0x7f23bcc3f107f2) (w 0x19f410b879b8576 0x2c60942178d02 0x1fbc137480792a2 0x18dc20d8c3c8fdf)))) (q (q (q (w 0x21261688676904f 0x1712470c1011709 0x1492472c23707ba 0x23be0cb8193069e) (w 0x146247bc5870a2d 0x6444bc88fb867a 0x1bc3c149ed832e 0x29962d38522941f)) (q (w 0x23ea54ac33b163d 0x2d6247dc1970322 0x2f3c2914abd848a 0x16145c64aef8c82) (w 0x37c0738782963f 0x2e1658187d096df 0x225a2f9c4050be5 0x227a5c9c8b709b2))) (q (q (w 0x64c1a5835d0b46 0xa941748af8979f 0x2be631688a5031e 0x226a609c6391835) (w 0x15a44554c298aae 0x148c47785a7111e 0x30f629e81970326 0x1902644c0ef0251)) (q (w 0x1745d44c8d990e 0x4400a8782991f 0x208264bc00b1927 0x32ae57c8ca988ce) (w 0x14f46558c35115d 0x22bc45285709963 0x3dc14545719956 0xa9c4f98893196f))))) (q (q (q (q (w 0x19c0f187071302 0x64c14c8571111e 0x20843168191032a 0x32c465588af15f2) (w 0x15c422a88968ae3 0x18b45e0864888ab 0x208417482a915f3 0x18b44f9445588aa)) (q (w 0x115615384551126 0x16dc5e0c63515a1 0x32c622f88969957 0x115465ec45f115d) (w 0x22ba22ac571112e 0x2f6429145718536 0x18ac15489f297b3 0x331e5368692997f))) (q (q (w 0x3326319862b1821 0x65c0ca84111385 0x14f4323889e9997 0x332c3c985171902) (w 0x191e0cb81910b0e 0x194c665ca29116d 0x1154459889b0c8e 0x191e66488930c56)) (q (w 0x1c3c6428cad16b1 0x23bc3d4801f155a 0x223c44f864d0a7a 0x191c45589df164a) (w 0x191e66488930c56 0x65c0ca84110eb5 0x191e153864691df 0x1e4c50f8c3d1995)))) (q (q (q (w 0x226c15385870a2e 0x159c2b4889f1156 0x115445981970322 0x14f466488930c56) (w 0x27b64f687a0964b 0x225c66484531125 0x114e592888f0c8e 0x191e0cb819314c9)) (q (w 0x1a42229c4531869 0x482532c653096e 0xa2c5d480ef00ba 0x6540c98aad0e1e) (w 0x114c457829b054a 0x2cdc26c8bb88243 0x1adc44b88b71156 0x1f6432084690d56))) (q (q (w 0x2dbc614829b0242 0x63c1ae8369111e 0x22cc22988af114a 0x10fa090c2a508aa) (w 0x190423486ab1726 0x158414d84551166 0xa2a592c453115e 0x2c943ec8aad11e2)) (q (w 0x22bc0ca81930536 0x303463b48f188a6 0x22dc44b88ab09b2 0x63c35586b90d6e) (w 0x22bc22a88b3114a 0x23c2592c2a508a6 0x1e0a090c1210c72 0x2744086810718a6)))))) (q (q (q (q (q (w 0x4861528121111e 0x11041d583d90021 0x9fc5b7810d00de 0x14c429b82311572) (w 0xa9431c88a5031e 0x106c31086250c1e 0x190213fc35d0242 0x226c14d8587170a)) (q (w 0x9fc29e85651156 0x2c9422988af0322 0x18944be88430936 0x115445981210c1e) (w 0x484231888e8243 0x2082090c453115e 0x114c457812108da 0x19041108b8c84ff))) (q (q (w 0x1adc44d854f0b0e 0x114c45784551166 0x208414e88ab0443 0x11b622988af0242) (w 0x1cdc19d805d17f1 0x155c44b840506fa 0x11b42b2889b08c2 0xa7413f888f06ba)) (q (w 0x114c45781211042 0x9fe22788ae8243 0x486090889308a6 0x11b644d85871719) (w 0x1cde2298467115d 0x280455c897516bd 0x1aac45b878398ee 0x63c11086411156)))) (q (q (q (w 0x150422a88b3114a 0x22bc090889f1136 0x1cdc41082a508a6 0x88622988af0536) (w 0x1c5c32a84130eb5 0x10bc19e83570e8e 0x228c4438001032a 0x25e428c8b8d0b22)) (q (w 0x115445981910fa2 0x287c2928523078a 0x15040cb82210f9e 0x22bc090889f1136) (w 0x16d2000c19308a6 0x7a432986550f62 0x161c2c888a3110e 0x22cc3e88979171a))) (q (q (w 0x149429183c508aa 0x65c11087cf143e 0x48444f889b0a82 0x23bc0c98453115e) (w 0x8843e880011126 0x226c2a7846c8003 0x6440c98bb28243 0x1adc2ae864083d3)) (q (w 0x22dc323889e8443 0x32da1e2c62f0c62 0x220c0ca8193052a 0x16dc29644538002) (w 0x227c4f6854288ab 0x15a42b1888f1136 0x11b2296c53d0326 0x14b4455853d12f2))))) (q (q (q (q (w 0xa2c02e8c888a5b 0x1c2414981e30556 0x6440ca81930a5a 0x293c29e80011106) (w 0x19b45c6452d84fe 0x220c0c8819504da 0x1cb44bc8a070002 0x23bc00088830526)) (q (w 0x293a296c52d0e5a 0x14b613f852d0a7a 0x64455789cb08a5 0x14b441080011106) (w 0x14b61638a1688a7 0xef42dac2190b41 0x1cde34183bd82ba 0x8ec18fc2c7063d))) (q (q (w 0x32145ac826d05f2 0x654556870f0daa 0x444182930322 0x22ac1e287a90f63) (w 0x192432689df0a7a 0x221e2548680878b 0x9b406c82c71086 0x220c0c8819504e2)) (q (w 0xaac1e248a38002 0x11442268821111e 0x114c459827f0c52 0xf1636a87a884ff) (w 0x1682229c3cd0a0d 0x158c22a45a1841a 0x23be2ac88fa88ab 0xcec02e834b0701)))) (q (q (q (w 0x151428c81e30a4a 0x23bc4478167113e 0x1e64322860d1136 0x1c7c3928a1f0e1a) (w 0xa441558821155e 0x64445281930c9a 0x9fc4498633032e 0x2082478c0011106)) (q (w 0x14f414882ab03d2 0x223c477879d0e1e 0x23ee478889b0ad2 0x4441829f159d) (w 0x1e7447d87b093db 0x15a444d888f11de 0x11b23d8c8f10a7a 0x18a444d88b30aa6))) (q (q (w 0x1c943cc87b11156 0x9fc5fe889291f7 0x17442914a1791f6 0x223c2b38b8d113e) (w 0x208414881e903be 0x6440c98ce90c92 0x9fc4498633032e 0x1c7c50f87b11156)) (q (w 0x23ec39287990e1a 0xc9a0f4ca170a7a 0x77c16388fb8476 0x1e74387829304da) (w 0xaac65088b308da 0x18cc0c881950326 0x1ec4455827f1126 0x14f40f480011106)))))))) (q (q (q (q (q (q (q (w 0x11b44f6882088db 0x324a0f4c8f103d2 0x229425484d1199a 0x1a0a236c27f1126) (w 0x2d544f2815d0b6a 0x118c44b888f0952 0x364163884308be 0x654138826d018e)) (q (w 0x220c0f488af0322 0x229464b45b58002 0x23c60f48cbc8f63 0x224c0ca81930659) (w 0x11ca196c60f04fe 0x227c2a08519179e 0x65c0c88405065a 0x7a4457827f1126))) (q (q (w 0x13441fc87b0865b 0xcec21f837d09ae 0x22ac2a78519179e 0x223c4788897065a) (w 0x260450f879911de 0x6442da871f0e4a 0x22bc13f8893032e 0x226c307860903d2)) (q (w 0x22bc00088830542 0x7a42b8432d83d2 0x506083814088e7 0x151c35884570c8d) (w 0x2ea222bc1e9115e 0x190402e87d90e1e 0x225c3d886bd0756 0x209c53484d909d2)))) (q (q (q (w 0x64c0ed8bcf0b4a 0x7a4457889b0a9e 0x11cc22b88b70c6e 0x2db22b8c27f1126) (w 0x25e41368b8d058e 0x15c43d487a10daa 0x6440ca8457116e 0x11cc19680011106)) (q (w 0x7a4457889b0a9e 0x191e02e81e28ae3 0xcae0ca81930655 0x110420d83cd0f61) (w 0xe0c1d5832b13a2 0xd74556870f191e 0x283a477c27f1126 0x146419d838100ea))) (q (q (w 0xd740a088ef0f3a 0x226c2a78571113e 0x224c0cb819108e6 0x15c60f488af04fe) (w 0x23be0f48469115d 0x27b60f48641115d 0x127c25283cf0f61 0x1364280869f0a0a)) (q (w 0x1ac445b86370cbe 0x1f64477889713da 0x22bc2ad827f1126 0x197c451455b83d2) (w 0x1af43588897116e 0x11b2477c1e9115e 0x110c25484d716aa 0x364309861d1086))))) (q (q (q (q (w 0x9c413f88931146 0x220c0c8826d058e 0x225a236c1950002 0x1b54195846d08d2) (w 0x7a4457855b155a 0x22ac2b8888f0542 0x444181e9115e 0x30a44574469865a)) (q (w 0x174091457183d2 0x64c398870d03c6 0x1acc44b49ed8322 0x281c3eb846d0c82) (w 0x1745d487090e1a 0xbe465588b70246 0x7a445789ed190a 0x218c2078c6088db))) (q (q (w 0x1a2c18288971386 0x32ac32088b70d66 0x1c7c50382f90fa2 0x11b40638271139a) (w 0x6440ca81930ae2 0xcb40008883032e 0x7a4457846908e6 0x11b613f88930c72)) (q (w 0x1a3445b863715a1 0x1f4429186410b4a 0x1c7c50382f9143e 0x6540c98271139a) (w 0x9fc44981970322 0x7a445780011106 0x1ec42cd89d88ae3 0x16fc2de84e303a6)))) (q (q (q (w 0x22940c78ad116d6 0x19020c7c27f1126 0x1f5c291859b8d1a 0x2ea4383870d143e) (w 0x65c0c9812300ba 0x1a2e0f488af0a96 0x1a2c45b8637031d 0x31c13f889305f2)) (q (w 0x7a4457854b0ae2 0x169458f85f0831f 0x2c845ac85230476 0x1cb439889790e1a) (w 0x227c2a5818f14f6 0x22bc0cb819308da 0xcb4000888303d2 0x228a0c7c46908e6))) (q (q (w 0x9c40cb842319a6 0x44418191140e 0x7a44578cb1032a 0x11cc0c7832b0e5a) (w 0x7a44578ca9065a 0xcec58c8896831f 0x2af428c845f1002 0x223c1ae8c8f1136)) (q (w 0x224c0cb81910ab6 0x14f40f488af04fe 0x1b543868799031e 0x11cc2da432d8e4a) (w 0x108c239832c8847 0x13a43d8432d9156 0x276434f83b909c6 0x148c16385a50d02)))))) (q (q (q (q (q (w 0x1f3c36a8a1f04da 0x6440ca81930fb2 0x14f40008883032e 0x9fc4498637031e) (w 0xbe459841938cbe 0x1c7c26c8981190a 0x190435e88ef112e 0x22bc0c7853d0326)) (q (w 0x9fc449863703d2 0xcb444f8457116e 0x23c444b41939156 0x2dfc61184d9032f) (w 0x18dc0c9860f0ad6 0x9fc4498457116e 0x227c455818f03d2 0x12945aa418f865a))) (q (q (w 0x22bc150818e8327 0x63e000888303d2 0xcb636a82c704d9 0x1ec2211c40b0a09) (w 0x14040ec84a5093e 0x9fc4498197031e 0x115e1778a0c832f 0x1294234c3ff0a0d)) (q (w 0x225c26b84d10f62 0x22cc0c7819711e2 0xdb20c7c27f1126 0x209c0b7869f0b6e) (w 0x7641ff87b10cca 0x136464186370a0a 0x1ec20cbc27f1126 0x140428384d107fe)))) (q (q (q (w 0x11b613f889303b2 0x129c42182d314cd 0x223c64184d10f62 0x194c236848708c6) (w 0x65c0ec88b70d56 0x9fc4498191032a 0x444181e9115e 0xa844788897031e)) (q (w 0x7a445780011106 0x9fe1638326832f 0x1b546478cf704e1 0x157411087d90e1e) (w 0x44418191032a 0x11cc0cb88ab031e 0x7a445784671042 0x1cb44bc81208003))) (q (q (w 0x63c0cb88ab0656 0x40f488af08e6 0x486198850c8003 0x1d620c7c3310e79) (w 0xecc3a741918662 0x65e31489d8832b 0x168a0f4c62f13a5 0x15040ed432b8a82)) (q (w 0x11b63188a528663 0x1a8a239c63313ad 0x324363450d8c5e 0x15ae2a48b468ab7) (w 0x31ba2b8c53f1711 0x197c5be45a3801a 0x1a2e15382848b6b 0x2c52346c6af14c9))))) (q (q (q (q (w 0x15d45ad46c78c12 0x1d3e31a8be68e7b 0x308a3acc3f518c5 0x15145f047b18c6e) (w 0x14d430a85389003 0x14e62a28b528a6b 0x1d6230ac38f0e9d 0xd460c474f880a)) (q (w 0x155c49a47598702 0x2ec59a48218a96 0xbd628582f49087 0x218e59c8a711055) (w 0xac405b8bab14e9 0x77c138826d043e 0x1c3c36a8a7b0516 0x40de8257155a))) (q (q (w 0x77c100826c9107 0x95c38786d51106 0x1b5c0ef4883837a 0x6f42a2821d0446) (w 0x2dc364421d8a72 0x146414580231756 0x281c4bc898104e2 0x2f412b87090e0e)) (q (w 0x6f42a281a90a16 0x6c13840238002 0x2f412b86d51106 0x195420a8760816f) (w 0xe942e885970d92 0x146428b88d7003a 0x77c01f80b70f3a 0x1b7c3d5802303c6)))) (q (q (q (w 0x14945f280bd144e 0x87428581bd0a8a 0x14e42bb81a904ae 0x29cc3b042238002) (w 0x41d287130cae 0x197420987608b2f 0x174410182230b2e 0x2dc3ce85190a2e)) (q (w 0x14e42bb8be5017a 0x14940f1803f03be 0x165e28581bd0a8a 0x1a0a2e8c1bd0515) (w 0x101c283465d876a 0x9c465985188daf 0xac415982868e27 0x220e55985228567))) (q (q (w 0x2a744b086ab12c5 0x224e49c8bc2911f 0x225e17784a90e6d 0x226e08681070f65) (w 0x227e006800501d9 0x133e38b8781099d 0x1e062d386b10bb5 0x3ee07d825f0515)) (q (w 0x492451c0e718cd 0x248a452c10701be 0x220225cc4bd0972 0x12e625c886f096e) (w 0x62e3ff818b1081 0x62c0c181870ff9 0x24245a1880a8317 0x242a3fec3e907de))))))) (q (q (q (q (q (q (w 0x1f521f5c3ef07d6 0x204c008800b002a 0x114e22985008fab 0x22ae31b84d90891) (w 0x22be1ff84a70a05 0x22ce1f884dd0a05 0x1f6a45bc311167d 0x10ac3ee48d792f2)) (q (w 0x1b544bc8b030fb6 0x1adc11087d90fa2 0x6a415085570b0e 0x1784101873c91df) (w 0x8543cd473d8bb2 0x5dc0ab81590466 0x10c081415782f2 0x11020bbc289050e))) (q (q (w 0x19023cdc04b009e 0xa5c4b988f1936e 0x275e58e8696936f 0x145c1d2858b13e1) (w 0x2cca1d2c0010a32 0xa324f6c63906ba 0x30aa506c30501fe 0x27c2507c00500da)) (q (w 0x12fe00084bf098a 0x131620083f70015 0x1bea50bc6331389 0x458d46fb8002) (w 0x256000809494a7 0xe82370c0010dc1 0x426043a18002 0x200e00088028983)))) (q (q (q (w 0x1afa0dfc001037d 0x400146bf8002 0x29960008a728007 0x1b12365c0010d95) (w 0x436446c58002 0x289e0008a268d93 0x1c6a0b6c00102d9 0x4558471b8002)) (q (w 0x1b7e00086de94cf 0x7aa371c0010dc5 0x415a41eb8002 0x27c600089f0856b) (w 0xc1a123c001048d 0x45a243078002 0x70e00081c294e3 0x1fba3b8c0010ee1))) (q (q (w 0x38c50440018002 0x1040b547ef81ba 0x11d4278404182d2 0x5ae3648a2682d3) (w 0x2f621a8c3510a49 0x29ce28585a70a7e 0x29a235fc6bf0db1 0x18c44a646d98c5e)) (q (w 0x443e54a758c5e 0x2a7649580150016 0x2ac623a83d90ee9 0x27041dc8bdb15a2) (w 0x3024174862d13b2 0xbc617888371046 0x20ec559c44f1059 0xbc455ec62f0c6e))))) (q (q (q (q (w 0x2b445588b3085e3 0x18b44ec89c10772 0x180c2914ab185d2 0x2b3e5568a1f0516) (w 0x1dd2558cabd1561 0x18dc534847509d2 0x20ec3178c10957b 0xee455e882d089e)) (q (w 0xba431689d91382 0x2c563168c10957b 0x1a6c58a844f1075 0x20ba58ccab1157a) (w 0x98c5f74b1b8896 0x2c64416827d0c4a 0x84c55e869b0d3a 0xc44174862d13b2))) (q (q (w 0x20dc4118ab112ea 0x127c22f882e8427 0x17454a88628d3b 0x1af40f28515105e) (w 0x1e845a4870f12f2 0x6f429c86ff0f52 0xf7441980af0a16 0x1dd42e083d5079e)) (q (w 0x153c10982910d3a 0x169434d8b151076 0x83410c8831157a 0xbc441c8ab112ea) (w 0x27044ec83b90b0a 0x208c41b862d05d2 0xc444ca881e815f 0x331c53d421385f2)))) (q (q (q (w 0x8660e085b30606 0x9c2178c3b30cb9 0x1a6e12b865d8352 0x12040a2469d8522) (w 0x21c05540c38186 0x314a055c0711686 0xf042ec4145854a 0x266c2d686910903)) (q (w 0x27063eb8abb0f9e 0x281c24d80d915b9 0x118c47f4a95930a 0x118c4844ab1889e) (w 0x77c38587f2957b 0x169c2a481bd0d26 0x2c2a385c6ad0ca6 0xa2256ec6310632))) (q (q (w 0x2c5612b829501ee 0x38c06e80570e95 0x14ec41b812b0252 0x21640da805d00ce) (w 0x1c3c4c88a7d03ce 0x24ac3ce8799003e 0xcf40d4845d0fba 0x25644a889090b0e)) (q (w 0x224c29e85630ace 0x2b74465864d13a6 0xe3c2bf823b0c62 0xc642c08399072a) (w 0x2b74231895495bb 0x2c76546853a9633 0x14ec12981c71499 0x2eec1ae86390aca)))))) (q (q (q (q (q (w 0x119c227883717aa 0x15fc0f88b191212 0xe641ca838f03ee 0x2b744aa83190b02) (w 0x2c6622f8a9c95bb 0x77c58fc1a91271 0x2cd60d481e6964b 0x15fc29980590a61)) (q (w 0x119c3ba4b398b02 0x2d16227891a967f 0x19fa5a3ca4518a1 0x2d4e2be85830c5a) (w 0x2574601831109dd 0x9f2277c399072a 0x192430c8b558366 0xc5c5a381f10c56))) (q (q (w 0x1bc55e4b598632 0x22943a5810d0252 0x2d644aa844f17aa 0xe641ca838f168e) (w 0x27325a3c3170632 0x31e406381bd163e 0x2b744a2831905f2 0x4aa5accb471196)) (q (w 0x17405dc1290176 0x29ec398870d03ca 0x1d2c150854b037a 0xc6417c823b16b2) (w 0x2d1c4658add128a 0x29ec57381e496b3 0x8ec02e8293037a 0x272c1384b5b8a7a)))) (q (q (q (w 0xa4c0d48b5f8512 0x4ac07780c71126 0xe3c12b8b5b0252 0x251417c8399072a) (w 0x19345a388cb15ba 0x2d6618c8b5912aa 0x2c925adc6290cfd 0x1c340de823b0a7a)) (q (w 0x95c14982890e62 0x2c925b6ca1301de 0x2db432689550a96 0x6f414487310e1a) (w 0x284c07782570526 0xc6417c823b16b2 0x2d1c4658add128a 0x6f45308270964b))) (q (q (w 0x6a4530c2570526 0x2d660de8a7a968f 0x2622564c1bd1591 0x169c51849898ca6) (w 0xe645928b3e9463 0x235a5b6c38f072a 0x1cb406a88d7940e 0x1dd417c829519ce)) (q (w 0xe3c1ca8399164a 0x2df658588ca96df 0x2554317831916de 0x2574188887916da) (w 0x251417c823b1462 0x2d6a5b7c58715ba 0x2d525adc57d0b06 0x2d6412a88cb182e))))) (q (q (q (q (w 0x7943838981050e 0xbe40f88299037a 0x354530425580c6 0x95431588cb0352) (w 0x2dbc4a882510faa 0x2c943ba83190476 0x25141c783950732 0x25545ad895915ba)) (q (w 0x25142a2831716da 0x1d2a12ac93915ba 0xc5e05d8129021a 0x1a82530c58f13e1) (w 0x18dc5a24add8c5e 0x95456e89550d42 0x492592c5830afe 0xc141464b55820e))) (q (q (w 0x42c43c8b23037a 0x6f40f24b2381de 0xd2c2b84b6d8536 0x101c4a8856d0706) (w 0x19c409890904a2 0x24e428e805d00c6 0x2db25b7cb2512ba 0x1ac46454b858a8a)) (q (w 0x9445b78951143e 0x25742a280631026 0x7c49c863b164a 0x39c5a388ca96df) (w 0x20dc0958317018e 0x151411d805d16de 0x6a413a43179272 0xb1c59d80c71196)))) (q (q (q (w 0x7dc5918321024a 0x19043558b3f003e 0x1c3450389810fae 0xc5c5c287090e0e) (w 0x8ec22f892b003e 0x2c944ae854504aa 0xe3c1ca839917aa 0x14e218bc9390c76)) (q (w 0x287c3eb8b590b36 0x77c383870d1302 0xa9446581bd0352 0xc5c1488467106e) (w 0x257449c85450476 0xb2c5134317964a 0x145c011821d040e 0x281c4bc8a1f04da))) (q (q (w 0x6a40ef87090e0e 0x232c0de825712b2 0xa4418d82a716b6 0x151428585730476) (w 0x81c11140239272 0x95c5ac826d05fa 0x1c1c50f8981140e 0x6a438489790a2e)) (q (w 0x257410ec5450a16 0x77a2cdc939164a 0x6a42cd8b23837a 0x166e49c85450476) (w 0x2f5257dcafb0a2d 0xe3c1ca83991652 0x2cfc2cd88ca967f 0x166e18b89550046))))))))) (q (q (q (q (q (q (q (q (w 0x166c59fc29316f9 0xc5c4aa86330046 0xe641ca838f17aa 0x256456c8276862f) (w 0x19342cdc4af0cfa 0x20dc324861912fa 0xe3c2c1801f0532 0x6f4315857d0732)) (q (w 0xe3c2c1859a968f 0x141a2cdc57d0732 0x2c2425889510bda 0xc841638b3b05d2) (w 0xe641c7897d0b36 0x192430c864d062e 0x7dc12a81bd0c56 0x8ec49c8b2512ba))) (q (q (w 0x256459d8b5a8b37 0x19c5ff4b6f83ee 0x166c3ba814d069e 0xe641ca838f0c9a) (w 0x2dbc56c8317168e 0x8ec0de8b2512ba 0x113c18b459b9272 0x12ba2cdc59b12aa)) (q (w 0x8740ef44af85de 0x6a40de8293168f 0x151411d859b1196 0x166e592895d1272) (w 0x6a459182910439 0x2c944ae85450476 0x2c8e49c859b0522 0x232c152845b0ee9)))) (q (q (q (w 0x166c01189551646 0xe641ca838f062e 0x159c54485328047 0x18c42c0857f12f6) (w 0x242218bc023128a 0x255418b845b88ca 0x141c495431788ce 0x178c24383e10ffa)) (q (w 0x1c3c4c287bf0ce6 0x7ec454823b0e12 0x257435686530a7a 0x160c2bf825515ba) (w 0x224c2b189510b0e 0xe3c1cc8023128a 0x1c84136459b872a 0x1ff60d4825703ce))) (q (q (w 0x1dd2454c6350d41 0xe3c1ca8399062e 0x2c8e03181e4862f 0x19ca592c56504a5) (w 0x2a325bec6530d56 0x7c4954b399672 0x15f42c189ac970b 0x1ab44e98958935b)) (q (w 0x21144654b898556 0x19244ac82c70c56 0xaac00f89d30642 0x15fc56e895d1712) (w 0x2cec5a94b898b06 0x14ca5a9c95903ee 0x113c4aa4b399672 0x2e4e2b38a4e971b))))) (q (q (q (q (w 0x251418b844f12aa 0xe541b5891b0046 0x25445c4893886d7 0x255449582ab146a) (w 0x18e4484846308ba 0xc5c12a836b06ba 0x246a12ac023128a 0xd844848369089a)) (q (w 0x956011894504aa 0x15fc29d80550251 0x95401189450b02 0x2a321b5c31700de) (w 0x194c08e439580aa 0x2d2a5c4c2c71676 0x2d144aa4b4b80aa 0x1d2a5a2c6310c72))) (q (q (w 0x5041b58b251146 0x113c231891b1212 0x2d1429881f703e2 0x8c4a282550afe) (w 0xdae18b82a50b02 0xa941b58b0b12a9 0x8c4a28b45062e 0x166c5c28a7c86d7)) (q (w 0x256449c895108ba 0xaac4e985631212 0x6d418b823b0ace 0x15fc5a285310a76) (w 0x1604011894504aa 0x2a3218bc36b1196 0x24ac5928407141e 0x2554231845f1212)))) (q (q (q (w 0x2d1429d8531062e 0x7c4011894504aa 0x16041c781f70afe 0x38c06e83348047) (w 0x2b2c14341f18246 0x1f643e78aad1336 0xc5e02b836e84ab 0xdae10282070a2d)) (q (w 0x15fc2c186370c2d 0x185e4d689588b37 0x2d1a4d6c53f1461 0x283e2a281bd0352) (w 0x1a2518c33d05e9 0x124430b40698d7e 0x122c3394617890e 0x2e9414346bf8caa))) (q (q (w 0x110253ecaad143e 0x186413e4b0b8216 0x1640fc4b258c12 0x7e62d589f080b3) (w 0x1bbe3bb86ef03b5 0x15fc31783150d41 0x2ce25a2c58316b6 0x15ac4a28b398c62)) (q (w 0x6a413a871f143e 0x20dc42c8939019e 0x2dbc15582ef1196 0x17c44a8858103ee) (w 0xa442be857f0046 0x2d144ae8b5b058e 0x28841114b4592b2 0x2ce2111c1a91902)))))) (q (q (q (q (q (w 0x16062c081f70afe 0x211416882cb0445 0x287c29c42238b0e 0x320457d85d30f26) (w 0x6a42c3850b0446 0x25140de85491272 0xa4415388cb0b02 0x8c2f88951168a)) (q (w 0x1606326857d0afe 0x9bc38f898116b1 0x8c19282f901b2 0xb1c0a1894510b2) (w 0x232c12b862905de 0x24220a1cb5b05d2 0x174e2c0856708ba 0x288612284910eb9))) (q (q (w 0x160c4ae84ef15b9 0x73c29144ef8afe 0x1fcc4bc87a31902 0x309a57acaf50fe2) (w 0x1f943f38a1f16f6 0x2d6259cc50b0fbe 0xcf417a8aff95fe 0x2d162c0853d029a)) (q (w 0xbe45a286bb0445 0x15fc2c1895d15ba 0x18ac46585d3128a 0x2b760a189590c92) (w 0x2d162c0845d0299 0x194c5a2858713b9 0x174c4a28add0d5e 0x25642c0853d0c2e)))) (q (q (q (w 0xb1c52f49dd8286 0x146c3ce86d5064e 0x25440d4833d0b0e 0x8c2b385631212) (w 0x50c4ac85810a7a 0x2b76324862b1196 0x204c5a2c0651001 0x17d419e840b0352)) (q (w 0x15f42bf8951029a 0xc92409c5810046 0x2bfc6404b478046 0x161c5a382f90352) (w 0x232c56e89451026 0x277449586490c56 0x1602409c14312b2 0x9fc584427784ee))) (q (q (w 0x246c13b81bd0046 0x18c4319895d128a 0x50c4ac88130c5e 0x174c49541439272) (w 0x20da13bc143003e 0x12bc33e45d38532 0x160c4ac862916b6 0x7c2be8399071e)) (q (w 0xa4c465438f8286 0x50c3178b3e8733 0x28c45958676895f 0x192431588cb0c2e) (w 0x53413b89450a7a 0x8c19382c71272 0x12bc4ae86af0ca6 0x50c2c0801f1256))))) (q (q (q (q (w 0x1dec2a14617871e 0x246c0de84b712e2 0x257435786170c66 0x251419282f9095e) (w 0x24ac49c814d04ee 0x16040a1801f0046 0x32fc1cc44af871e 0xe664ae862f09de)) (q (w 0x161c59c827f03a1 0x194c49c86bb0046 0x160429e83990b4e 0x24ac2578277128a) (w 0x174c1c78143003e 0x287c2b541438286 0x42c509874c84ef 0xe660358128871f))) (q (q (w 0xaac41b84611255 0x114448d44af8286 0xaac41b84af0b36 0x9b2257c14312ba) (w 0x87456d44ef8352 0xa4415388cb037a 0x251449c80670286 0x16044a8814d0ac6)) (q (w 0x174e41b814d895e 0x25643d4832d16b5 0x12bc14882230ad6 0xa9c46581a904ae) (w 0x159c22d432d8286 0x1604196894508b7 0xcb649c85d3106e 0xcb2257c05306d9)))) (q (q (q (w 0x20da196c1430556 0x5360a1814d0556 0x246c2b384591211 0x256435d892b0b36) (w 0xcb40a6831516b6 0x1604321895d0d42 0x174e0a1857f0b06 0x185e28581a911ed)) (q (w 0x25e42e989451272 0x166c48d8b150e5a 0x2d6c4ac86bb1256 0x257435082f9062a) (w 0x190c29e857f0b06 0x232c0a6832d0b02 0x16022e9c143054e 0x15ac49c445b88b6))) (q (q (w 0x1c7c50f845b128a 0x25645ad82c70d0e 0xa9c46585d30d5a 0x20dc0a6832d0286) (w 0x299a0a1c1430556 0xb1c137414d94e2 0x116e12c826c865b 0x160625d85b10d21)) (q (w 0x14622e9c6df0f55 0x13fa321c1ab0686 0x119c41b47ab880e 0x1b12409c14312aa) (w 0x19ca41bca670376 0x19d2238c65508e2 0x2c5a47bc6570596 0x23c44b849398ca6))))))) (q (q (q (q (q (q (w 0x178410185d8928b 0x2b760a18b8c93bb 0x12cc26d897310f1 0x2bfe0a189550d56) (w 0x4a4509879b0e95 0xc4c192474b9026 0x229457f874b0216 0x266c1528add1236)) (q (w 0x2d4c35586410f9e 0x204c01181fb03ee 0x1d2e0a189550d12 0x2af258ac4a91989) (w 0x1ac44a885f5080a 0x8c2be857f117a 0x1d2c465814312aa 0x2cfe3078c60957b))) (q (q (w 0xc8c33f83130c12 0x2b7448d8abd058e 0x160c58a885901b2 0x8c2be81fb03ee) (w 0x204c3a588cb0d12 0x289c5cf81e683ef 0x36c09186c900ba 0x15cc063826b019a)) (q (w 0x1c3c556881311d2 0x19043e7899b0fb2 0x21e20fdc14312aa 0x3bc0858289060a) (w 0x121c28045739026 0x191a42cc6770b07 0x9ac0fd81230376 0x1f643878813018e)))) (q (q (q (w 0x273c0a189550c82 0x95c2b986d5163e 0x232c32087d9155a 0xb2c0a189550e96) (w 0x246c57f885905a2 0x1f3c4c2899b15ba 0x1aac32986410fa2 0x1d2c46581f712b2)) (q (w 0x7c0a189551256 0x102c2fa41f79256 0x2b742cd891a83f7 0x7de49581f712ba) (w 0x15844a885f31211 0x8c2be857f0aba 0x14f4495814312aa 0x17ec291402383ee))) (q (q (w 0x9ae2d38b1703ef 0x25522b9c6090cfd 0x8e011814308be 0x78a0a1cc8d0511) (w 0x2de0d4850b016e 0x30b22bec0db0d89 0x18c0f3457f8d56 0xb640f587408b37)) (q (w 0x1594202837c83d7 0x17ce1fc880685b3 0x2c02323c06f0f21 0x1d0615280e505ce) (w 0x20fa3a5c2e9064d 0x2be412883d015e 0x270a010c01b0041 0x1d92409c57b0af2))))) (q (q (q (q (w 0x8f453347658aca 0x1d2e152874a847b 0x261a42cc65b1715 0x1a5243cc2570346) (w 0x77a465c65b0562 0x1ce409048e98402 0x90c11f8a668243 0x12642458ab68e73)) (q (w 0x8f6120823c9213 0x270a120c2cb08b5 0x9ea15bc287056e 0x12a44f2445b854a) (w 0x149e0de85269237 0x7f2495c02312e9 0x8c51941fd8046 0x255601189b292a3))) (q (q (w 0x2a9a4acc023152d 0x8c171495d8046 0x25d60118ab885c7 0x28424d9c0231679) (w 0x8c5024a118046 0x1eee01187ba940b 0x2c3a0e9c02303a5 0x8c0054a338046)) (q (w 0x2a5e0118b408017 0x280a553c0231621 0x8c5a14a038046 0x460118010956f) (w 0x222200ac0230029 0x8c38c48898046 0x2ae60118bda8e33 0x1d3a55ec023166d)))) (q (q (q (w 0x8c04e474f8046 0x2b760118ae4813b 0x2a6a3c1c0230f05 0x8c5e94a9b8046) (w 0x2bfe0118c7a95cb 0x59a10bc023042d 0x8c3bc41678046 0x131601184c48ef3)) (q (w 0x2aa0abc02302ad 0x9744e140238046 0x75438e823c8157 0x1a605e86c500d2) (w 0x2aa0eac25d056d 0x8ec0ef40ab8cae 0xade00587cc847b 0x20bc461874110a1))) (q (q (w 0xb5e36f82d68e3b 0x1dc44f882fb099d 0x18b46028a96899f 0xbbc39b46df85d2) (w 0x2c3e00a87909603 0xfe41f887790016 0x5400887c69623 0xb944954b1f8016)) (q (w 0x2cf600882b6966f 0x142c28b4b41802a 0x278630489e09687 0x2d1e40f80d510cd) (w 0x2c3e0058011161d 0x2d4e41780d51185 0x2a6440e80d91049 0x2d6e2d286a49533)))))) (q (q (q (q (q (w 0x1f2a5b7c5870a35 0x1a7a5c2c0dd01c6 0x37409243d587aa 0x5400880169717) (w 0x4d40ab4b8d8016 0x18b41748aaa82af 0x55e08281569557 0x55a5cfc5af0d25)) (q (w 0x137c5a041578026 0x16bc2ed4ba589aa 0x33406d816a9753 0x2ece26a87749757) (w 0x2f0e42e80d11075 0x34642880d1105d 0x7420bdc8e502f5 0x4245044bcf934e))) (q (q (w 0x12844144bd3820a 0xfdc200882897b3 0x134c253882897b7 0x102c2834be189ba) (w 0x2fbe26f882897cf 0x19f644686c30cf9 0x2f2a361cb9d1751 0x223632d825d1896)) (q (w 0x2e762d581c10a45 0x52530c58d14c1 0x14325d4c4a1094e 0x17ec1d24bcb8622) (w 0x300e254850097f3 0x20a25ecc4a717b1 0x258a604c4d309ba 0x7a441f4c0d9452)))) (q (q (q (w 0x1ab44854c1788a2 0x1ab44964c23921e 0x16fc4ae4c279262 0x2cf24aec9b305d6) (w 0x2d0259ec4a11752 0x20a2614c49f094a 0x31fc0ed4c3587f2 0xf8411d85e083b7)) (q (w 0x126424589f0987b 0x174e2e985949897 0x17e20bdc63502f5 0x5ec45b4c5187f6) (w 0x286c41486651922 0x1a942808505075a 0x20a20bdc31109c2 0x129c3ba4a1b89a6))) (q (q (w 0x319e270850098c7 0xc9a637c49b1039 0x293c4184c779366 0x32161f785e098f7) (w 0x322624f84a51051 0x1404623849f1051 0x2432646c90d16f2 0x20a2647c92f16f2)) (q (w 0x24ba648cc4709aa 0x323c6484c8d991a 0x3236497890d191a 0xac6158820503d5) (w 0x165a648c0d910c1 0x1c7c1a18c93943e 0x142c10e82710e26 0x325e14982570352))))) (q (q (q (q (w 0x1a243cc1a710f1 0x8740f1859717e2 0x6f412b81a9141e 0x2b9c5ac40698526) (w 0x261a573c2f903ca 0x89c5014987834e 0x221e17788869407 0x324a654c5631269)) (q (w 0x145c3ce87930e1e 0x324e12b850b0352 0x1c624dcc2ef1371 0x26040ea45e98bd2) (w 0x1a841ec8b3083ab 0x15a458947198cbe 0x278430f8a7f0cfe 0xba4555827b19c2))) (q (q (w 0x18a4412882b054e 0x187e3178ca084f7 0x2e946238c290a01 0x2aae43389e196f2) (w 0x1f6a443c629110d 0x24aa296c2750a5a 0x28f44ec8321041a 0xa9c57c420d85de)) (q (w 0x16e429a47db85d2 0x2c4e43c827095f3 0x2e9646689df117d 0x2b72655c5b90bed) (w 0x2fe209bc323026e 0x1a5c34a85af0b5a 0x156449e4bf990b2 0x32c62af895e995b)))) (q (q (q (w 0x249265bc0550a6d 0x170c5e04cbd8aae 0x24b42a789248b87 0x2c8432185969783) (w 0x1cb439889790e1a 0x331e12b81a90a16 0x332e50f899b04d5 0x2060a780810dc1)) (q (w 0xab2370c06517fd 0x24ac2e142ad84d2 0x2ed22e1c1d305da 0x443c7402f805e) (w 0x23225dac0150016 0x151c49a4bff99b2 0xd6c57c4cd19276 0x334e14b876295f3))) (q (q (w 0x7f2655c3f31955 0x15944864ce58b3a 0x16e464d4ce78ac6 0x33b66638b589937) (w 0x1a125a1c5451685 0x2402679c6610946 0x151464b4cf5943a 0x33e63db85da99ef)) (q (w 0x33f65ac8a6d18e9 0x14020fcc5a903f1 0x68c1364a1b9436 0x2b1e0718ac684db) (w 0x16d25bac03116e9 0x18cc4e945b58c52 0x2be62b28af899ff 0x24e217ac54505e9)))))))) (q (q (q (q (q (q (q (w 0x159464d49398d5a 0xcbe1978a649937 0x2db23c0c5470f01 0x15645184a658a96) (w 0x2b2614c8ac89463 0x2512507c293141d 0x14fc30b49458d56 0x8e00480228c2f)) (q (w 0x872111c2930445 0x136c1c7421d8526 0x29862ba8a60871f 0x7e25b6c293198d) (w 0x151437741f98aee 0x324e2a28c928ddf 0x165a446c2fd1119 0x152459c45978352))) (q (q (w 0x5b60c0816c9673 0xe9243cc29310f1 0x1ab44c443a59746 0x2d661498b589313) (w 0x55a54ac2d31529 0x15145b6415781ba 0x26de35589b696db 0x25722cbc2930b2d)) (q (w 0xa4c67e495d85de 0x33f63148a1c998f 0x34062b482a90c99 0x157e2af854d128d) (w 0x1a04341866319c9 0xbe45ac42e385c6 0x114c5bc8bb299cb 0x19f25d9c4a91806)))) (q (q (q (w 0x2d62330c661093e 0x325c492467d9396 0x249c32689330a7a 0x20bc50e82ab1452) (w 0x165a601c9011186 0x287c38687990c86 0x142c38f872504ae 0x305c419869d0a8a)) (q (w 0x2be2288669015e 0x165a53aca751941 0xd0c60bca1f0e1a 0x9c4389871f0e4a) (w 0x325e12b850b0352 0x29d464b861f11a5 0x7c0578a4f0a7a 0x1134228844b1806))) (q (q (w 0x187c4a040af8c52 0x114467e80af1062 0x24441558a28815f 0x113431480af1056) (w 0x10c429340af88a2 0x6f439687a10516 0x20cc67b88308863 0x10bc549882b19fa)) (q (w 0x187e057844d08a2 0x168633f85a1064d 0x311c43a83051329 0x1c7c4c08b79163e) (w 0x95c0d48cf704e2 0x7c52785690cc2 0x300c67e861f015e 0x18a422684510896))))) (q (q (q (q (w 0xc1446f89ae8cc3 0x6f42b480ff0992 0x293c433850b0a8a 0x33f433089e1118e) (w 0x112c601861f015e 0x1986314844d08a2 0x33dc65086311209 0x187c0578661117e)) (q (w 0x281c1964661889a 0x2de430984310b42 0x328415582570b4e 0x15a446289351276) (w 0x7c67e8a4f0a7a 0x18a4228844b1806 0x187c3308903089a 0x149a057c44d015e))) (q (q (w 0x30ea196c28d17e2 0x113431489011a02 0x2ba2d0c2a90896 0x13545f740af8fb6) (w 0x198602e8c328c3f 0x19fe1fc83f10015 0x159457c8a891955 0x4ac0ca837e94eb)) (q (w 0x9c40d4893c832b 0xc144ca872d140e 0x323443e801f04ae 0x259c226844b125e) (w 0xa9454b4a89815e 0x20ec4588a89119e 0x286a544c0af08a2 0x13746224a1b88a6)))) (q (q (q (w 0x323c50d8c89152f 0x2a2450dc92f121a 0x2be057844d0896 0x15aa544c4511635) (w 0x249258dc1bd184a 0x28f4493823b141e 0x36442882ab19ea 0x112c2d089331186)) (q (w 0x2a2431480af06e2 0x112c22689008b43 0x24ba2d0c5a117df 0x16862d08c038896) (w 0x24bc3178ca11511 0x4aa2d0c5a10896 0xaa44e986191012 0xc146764c258c52))) (q (q (w 0x2ecc4198b470a8a 0x20c44128a9919fa 0x2d1e00f883f1056 0x2c025d9c6311941) (w 0xa2a580c4a913ca 0x6f4034c0690202 0x33406d825716da 0x240c45f89050a8a)) (q (w 0x31c5808911120e 0x7c5d9844d08a2 0x406228844d168e 0x2ece42680d9117d) (w 0x2152619cc9111a5 0x214a61dc8c701b2 0x323e4628c8d81b2 0x1a264bc2ab13bd)))))) (q (q (q (q (q (w 0x36c12b8b6d10ae 0x113422880d9019a 0x14e2034c545037a 0x237c4f0886715e6) (w 0x30ec0de8c9700d2 0x18a42268bb3143a 0x2d1c0808c33191e 0x11442d0801f015e)) (q (w 0x197c4434069889a 0x4046508a988203 0x2bc2d080690c5e 0x9a4612827a80d3) (w 0x113422880c700d2 0x2c044864069815e 0x233c06c885d089a 0x1a42d080af018e))) (q (q (w 0xbcc254802e8203 0x4042d080af018e 0x9ee15286de805f 0x1a40178bc30202) (w 0x18a4618402f815e 0x222400a82b680d3 0x152c49340af89a6 0x127c26a85008203)) (q (w 0xbce1f889da856f 0x1a022d0c8e719a1 0x201a340c61b0c1a 0x113c017488789a6) (w 0x276e2ac88c491cf 0x6a450389790a59 0x154c46b8cf88a5b 0xb8c125832293c3)))) (q (q (q (w 0x155c46b42e385de 0x2c061e680b095e7 0x280e1908a03064d 0x289a5a3c22703f9) (w 0x9ba167c2c9059e 0x2de43ba4c2584b2 0x32ae1778a029867 0x2ad448585531205)) (q (w 0x334617c8994956b 0x29ea09ec13d0029 0x16a67ac303036e 0xd9e1b3853b07ba) (w 0xf76122806503c9 0x1b2204cc0990159 0x32616780c901ae 0x20fa167c25709dd))) (q (q (w 0x1ad44694cf98556 0x173457d4d01919a 0x173628581a90dde 0x1bbe4af86b512cd) (w 0x1bbc35986bd12c5 0x197406b85968d7b 0x1cc4503870d1642 0x35e14982570e5a)) (q (w 0x1bbe0f681ef0625 0x1c3c36a80210cb9 0x6a46498b430f3a 0x324e0de82570a8a) (w 0x95c649876909dd 0x324c2eb85cc8ed3 0x2fc429c45cd837a 0x340e2698c9c8baf))))) (q (q (q (q (w 0x24122a1c1bd0a85 0x157e2af890b0a92 0x2da58dc3051635 0x173205bc70f037a) (w 0x1da22e6c5530526 0x2e8c05b467d8cfa 0x73c19847698352 0x1e042d381cf9686)) (q (w 0x1f3c50f87d112f2 0xdfa198c7d71576 0x6f4665478180ee 0x301660288849997) (w 0x19725dbcbb712b5 0xffc3ba4d05818e 0xfcc1fd800a9a0f 0x221e26e88869a13))) (q (q (w 0x25022cdc2450b35 0x2d92685c94d1926 0x288c5fc4b658532 0x196c17e86949447) (w 0x343626c843e97f3 0x2bba3e9c7d30c81 0x15de2bc85770a96 0xcca577c60f087d)) (q (w 0x159c2984d0f805a 0x20de0db88369a23 0x176a098c1310e21 0x76a388c5870aa6) (w 0x19e20e0c3030382 0x36424d826f1486 0xb6c56e41db85a6 0x280450887bb05b7)))) (q (q (q (w 0x2bfe2708afe8f77 0x146a3bec22d0ef9 0x127c2804d138aa6 0x345e233882c9a2b) (w 0x20aa68cc21106d9 0x34762338d1b88c6 0x16762ce82ed0d05 0x247a68fc8e71181)) (q (w 0xd6421f402f805e 0x348e232890c9a43 0xcf45d84d2588ce 0x348626b8d209a4f) (w 0xb1c0e9821b0101 0x24345f685069a53 0x24f452c855912be 0xccc57282d89a57))) (q (q (w 0x540058807163e 0x152c5bc8d2d8022 0x239c44a4d2f8aba 0x247c2ab89149a63) (w 0x34d64738bd49a67 0x34de076807b0255 0x14ea69cc77d0729 0x18e421f8d3b8c42)) (q (w 0x34fe67b893c9a7b 0x35064b388cf1292 0x6f43208c8714f5 0x241435883051a87) (w 0x22fc488890b10da 0x10fa6a2c55f08c6 0x18dc5344d478c42 0x35066a28d409a93))))))) (q (q (q (w 0x6a44004d4b818e 0x353e6a288ce9a9b 0x323c61d833d1a9a 0x4ac02e8d411766) (w 0x34e469e8d491a96 0x135c28283cb079e 0x41c69b800b03b2 0x33fc62a810b021a)) (q (w 0x127c25484a5003e 0x1e3406c8cf69877 0x1f3400b87c71136 0xdb244dc107021a) (w 0x2ed262ac3cb0022 0x32266448d3788c6 0x205a69cc49f094a 0x157c6a2895f07ba))) (w 0xf746a2890c87bb 0x6f414587310e1a 0x3dd84ae 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,419245489656327940694835022079388746301444),(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(15,1843257),(16,10920940896786176974853),(17,6862968002277859770501),(22,1044949476249747589),(23,139104865665144),(25,9002857885867424759941),(32,86441664369572614550798343),(35,12027664488512367419431),(44,1108003719927357575),(52,140204713124072),(57,923348437818286213),(64,3166850113202627106908418604445470220431294481),(65,8892371098750474723463),(66,7674750854955835465861),(73,1148536114828820639),(74,38365811920806453636391324482660539411576364630033),(76,7674561686727914750087),(78,828761848111423633),(83,5030552625516973389041000359534712),(85,1860055372158091323),(87,77077323039681759478710324),(91,1072164276793173001993076539445),(92,129660319644891343849947155),(93,101165338615944),(94,67),(95,1108007568822427798),(96,1013431976714674377),(97,116010960257179),(100,262463237855265752723526688774),(101,8781690634858913120422),(104,1008892088639291413),(107,1400676115739484189),(125,1396163716999069715),(128,1035951067718557792),(142,14020102025499227160605),(144,262474119626695511910847709250),(147,9187325324955051303060),(152,1032478867289171909012273487901),(153,14093889002893778731070),(155,619042864433931441464321237149),(158,75566055071188231870718099),(160,1040449724912705683),(161,38690090808142421167587350),(162,110513066549381),(166,262463237744553761984097738756),(169,136349642858549),(171,8191345248066774179987),(173,8117414171977157157004),(176,703177749932507118923143110676),(177,123709488234655),(179,1121523315976626377),(180,9371954918371362455710),(181,262463237744553761983627837444),(182,389300641935232441916208542080267184160785),(183,1108007568822427783),(187,6288235297788053273065227989221394),(189,9408956502255955337336),(197,711654512695975969),(199,218259904036963),(200,224307217989731),(201,139103322087612),(202,66800826284575314177892488),(203,1148557009912430780),(216,1396198901773959218),(217,11544076420),(223,262474420603587145679784525828),(224,316951037953331121976131756079),(225,3456759802610970293229149040438857364335116292),(227,12819161239),(228,15436464295),(229,15436406918),(230,126455515504774),(231,886472666990885500001584980017),(232,114852675792889672457035836),(233,139100905914530),(234,15237452002731508564006),(236,132506252402895),(237,37783433354930696478933021),(238,77078097884006443725979810),(240,1612345848116297798),(244,140204713124024),(245,37480611392548597035008028),(248,60150036978056947540492422),(251,13208422760010325221414),(252,279808000370424893023302664236),(253,8892402629996791070865),(254,102266259734690),(260,11879620740),(262,9408979022450364006557),(263,309521885896220999690804895773),(264,1108007568553951367),(265,767599900425277034180267909144),(267,76473782561661418252648610),(268,38690312250158638963269679),(270,1337638915230441525),(272,1693422187489140792),(273,4722929494952386535477),(284,12348547133),(286,10921269685948462186532),(288,11363757331797856657444),(291,33853833920188962826453008),(298,113945981437170503245037606),(307,12081062043),(309,7748766872353378643851472991404070),(310,11363464596172608782381),(315,1860056472676524133),(316,9002839869819446263940),(317,16980025497),(319,12349472829),(322,1139511872942522516),(327,1148541614467727510),(342,136351858229301),(344,37480611401557445557133340),(345,1396149423549382694),(346,7707632599820608592487168744980508),(347,139103322202271),(348,129359563983575473029791770),(350,1013428127148531847),(351,7674768869354344947848),(352,64987400661665223802036359),(353,905307647808536711),(359,1387164214594306101),(363,32038784983802034472189980),(364,8892371098750475092164),(365,1085471426193268898),(369,76473561187221734788710557),(376,139101979844796),(377,1013430876330598559),(378,1603338098971279413),(379,1135011022027219100),(387,38085074311364760144543774),(388,609136020754357694537387278470),(390,1013428126947205270),(395,1035945575865442455),(399,104465954111549),(404,80273342496835),(405,13208413748962578186278),(406,272378244514438206083052126230),(407,3911083585281550499844),(408,113945944516671206509568101),(409,887298196832829572),(410,896305396087570564),(411,950348591616016516),(412,124804368744580),(415,13422338053),(419,13423386756),(420,13691822212),(422,123709018448029),(424,108202698242201285311119367),(427,12027664488512367419398),(434,999917328669024391),(435,609136323133350497794323972231),(437,13134550210374361653293),(438,1035941177416278150),(439,1035945575865442438),(451,15053020595190753755202),(453,923326993851793540),(455,69823768085953089964859545),(456,932334193106534532),(458,11678310551),(459,986377388634980484),(460,828746454143213703),(461,119860593524899),(464,2576175538829649066685521377902640),(466,484580867950477526198262923972349360717860),(469,1044947826982305928),(478,8855504629451168391316),(482,2941237),(484,129661352860747545828704270),(490,9408965512753544028359),(494,2832532240202880032917531165403104441209888790),(501,1080973868241920017),(523,2474681780119004701627357191184404),(527,117658348609669),(529,132506252460177),(536,125732343992048642205089842),(540,8892375602350102446216),(544,122060220711062),(547,1148536115969646727),(553,15101296847),(554,1148554810352263394),(555,139104395829405),(557,846776246755074196),(564,132506252443853),(566,9187550532977523703905),(568,14020102025498287923291),(569,9187491976835109216406),(576,911162558709727166457323446351),(577,905324690440110215),(599,1035941177416278159),(604,1144031963700273247),(607,2576128491667288936085707345477676),(608,314470321470415540720478142508),(610,1013429776952729733),(611,136353804779640),(615,17614218290707897049534109230584676396),(631,11363649245956555579442),(644,13135104154777997049892),(646,1148555360644874430),(647,1884387),(659,1612349146718330950),(660,9371954918370355814558),(662,1032518465439133596883714744340),(663,1013430876867526815),(666,1071984270166769830),(668,196819964190821),(673,1612345298226176073),(682,900818889641631796),(685,124824616379946375282081811),(687,131956832010345),(693,1612358493171146853),(696,13208440776058035019846),(697,1139548161256030396),(699,4722911477255341801510),(702,14647012061239258005510),(703,14093884498194371297374),(704,115457138711704185628008527),(705,15101313117),(708,911162558709727164258098741325),(714,13429734148748914294828),(715,108209781791927237704302596),(716,13429788191944442740780),(717,89464680084048367275155473),(718,139104395952301),(720,131956831363177),(721,9187514494832574906515),(730,1148557009912176828),(737,1148557008704086178),(738,1080995317645164718),(739,1144046262788145326),(740,1144045712428351662),(742,581026481250803765),(744,1396172513092190230),(745,277331515939669825596911108140),(747,170981440938085),(756,9408947495606993428642),(761,72543851193610551338541168),(766,7707625167042290613445144036737044),(771,139102986592444),(778,9408924972109419585698),(779,13134644792563942072373),(783,9150598493085333971064),(785,1139511872942645421),(801,1603338648727339013),(803,76169742915970285777748092),(806,16712007864),(807,12950091770787864870978),(814,11363649243757330972692),(816,1044949476248707081),(819,1148555905367113890),(823,123709756727453),(830,626473226744603367683754754101),(831,1013429776953188485),(832,139103456428220),(833,139104060407996),(835,169328817643545),(837,1139547607070425236),(838,14093884498193632993367),(845,1387164214325846036),(846,1387210396834111508),(850,140203706269886),(851,138551887888453),(862,1144050660901134433),(863,1711438235534458971),(864,11437553313641474023449),(865,7748791631154164391994315758174255),(866,1787965337157812228),(867,9335165022359006937269),(868,1823994134176776196),(869,1842008532686258180),(870,3514711),(871,14130782489941484732476),(872,138552828035196),(873,3514653),(874,3547445),(875,123709823721617),(876,1148557009912447198),(877,2596428236965737314759492095311940),(878,38388006967740244951531551),(879,16980050101),(880,31133566426180850041618449),(881,1769972931565568044),(883,3350807),(884,3449113),(885,3514649),(886,3547417),(887,139650795937950),(888,3416349),(889,16107118697),(890,1013430327111630998),(891,3547421),(892,26296424243130092059090964),(893,389300641935207681905832873525591345864708),(894,2576175538829796645141711352627231),(895,1080947483116707864),(896,3514655),(897,3547423),(898,3318049),(901,314474553079777612494683897892),(902,3481897),(903,3547433),(904,111225898334040836929265712),(905,2109620692288900960889202582781972),(906,117659824365620),(907,14499618272979467206722),(908,1148557009710866622),(909,1842030525603495980),(910,8265132189719948656664),(912,2531625),(913,3449141),(916,943342954769967026144683524116),(917,1135039057157390385),(919,9408852910115656376372),(922,314474553079782138636379930655),(923,9335133486166498844820),(924,1783487581959700529),(925,9408852908466388934708),(926,4103511361706824297865518482581042586588905538),(927,126035128889807458127323172),(928,120958427046041),(929,968387732626989206),(930,3252551),(932,3318087),(933,139100369059993),(934,8523395679379461947524),(935,1085491219885858953),(936,1085497266528518319),(937,3481929),(938,1080973871395962929),(940,1044945627757322376),(941,1878068121400131634),(942,314474553079800153584981114928),(943,9408911461862038323398),(944,1945622115810689074),(945,1387141674337476628),(946,9408924972109151125670),(947,3416405),(948,1072164286016545038847852347445),(949,232751467802116052264348237846),(950,3514709),(951,14093884498193834295327),(952,314468809833471633322033012780),(953,905324690708570245),(954,981897982155882520),(955,89464348029144242762154022),(956,1013429776953188487),(957,3137895),(958,12349464743),(959,139650057355321),(960,7674750867053080682641),(961,1148550408480137378),(963,21269940112270350741262677988163846176),(964,3514721),(965,80273342496875),(966,80273342496868),(967,900800198816596040),(968,1134987379439861884),(970,131951059828785),(971,136905640345657),(972,3481957),(973,122060220211335),(975,38388006967745191814332452),(977,3449191),(978,9076838540037124833391),(981,1013431976714641553),(982,2271899778577775274351287710793772),(984,77078356133924276226678990),(985,1143994578694602878),(989,1085468677414076575),(990,109963243085876),(992,314474553079809160784370073648),(993,1080944183911415920),(994,963850593599782998),(995,1035908187637710950),(996,684627416702812184),(997,1008886589873487968),(998,810728206269186100),(1001,1715941834893361208),(1002,981897982155816976),(1005,16980582581),(1006,13134568226422339960885),(1008,16644472889),(1009,13422764137),(1014,9187564044322737938484),(1015,9150292209824074612856),(1022,31435797822530015396757512),(1024,3800484180133685788680),(1025,51177427936563469323099978281175384070),(1027,1080983771162443888),(1028,9002839869819446263945),(1033,227056332455986),(1040,15436030057),(1043,140202431144134),(1044,1117012568181407864),(1051,32038969451238373051219972),(1057,1108003719121903763),(1058,38690238422648848235561013),(1060,114852675792889671047356461),(1061,1724912745901867030),(1068,14093889002891697938463),(1073,109961364504585),(1077,711649014467035166),(1084,6287861445940965769256792995545094),(1089,886458763938104537795170598950),(1091,9408920465212465315952),(1092,1148541615004549255),(1094,4722938500502038134843),(1095,1144052859924390009),(1097,119860593524836),(1099,1139542662220849300),(1101,628943061124511706226510454916),(1103,98966516703367),(1105,828761847507329157),(1106,968375087102369939),(1108,1148555359906750654),(1109,9408852905719624155286),(1111,1085491220154261661),(1113,1148541614803247305),(1115,1148555360443572383),(1118,4722911475603188654100),(1125,14093889002891697954875),(1131,126034501659974903068532756),(1133,8486403092793753395252),(1135,8855473082259450224692),(1136,1396163716999168007),(1137,1080962874736451636),(1138,131957436235919),(1139,2072663),(1140,89464347849000257130381348),(1141,89767464981835224367890480),(1142,11400641839687277518884),(1143,563016481458921525),(1144,1724949034148102200),(1146,5172623587369781914494649096257638),(1147,14020102025498287628341),(1148,1116979577059745815),(1149,12617973809),(1150,140200082014383),(1156,14610384314611744227394),(1165,1139543211977023645),(1173,140200551743650),(1180,14093884498193834369118),(1186,38388007003775639510040632),(1192,123709018398917),(1194,105014904504479),(1196,828759099332354205),(1198,77077913376015167102664861),(1205,123159664599136),(1206,15034138745),(1207,77078245480483081605071047),(1208,14093889002893778599998),(1209,14093889002893778599967),(1210,103915996954786),(1211,93701159967618915289726998),(1212,3416421),(1213,136904701452423),(1214,1098977826827378841),(1215,1148536116574019782),(1216,3383607),(1217,1720444885033295903),(1218,3416445),(1219,3456788386828252150479423526943288122042105862),(1220,14093884498193834369086),(1221,140203706269907),(1222,66498963570875804693971084),(1223,945879886487989155487499616278),(1224,15643401961846073491485),(1225,1396149973103845398),(1226,11437373172956122226719),(1227,1148539965200285846),(1228,139651399532631),(1229,3383679),(1230,3137917),(1231,38690312263664490445709341),(1232,316951038063930512276495761439),(1233,131954818097257),(1234,1013428127551529110),(1235,3121521),(1236,2596457951153642117196160751599696),(1237,93089501971846011145134105),(1238,38388006967746293205024816),(1239,2576138397908276708165766120521750),(1240,134702322122872),(1241,103915527094429),(1242,13208364209916567396422),(1243,38388007003775639509966879),(1244,1148557009576755357),(1245,2531613),(1246,9187577528179961495624),(1247,1085491220154384585),(1248,933445479933426891413951152207),(1249,1860053722890649650),(1250,139104933036264),(1251,64987179143083960426365063),(1252,76171551115762207072157726),(1253,2548021),(1254,4464391318154217029652),(1255,1387175209240657940),(1256,1040449725517078678),(1257,139104933036216),(1258,3449173),(1259,2596462900193605457090606491222064),(1260,1148557009576886460),(1261,98963093528628),(1262,111225898279995991730552877),(1263,136905372541112),(1264,2596428236965737301223951181414420),(1265,139651399532613),(1266,132506252443849),(1267,136905774579798),(1268,115759370103549751624073264),(1269,3023207),(1270,1040455223679312073),(1271,136905640345652),(1272,262470492037476332793191841836),(1273,136905573982392),(1274,9002911929058858811464),(1275,139104663568436),(1276,1103491867922202676),(1277,7933005284632488460420),(1278,1108020212937572502),(1279,860283745827127432),(1280,132503500660909),(1281,9335151500565008548002),(1282,105015844151461),(1283,3416373),(1284,1116972980930379896),(1285,138003609215111),(1286,11437553330685112270879),(1287,572013784303312944),(1288,1085470876638658719),(1289,101165338640517),(1290,1134990675491397656),(1291,139104932921559),(1292,3449209),(1293,9408979024645091754056),(1294,136905574113481),(1295,3383655),(1296,314474553079800153585316659217),(1297,34897321298166321273160507508449169626999627743263),(1298,13171443699621292458022),(1299,1819512527466643500),(1300,140204444647608),(1301,707149264204226696),(1302,140202833739935),(1303,5756073284213538881668),(1304,1603338098971320373),(1305,855785096418181265),(1306,136905372786872),(1307,99516339658888),(1308,968358042658701342),(1309,689133764974657566),(1310,139100570386589),(1311,1040445326731427912),(1312,41543425797410182436457300083856261254),(1313,3121461),(1314,846777897163235461),(1315,11400664367032471093308),(1316,905307647808536721),(1317,871548476862227120910103715857),(1318,905324690440110225),(1319,16712007833),(1320,1121523864926076952),(1321,2150128559605231334346751075393563),(1322,138551887888481),(1323,109963243167796),(1324,16643924073),(1325,109961364119576),(1326,14020102025499227463740),(1327,1387141674337476644),(1328,309519165997544756919495245870),(1329,12080414777),(1330,1333132017067753480),(1331,1783483730447679532),(1332,1148557009711120606),(1333,3449143),(1334,3137847),(1335,316951037953259041289195110438),(1336,1787965337627713540),(1337,316951037621258201802096492582),(1338,1085494517682479238),(1339,1098981675722277045),(1340,1139531116677685405),(1341,1396149973103845414),(1342,1072180899449401205105204068390),(1343,136905708339381),(1344,316951037953259037990257475615),(1345,38388006895662857221095455),(1346,136905574121703),(1347,13134536697924534435893),(1348,15033630807),(1349,139652339056665),(1350,11678310534),(1351,12752126013),(1352,1085498367650955437),(1353,117659825012788),(1354,15385161086949304737821),(1355,140202833731785),(1356,98966516727829),(1357,1148550411634221218),(1358,1008926177124515936),(1359,963839047318216790),(1360,117653515968549),(1361,93095183704130351977086996),(1362,12617900199),(1363,1148521271421845649),(1364,1080973870121197640),(1365,9335065921726190092318),(1366,3547447),(1367,169328347742233),(1368,14362935417),(1369,117657945710616),(1370,16107765865),(1371,102266460979345),(1372,9408947495606255190178),(1373,3481969),(1374,9408699766287916875924),(1375,2924841),(1376,136905640345637),(1377,11363446580124630417433),(1378,900799097895395409),(1379,8117414155484079988869),(1380,1396172513494687769),(1381,14093889002891697963059),(1382,1121530463137636536),(1383,1072180899670766655730885115926),(1384,1148557009711120574),(1385,1396146674367512598),(1386,7379508339545664528436),(1387,1080950780511256639),(1388,38388006967746293204910118),(1389,89464237222579010938388488),(1390,132503634845858),(1391,1059715363866613566029454286868),(1392,1134992876326625373),(1393,7674534665130284777605),(1394,65894390187793823386845316),(1395,472924530878606755273587867656),(1396,114852675792889672457035868),(1397,38388006895662857422422047),(1398,114852675792889672456642605),(1399,1108020213407473862),(1400,139103322112205),(1401,126034981293335218026356756),(1402,521333690152891819720154550011300904976478),(1403,316951037953344634974104174639),(1404,1085494517682479270),(1405,267426484283635806179112042532),(1406,139651399532569),(1407,9408852888673972379805),(1408,8228180198764080906376),(1409,1032480683002407281767987511332),(1410,1020101282609616534361581486133),(1411,1085498367650930864),(1412,38388006967746293205008422),(1413,999917328065093785),(1414,37783433323419794349195284),(1415,1135026966690889852),(1416,9298172442926567202940),(1417,3457034754751937715054166445518390397021339654),(1418,139104060448925),(1419,115457138711704186299146334),(1420,1008926177124515961),(1421,38387564200851425370300438),(1422,74357719596934552016502918),(1423,1035947774888738918),(1424,3481959),(1425,89464347826477860477149201),(1426,1112492474403037348),(1427,1080995314960629904),(1428,136903627571381),(1429,3121509),(1430,136347495505989),(1431,9076811512392852299974),(1432,1148557009710989502),(1433,1108009218089869510),(1434,89464348029144242762153992),(1435,1148522921024987298),(1436,115154907193743536816971877),(1437,103915996954748),(1438,68010231742057156204273716),(1439,9076901589883292999833),(1440,981897982156111924),(1441,1603340847884836900),(1442,31133566426179750529892369),(1443,860289795288826018),(1444,2596428236965737314760591606677542),(1445,101166278189191),(1446,123314603042287727034376258),(1447,9002839869819446304901),(1448,1130538760830238870),(1449,1008905282778824725),(1450,968375085223280787),(1451,314474553079782138636850036784),(1452,170431215026229),(1453,140202632265839),(1454,2596457951153642108186761668198448),(1455,18740416478081278135156756),(1456,1396149973103616019),(1457,13909313436727795548168),(1458,12080840761),(1459,136352864600151),(1460,114852565098909483380998204),(1461,1148557008100319422),(1462,170980971159605),(1463,107599010140684363212816420),(1464,77078171589914098054824056),(1465,140204712845471),(1466,108313439338637),(1467,136905573982389),(1468,139103322087625),(1469,3449189),(1470,14020097521899533074524),(1471,1148536116574019785),(1472,9150589481488032718968),(1473,1396183508611170342),(1474,8264848494286016135264),(1475,1144034165945630846),(1476,114854926547896832464248861),(1477,828748653367836819),(1478,981897982155915292),(1479,7932996253789706584092),(1480,11437260579666500247577),(1481,136904701452441),(1482,14020102025499227553889),(1483,14020102025497213894715),(1484,14020102025497213886493),(1485,9408965508355497582782),(1486,13208377720715449483311),(1487,115457138711704186298810415),(1488,1040453574143393993),(1489,1603340298196131876),(1490,9187307310002356158516),(1491,11437233554770134163494),(1492,1013431426018943123),(1493,262463237744585288282276012038),(1494,1144011620587798544),(1495,9408924972660920287408),(1496,13134568226422474448964),(1497,900818891990171669),(1498,981897982156275784),(1499,1720514704223068254),(1500,1148550411634589886),(1501,8781695141208057897161),(1502,9408924972110828986569),(1503,114852675792889671651303469),(1504,1080987063992262752),(1505,1116978479696379925),(1506,118207567093831),(1507,118210788319255),(1508,118203875909655),(1509,1148555360644874399),(1510,11437233554769395834905),(1511,111528129788949442226593852),(1512,9408979022454189424813),(1513,9150301217023463555192),(1514,981902380337037398),(1515,9335169515514481582200),(1516,9150598491985956544632),(1517,9150598490336890331256),(1518,13245230650074251706376),(1519,7708197100478522779962659396091940),(1520,77078171598925696362324088),(1521,10920940922625908310024),(1522,196819494412367),(1523,132506252443793),(1524,8560329699926614810760),(1525,8892371093253386739848),(1526,9150670547930928717944),(1527,15034024023),(1528,2941239),(1529,1616826354844975142),(1530,122408425186410819356295234),(1531,119688342092277903713206338),(1532,1720445434923302971),(1533,1108003719926571031),(1534,136905574121687),(1535,15385395272484083482706),(1536,129659360333134167904780296),(1537,136354475212887),(1538,1098981675520778292),(1539,1135033556780458077),(1540,9408956494009484279928),(1541,9261364504478491115668),(1542,9187577558970179502192),(1543,828761848245624980),(1544,136905708437685),(1545,8560329705974398500998),(1546,1040453574143320214),(1547,128463605808585524415709188),(1548,1044945627757215876),(1549,9076843046387410583686),(1550,34155954888294507382710280),(1551,1044949476451098822),(1552,1080995317645164735),(1553,9298239987020003795016),(1554,11363464597822077575188),(1555,9298240000214143328352),(1556,9335065932723052249140),(1557,7674764379501364314244),(1558,14093889002893778731102),(1559,9408965512754818957487),(1560,140204444647656),(1561,76472860107356446552948760),(1562,74961702832839809687953528),(1563,963857187447447575),(1564,1144046262788169902),(1565,5132006769542635572863408815677584),(1566,111228886940776205038501992),(1567,77078097884011393944461510),(1568,1076488417469587590),(1569,981886983952621719),(1570,123709957988553),(1571,123708951306399),(1572,314474553079800153585719410768),(1573,309517049787010571166598676524),(1574,77078245480486929828659406),(1575,1035950524204638342),(1576,8892393620597171101872),(1577,905324692319182981),(1578,8486484173537817460935),(1579,128453091209504457470115888),(1580,1932094823180304404),(1581,631424986976117399559463297158),(1582,1035941177416278153),(1583,609136020865038158979241525385),(1584,9076811512392851906713),(1585,68010231796101449700802584),(1586,63475626843488841006393312808362819646),(1587,140202833838239),(1588,911162558709718157058575302673),(1589,63778253305456582278062212),(1590,74357535057427424991166601),(1591,702645113142878232),(1592,828749752879349895),(1593,828749752879423623),(1594,115457138711699237825658942),(1595,828759100137685149),(1596,101165338624135),(1597,136904767733784),(1598,85839452097665674579779604),(1599,13245338775502938030142),(1600,13134590746619634556964),(1601,132506252460233),(1602,911162558709727164257830043665),(1603,3088695),(1604,626472621581248774655329272008),(1605,1855553423341846584),(1606,85768618287125),(1607,98966516301845),(1608,1144000075715223573),(1609,486445391383298101),(1610,316949224048065842721134772280),(1611,136905372541081),(1612,1139548161054449861),(1613,9076883578784056991945),(1614,1148555360108077278),(1615,544759511306613043529272934533),(1616,139104933036185),(1617,1148550411231813822),(1618,1013430876867518665),(1619,140202833797328),(1620,1121528814003601508),(1621,9335151500564739932317),(1622,136347495768137),(1623,139104932782233),(1624,1117024657037140041),(1625,2924853),(1626,981888634763567250),(1627,74357498236005667501695111),(1628,123709488226505),(1629,11437553313642279329814),(1630,123153423343712),(1631,136903627546777),(1632,1040449725517054102),(1633,11363464596172608782365),(1634,139104060407965),(1635,38690312209626244867145781),(1636,16711868597),(1637,124826313813712613996814430),(1638,8117414155484080029829),(1639,123709957988497),(1640,11437841561061264105503),(1641,1387175209710559252),(1642,1108003719927685270),(1643,136899466543252),(1644,1878068121400131637),(1645,1148554810553671881),(1646,302086991293749620346058063892),(1647,7674750867053080682629),(1648,1121499673456427156),(1649,77078245493997728710770894),(1650,170437120942133),(1651,1085495618804056136),(1652,136905573982361),(1653,1400686560898859058),(1654,3837386693622704308277),(1655,936859236700299369),(1656,136905574195431),(1657,9335151509363181977757),(1658,1396185707231748143),(1659,572013784303312916),(1660,1144051206965936152),(1661,1396185707030241305),(1662,139104932913353),(1663,139104932782264),(1664,9372026952319725477940),(1665,9408965510005369086171),(1666,11363865441278657732658),(1667,72846082648514208631816216),(1668,1085487370991116421),(1669,9371981886635228201013),(1670,9408947486809692717254),(1671,574467049787519346940505636998),(1672,75264709141078651300290758),(1673,13134590746619500068900),(1674,139103322226907),(1675,117657945710678),(1676,609136020754357694537387278535),(1677,109961364316184),(1678,13423018105),(1679,139102583685172),(1680,9076811512392852299977),(1681,136352864600089),(1682,16644636697),(1683,13134568226422474448969),(1684,25944475364171529331250155504607190672231849164817),(1685,9150598491437005733993),(1686,4564081967666118052877509807964262),(1687,5132006768635941235183379339485289),(1688,16980295843),(1689,136353804001366),(1690,1139530566855147724),(1691,981897982156275833),(1692,9335169517714511872200),(1693,9076870067984168173734),(1694,8781690632659889864870),(1695,9150157083690223968276),(1697,38690090808164961558659125),(1698,628946083992553150197756010552),(1699,1108010317802823878),(1700,1148557009174118615),(1702,3800484180133685927944),(1703,5152346130131045416269500792635444)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755172 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x353c1ee8d451291 0xaac00f8d3903b2 0x3154220810b01de 0xf76252849f0a0a) (w 0xf3c3078bd10b89 0x10fc495830f062a 0xf7431b8b6b1a92 0x127c252850518aa)) (q (w 0x135c69c43159876 0xc5661d82ab062a 0x2dae61d82ab1a71 0x281c66984631765) (w 0x2f4612b828b0e5a 0x60413789bb1a51 0x217440b887d01b2 0xb1c12b8bd112a6))) (q (q (w 0x2f4623188be9377 0x2f44dd8d29919e 0x34f40da8395154a 0x11041e780ef0216) (w 0xefc26b83630a0a 0x30ec155831516d6 0xc5600f84870952 0x95c66984ef191d)) (q (w 0x1ac41ff890a877f 0x19042318911176a 0xb1c17783be9377 0xefc0c98d36877f) (w 0x7c4dd87d90daa 0x34aa1dfc7e308a6 0x1404268853d149e 0x9143fe893c954b)))) (q (q (q (w 0xffc03282c712be 0x20a440b890d0326 0x32bc00f83bf154a 0x136426884530a0e) (w 0xc5469481938a02 0x2d042008315995e 0x13442298507110a 0x18e463243bf8a02)) (q (w 0x1f3c58f81b51336 0x26ec1828cc704aa 0xcd419c886b0d62 0x4400a8b870736) (w 0x100426288071346 0xefc0c98be717b6 0x12cc26884d909b6 0x32bc283850108a6))) (q (q (w 0xfdc69c4193803e 0x141426b8c8884ab 0xefe24f84a5195e 0xf3c6a48d3d07b9) (w 0x30ec0cd839b0796 0x32bc27d8255062a 0xefc0c9849f094a 0x135c66741938326)) (q (w 0x64e13d819284ab 0x2bba18ac4d11a29 0x169469e43bf8c12 0x178458f84b307bb) (w 0xa2412281bd1596 0x101c18287d5051a 0xdfc0778a3907c2 0x441998ae50252))))) (q (q (q (q (w 0x13161cd80150016 0x1b7c44981a91681 0x1dc3ea824503ce 0x266c55d84c500ba) (w 0x1f3c3eb8aad0e1e 0x7c69786410fb2 0x20a4358839b0efa 0x64c65c831516f2)) (q (w 0x32c58f46df995e 0x2aec262805d14ca 0x1f5c556870f1336 0x34bc32087d90f9e) (w 0xce4572801f151a 0x1ac40058011002a 0xc9c11d8caf1052 0x32e45bc839b03a6))) (q (q (w 0x201c2e383150326 0x32e418a8b79170e 0x281419044c58326 0x2e1c36f84c48efb) (w 0x2de465c8315100e 0x18dc68644c58326 0x21ac0778cba8dbf 0xa2a3eacc61088a)) (q (w 0x1f1c0de8ccb178e 0x1f3c55687d50c72 0x34bc12b86410fb2 0x1ac414882a51682) (w 0x32bc4148807098a 0xcdc57286df170e 0x2c00880150736 0x64c65c831516f2)))) (q (q (q (w 0x35c1828a7a898b 0x224c0de886b1682 0x2e3400f84db04f6 0x172c48d8c831a5a) (w 0x2b9436f8b87098a 0x2c00a8011066e 0x64c5bc8cb90736 0x136c08940d7862a)) (q (w 0x9ee23387c88327 0x64c22244c581ae 0x20a4319843f0dbf 0x2b9406b8391098a) (w 0x1e6c61547d5862a 0x26ee3bc801109ae 0x1f5618a8ae50faa 0x20fa51cccb90735))) (q (q (w 0xcda552c96708ce 0x28e457287d51376 0x14b439647d5862a 0x184c5a8452d99f6) (w 0x1f565bc87d49377 0x44a51cc0150016 0x11f42784acb800a 0x1d7a278c441088a)) (q (w 0x2823afc5c106c6 0x13645984aef87b6 0x169c57a4b318c6e 0x2bd62c3850b1272) (w 0x22fa5a8c2ab119d 0x94a5b5c80500ee 0x9b20fac1ef03ea 0x12241c3426d85a2)))))) (q (q (q (q (q (w 0x1864312843e8913 0xcd419b843e8c4b 0x2f6e50c8640978f 0x166638d87af0b31) (w 0x1d722c4c3e70b11 0x67c29b4c3b892e 0x225431c835d0336 0x13a42718b4098c3)) (q (w 0xdf402c8d0e9913 0x323e1ae86390282 0x34c265dc4a10735 0x1d145334ccf99fe) (w 0x7543714d0d86ae 0x7561ab832f0e8e 0x6945a1820303bd 0x1f444bc87d90e1e))) (q (q (w 0x67c0cd80ca865f 0x150e5f885428197 0x1a4a371c4a71975 0x13325a1c65311e2) (w 0xd7406544cd8c9e 0x30625380c08197 0x3b22bec0cd0af9 0xdb452487ab02a2)) (q (w 0x5e422083d7013e 0x2400984db02fa 0x1e3a04fc1f3001e 0x117c44c40ed889a) (w 0x239c3e280d702a3 0x208c00780090026 0x1474672809e82f3 0x10bc0048a3b04d2)))) (q (q (q (w 0x1f6455688651046 0x27c2a58640813f 0x27e22f8899052e 0x1aac14b854b1a85) (w 0x22d4355809f060a 0xf2c1b6409f82f2 0xe6c23c869e82f3 0x320c65c864f8b8a)) (q (w 0x14141d684631122 0x18dc0f984d90a02 0x4c04f87b302a2 0x27e28e800f0012) (w 0x27c432c44f1129 0x1e343568222813f 0x2400989df115a 0x31c0954cbb801e))) (q (q (w 0x6a402e83730e26 0x6f4285821d15b6 0x32ec3c782930f1a 0x333c52788b50a7a) (w 0x95c00780090026 0xdce45c88230556 0x22b465dc5cd0445 0x339641182ab13be)) (q (w 0x13642828179077d 0x117422688990f8a 0x22d43c68ce50f1e 0xaac1b981e91452) (w 0x24009809f1162 0x27e28e8823001e 0x1e3a0bcc54515e9 0x1f0c641837388c6))))) (q (q (q (q (w 0x25cc4c488990966 0x28ec18286ab1306 0x3c0048823089e 0xa6c3204ce58026) (w 0x343e35587f31432 0x26145328b8911f5 0x5c3ec87d10e1e 0x7c072805d0c82)) (q (w 0x152c0f981250252 0x3c0098009054a 0x339435581511046 0x5e442854b1a1e) (w 0x32e428083ad0c9d 0x226426c85051906 0x18dc231889108be 0x7cc45a80170f66))) (q (q (w 0x27c22787c50a3a 0x5e00780130012 0x2214174862d1809 0x22b4584878c82a3) (w 0x301416388b5192e 0x6f43158a291172 0xa940a880171162 0x24411809f110a)) (q (w 0x22540768013001e 0x3c0048013197e 0xa940a880171162 0x5e411809f110a) (w 0x282204fc2d31089 0xa5c4c940ed889e 0x264e2b3864c8c9f 0x208c00b82ab1142)))) (q (q (q (w 0x2822602c4611713 0x240098c0508be 0x301622e8891001e 0x148213bc2770f9d) (w 0x542023c523008e 0x542672c885054a 0x78a0a8c269054e 0x305c3924d0f8e42)) (q (w 0x318260bc2570e3e 0x2aba694c56711ce 0x1f1c44e81a9182e 0x4c0a887cd1a52) (w 0x318244ec00f0012 0x8740f14d2988a2 0x1a403088b91a57 0x88c0de88b5113a))) (q (q (w 0x2e2469487c70b9a 0x1f340d4801f0aa6 0x246028899054e 0x343a694c013001e) (w 0x22d444e8aaf00c2 0x1f1c2e68223037a 0x1f340d48d290ace 0x242a98b89054e)) (q (w 0x226400f8013001e 0x7c649489d980a 0x1f1c66788b50b0e 0x226444e864d0ace) (w 0x3c0048013180a 0x22e40de8b089713 0x18ac13e8a29058e 0x159c3e38b89110a))))))) (q (q (q (q (q (q (w 0x2274667864d116a 0x3c004819d0026 0x15bc326489d8332 0x8f25c4c51d1173) (w 0x36c0668327106e 0x9c413682c70596 0x1c3c36a825714be 0x1f340d487dd0f3a)) (q (w 0x18c419e86490c56 0x172c00f8b891142 0x1e3c2a888a71116 0x333c45a8587113a) (w 0x4c3c68c051132 0x1f2211ec00f0012 0x8f4155855188ca 0x4c3c6889d0f1e))) (q (q (w 0x331a11ec00f0012 0xeb4280488b860a 0x141c26c8c38913b 0x2f3c2ed48a78a02) (w 0x161c29f85a70ca6 0x339407582828bb7 0x7cc0cc819d1676 0x24316866904d2)) (q (w 0x119c50440eb8026 0x4c007823d033b 0x229c0654b3b8012 0x229e00b88a103e6) (w 0xe241fc8ca70b8d 0x32c4f688a70962 0x5c45084631122 0x22640f985cb1676)))) (q (q (q (w 0x3c11e8a09180a 0x32e07580090026 0x4c004823d01d9 0x32c3e240eb801e) (w 0x3c009800901d6 0xa940728c0e8197 0x32c59d81991046 0x2824477878c8197)) (q (w 0x2406587cd047a 0x131445a800f0026 0x8f450480eb0f8a 0x240078c051132) (w 0xc140a140cb8026 0x136c4db886a81d7 0x18cc21f41438966 0x7ce085830c8333))) (q (q (w 0x2a7211ec6390f8d 0x11ac21f84450326 0xc1451d4193822e 0x7cc58c430d885e) (w 0x18cc504830510d6 0xe4419b8335088a 0xc34065838b072e 0x11ae5748892861b)) (q (w 0xc3413d48a7930a 0x171a477c6331412 0x8c629b85310462 0xce40b384650f1d) (w 0x2cec0c98a089677 0x1f2419b838b072e 0xcd41c888ef061a 0x11843e441938196))))) (q (q (q (q (w 0x15b25c4c30d1677 0x12cc2bf4c058c56 0x1f3c3c8843f1336 0x1ac4607c641098a) (w 0x30145bb8a091873 0x32c19b83350b96 0x152400f85a711de 0x30e25bbc1930f8e)) (q (w 0x23bc0658337066a 0x1f1c2a4801f0b4e 0x29fc4144c058326 0xe5c1c88b77180a) (w 0x29fe47780cb0716 0xe4453f8b891539 0x29fe06583970716 0xcdc19a86df0331))) (q (q (w 0x2e2454e88ef061a 0x32c1cb838b0722 0xa8c2a38c0e8dbf 0x2a7436f8a090d62) (w 0xe4419b83351712 0x1f24065838b072e 0x1f1c2d388ef061a 0x64e53f87cd0326)) (q (w 0x9aa151c5491995 0x1cc45568b210ff2 0x2ab400f828884d7 0x1ab44b882570ff2) (w 0x32bc65f87910f9a 0x136c22280ef0226 0xcdc19a81990966 0xc3631981930196)))) (q (q (q (w 0x14ec3148a4113a5 0x1f1c2d287910ca2 0x31d434b89710d2a 0x32c19b83350672) (w 0xa2412b87cc8dbf 0x11aa477c291054e 0x274c3c886530922 0x1fc4556898511de)) (q (w 0x111407786df0ff2 0x18cc0c98337066a 0xe441868a9d0d6a 0xc3606583970716) (w 0x11ae1908a05064d 0x18cc18684b3178d 0x7c4a2430d8196 0x1e34259854f0dbf))) (q (q (w 0x28240c98335077e 0x224a477c0cb061a 0xa745a14a418a9e 0x25f43e387c90b4e) (w 0x12cc21f86250c72 0x2e344778a410dbe 0xe4419b83350936 0x64c065838b072e)) (q (w 0x1e441868a090d62 0x169c00f8b42853b 0x10fc31c8a410f8e 0xe2c1c88335072e) (w 0x1ac40c980cb066e 0x1b7e3c8830d1412 0x12cc4b888a70fe1 0xe441cb829d0dbe)))))) (q (q (q (q (q (w 0x1ac40c980cb0716 0xc3450487910ca6 0xe2c1868a091632 0xa7606583970722) (w 0xa7418684c51411 0xe2c1868a091632 0xa7606583970722 0x14f42a382310f8d)) (q (w 0xe4419a83390b96 0x1a242a3823d0196 0x1f3211ec30d1412 0x1f64556829d16b2) (w 0x18e43e3823d0c82 0xc3450486b10326 0x1a5c3d287c6898b 0x3bc22484b318ea))) (q (q (w 0x95c53d8289036a 0x2ab44cd829d0f9a 0xce432087d90f9e 0x64c0658337066a) (w 0x8f41868a090d62 0xa843e64193898a 0xc345048193053a 0x8f626c81988327)) (q (w 0x2ed42b382230f8d 0x1f3435d878d08ba 0x7a465f87910c9a 0x2a7423087750556) (w 0xe4419b8335047a 0x1ecc065838b072e 0x136458c429d8326 0xe2c1c881930f66)))) (q (q (q (w 0xa7450480cb072e 0x64c3d98637087e 0x64e0658337066a 0x2f5214ec5671835) (w 0xe2c1c8819308a2 0xc363e480cb072e 0x64c262c44d17a9 0x32c1cb838b0722)) (q (w 0x7c64987c68a8f 0x161c2a38bb50ace 0x293c315878d0f9a 0x2a7418682ab1452) (w 0x1adc35d87b31052 0x2f5447387910d5a 0xe5c1c583910326 0x88c3c6430d8196))) (q (q (w 0xc3452785670f8e 0x64c2278bd48a8f 0x32c1cb838b0722 0x1a5c2a388288d2f) (w 0x32c1c58391072e 0x151c22887c88a8f 0xe2c1c8819317aa 0x1e422a3c0cb072e)) (q (w 0x64c2a386df9a6a 0x32c1cb838b0722 0x1e9612285e28a8f 0xe441cb85471769) (w 0x14da2a3c0cb0716 0x6d40de87c70ace 0xd040fc48a78672 0x14540d285390683))))) (q (q (q (q (w 0x1cc44bc8b031642 0x161c18683290e5a 0x1dd41548a288a2b 0x151c3e6828b01ee) (w 0x18bc453819317aa 0xe2c1c88397176a 0x28a2477c0cb066a 0x14544778a418522)) (q (w 0x17fc2fd86550cae 0x18bc14e87c70f1a 0xe5c5da86971052 0x32c19a838b0722) (w 0x10cc14545158672 0x1b24513825d0156 0x6940d58a4101f6 0x16ac292851706aa))) (q (q (w 0x2ce45568a1f16f6 0x2ba43f587df0fca 0xa743e385150a16 0xca43c5862f114e) (w 0x1e342c3830d066a 0xce45da86971052 0xe2c1c8819317aa 0xa72055c0cb072e)) (q (w 0x287c2b587c70c62 0x1ecc3298ae90fbe 0x1e3418683350156 0xe5c5da86971052) (w 0xce4065838b0722 0x151c60887cc8157 0x90c44682d68357 0x2b6458485a7047e)))) (q (q (q (w 0x1f1c3d9850b037a 0x1e2c0d586310c5e 0x10443c68547061a 0xe5c24d819317aa) (w 0x2ac065838b0722 0xe5c0c98bd501da 0x1b7c065838b0722 0xe2c1c883970326)) (q (w 0x18ac07640ab8196 0xe440c98bd50156 0x1f3406583970716 0x154c44940ab8a8e) (w 0xe2c1c883970156 0xe5c0c984c50196 0x2ae06583910716 0xb3416a86c313e1))) (q (q (w 0x842076c49d091a 0x269c2ef419389a2 0x7420d5c58715d2 0x194c5be89c101da) (w 0x1f444c285870d6e 0x1f5c55d87cf1336 0x37c07387c481db 0x1c403587c4853b)) (q (w 0x201c00580aa859b 0xfe43bc8015061b 0x114c28384d30653 0x1b404c44338a02) (w 0x159c1ad8c1e80db 0x1c343eb86408133 0x6f42858afa891b 0x14560de8ad2898b)))))))) (q (q (q (q (q (q (q (w 0x2f8a2a3c4e5017d 0x32dc60d45df80ce 0x18e41b18b2e8d2f 0x1b7e28587128d87) (w 0x1de606782d304e9 0x20da0a3c47b028d 0x163c33d447b8596 0x2d8c32042d585aa)) (q (w 0x1b7e0d486de8f17 0x13f2446c4d1017d 0xd7416c48a787ea 0x5860b0828a85b3) (w 0x142c17a81bd1449 0x15a450b48ef8a8a 0x28962cf8c50942f 0x29061ff87ed0bf1))) (q (q (w 0x290453fc44f119d 0x2b4e08384449483 0x2b9657283590015 0x8c41c483cf0131) (w 0x27dc5fe40999a22 0x172c68f88e3119e 0xeb45a042318a7a 0x2bee23a83cd13ef)) (q (w 0x1ab42ed82391359 0x19d44ce89888bb7 0xc9c19282c705f2 0x161c35685db0476) (w 0x2cfc4f945db8ca6 0x22fc38a89ad8c66 0x2e92584c2ab080a 0x58c46082ab089a)))) (q (q (q (w 0x231a584c5cb1612 0x22fc2b388c515ea 0x28b425988d3089a 0x14f458488cd0a0a) (w 0x230447388d10c9a 0x9140d54b19935a 0x159c462880511be 0x1ab432983e1080e)) (q (w 0x193458487bd119a 0x26b446088e711a2 0x182c45b41ab9632 0x6ac469862f1452) (w 0xfdc5a041ab8556 0x32bc68f49ad8802 0x129c64f4b1991a2 0x38c091438d871a))) (q (q (w 0x2cfe63f8538965f 0x1c071838d1679 0x2dde1df88c096c7 0x182c34f844d1882) (w 0x293c002862f1452 0x1cbe45f872f117e 0x1c0457186fb1009 0x83c3a887330146)) (q (w 0x211c1dd83b9051a 0x2d8c5a081bd060a 0x1446488bb09ae 0x3bc527853d0032) (w 0x7c0d588671426 0x231451a88c70a16 0xaac39788d30ca6 0x2bec2598b19090e))))) (q (q (q (q (w 0x6ac20f46fb88ea 0x1bec30783088e5f 0x1cbc31989f303b2 0x284c2438005146a) (w 0xaec18943098556 0x8ec193832505ee 0x1a7c46986fb8eba 0x1b0c21f8b631882)) (q (w 0x121c334853d000a 0x1924305860f083e 0xaac5098a4f0c62 0x23342c384870356) (w 0xf8458c88c50612 0xc24527856f0a0a 0x2b8e3978a12883f 0x1ab43b7899d15d1))) (q (q (w 0x234c5c4c65316c7 0x12cc57d8ae3194e 0x219c18488cd083e 0x2c6446282ab0356) (w 0x182c6264309890e 0x136431989f31972 0x42c4338b1b11a6 0x23344628a1301de)) (q (w 0x159c463801f0ad2 0x121c509872f149e 0x1402184c2ab0612 0x234c57a841f8966) (w 0x159c46688c70866 0x2c64527853d0ad2 0x178a397c309118a 0x9141f682c7179e)))) (q (q (q (w 0x1c4013880502ba 0x1ab432980e30b0e 0x9c155812a804f 0x2c64527853d118a) (w 0x38c39788bf0612 0x114c1c680ae804f 0x9c4698c670a02 0x9e184800701c6)) (q (w 0x219a057c3090a01 0x136c34a8ae3860a 0x113446080af0966 0x1ab457487df1336) (w 0x231439788bf0ca6 0x9c4238b190936 0x9c39d88d2804f 0x9e39788bf0612))) (q (q (w 0x2d02057c4d10e29 0x230426b873b88d2 0x9c46680af089a 0x1404184872f117e) (w 0x1b8445f40278612 0x158c2b488c711b6 0x1ef2057c01f118a 0x230446984690866)) (q (w 0x1ccc380816c8613 0x6f4262828d034a 0x113445f8567118e 0x3fc29e88c91176) (w 0x1c0659386a08dc3 0x182c38082f90dc1 0x161c1228b511452 0x2314317863b119a)))))) (q (q (q (q (q (w 0x1b8642380a5003e 0x1b84520823b015d 0x14c1b740af873a 0x2dac2b3837f015a) (w 0x2bc402844d117e 0xee44688a4f1182 0x2bec25383b30776 0x219c5a083091852)) (q (w 0x138426984d909ba 0x1ef2057c4b311a6 0x233457a88c70ace 0x10bc68f88d10fda) (w 0x150c5d243098a7a 0x7c0de8af5141a 0x12cc18488c486df 0x4a2184ca4f015e))) (q (q (w 0x158c2b4889b18be 0x2d8c46645438c66 0x219c34480270a86 0x183c326865309b6) (w 0x2bc46282ab0c92 0x30a446884870966 0x11d426b8b41094e 0xc2618488c10c66)) (q (w 0x231c268836f1181 0x23341ff85631682 0x6ac28388671712 0xaac52784530a7a) (w 0x231418480af0966 0x8ec4f486948a87 0x1b86190832705f2 0x30b4397c5ad1895)))) (q (q (q (w 0x1f7c0d2899b17f2 0x1b8416381d10f3e 0x159c28388bf07c2 0x2bdc57a88c7149e) (w 0x161c32983090aa6 0x2bc2a182ab0d5a 0x22ec46488c50966 0x28d41b788c68a87)) (q (w 0x2d0426888c116a2 0x114c45f83ff13b6 0x231431d89e50a0e 0x2c2443380af0966) (w 0x2c641848543119a 0x1032184c501015f 0x14341e78c210ace 0x18bc514860b0d3e))) (q (q (w 0x9143ae436f8c9a 0x161c402836f11a6 0xf84326853d118a 0x23342438505075a) (w 0x1bea1b7c309015e 0x6ac46285870d12 0x14141f0864d0a7a 0x2dda0d5c0af11a2)) (q (w 0x338c34f844d0a56 0xfdc326862f1452 0x101c45f89ad08f2 0x2bc184850506de) (w 0x14ac0d588d28a57 0x14141b789ad0942 0x23441848487015e 0x1b0a0d5c2ab119a))))) (q (q (q (q (w 0x19142b787cd083a 0x347c3198cb906ca 0xc240d586291852 0x1f320d5c0af004e) (w 0x110c1088309820e 0x9c31989f30c1e 0x172c5d28715015e 0xc22013c2ab0356)) (q (w 0x106467540af821a 0x209207dc25f01f6 0x84665781ab88c2 0x1412184c8d11a3e) (w 0xc244618c29079e 0x85c2da8c890db2 0x2214495830f05da 0x234468f865f13de))) (q (q (w 0x2cc410888c2842f 0x8464688d1f042e 0x3cc4628b1b118d 0x191441282910ace) (w 0x234c4f78ce913a6 0x285c46686330422 0x196458b421791a2 0x1d1c3a2871717ee)) (q (w 0x6f45c18b3e85db 0xdbe29c87a9155a 0x70c39c858b1691 0x142c14580f114e2) (w 0x14e43d48aad037a 0x27c40d283a48387 0x17fc2c08b17096a 0xdbc18182fd0386)))) (q (q (q (w 0x1ed43fa86430b12 0x1e8450f8b2112f2 0x231c46f850b0a72 0x20941488567118a) (w 0x340467489d30c8a 0x234c4f788c91176 0x233411886330422 0x22fc4688d1f142e)) (q (w 0x234410b8aaa8387 0x234468f81c31186 0x43c5e341c3917e 0x295a087c74d0222) (w 0x1e8c441421186e2 0x30a439d4217955a 0x2d02118c31503b2 0x20921b7c3f507fe))) (q (q (w 0x70c1d2c02708ca 0x2d020e1c3091186 0x2cf42804309894e 0xdba20cc1d9115e) (w 0x14ae280850709a2 0x106429584d10611 0xf2c4fb430983b2 0x19940cc85050a02)) (q (w 0x66626c869f1316 0x1066678860d08a9 0x182c1ac835d1899 0x18cc26c8c31077e) (w 0x264306864488ab 0x22fc2e5856706ba 0x2ba204cc3a50c66 0x2bd459c84b30b06))))))) (q (q (q (q (q (q (w 0x1ab432985490b0e 0x172c46f88c50386 0xe9445f4543918e 0x231c2eb8ac88b13) (w 0x22dc0b382f910ce 0x2094305860d0d46 0x6642d284d9004e 0x175e2c488c50c66)) (q (w 0xbe41888ac910cd 0x20140318c1c8cb3 0xde41bb822b0162 0x348411e85c50696) (w 0x2ab432c850d0c3a 0x239446385390f52 0x30c466d8a1d119a 0x23142c4801f0bae))) (q (q (w 0x169426c8027104a 0x16220ccc6330332 0x17162a188cd0ad2 0x1bac29286610235) (w 0x3cc39887331642 0x58c433817f0d82 0x211c54c88bf080a 0x15144668309074a)) (q (w 0x19341488543037a 0x231c462850b0b8a 0x2a4a184c027104a 0xcc2184c309004e) (w 0xc2453f43a58b0e 0x17bc12585c88a87 0x35c23388248b8b 0x312a2f7c8cf0baf)))) (q (q (q (w 0x86c1e184cd05fe 0x11bc5a1857f136a 0xfd41b785a50b92 0x16442c985f90be2) (w 0xb1c33b86750b0a 0x13d434488c91176 0x287c3e889850ca6 0x1aac32087cf1336)) (q (w 0x22fa17fc8c711a2 0x17c464185851a4e 0x2d0c4a285a50966 0x1f444bc832305f2) (w 0xbfc2a586ab0c82 0x23042f788d1118a 0x231c2a5801f0a86 0x343217fc309119e))) (q (q (w 0xcac2d98065007e 0x14e45f28a65065e 0x2b7440282af037a 0x287c17f823b04a2) (w 0x19043ec87cf0e1e 0x22142f788d10d56 0x7c2a188c11192 0x233c46288c70a96)) (q (w 0x9dc320403f8612 0x231401f88cd0d62 0x233c463801f0a96 0x844461403f8612) (w 0x230213bc01f0423 0x2bd446242af8896 0x2dac1f78a2085ff 0x70c2a985870252))))) (q (q (q (q (w 0x22fc4628c97119a 0x12f42488b88865f 0x2314197810b10ce 0x22fc64b88cd0386) (w 0x277c46642af855e 0x230c15781aa865f 0x233c1488277003e 0xd742b888c6855f)) (q (w 0x237c59c436f8696 0xdbc1df8acd118e 0x23342c387df143e 0x2ca1b7c1c3118a) (w 0x2d9455b808b16d6 0x2014350830b1256 0x1c441f083ef0b4a 0x2aec64081d70bc6))) (q (q (w 0x22143f287e716f6 0x22e2c3860b0d76 0x7e435081ff1255 0x75c39f45438b4a) (w 0x14e40de87a11692 0x2ba432a86570a86 0x142c644839d0116 0x12445bf88c719c6)) (q (w 0x183c2c3853d0ace 0x27cc462864d0c16 0x18bc14888851176 0x7c46186bb0b96) (w 0x230a045c1c3117e 0x230400f81d78896 0x9dc15788d30116 0x9dc45f832f119e)))) (q (q (q (w 0x75a045c8cf0522 0x23044678a93004e 0x1fac56787de83af 0xabe12e883684ef) (w 0x75c0cc84611185 0x31da2b8c8cf065f 0x19342f485c991fa 0x22142b8882516a2)) (q (w 0x265a2f7c8cf0c5e 0x1efc2598aad0362 0x2d742f187870bfe 0x2adc40283ef030e) (w 0x1aec04582f90616 0x230c248809310ce 0x1934307853d0332 0x75c4f988c50b0e))) (q (q (w 0x8ec0e185ef119a 0x22144678b510b92 0xc8411589b28617 0x182c2e4830b0d42) (w 0x18bc4428b5113e6 0x2312185c1d7119e 0xcbc41245ef8b0e 0x2092185c8cf0616)) (q (w 0x664108432f8ae2 0xf9427c4211919e 0xb5411f878913e2 0x14e459c8b490f4e) (w 0x125c32a86570a86 0x6f428586bb0b0e 0x75417c80408a87 0x149432186a114a6)))))) (q (q (q (q (q (w 0x2dec2d285a90b56 0x1f9459c8703143e 0x2ba410787eb0fbe 0xe740c181bd0a86) (w 0x12cc2768c8910ce 0x1aec4638ce30a16 0x14f42b38b7f0b0e 0x182c30788c5119a)) (q (w 0x22fc4f989df0c9a 0x221446488bb0422 0x125c217862f0116 0xc2c42381991186) (w 0x6aa020c8cf0386 0x230c02081ab8556 0x2c8a020c8cf0332 0x9c19741d5848a))) (q (q (w 0x295a013c8c3119e 0x112c01342118ace 0xb5a013c0411182 0x17e2020c2fd0606) (w 0x6ac46742d78b8a 0xc2e24881c28357 0x1a4c3fc82170fe5 0xcbe1b78ad4842f)) (q (w 0x12ec53086731892 0xbf445d84b3096a 0x194c35782170606 0x70c17f88cd0386) (w 0x70c24888cd037a 0x230425b82fe86df 0x70c04588cd06de 0x9c46981ab119e)))) (q (q (q (w 0xbfe4ef8a568117 0x22e0d588cf0116 0x147404582ff11bd 0x9c46981ab119e) (w 0x11b4306864a8117 0x6ac2d282110c62 0x846467808b118e 0x70c2c38a351199)) (q (w 0x26145ca42ff918a 0x234c35786530fe2 0x6ac17f81c3004e 0xcbc4d4436f919e) (w 0x28d4466830b15d2 0x1a3461688c10966 0x231410882ff06de 0x1abc329808b118e))) (q (q (w 0x233c0e1802711a6 0x14f4326408b8356 0x22e0d588cf0116 0x266c023c2ed008d) (w 0x92c4d941ab943e 0x59c2c442119422 0x230c1848cf10c1a 0x233c01388d30116)) (q (w 0xbb404c88cc85db 0x234c04588c30612 0x9e0eb88cf004e 0x329c461408b889e) (w 0x3120ebc45f0133 0x5bc1b640c584ca 0x113c4604265904e 0xbfe22f88c285db))))) (q (q (q (q (w 0xbfa184cbd107e2 0x238a184c3091852 0xc2e17f8555080a 0xbfc1f889ed1681) (w 0x2f441d6844f1182 0x234c2f78c48865f 0xdbe46688c7104e 0x10f4626803f11a5)) (q (w 0x190407688c4807f 0xfc147801f11a6 0x11dc423836f06ee 0x2d0435b84790942) (w 0x22fc64183f1119a 0x230c22784631182 0xf8446488bb08be 0x23441d68afb090e))) (q (q (w 0xfe197830b0612 0xf3c1e5898b12fd 0x18cc08580be851f 0xfe01f80268613) (w 0x1102185c3ef1495 0xd2c290432f95ca 0x10f6037837e86df 0xdfa236c4d90f61)) (q (w 0x11de30784371932 0x233a23cc07518d5 0x12de33481c308be 0x347c25b85d71185) (w 0x12de33481c3119e 0x3522290c3890a51 0x2e22294c5bd09d2 0xfc28045438992)))) (q (q (q (w 0x18dc55c45558a0a 0x16261b48cc08ae3 0x15520fdc25103f5 0x94405945bd89b2) (w 0x175e4f585d88b8b 0x17be6658bc50a4d 0x2d02102c2050a35 0x56a28dc4d109ae)) (q (w 0x56e1248ab71366 0x28a124c6651899 0x8d42e345f18466 0x1c071838c846b) (w 0x2134072882a871b 0x42c09445c7917e 0xaec1058b468c97 0x44e20e81128417))) (q (q (w 0x18cc20e8c6d0b45 0x11141bc8c5c8cb3 0xff4036437999aa 0x20b4067884e80db) (w 0x1f0a33ac8c10cc3 0x32c456468d8156 0x1b66473882c8d43 0x1b864d18cb11219)) (q (w 0xe02176c2ed119d 0xcd4199868d0aca 0x1904643828c8df7 0x228238ac6ab060a) (w 0x118c00b878f177a 0x3c004801308ce 0x219406588ad033e 0x95c54040cb9256))))))))) (q (q (q (q (q (q (q (q (w 0x56e0ad80b2833f 0x33c238bc629005d 0x134c68a473b8c52 0xc2627283088e8b) (w 0x8a0a8c1510d15 0xa4c649402383de 0x64e20d81928d17 0xa3a3a3c41d15a5)) (q (w 0xa84579428f89d2 0x1e7e1498cf48f0f 0x16623d8c4a91955 0x1aac5a145998aea) (w 0x43e31c810e8f7b 0x1ff22cbc2570b2d 0xa4c68547c38526 0x66e0cd8c8e8f9b))) (q (q (w 0x1b7a2efc54d0bbd 0x151426246df8a8a 0x19f6149867c898b 0x2da3b4c5450ed1) (w 0x153c07640b78a8a 0x11de30e847681db 0x288a040c1810101 0x8a4051454f9746)) (q (w 0x2ffa114c0b3015a 0x340a2bcc57b0af2 0x11d44f2457b8cca 0x135428147e79906) (w 0xe2425845038942 0x1ff64ae83228fdb 0x14ca44dca9b175d 0x18d430d8667044a)))) (q (q (q (w 0x204c090875a844b 0x1abc24b89a08243 0x194c35681d0892f 0xffc1fa889283a3) (w 0x14ce473891487eb 0x141c22984011125 0x95c14a826e8ccf 0x194c3568ae89027)) (q (w 0x22be5d381de915b 0x26aa46dc4b30e99 0x4343e548df85a6 0x22403648e3820e) (w 0x7400d871280db 0x87452f81e3182e 0x6a42858257037a 0x241416389030037))) (q (q (w 0x293c51a8a110a7a 0x7600f88910556 0x7445f82a90f75 0x83c426401d9122) (w 0x1b144be8a271212 0x97429283550d92 0x25e43ad8b210c86 0x1cb439885b10b66)) (q (w 0x3fc2648a0d135e 0x7407d886d060a 0x239c208890f0ca6 0x6f430c853d0a16) (w 0x19244fa864d1206 0x18ec46a8907003e 0xaa43158a291222 0x193431889050ade))))) (q (q (q (q (w 0x22fc31582a90c92 0xa9c1738320803b 0x136c44e816281f7 0x24ec676894686ab) (w 0x10fc1fc836c8a4b 0x184c1c484fd1416 0x8e413746c58c3a 0x19223adc2570512)) (q (w 0x70c4f788e58552 0x242621786d091fb 0x31024aec2ab1079 0x1a7c4ae864d06ee) (w 0x2c3c599816f0cca 0x140428283ad051e 0x1c9a1bbc4d90c5e 0x1974031895d9802))) (q (q (w 0x95c0798819127e 0x25fe0bf80d5052a 0x101c4cbc465121d 0x136442f897f0a0a) (w 0x2686147850492ff 0x140425084a7161e 0x25fe4bf89a389b2 0x6624d1c9a30961)) (q (w 0x18cc66489c912fe 0x268c33283770d12 0x14120ccc4d90a02 0x6641bbc501075a) (w 0xffc2b7419989b2 0x34641df497f87f2 0x26ae2ac8b349347 0x264c4c085d11295)))) (q (q (q (w 0x95c32e86d10e3e 0x141c253885f01b2 0x23f40778199003e 0x13742698b0f0c5e) (w 0x1b422e8c2ab127e 0x66426985d11622 0x30842b386d08ba3 0x66428283cf0bce)) (q (w 0x182c351869f0c9a 0xf3e155862f1452 0x1dc38045d18ba2 0x265448482f913be) (w 0x95c138871f1302 0x23f40cc8921003e 0x2b0430581290c5e 0x174409280c71452))) (q (q (w 0x13841e745d18556 0x2c3a1e7c5d110fe 0xc241aa81630796 0x138636883cb83e6) (w 0x4240e18c530f21 0x252c05d8129141e 0x264c395837b127e 0xaac20284070c9a)) (q (w 0xdee1e7896909c2 0x138649f8cf71295 0x1b441e789691326 0x217c1e588d101b2) (w 0x135426f8b0f094e 0xdee1bd85070a0a 0x26c43c880df1011 0x1bc36844df8c76)))))) (q (q (q (q (q (w 0x18645a783cb09be 0x9a447e863b1362 0x4243c843cb86f6 0x2d3c1e580bb0252) (w 0x9a44d888fd0c32 0x426155863b06f6 0x65421d83d3062d 0x1dc28285070252)) (q (w 0x2c6a18bc993080e 0x21fc00f812901de 0x25a44b0893f0212 0x277c4c9894b079e) (w 0x3fc32c892086f7 0xf2e4a58b1b01de 0x11d426fc7ed09e5 0x1e422e8c5050a0e))) (q (q (w 0xdec03a806f0796 0x264c4ef893f12c2 0x21fc1e78969003e 0x1b441bdc64d0212) (w 0x179e3008c588797 0x197438984870e4e 0x1a9c20082570a0e 0x22345608b0f127e)) (q (w 0xf2c31989f304aa 0x49406380df11a2 0x7c003800d00f6 0x1ee1bd864d0a7a) (w 0x11141b48a130f21 0x18cc4f9860f06f2 0xdec368807b0c9a 0x1c3439581e680f7)))) (q (q (q (w 0xa244a587310ac6 0x1c418282571002 0x2b043c8893f0d4e 0x18cc4f9810711fa) (w 0x1ec077804b0796 0xf3c4b4801f00ba 0x193429e810910fe 0x31c5af407b86f6)) (q (w 0x95c094812b01de 0x27cc47e8ac1060a 0xf3c4b4801f0c66 0x1b4403d810910fe) (w 0x2cba03dc2ab06f6 0xecc60f410980ea 0x169c10b437b86fa 0x119441e43cb837a))) (q (q (w 0x2c842cb43cf80f6 0x78c39880610cb3 0x15140d4821d0516 0x25a4468893f04ae) (w 0x20f400f81991992 0x165a0ccc1bd00f6 0x1cb4503865d01a6 0x34e3988b210e1a)) (q (w 0x1b460e189ef1821 0x95c3f6c0d30515 0x20f400f893f0da2 0x15aa368c1bd00f6) (w 0x24fc29e806317ba 0x193440c89610e56 0x70c1538a330f76 0xa2c17c887f04ae))))) (q (q (q (q (w 0x7c45a828d141a 0x24840de807b107a 0x1b4431789690332 0x25842b5893e8333) (w 0x25a41e7890f13be 0x1cc459086d10c5e 0x34c49f41c38332 0x70c15388d104ae)) (q (w 0x1ec41e801f0332 0x223458881628333 0x3cc490887f0c66 0x243c0cc80ef01ee) (w 0x66603d883d079e 0x18340b384511241 0x252c03d883d143a 0x1ec41e89970332))) (q (q (w 0x6660608ae480f7 0x4e609c84a10909 0x70e03d844f12c9 0xf3e07380df0f21) (w 0x70e0e1844b1261 0x24fa242c343182d 0x1d432346d196da 0x199427386a28c8f)) (q (w 0x1cae0d386ca89cf 0xa5c52f80c9139d 0x43408387908193 0x22d63058c0a9033) (w 0x120a47ec463121d 0x248447e8483821a 0x23f2484c2a50386 0x248409588a50c8e)))) (q (q (q (w 0xa9448483cf0386 0x2426182898e879f 0x24c4094864714a9 0x259415488a500f6) (w 0x191e0e18921079e 0x191c40c8c5314a9 0x259403d82a91262 0xf3e0e18921079e)) (q (w 0x3252131c26304f1 0x1b7a323c5410a16 0x206606c82570526 0xe1c3b886e702ed) (w 0x5de3028413082a 0x230a209c4051459 0x18ec01344158aaa 0x23423b8c7e10dcf))) (q (q (w 0x119c01344b7896e 0x121c5be47e1904a 0x251426d8ae2904b 0x230c04c88d309fe) (w 0x1dc42a984870922 0x12dc04588c1004e 0x22b40eb88d2931f 0x230425b8027131e)) (q (w 0x8820ebc3e10116 0x1dc40eb87e51432 0x1ee20ebc4b7004e 0x1ee635b855317b6) (w 0x234a4c7c221004d 0x13fc2438985115a 0x1f4422f88c30132 0xf840eb84b3131e))))))) (q (q (q (q (q (q (w 0x22c46087b90bc6 0x1adc2c387710aa6 0x236a045c4b7004e 0xb1c56388cb015e) (w 0xad40e884871896 0x3b44c2899b108e 0x8843e887cf1382 0x22142de88d30ca6)) (q (w 0x161c3b888bb1192 0x8fc25b86b7118e 0x22c12288050486 0x9c31d82ed0fc2) (w 0x22e01382ff0aa6 0x141c28084d31359 0x26424888c28133 0x8841d288d3090e))) (q (q (w 0x12dc0458771004e 0x161c0e787108133 0x195c1a040af8d6e 0x22ec04c8ae90caa) (w 0x6944c286b70c8e 0x2aec05785871902 0x25e43e78a1f0fae 0x9c3b882210fa2)) (q (w 0x313a04cc4b70116 0xdf41c285bd009e 0xf841f688bf082a 0x91463485e31186) (w 0x2aec4698099100a 0x191c3eb83a50676 0x18ec35b856d0442 0x1dc42a985cb004e)))) (q (q (q (w 0x22c28e84b70b0e 0x22e30789a2804f 0x11041af807703e1 0xe1c2ca86be8133) (w 0xbfc46740af8f5e 0x16f446041a58dce 0x69437388cf089e 0x6941188d1e839f)) (q (w 0x7c66a38bba83af 0x14f416b82d917a1 0xecc4338305128a 0x146c26d803f0772) (w 0x113c460852b03b2 0x75c46885550966 0x73c46986e7119e 0xfe0d2801f034a))) (q (q (w 0x23320d2c3930491 0x9e462803f004e 0x13fa01fc10b0245 0x73e1f085cf104a) (w 0x2b920ebc3d7095d 0xa9404e42318736 0xec4048423f912a 0x82c11989ff0162)) (q (w 0xdfa058c97505ca 0x13e41f080ad16ea 0x1ad463a87f70f12 0x2b34377891d122e) (w 0x12e40288057192e 0x28a409488ff1246 0x124c437818308ba 0x18ac1528913047e))))) (q (q (q (q (w 0x39c3e280e5109e 0x14617c80df059a 0x7c48b81a10e15 0x9443188b25123a) (w 0x19241e789230476 0x1443ed8a29064e 0xa9444a82f90162 0xb3407380e50c56)) (q (w 0xa9444a8a3301be 0x2c6174832080a3 0x82e19082db0649 0x1aac119c01f0c81) (w 0x24640768914847f 0x213c11f824991b2 0x320c47f42b581ca 0x21bc4b984b308c6))) (q (q (w 0x1aac15288950f76 0xb6c15a891c85b7 0x8fe11f87cf1336 0x39442782490465) (w 0xb3405642338aba 0x24412983f70136 0x129424f822717aa 0x1d2c50183210c46)) (q (w 0x8cc1e7862d05d2 0x39415288950b96 0x24606f80e70f8a 0xba43a58a7715b9) (w 0x23fa04dc2a50c5a 0x152c2b089170106 0x247404d83cf047e 0x39c3e288950122)))) (q (q (q (w 0x26c1e7409181be 0x24435886ab123a 0x225404d4091912a 0x8fe00f82208467) (w 0x6dc556870f115d 0x2de415b8bd48493 0x248c209891c84a7 0x94c49086ab0d6e)) (q (w 0xa943c14253988e 0x1b4c0b08286856b 0x334c38f87271302 0x36416981bd04ae) (w 0x245c42782b5004e 0x129430a84a71242 0x320c44a84dd17aa 0x5864f284870fce))) (q (q (w 0x307c6768565122d 0x8cc0138305122a 0x1aac1c483d31242 0x10140b0892309e6) (w 0x18fc31e8c830fce 0x2ac44b6825310de 0x1d1454b8d3482c3 0x24844918b7904a7)) (q (w 0x58448e86b70d62 0x58668b8ab112da 0x334a15ac2b5004d 0x21ba15bc0d905a6) (w 0xb3617c83111592 0x9a16dc4d30a01 0x159444d42ed92ea 0x6f448b42ff880a)))))) (q (q (q (q (q (w 0xe1623288fe8683 0xe6e24f84a517a9 0x2f521d2c2e9004d 0x10b21d8c4d309ba) (w 0x199435143d78ece 0xd740f844158c6a 0x2e7c3d641f18c72 0x25c434983c713e2)) (q (w 0x127e2748b70878f 0x1f72257c99b1859 0x4342c444b78b0e 0x97e12f82ae8973) (w 0xaac4b189df1221 0x21ec4ef886c855f 0x8444ac451b8556 0x8ec13f801a8423))) (q (q (w 0x74295ca0f04ff 0x9fa2aac2ab003e 0x27d213fca0f0526 0x155413f89f917de) (w 0x14f451a89050c76 0x9fe155864d1206 0x2064139833f182d 0x6a44268bb305a6)) (q (w 0x27e42e4890f04ae 0x18bc2f481e90c56 0x240c13f82af137a 0x224451a864d120a) (w 0x9ce155863b1216 0xbe40778a4d0e01 0x6f45b685250516 0x9c4a382570526)))) (q (q (q (w 0x18ac49d853d0ace 0x18bc514864d0c16 0x9fe1398c970556 0x24ec149852b128d) (w 0xaac326853d0ace 0x9cc13f82af192e 0x14960378c70867f 0x41629281050d19)) (q (w 0x18ac15580df04c5 0x1556535809484c7 0x6f449d8a0d161a 0x24b400f8317102a) (w 0x132424b849b0822 0x120c63c891d018e 0x253c05e82630d1a 0x325c3158acd128e))) (q (q (w 0x3bc155802718a6 0x2c92131c653060a 0xc9c1908a77140a 0x125e155862b0c92) (w 0xb1c173826310b5 0x9c24b8027192e 0x274c17486c684c7 0x98e131851a85d3)) (q (w 0xabc03785250252 0x9c174896104fe 0x9cc64b82ab067e 0x4940828262892f) (w 0x314c24b868d01be 0xba44b0827f055e 0x325c155833f004e 0x11444fa426384e6))))) (q (q (q (q (w 0xa9c315863b1056 0x9fe0e1892084e7 0x9ce15389df04e5 0x3324157c4511239) (w 0x125e230892c867f 0x9cc41c833f004d 0x20e2139c263004e 0x201a19fc26308a2)) (q (w 0x3114403451b8942 0x6944034561910e 0x1154282856707f2 0x11563198cb909b2) (w 0x11544b18cf71275 0x183460d4455819e 0x159c4bd8a1d06ba 0x13442f945958c66))) (q (q (w 0x16f665c85010a0e 0x115442d84a70a35 0x32e42ca89470b7a 0x242c139833f123a) (w 0x69219fc2631072 0x121436f445589c6 0x91a242c2570cba 0xcfc24b424780c6)) (q (w 0x245219fc2631072 0x2a845574497890a 0x173e0de87ec8a37 0x80c3cf82b3048d) (w 0x34c00d81e30aea 0x15143458a0f043a 0x80e0de82570352 0x4de308860b026d)))) (q (q (q (w 0x1212123c7290ce5 0x17ce4a082b381aa 0x240a316c4ed1795 0xa542b189050406) (w 0xa2c5fd88ee8c7b 0x12140de8b6d0852 0x183430781671066 0x112c41686330c8a)) (q (w 0x15a412b89df0522 0x290c424463f9062 0x9243b0464784da 0x3fc27783070cda) (w 0x164c06d828b182e 0x1a2c2428b6d19da 0x6a40de850b0a8a 0x20aa183c2570822))) (q (q (w 0x9cc13184610c7e 0x14443e1463f867e 0xb4c0ed823b19ba 0x17440e8a990bf2) (w 0x1dd421c84a70772 0x9a41bd83d312a2 0x95c202850708ea 0x104403d86531062)) (q (w 0x20b464185690db2 0x1dd41dc82d68a23 0x1a242888cb90b2a 0x141c23a8569003e) (w 0x20c2288cc83080a 0x20b4419807b060e 0x20fc26c889b00d2 0x101464185690a22)))))))) (q (q (q (q (q (q (w 0x20bc41a882b003e 0x13c21c45119046 0x10e62028951189e 0x320c21c84191515) (w 0x15a4202850706f6 0x13642f9894c8873 0x141c1bd843906ba 0x15a414a84051906)) (q (w 0x249c24289248873 0x10e4499841901aa 0x12144814439852a 0x244406a8419120a) (w 0x18fc28882950872 0x10661318273067e 0x1b4c0c48c7d0589 0x1c9c406860b0c22))) (q (q (w 0x94418d8add19e2 0xb5c16988df0632 0x1ec42786750bf2 0xe245bc84a70772) (w 0x277c14f856904d2 0x22542028507090e 0x6160c2811a858b 0x174399880d0dd6)) (q (w 0x3540798cfb04a2 0xf4c43785f70706 0xb145ea8c4707b2 0xa7c2b4868908a2) (w 0x1014283847504ae 0xee411842c59906 0x32e42ca837b05ae 0x320c2838475058a)))) (q (q (q (w 0x8c62b48689080a 0x18341018167124d 0x15a43198645124a 0x11444894203853e) (w 0x14441188203058b 0x98c139833f0c7e 0x114428842038832 0x9cc19f82630c7e)) (q (w 0x46c0c4884c8463 0x3bc40588630cde 0xd54239840b176a 0x1bac67d886d02c6) (w 0x197438f87271302 0x2ff40ec860f1206 0x18f411888ff01aa 0xcfc288829504ae))) (q (q (w 0x240420c826304e6 0x732101c63f0406 0x18340b3422d845a 0x8c6149830682cf) (w 0xc1e12b82950b9d 0x78a18cc60d1439 0x119c4af431b8232 0x4e626a8138867f)) (q (w 0x247219fc203067d 0x29b44b94383889e 0x117c4af43d999f6 0x10f4346440b8406) (w 0x270a20cc14106ba 0x1bc346417782ee 0x193a21cc1090246 0x10f6077810b15ae))))) (q (q (q (q (w 0x2fe31b84e3017d 0x18dc1fc8455100d 0x267a239c92d194e 0x21ec42d84b3060a) (w 0xfe41aa84a70a0a 0x168445e45118b7a 0x128442d80d905a6 0xd742de8511100e)) (q (w 0x291a288c96106b2 0xade15b82d30936 0x11cc4b1888f0a21 0x24b406b835d06b2) (w 0x168432044738706 0xc1414489810f9e 0x223c43d80ef12c6 0x7cc4f686f5104e))) (q (q (w 0xa5c227891d01ae 0x1902288c83904ae 0x2c3e783f119de 0x10f43468981071a) (w 0x7cc14b810d020e 0x12cc37989b6887b 0xadc42d843d0882 0x25844b1888f0ca6)) (q (w 0x158221ec1f310f6 0x35c21e8ca707f2 0x11cc288844f123a 0xcfc205892d1072) (w 0x102e485820312be 0x314c45284830d19 0x11ce63c868c887b 0x9c152843d0705)))) (q (q (q (w 0x10f60de87148707 0xdfa288c4671071 0xe0c28845618056 0x80c4af890b0816) (w 0x15941ae802c8707 0xd6426b83de8817 0x1aac3e98b7c87bf 0x1686233881c8ad3)) (q (w 0x28922dec4671079 0x11d428345cf849e 0x113c49144758a0a 0x17de227884e8be7) (w 0x31822fcc4d1137d 0xf3c41e46118aca 0x18fe47389168c7b 0x1052336c07b1261))) (q (q (w 0x23ac2cd467589a6 0x100428346bf848a 0x110431086968d8f 0x1a5e1b184d70d86) (w 0x16220b3c1671599 0x1bfc4d546df8222 0x23b433c46e790c6 0x1bce1c286d88ddf)) (q (w 0x1bba385c5871875 0x1bbe16987790936 0x2a0a3c14702a9 0x2a1a0aac4a70942) (w 0x9d43cc87270bce 0x6a416980d91322 0x119441f45e78936 0x119443647119222)))))) (q (q (w 0x11d463185068e2b 0x1d2e1ff834c8e8b 0x14d62dc83630a69 0x2e4c4918451107d) (w 0x2e1a2dcc9231332 0x158c34b866f0e96 0x1e644998b6f12c6 0xcf4318872508ba)) (q (w 0x2afc56d45638b72 0x4ac4b1805d16de 0x36c41b8cf9146a 0x9b412080c7019a) (w 0x179c43085630cba 0xcf40d484650e22 0x24444ad80bd0ab2 0x158e4a0829304ae))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,419245489656327940694835022079388746301444),(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,10939588632),(13,38387232159458098867011637),(14,9187491968584946090036),(15,1843257),(16,10920940896786176974853),(17,779206857906569349),(19,1474612),(22,1044949476249747589),(23,139104865665144),(25,9002857885867424759941),(31,968361341327933576),(32,38387305766268417840873500),(35,19185017532748789600633554892381428970491161101379034101121090),(40,75263528292709869007544406),(44,1108003719927357575),(52,140204713124072),(54,7564070381167729320071),(57,923348437818286213),(61,138555177050236),(64,386578382959305066761281567924922548912145),(65,8892371098750474723463),(66,7674750854955835465861),(69,74357977846845786440712392),(72,557137701888180993713438138454),(73,1148536114828820639),(74,38365811920806453636391324482660539411576364630033),(76,549710364621833915466157047953),(77,1139543209023914137),(78,828761848111423633),(79,38690238422648847967100957),(83,5030552625516973389041000359534712),(85,80273342496881),(87,555403963741229304007259558854074091192364),(88,139100973105333),(91,130879428319478576329457717),(92,129660319644891343849947155),(93,101165338615944),(94,67),(95,140202431144086),(96,1013431975708008605),(97,116010960257179),(98,7748474768760792842387),(100,6247281771453190981323753208913926),(101,140200551743609),(104,1008892088639291413),(105,93997782959210954748215321),(107,139103322169497),(117,316951037916410585839112019990),(118,7646782895130054720405976321114141),(125,136901949825181),(128,1035951067718557792),(130,72542965596745134601592964),(132,905309847033135237),(135,8523395679379462021252),(137,7933050298088102748294),(142,14020102025499227160605),(144,567659611894114294978831787170373013356594),(147,9187325324955051303060),(152,1032478867289171909012273487901),(153,14093889002893778731070),(155,74055598637826859120976029),(156,9224385467181551575197),(158,75566055071188231870718099),(160,1040449724912705683),(161,306291186820306705427460282050743223779381),(162,110513066549381),(163,547226323740560419559297925260),(166,262463237744553761984097738756),(168,139104932503700),(169,136349642858549),(170,1013431426018943109),(171,8191345248066774179987),(173,544756487405648520216740724872),(176,117656402206806),(177,123709488234655),(179,1121523315238314168),(180,9371954918371362455710),(181,262463237744553761983627837444),(182,389300641935232441916208542080267184160785),(183,1108007568822427783),(187,2531914614652355290986327220868982798391040932691247874072),(188,4686036006804967432286),(189,9408956502255955337336),(194,693263348105098293408602136584),(197,711654512695975969),(199,218259904036963),(200,224307217989731),(201,1108009218089869447),(202,66800826284575314177892488),(203,1148557009912430780),(204,557140121105158536195325837469),(205,574474001627545014367587459225),(206,1116972980930379801),(207,316951037953259037990458802207),(210,9408947495057036656859),(213,2531778426083681900221251404773470902758985703825022189634),(216,1396198901773959218),(217,11544076420),(223,262474420603587145679784525828),(224,316951037953331121976131756079),(225,16912449623),(227,12819161239),(228,15436464295),(229,15436406918),(230,126455515504774),(231,7707872789505382206846782975893585),(232,14020097521898996146236),(233,139100905914530),(234,89464680084048367409373201),(235,126457260597391),(236,132506252402895),(237,37783433354930696478933021),(238,77078097884006443725979810),(240,1612345848116297798),(244,140204713124024),(245,37480611392548597035008028),(248,8781695141207789461705),(249,1013428126947205273),(250,131953946140816),(251,13208422760010325221414),(252,279808000370424893023302664236),(253,1085498367919530129),(254,102266259734690),(257,16711024712),(258,107598382910851808959635501),(260,11879620740),(261,1085471976150442146),(262,9408979022450364006557),(263,309521885896220999690804895773),(264,1085468676138983581),(265,767599900425277034180267909144),(267,2596462902913688551228468728627238),(268,38690312250158638963269679),(270,1337638915230441525),(272,1693422187489140792),(273,4722929494952386535477),(274,631425288912419899384035377314),(276,62871743390167550533894278),(278,126456656355462),(280,38085775481317438519959605),(281,9335137986467121537110),(282,1144046262788145343),(284,12348547133),(286,9408960997608574828742),(287,1693477163339030641),(288,11363757331797856657444),(291,174245343525676030733549321496528544890900),(292,15975348772983399637028),(297,9408979012007017152713),(298,123709488226449),(303,3911007009242331013124),(305,136899466231880),(306,631423777459952433327421112520),(307,12081062043),(309,770037394747716157782482468902),(310,11363757330148387864621),(313,136896714440756),(315,115154243070420634845888534),(316,9002839869819446263940),(317,684627416702812281),(319,16913186940),(322,1139511872942522516),(327,140202162659535),(334,7896021699202881994838),(337,15237587135462965567582),(342,136351858229301),(343,131955757547545),(344,37480611401557445557133340),(345,463926290714894361),(346,1148550407003512884),(347,4722929499901396426781),(348,129359563983575473029791770),(350,1013428127148531847),(351,7674768869354344947848),(352,64987400661665223802036359),(353,905307647808536711),(354,123159664394265),(358,93701159823486683441709081),(359,1387164214594306101),(362,114852675792884723244965917),(363,76775681939149551442723022),(364,8892371098751414640836),(365,140202833838299),(369,76473561187221734788710557),(372,1139547611030028469),(374,103915527094324),(376,139101979844796),(377,1013430876330598559),(378,1603338098971279413),(379,1135011022027219100),(383,9408924972110761762978),(387,463926290513338390),(388,1121516718168203417),(389,871548477452536443168008413201),(390,8855419053362740609158),(394,139103322202327),(395,9187491969136782942353),(396,136904701665481),(397,732891937394461595933020971029),(399,104465954111549),(404,8855450585157538005193),(405,13208413748962578186278),(406,272378244514438206083052126230),(407,67103426737414140121596054),(408,113945944516671206509568101),(409,887298196832829572),(410,896305396087570564),(411,950348591616016516),(412,124804368744580),(415,131948912115737),(416,126458199195687),(419,13423386756),(420,13691822212),(422,123709018448029),(424,108202698242201285311119367),(426,123709488210079),(427,12027664488512367419398),(434,999917328669024391),(435,609136323133350497794323972231),(437,13134550210374361653293),(438,1035941177416278150),(439,13208765033582005379170),(441,900800198816596089),(443,15101313229),(444,74357535124984168784773257),(445,1044956623545114822),(449,16107044936),(450,117661166649369),(451,15053020595190753755202),(453,923326993851793540),(454,8301958157964865118341),(455,69823768085953089964859545),(456,932334193106534532),(458,11678310551),(459,986377388634980484),(460,828746454143213703),(461,9335065932723589333078),(464,2576175538829649066685521377902640),(466,16980090932),(469,1044947826982305928),(472,9408852910117939150934),(478,8855504629451168391316),(479,134705074331846),(482,2941237),(483,285858029665093445140388143360172914603925052773056556),(484,129661352860747545828704270),(485,316951037953344632775013548088),(487,138550613057660),(490,9408965512753544028359),(491,1878051627651858452),(492,38690312263664489841549337),(494,8523395679381877997679),(495,71939388270291888180371598),(501,1080973868241920017),(506,1085491219885858916),(517,8892371093253386739845),(521,1148550411231764639),(522,1148544913472446654),(523,2474681780119004701627357191184404),(524,594281042256102087718092349572),(527,15101296735),(529,132506252460177),(536,125732343992048642205089842),(537,1148549861476106441),(540,72542965475144645926355090),(542,314474553374930043813652324374),(544,122060220711062),(547,1148536115969646727),(553,15101296847),(554,9408947495057036632279),(555,139104395829405),(557,846776246755074196),(564,132506252443853),(565,103366576767141),(566,77078356133924276428005582),(568,14020102025498287923291),(569,8855265901834593779844),(570,15101288656),(571,626465065425896260254897348744),(572,7785431311701242953865),(573,2535563663694314068745031096877060),(576,911162558709727166457323446351),(577,968384433152532615),(578,463926290714894356),(580,1010196854899879905402200621122),(582,1337639466194239544),(587,7895670381592065777684),(591,9408956492909435781240),(599,15237587135463770931294),(603,107599010140684363212816437),(604,1040449725516685447),(607,2576128491667288936085707345477676),(608,314470321470415540720478142508),(610,3984960646211978002468),(611,136353804779640),(614,2150173131189928875084353894891550),(615,17614218290707897049534109230584676396),(623,628949710511852173540000514204),(624,9298194910891219525652),(627,1148553159608090783),(631,11363649245956555579442),(632,628947897159989211547749826710),(641,1013430326641549469),(644,13135104154777997049892),(646,1148555360644874430),(647,1884387),(648,131951596871792),(650,1396172513092214806),(653,1387226338746081305),(656,1144037465621373086),(658,905324690842787975),(659,1612349146718330950),(660,1148557009375387855),(661,55615273643698657136410677),(662,42041297811278973624367270467169624084),(663,1013430876867526815),(665,16980295780),(666,8892375605649576943782),(668,196819964190821),(673,38388006967745193089622047),(675,1108005919286091926),(679,4259926916280068514789496440593174179065659423),(680,684627416702812233),(682,28409332016489677506128721559780861340170324181009),(685,124824616379946375282081811),(687,131956832010345),(688,7674750867053080780933),(689,76775977064519133492650037),(692,38388007003777839204630584),(693,1612358493171146853),(696,9408924967162288111778),(697,1139548161256030396),(699,4722911477255341801510),(700,229260254863442),(701,1148550411634614491),(702,1787965339506745350),(703,14093884498194371297374),(704,115457138711704185628008527),(705,15101313117),(708,1040449725516660871),(714,136904701567177),(715,13209201878897367883780),(716,37480722248663321169739820),(717,89464680084048367275155473),(718,139104395952301),(720,85772108505116),(721,9187514494832574906515),(730,1148557009912176828),(732,1144051210053664894),(734,138548666663033),(737,1148557008704086178),(738,1085481869137510536),(739,7379368705414207340568),(740,1148519071861719197),(742,581026481250803765),(743,1085495067304075437),(744,76776087717969680070328476),(745,277331515939669825596911108140),(747,108505815185863076356096080),(749,6788973845004851929189),(751,10920936402533606522905),(755,37782658434060210990915613),(756,9408947495606993428642),(759,68628656917393945570558381555719143527),(760,927846537203146886),(761,139652339056761),(763,117658214146076),(764,8892344074405139898569),(766,7707625167042290613445144036737044),(771,139102986592444),(776,1085494517279514710),(778,9408924972109419585698),(779,13134644792563942072373),(783,9150598493085333971064),(785,1139511872942645421),(786,122060220711091),(790,1148555360644817055),(798,138550612819992),(799,139103657705574),(801,1603338648727339013),(803,316950433490340223476616806445),(805,968375085625974920),(806,16712007864),(807,1396182409099517974),(812,15681065584774447800324),(814,11363649243757330972692),(816,7895909108658213396501),(819,1013430877068337252),(822,138555176222816),(823,123709756727453),(826,1148544913673773246),(830,76473782561597090781708341),(831,1013429776953188485),(832,139103456428220),(833,139104060407996),(835,169328817643545),(837,59380540940341),(838,131951194325124),(845,1387164214325846036),(846,1387210396834111508),(848,1966243),(850,140203706269886),(851,138551887888453),(862,1144050660901134433),(863,2596428236361126722888453601828881),(864,11437553313641474023449),(865,1040455223410835663),(866,75868581696523863821312205),(867,123709823754385),(868,1823994134176776196),(869,1842008532686258180),(870,3514711),(871,14130782489941484732476),(872,1400758030899666997),(873,3514653),(874,3547445),(875,123709823721617),(876,139102583455768),(877,2596428236965737314759492095311940),(878,38388006967740244951531551),(879,1040449725516734599),(880,136355549610089),(881,1013431426018992285),(883,49186304117568723906757271365618147352),(884,3449113),(885,3514649),(886,3547417),(887,63140865368410444705180482114416779289),(888,3416349),(889,1139528366891925590),(890,1013430327111630998),(891,3547421),(892,26296424243130092059090964),(893,69822882403525879189782660),(894,2576175538829796645141711352627231),(895,1080947483116707864),(896,77078245480486927143993488),(897,3547423),(898,3318049),(901,2576175538829575270707525514035229),(902,3481897),(903,3547433),(904,139651399745662),(905,2109620692288900960889202582781972),(906,109961766223897),(907,139104664338552),(908,1148557009710866622),(909,1842030525603495980),(910,8265132189719948656664),(912,2531625),(913,3449141),(916,943342954769967026144683524116),(917,15089733919009360986118),(919,21104030014093996422269793254708199468),(922,314474553079782138636379930655),(923,9335133486166498844820),(924,1783487581959700529),(925,139104932995303),(926,4103511361706824297865518482581042586588905538),(927,126035128889807458127323172),(928,120958427046041),(929,968387732626989206),(930,8301971695152026288152),(931,1108003719121936531),(932,3318087),(933,132506252320925),(934,8523395679379461947524),(935,1085491219885858953),(936,1085497266528518319),(937,3481929),(938,1080973871395962929),(940,1044945627757322376),(941,93703115043176287442223124),(942,314474553079800153584981114928),(943,9408884439714182652111),(945,1387141674337476628),(946,9408924972109151125670),(947,3416405),(948,130879429445378483172081717),(949,232751467802116052264348237846),(950,3514709),(951,14093884498193834295327),(953,905324690708570245),(954,981897982155882520),(955,89464348029144242762154022),(957,3137895),(958,846778996876517541),(959,139650057355321),(960,7674750867053080682641),(961,1148550408480137378),(963,15385129552409084207124),(964,3514721),(965,38690090808139122095718408),(966,80273342496868),(967,900800198816596040),(968,1134987379439861884),(970,131951059828785),(971,136905640345657),(972,3481957),(973,122060220211335),(975,170432825565231),(977,3449191),(978,111225898279994892218925073),(981,1013431976714641553),(984,9335151503313519001757),(985,1143994578694602878),(989,1085468677414076575),(990,38388007003778938716012600),(992,314474553079809160784370073648),(994,963850593599782998),(995,1035908187637710950),(996,684627416702812184),(997,1008886589873487968),(998,1144040757645901877),(1002,9335065929424181543044),(1005,16980582581),(1006,13134568226422339960885),(1009,13422764137),(1011,132506252435657),(1015,9150292209824074612856),(1022,77077913376015716858478749),(1024,3800484180133685788680),(1025,51177427936563469323099978281175384070),(1027,1080983771162443888),(1028,9002839869819446263945),(1033,1387141674135920660),(1040,15436030057),(1043,140202431144134),(1044,1117012568181407864),(1051,32038969451238373051219972),(1057,1108003719121903763),(1058,38690238422648848235561013),(1061,1724912745901867030),(1068,14093889002891697938463),(1073,109961364504585),(1074,14362632313),(1077,711649014467035166),(1084,6287861445940965769256792995545094),(1089,886458763938104537795170598950),(1092,1148541615004549255),(1093,38690312209626244867072031),(1094,1108009218089869462),(1095,1144052859924390009),(1097,119860593524836),(1099,1139542662220849300),(1102,123709958004941),(1103,98966516703367),(1105,828761847507329157),(1106,968375087102369939),(1107,1085491220154384591),(1108,1148555359906750654),(1109,9408852905719624155286),(1110,14020097521898996146268),(1113,1148541614803247305),(1114,1130504673687797908),(1115,1148555360443572383),(1116,1121528264047263928),(1118,4722911475603188654100),(1131,126034501659974903068532756),(1135,93091900048575593386844185),(1136,1396163716999168007),(1137,8265109703064537825376),(1138,1121531563521515673),(1139,2072663),(1140,89464347849000257130381348),(1142,11400641839687277518884),(1144,1724949034148102200),(1146,5172623587369781914494649096257638),(1147,14020102025498287628341),(1148,1116979577059745815),(1149,12617973809),(1150,138551887888505),(1156,945879886487989155487096758294),(1165,1139543211977023645),(1173,140200551743650),(1180,14093884498193834369118),(1186,38388007003775639510040632),(1194,105014904504479),(1196,828759099332354205),(1198,93391585744695292663595016),(1205,123159664599136),(1206,15034138745),(1207,77078245480483081605071047),(1208,14093889002893778599998),(1209,14093889002893778599967),(1211,93701159967618915289726998),(1212,3416421),(1213,136904701452423),(1214,1098977826827378841),(1215,1049465172115726541),(1216,3383607),(1217,1720444885033295903),(1218,3416445),(1219,3456788386828252150479423526943288122042105862),(1220,14093884498193834369086),(1221,140203706269907),(1222,66498963570875804693971084),(1225,136904701452472),(1226,11437373172956122226719),(1228,139651399532631),(1229,3383679),(1230,3137917),(1232,1148541614937530575),(1234,1013428127551529110),(1235,3121521),(1236,2596457951153642117196160751599696),(1237,89464237222579010938470408),(1241,103915527094429),(1243,38388007003775639509966879),(1244,1148557009576755357),(1245,138003139313814),(1250,139104933036264),(1251,64987179143083960426365063),(1253,2548021),(1254,4464391318154217029652),(1255,1387175209240657940),(1256,1040449725517078678),(1257,139104933036216),(1258,3449173),(1259,2596462900193605457090606491222064),(1260,1148557009576886460),(1262,111225898279995991730552877),(1264,2596428236965737301223951181414420),(1265,139651399532613),(1266,132506252443849),(1267,136905774579798),(1270,1040455223679312073),(1272,262470492037476332793191841836),(1273,136905573982392),(1277,7933005284632488460420),(1278,1108020212937572502),(1280,132503500660909),(1282,105015844151461),(1283,3416373),(1284,1116972980930379896),(1287,572013784303312944),(1289,101165338640517),(1290,1134990675491397656),(1291,1139547611097391305),(1292,3449209),(1293,9408979024645091754056),(1294,136905574113481),(1295,3383655),(1299,1819512527466643500),(1300,140204444647608),(1301,707149264204226696),(1303,5756073284213538881668),(1304,1603338098971320373),(1305,855785096418181265),(1306,136905372786872),(1307,99516339658888),(1308,76472860107361394691244233),(1309,689133764974657566),(1310,139100570386589),(1311,1040445326731427912),(1313,3121461),(1314,846777897163235461),(1315,11400664367032471093308),(1316,905307647808536721),(1318,905324690440110225),(1319,16712007833),(1320,1121523864926076952),(1321,2150128559605231334346751075393563),(1322,138551887888481),(1324,16643924073),(1325,109961364119576),(1326,14020102025499227463740),(1327,1387141674337476644),(1328,309519165997544756919495245870),(1329,12080414777),(1330,1333132017067753480),(1331,1783483730447679532),(1332,1148557009711120606),(1335,316951037953259041289195110438),(1337,316951037621258201802096492582),(1338,1085494517682479238),(1339,1098981675722277045),(1340,1139531116677685405),(1341,1396149973103845414),(1342,1072180899449401205105204068390),(1345,38388006895662857221095455),(1346,136905574121703),(1348,15033630807),(1350,11678310534),(1351,12752126013),(1352,1085498367650955437),(1354,15385161086949304737821),(1355,140202833731785),(1356,98966516727829),(1357,1148550411634221218),(1358,1008926177124515936),(1359,963839047318216790),(1360,117653515968549),(1361,93095183704130351977086996),(1362,139654620971134),(1363,1148521271421845649),(1364,1080973870121197640),(1366,3547447),(1367,169328347742233),(1368,14362935417),(1369,117657945710616),(1370,16107765865),(1371,102266460979345),(1373,3481969),(1374,9408699766287916875924),(1377,11363446580124630417433),(1378,900799097895395409),(1379,8117414155484079988869),(1380,1396172513494687769),(1381,711652314142883973),(1384,1148557009711120574),(1387,1080950780511256639),(1388,38388006967746293204910118),(1389,89464237222579010938388488),(1390,132503634845858),(1391,1059715363866613566029454286868),(1392,1134992876326625373),(1394,8043748802220925706402),(1395,472924530878606755273587867656),(1396,114852675792889672457035868),(1397,38388006895662857422422047),(1398,114852675792889672456642605),(1399,1004398385019617423),(1400,139103322112205),(1403,316951037953344634974104174639),(1404,1085494517682479270),(1406,139651399532569),(1407,9408852888673972379805),(1408,8228180198764080906376),(1409,1032480683002407281767987511332),(1410,1020101282609616534361581486133),(1411,1085498367650930864),(1413,999917328065093785),(1417,3457034754751937715054166445518390397021339654),(1418,139104060448925),(1419,115457138711704186299146334),(1422,74357719596934552016502918),(1423,1035947774888738918),(1424,3481959),(1426,1112492474403037348),(1428,136903627571381),(1429,3121509),(1430,136347495505989),(1433,1108009218089869510),(1435,1148522921024987298),(1436,115154907193743536816971877),(1437,684627416702812257),(1442,31133566426179750529892369),(1445,101166278189191),(1446,123314603042287727034376258),(1449,1008905282778824725),(1450,968375085223280787),(1451,314474553079782138636850036784),(1452,170431215026229),(1453,140202632265839),(1456,1396149973103616019),(1459,136352864600151),(1460,114852565098909483380998204),(1462,170980971159605),(1463,107599010140684363212816420),(1465,140204712845471),(1468,139103322087625),(1471,1148536116574019785),(1472,9150589481488032718968),(1474,8264848494286016135264),(1476,38388006967745193223880735),(1477,828748653367836819),(1479,7932996253789706584092),(1480,11437260579666500247577),(1483,14020102025497213894715),(1484,14020102025497213886493),(1485,9408965508355497582782),(1486,13208377720715449483311),(1487,115457138711704186298810415),(1488,1040453574143393993),(1492,1013431426018943123),(1493,262463237744585288282276012038),(1494,1144011620587798544),(1495,9408924972660920287408),(1496,13134568226422474448964),(1498,981897982156275784),(1499,1720514704223068254),(1500,1148550411634589886),(1501,8781695141208057897161),(1503,114852675792889671651303469),(1504,1080987063992262752),(1505,1116978479696379925),(1507,74357129229031411410845828),(1508,118203875909655),(1510,11437233554769395834905),(1513,9150301217023463555192),(1514,981902380337037398),(1515,9335169515514481582200),(1516,9150598491985956544632),(1519,7708197100478522779962659396091940),(1520,77078171598925696362324088),(1523,132506252443793),(1524,8560329699926614810760),(1525,8892371093253386739848),(1526,9150670547930928717944),(1527,15034024023),(1528,2941239),(1529,1616826354844975142),(1530,122408425186410819356295234),(1532,1720445434923302971),(1537,136354475212887),(1539,1135033556780458077),(1540,9408956494009484279928),(1542,9187577558970179502192),(1544,136905708437685),(1545,8560329705974398500998),(1546,1040453574143320214),(1547,1391668916484743172),(1548,1044945627757215876),(1549,9076843046387410583686),(1551,1044949476451098822),(1553,9298239987020003795016),(1554,11363464597822077575188),(1555,9298240000214143328352),(1557,7674764379501364314244),(1558,14093889002893778731102),(1559,9408965512754818957487),(1561,76472860107356446552948760),(1562,74961702832839809687953528),(1563,963857187447447575),(1566,111228886940776205038501992),(1567,77078097884011393944461510),(1569,981886983952621719),(1570,123709957988553),(1571,123708951306399),(1572,314474553079800153585719410768),(1573,309517049787010571166598676524),(1574,77078245480486929828659406),(1577,905324692319182981),(1578,8486484173537817460935),(1579,128453091209504457470115888),(1581,631424986976117399559463297158),(1586,63475626843488841006393312808362819646),(1591,702645113142878232),(1593,828749752879423623),(1594,115457138711699237825658942),(1596,101165338624135),(1597,136904767733784),(1601,132506252460233),(1602,911162558709727164257830043665),(1605,1855553423341846584),(1606,85768618287125),(1608,1144000075715223573),(1611,136905372541081),(1613,9076883578784056991945),(1614,1148555360108077278),(1616,139104933036185),(1617,1148550411231813822),(1618,1013430876867518665),(1619,140202833797328),(1620,1121528814003601508),(1622,136347495768137),(1623,139104932782233),(1625,2924853),(1626,981888634763567250),(1628,123709488226505),(1629,563012082741321781),(1630,123153423343712),(1631,136903627546777),(1633,11363464596172608782365),(1634,139104060407965),(1636,16711868597),(1638,8117414155484080029829),(1640,11437841561061264105503),(1642,1108003719927685270),(1643,136899466543252),(1644,1878068121400131637),(1646,302086991293749620346058063892),(1647,7674750867053080682629),(1648,1121499673456427156),(1649,77078245493997728710770894),(1651,1085495618804056136),(1652,136905573982361),(1654,3837386693622704308277),(1656,136905574195431),(1657,9335151509363181977757),(1659,572013784303312916),(1661,1396185707030241305),(1662,139104932913353),(1663,139104932782264),(1666,11363865441278657732658),(1667,72846082648514208631816216),(1668,1085487370991116421),(1673,13134590746619500068900),(1677,109961364316184),(1678,13423018105),(1681,136352864600089),(1682,16644636697),(1685,2576123542325499852548789250588680),(1689,136353804001366),(1690,1139530566855147724),(1693,9076870067984168173734),(1694,8781690632659889864870),(1695,9150157083690223968276),(1702,3800484180133685927944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755172 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x158c4b48caf0e21 0x18a454245638b72 0x9c66485b88d2f 0x158e2dc85950ac6) (w 0x16e612b81a90e25 0x6a432e8cb316dd 0x161c1698bde8e23 0x17441b8ada8ec3)) (q (w 0x1b54095826d0482 0x31c06680db0e1e 0x6a43ee87110f3a 0x32fc01382570526) (w 0x2404496833d0b0e 0x59c05e89251252 0x26aa3b8c2ab146a 0x13bc02e82c711f6))) (q (q (w 0x31c38786d50256 0x6a45b787110f3a 0x3e406d883689df 0xa2432e826d0482) (w 0x2f455686d514f6 0x1a323bcc1a904ae 0x1d1c22287ad821a 0x1de43ab83750696)) (q (w 0x158c40a830500ca 0x141c26c83e10802 0x201c253838d0a02 0x253c42d887b0cde) (w 0x18c419e85e709de 0x95c51a86a1071e 0x183c3618cc9004e 0xf1a3abc2ab13e6)))) (q (q (q (w 0x19dc261858d0596 0xc143b786730c8e 0x95c05e86530d5a 0x8f2339c7f90fd6) (w 0x8f631884d912de 0x9bc13882cb130d 0x3bc07c8cd7018e 0x1b5453d82890376)) (q (w 0xc143398647155a 0x24ec49b88730d5a 0x19ce3298257017a 0x22b418287790fd5) (w 0x1d5c1c1890710da 0x28d4350838f0ce6 0x158c66480270556 0x7c305860f047a))) (q (q (w 0x293c29e877113e6 0x25ca11ec2ab02ce 0x308c4368b051336 0xe3c33487570706) (w 0x9c1558a350d42 0x194c527853d1992 0xe1c07c86ca8ce7 0x79c2d68289034e)) (q (w 0x1f040dd8aad0e1e 0x1e540cf87f900ca 0x1ab4182876f1022 0x24dc48188730cce) (w 0x158c32986731276 0x136426883e104ae 0x141c013853d0966 0x293c1c7801f0a02))))) (q (q (q (q (w 0x1a840b380bd1992 0x1c420f3c2ab146a 0xcf412b8293084e 0x2404496871d0ab2) (w 0x126424581e7124a 0x28d411e84870936 0x1ce20f3c2ab02ce 0x2b6c3bb805f0afa)) (q (w 0x1b541368241106e 0x33406d879d0e1e 0x2f42c387111a26 0x15640d4833d04ae) (w 0x764683874480bf 0x2074337805f1072 0x20ac418833d0bce 0x7c6648595004e))) (q (q (w 0x79e0f38835105e 0x240411ec29300bd 0x19343158567004e 0x28d4492892d0c92) (w 0x18c441789290556 0x13be19e84ee871f 0x238413682411755 0x1e7455686d50492)) (q (w 0x161c05e87dd0e22 0x10a42acc1a904ae 0x95c27788ff120e 0x18c4324862b004e) (w 0x264c00f864d0a7a 0xc84668886c8ccf 0x19e42b182c715fe 0x76c4268425115a)))) (q (q (q (w 0x1cb43cc85170bf6 0x197439488d70e4a 0x23fc48385590cce 0x161c00f81a909de) (w 0x14f44c985cb0d42 0x18ac01382570c9a 0x20aa277c6310c92 0x9c277883500be)) (q (w 0x18c44c986490c56 0x13be1c7801f03ce 0x14343a284fb0865 0x158c3b08213103a) (w 0x1c9439688ad0f32 0x109432e88d70e52 0x183460d835b0852 0x159c50e897b0c16))) (q (q (w 0x17c2ac82571056 0x20b401385530352 0x13bc15582a7106a 0x79c31885cb0b0e) (w 0x20b202fc38f003e 0x84e10182ab089a 0x84c51a844d1239 0x17e0f3805f0406)) (q (w 0x31ec2b3844d1205 0x17e02f81e7122a 0x141c3ba84010dcd 0x1db4216848708a6) (w 0x1c9439386010e1a 0xcf400f869d0b72 0x225c54c41e79056 0x14f441881e7018e)))))) (q (q (q (q (q (w 0x1a5c18a802719e2 0x18a436c89f31992 0x19b4650882f19fa 0xa3202fc63100be) (w 0x79e05e828904be 0x1d32109c62b11c9 0x1e642a7425f8f5a 0x2f4168847a871f)) (q (w 0x97c083874c88f7 0x13be22e890284bf 0x211227dc45d10d9 0xda4278431f863e) (w 0x1ffc4518a3b10d6 0xb9c420870b048a 0xc7c01388a5063a 0x13d443d886d07d2))) (q (q (w 0xc7e3578689085e 0x32d4346804902e9 0x42c509864b114a 0x1b543f58a5c8093) (w 0x124013825704de 0xc7409282c7018e 0x18c418f83090216 0x1abc1558a3502ce)) (q (w 0x293c29e865300be 0x1fe436a869a8093 0x34ea18ec6af12e2 0xda436f804d809a) (w 0xc7401388a50d1a 0x49412f80c70966 0x1a84085864b1426 0x18c417c823509f6)))) (q (q (q (w 0x1a241558a3502ce 0x4fc0ba423580be 0x31cc55b80a90156 0x161c248875d158a) (w 0x80a054ca130476 0x192c054813f88ba 0x8d402484fb0216 0xaac51a86a102ce)) (q (w 0x126527853d00be 0x13ec054c10b0e85 0x59c02f804906c6 0x124402f40498556) (w 0x8d45c4813e846b 0x13bc02f8049097a 0x126155816700be 0xb9c4528a4508e5))) (q (q (w 0x162211aca3701ca 0x4a43468369009a 0x1362178a3b114a 0x42c562818b09f1) (w 0x16940268a131146 0x13611a86af185a 0x97c27d810b1425 0x1e244c1804d0966)) (q (w 0x22b43ef87e91336 0x1244277813f0d42 0x18c40248293004e 0xaac51a816700be) (w 0x13622e805e8093 0x2a9c11d8ac50bc5 0xb4c3db884d0b92 0x6a44228b03058e))))) (q (q (q (q (w 0x1aec35089031552 0xa4c09f8167009a 0x84c013864d0a7a 0x28d402485630c62) (w 0x17c248805f0556 0x17c657816714aa 0x2cdc51940498556 0x112c02f4167954e)) (q (w 0xaac4c9804911fe 0x36c23d4049809a 0x112c416418b819a 0x124026882b0b2a) (w 0x49c013404980be 0x138c0b78c5a809b 0x2ea419a405f904e 0x19fc016412782aa))) (q (q (w 0x3de07b8c3682df 0x128411ac0110619 0x8d2186c4a71752 0x19bc12a8235802a) (w 0x1194480431d8d8e 0x18ac3188c10863f 0x13a453443e9804e 0xfac40a44738b82)) (q (w 0x11ee2da823487d7 0x128625184ab0469 0x239c3148a1d0de5 0x122255c049022e) (w 0x17c23d44ef88c2 0x197c37985c308e6 0x45c473863100d2 0x17e39d86a10092)))) (q (q (q (w 0x6a432e87210b35 0x119419f89031016 0xa5412b823504aa 0x1c52034c31501aa) (w 0x129406a82950a5a 0x11ce2328902867f 0xc7c0348355067e 0xfa454284ab0a7a)) (q (w 0x13bc39d86290092 0x18a450e805f0ac6 0x18c44bd8c1a80bf 0x118416240698ace) (w 0x1a6024806906ba 0x1a2162c7291159 0x101c40640698632 0x1c24243859b0a0e))) (q (q (w 0x154c2c388d7048e 0x114448a8aa101aa 0xa542b186530d5a 0x17c03d804907d2) (w 0x1a41b882030b2a 0x172c18684328633 0x1bba19fc3710406 0x1b543f581a90aa6)) (q (w 0xfa414a825711be 0x1a403d85870092 0xd561b8820300be 0x1241aa84511229) (w 0x114442743558b2a 0xd6c18c833f06aa 0x28744bd860d1836 0x12431880690b2a))))))) (q (q (q (q (q (q (w 0x6a43b040698ace 0x80c2e58903156a 0x1e64034849b08ca 0x237c36a87eb0e4a) (w 0x95c02f84ef0cda 0xc6602483e9052a 0x19da19fc58703b5 0xc3418e43558596)) (q (w 0x1c242cd880b04aa 0x2aa448181a911ae 0x213410185cb156a 0x1241f482951202) (w 0x17e02f866d00d2 0x17c1adc4650091 0x13bc1f4804901aa 0xd6c47f405f8632))) (q (q (w 0x12202fc06900be 0xc32024c05f08a2 0x11b202fc433152e 0x22a034c4d91342) (w 0x136430583bf07aa 0xd6e1e184cc8633 0x126c1698a4711bd 0x2ab43fc89888787)) (q (w 0x6aa1eaccfb060a 0x2ba44d487df07ce 0x142c2d385870a7e 0x175c02341ab8ca6) (w 0x16040d5849509ee 0x194c29f850b1272 0x22e2023c5a70b0e 0x18cc59941ab8092)))) (q (q (q (w 0xfa631b81a487cf 0x9a173c2e7004d 0x76404542a7854e 0x12431989f309b6) (w 0x10ce264876e8117 0x12431784d30349 0x11c4ce88ac88db 0x6b438940478d76)) (q (w 0x42c09241ad8686 0xafe12882be88f7 0x2a2019c033004d 0xd6416044a586b2) (w 0x12ae4f6816e8583 0x9a266c4d7114d 0x138c13240e581ca 0xa9401342658726))) (q (q (w 0x134e36b8ab0854b 0x9a277c28f194d 0xaa401341af835e 0x13ee4be80268553) (w 0x9a13ec27d004d 0xb9401342818502 0xa0e141802685cb 0x9a074c0e9004d)) (q (w 0x37c01340e181c2 0x39e073802681bf 0x9a286c62b004d 0xb84013426184c2) (w 0x99e134826685c3 0x1dfa28bca01004d 0x9a4531452d84d2 0x158e52280268a7f))))) (q (q (q (q (w 0x9a2b3c623004d 0x9a417b45899466 0x165653b802685ef 0x9a2cdc809004d) (w 0x27401345b9957a 0x175e6298026813b 0x9a300c783004d 0x544013460d99c2)) (q (w 0x188e65f802682a3 0x9a315cb29004d 0x9a444f4631914a 0x5160a280268ccf) (w 0x9a339cb25004d 0x9a45a9467f8e82 0x1a6e1348a988d2f 0x9a142c285004d))) (q (q (w 0x1eec013469d8fb6 0x116e22d80268d8f 0x9a365ccc9004d 0x9a42bc427984f2) (w 0x3ee07d802684d3 0x9a1e7c3cf004d 0x2440134579916a 0x18f631e80268123)) (q (w 0x9a04dc09b004d 0x8cc013420b8416 0xa7614e80268467 0x9a028c051004d) (w 0xba401340b18162 0x84e109802685d3 0x17c2013c167004d 0x95c661416782e6)))) (q (q (q (w 0x4a4037829c82e7 0x9143c545f1824a 0x161c1e346d78aba 0x178c12e858f0b1a) (w 0x12cc26181cf0512 0x2ab44c2899b1576 0x1f5c12289450f7a 0x15743ec87d10f9e)) (q (w 0x7c11f8653101a 0xa14095827f00ee 0x24640b08091060a 0x28ec07788d9112a) (w 0x20b415285f10bae 0x9fa048cab108ce 0xfc42f1839b153e 0x914280850507c2))) (q (q (w 0x1f5c55d8027101a 0x2ac4152855d0c82 0x247404885f3003e 0x584233882d112a) (w 0xa2c4548340839f 0x19dc11585ff0ca2 0xc9419082c705da 0x17dc16a816d05f2)) (q (w 0x9fc2838487061a 0xec41ce8b7907f2 0x26140e784b309ba 0x1f643e88aad0e06) (w 0x7c406855d0c82 0x28ec04885f3004e 0xa942eb85f101de 0x236444a891902c2)))))) (q (q (q (q (q (w 0x119c4168ab1123a 0x3642ae88bc8123 0xc342fb816d85a6 0x2de41fc827f0a0e) (w 0x24740b084dd0762 0x9fa0e7c0911562 0xc341cd85f702da 0x73c280850507e2)) (q (w 0x244558891d02c2 0x37403787c482db 0x73e3b981250252 0x157412b80eb0be5) (w 0x58448e809102da 0x1dcc0e78a3b01de 0x7c233882d1562 0xc142a5894481d7))) (q (q (w 0x137453a85f3122e 0x2794259827f1752 0x7c0758c831236 0x1dcc0e78a3b0f8a) (w 0x5b6233882d1562 0x3ac202819513c9 0x73c0b6804b00ae 0x12e233882d1562)) (q (w 0x1d6a075c66718f1 0x19043ec8aad0daa 0x24742ae829702c2 0x12c2fb80d901de) (w 0xb2441b416d8122 0x1f6438781e5117a 0x2d432081a70346 0x1f142ae86d7048a)))) (q (q (q (w 0x2934509805d101a 0x3ac0b6801f0252 0x58448e809101b2 0x20b455888d91232) (w 0x24602585f708ce 0x29d42f98cf7122d 0x2de41cd82530a66 0x22f205acab113ca)) (q (w 0x2d413f82d31a66 0x58431d80d901d6 0x119c416804b0bee 0x26c26f416d8122) (w 0x1f9c0b686010d8e 0x12c0488c8313ca 0x119c4168ab1112a 0x17cc17f89168097))) (q (q (w 0xadc45e86530a96 0x2ac444a816105a6 0x20b402582a501b2 0x1bc615409188ce) (w 0xe6c05a83d3000a 0x364048892116f2 0x320c202804b054a 0x119c4168ab113ca)) (q (w 0x6f457c89168123 0x194c437819f036a 0xec45ea85f3188e 0x17dc48d84a704fe) (w 0x27943f384b30122 0xa4455881611906 0x119c416804b054a 0x13744db85f28123))))) (q (q (q (q (w 0x311c282886f0966 0x9fc558830d07e2 0xa94048891d0aba 0x26e233882d0096) (w 0x21bc27f84b3136d 0x5da05ac2f307e2 0x2f54456839d0322 0x21bc2d684d51896)) (q (w 0x2fe43b78c2d0e36 0x236448c84b30546 0xd520b6c6531336 0x16340908a610842) (w 0x178c2d685a70b0e 0x203423782450bc2 0x13fc3d5823507c2 0x1e7c05a816d0182))) (q (q (w 0x1f3c23388d90ca6 0x2aec3e88985155a 0x1f6436a826d0fae 0x95c48e855d0c82) (w 0xb6c1fc8bd4816b 0x2d42f985071166 0x2ac40b0827f0136 0x20b402582a50522)) (q (w 0x1e9204dc09108ce 0x141c2c2880d07c2 0x26c2548b1509a6 0x157432087d71576) (w 0x12c1488091123a 0x364551409b82c2 0x1f6436a809b0bee 0x24448e855d0c82)))) (q (q (q (w 0x12c14882a504ae 0x12e0b08467105a 0x40c17d8301144d 0xe00186c90dca) (w 0x532048c1a304e9 0x26e12b828b0f3e 0x26a05ac51b054d 0x77c0f1824300c2)) (q (w 0x30c287862680c3 0xb7c11b817504ce 0x2f542da82ef03a6 0x3bc38c8ad109ce) (w 0x2f3414582cd10de 0xa9c12b8291112a 0x1c5c0248917037a 0x248c32f89e70c76))) (q (q (w 0x40e06989148187 0xa9c12b82910186 0x40a061c049122e 0x245c15382570522) (w 0x152403041038092 0x1c9438685df0406 0x3c407a8879016a 0x40c53d828b05fa)) (q (w 0xa4446c89190186 0x245c0de82a704ae 0x185c48a40618092 0x18449085df0406) (w 0xa9c39287990e1a 0x2a8402489170522 0x2abc1534061854e 0x1861538aa100c2)))))))) (q (q (q (q (q (q (q (w 0xa5453d82fd0135 0x177c04dc1a70346 0x1c7c39289810e1a 0x236448c81bd0a36) (w 0x80c14a8049122e 0x176c48a40b593ce 0x279c0308049122e 0x198424b40b5816a)) (q (w 0x225405a89210f62 0x1840248917022e 0x274a05ac609052a 0x2fcc29c40c380c2) (w 0xfc419440f1837a 0x36416986f881eb 0x3d44f683e88207 0x48626c85051906))) (q (q (w 0x2f643378c350a0d 0x74449e414d9972 0x1ab44b887f1130a 0xd7466f841882db) (w 0xeb41d7868282eb 0x25942e1868282ef 0x13b458541919162 0x34f40e386a8833f)) (q (w 0x10fc30e84410b82 0x17f20e3c35d0c72 0x420e7cbb11656 0x7961af89a50dea) (w 0x58a11fc8f118e9 0x29f43e74253880a 0x138c34f42678fb2 0xa2a166c6370cca)))) (q (q (q (w 0x70a16dc257052e 0x186414041c391ce 0xb4c08e42df8c12 0x12f41828a72823b) (w 0x99e0de826685e7 0x287c17c8b5b0a4d 0x217217fc7cf04ce 0xa9401343298bee)) (q (w 0x126c33f885c804f 0x51c0ae4341890e 0x29ea0a3c1ef05d6 0x3f4145416582ca) (w 0x59414540fd8376 0x4bc05c416584ae 0x12c422940b981f2 0x329a097c3890726))) (q (q (w 0x48a0f7c4d9113a 0xe2a175c06f021a 0x25b21aac0e301ba 0xaac416439b8096) (w 0xb7c109406180c2 0x125c48b42a98552 0x31c14e82930092 0xa7600280610256)) (q (w 0xaa4550833d1001 0xa402e8049122e 0x1d447f801f0056 0xf5a014c29d122a) (w 0x14e407887a10c0a 0x97436982b881e3 0x16c42608a530102 0x86c2c8846f01e2))))) (q (q (q (q (w 0xbb40e7820f17aa 0x126c4bf880d058e 0x31c028827d067a 0x6cc17c812f0ba2) (w 0x82c00f827910de 0x80c42786c70a2e 0x176c32984fb123a 0x1a7410989210c32)) (q (w 0x236444a89190a1a 0x245c48a850b0052 0x294429e80610092 0x14aa014c689022e) (w 0x12448b8029003e 0x294429e8061122a 0x2eaa014c91f022e 0x12142c982fb0602))) (q (q (w 0x1a2c5b68ced01fa 0x95c45b886f003e 0x7a4109860b1242 0xa449189e71452) (w 0x24540308a510a7a 0x245c08b88d91232 0x7da014c91f0092 0x3c639882171642)) (q (w 0x11e248845d008d 0x24520e7c5cb027d 0x124448942178446 0x7d40fe421b8052) (w 0x1441938567044e 0x5440588233074a 0x2c648f8061112a 0x7d450286730425)))) (q (q (q (w 0x184193832100a2 0xa448981cf123e 0x11c48a4051923e 0x12448b88d91232) (w 0x11aa023c0291226 0x144306845b04c2 0x260a028c91f00c2 0x21bc32986af0d9e)) (q (w 0x225418789551246 0x4aa0a8c2c71242 0x84c30c850d0b36 0x19dc4d385e0839f) (w 0x28a449186530b4e 0x20342a486bb07de 0xc942c4891d0476 0x12448b81510416))) (q (q (w 0x143403080291226 0x2c4490821b123e 0xb9444a82ed058e 0x3c45ac405180a2) (w 0xa4c24b40f1837a 0x12448b805101b2 0x2b741934051923e 0x143427d82e704c2)) (q (w 0x194573832082a3 0x94456e880d05ba 0x6f42a688950476 0x2484575892280cb) (w 0xa4c0328a3d0b92 0x84443781bd02a2 0x245c44a891d0406 0x18401489130092)))))) (q (q (q (q (q (w 0x196028884f123e 0x24844918aeb10dd 0x225451e85c912b2 0x213c03080291226) (w 0x12448b81bd00a2 0x24520a8c293123e 0x247c0248917141e 0x245a0a8c1510476)) (q (w 0x247c0328049042e 0x82e38b820c83eb 0x82c49086bb03e9 0x244c44a81511246) (w 0x213c48f80610052 0x1920a8c06500a2 0x2c4490891f008e 0x1df42e4404782a2))) (q (q (w 0x98422d80471246 0x143427d82e701ca 0x184028884f02a2 0xe6c023c895123e) (w 0x15e416f870080a3 0x196232820280c3 0x2c6416839b123e 0x9141d0415180a2)) (q (w 0x247c4a4881712ca 0x2e7400041f592a6 0x9bc0d181a70c06 0x1aac499400184ea) (w 0x1ae44b4420b9262 0x1412105c20b0d66 0x12f442c420d9812 0x84e1f185d88423)))) (q (q (q (w 0x18cc1f3819306d9 0x13f43628c548327 0x64a10bc61d087e 0x193a0c9c0490726) (w 0x812021ca7b0086 0x239c0254205840e 0x86e4738029040f 0x32e461942278db2)) (q (w 0x89e11380d7062a 0xdfa119c3151471 0x1f541a4800d00f2 0x8cc1f8835904aa) (w 0x1e40038aca80f3 0x8cc1f889a502c6 0x1e113811716f2 0x2d40614079840e))) (q (q (w 0xbc11388e7016b 0xbc34e800700f2 0x346c003c00700f2 0x30e06b821a80f3) (w 0xcf46a6407980f2 0x95414888631062 0x20ec0248cff1066 0x1e4003882b0db2)) (q (w 0x26c55740798186 0x1e400384728437 0x8ce0038d22844f 0xacc482425580f2) (w 0x9542328049052a 0x119c03c8007044e 0x12458f407980f2 0xa405842279052))))) (q (q (q (q (w 0x20ea014c5cb11ce 0x2c601480d70466 0xffc119c4650ee9 0x2bc403c823284ab) (w 0x2c4101831504aa 0x172c03c802901ae 0x1e60038d1c8053 0x1912014c0c30052)) (q (w 0x12431486330ade 0xa40038d230163 0x95650381728467 0x1c11980b11075) (w 0x247a014c0790052 0x1b644738207016a 0x20ea014c0c30052 0x2c668e80799a4a))) (q (q (w 0xa436580070186 0x30c47386f30053 0x15940f84007800e 0x40df8350816b) (w 0x180c12c825b034e 0x62a6826f04ea 0x20e43fd86ff1909 0x6fe249881c8187)) (q (w 0x19da0f8c49115c1 0x297a103c48705a6 0x11844164233982e 0x244c31d804704b3) (w 0xc142a7425b800e 0x9e6182894484eb 0xdfa14ec623125d 0x118c48042a99a12)))) (q (q (q (w 0x39c152812a8567 0xa76231829c8573 0x240216ec463125d 0x14415c8075053a) (w 0x13642dc86a2853b 0x180c107893c8573 0x254c00c828903ce 0xd2c59683748033)) (q (w 0x1d441f0874f1666 0x19dc2c286ad12be 0x1cc44c287530cf2 0x126c65680190e5a) (w 0x21f442e8653060a 0x7c365846312ce 0xbb417382c700ba 0x15e416f82b90ac6))) (q (q (w 0x190200cc0090056 0x19dc3f28a190fc6 0x244424d86530d56 0x1b2c00c890d109a) (w 0x158c17382c7003e 0xac2bc82df0572 0xf3c23d80ef0012 0xa140a281250256)) (q (w 0xa9400480e7053a 0x118c504401980a2 0xae15286310d96 0x32c5dc80170f8d) (w 0x282408b84d9056a 0x18c434685170d96 0x155c3c6420f854a 0x7c259886b04f2))))))) (q (q (q (q (q (q (w 0xac3c78c8304a6 0x1a34504820f0f66 0x1b2c06b8631079e 0x18c43e5402b854a) (w 0x14400c802b054a 0x15c420a81a48033 0xd24160402b8c6e 0x83e159892e834b)) (q (w 0xa161da83af06fd 0xd9c29d82370141 0x120c159405b80b6 0x286311892f054a) (w 0xda429d86210889 0x6211bc10d0c72 0x2182050c0510142 0x25ca14ec84104f2))) (q (q (w 0x126c32986ab0d9e 0x118c43689110b8e 0x141c1dc87508573 0xc140b6895f0e9e) (w 0xbb415c887d12ce 0xc9a0b6c6cb058e 0x8dc4a4424b8496 0x1ab44eb85a50b4e)) (q (w 0x257c370824507da 0x19cc4fe4237921a 0x145c0fe81b30b2a 0x259c18282370496) (w 0x1b2c002881710fa 0x5b4027806b1696 0x134426c84d70022 0x4a43cd84b309b6)))) (q (q (q (w 0x120c1e78c79021a 0x45c152800f01ae 0x25142318910809f 0x7c19082f90fc6) (w 0x136426b801102da 0x1e6c25984db09a2 0xf3c63c810d0252 0xa9400780d70906)) (q (w 0x64050804f022e 0x5c450401980a2 0x1ae22f8018809f 0x28637d86110d19) (w 0x7820b6cac507d5 0x18c4504423797e2 0x51448642b98906 0xb7e035801908ba))) (q (q (w 0x2822172c45d1219 0x243218ac107021a 0xb7c152845d0572 0x66035801900a2) (w 0x1ae27885210349 0x6602886230031 0x113c00c41a58896 0xae40d2892e8573)) (q (w 0xb7e0de8734834b 0x131a1a8c44b1265 0x641acc42f089e 0x822026c04d06cf) (w 0xc9c130804d028a 0x136152845b08d6 0xad41b4c12f09e5 0x6421781150026))))) (q (q (q (q (w 0x1f9c64182e7074a 0x1b1c4328bd2822b 0x10bc1528c97022a 0x18208ac1450032) (w 0x259c18783250412 0x113c43e849b0dba 0xb1c00c842f0652 0x1dc1d283cf05ce)) (q (w 0x4141b883830256 0x49408a86a105da 0xa9463c8145009a 0x73a026c2a5039e) (w 0x1341b34061854a 0x1434514404d80c2 0x73c4974061854a 0x1341528019089e))) (q (q (w 0xb7a026c0190896 0x113410141058a92 0x320c3f38368822b 0x4ae574893c824b) (w 0x16a414682390101 0x9dc55686f70b56 0x940b540818fd6 0x2e421681df173a)) (q (w 0x1ccc3b3870d1642 0x17ec145872d0e62 0x2e6416a812b0bfe 0x126c0de89530a92) (w 0x962e5817b10fa 0x7dc1d3807f03f1 0x1d9c590814f085a 0xa2c39687310de2)))) (q (q (q (w 0x17fc32a86570cd6 0x15b41c040b98936 0x1cb43b3842d0676 0xd4c1e487a68257) (w 0x298429184b3012e 0x19e45b486a50baa 0xb1c176822b082e 0xbec3018321064a)) (q (w 0xa3414582f90602 0x20401280b90256 0x2434037812900ae 0x21f407f8181089a) (w 0x5ec0de849b048a 0x28a41948953102e 0x31c21782a5017a 0x70c20882b90a3a))) (q (q (w 0x37c055803b0b96 0x152400f802701ce 0x1340728117002e 0x155414640258032) (w 0xbe40de839d01fe 0xd042598c0910fa 0x1c041948953102e 0x182c2868c4d116e)) (q (w 0x2f409780250c12 0x394063842f054a 0x239c0e182b90a3a 0x9c02685cb0032) (w 0x9608b8017003e 0xb1c33d80b90cf1 0x3bc0c086730102 0x131409488810342)))))) (q (q (q (q (q (w 0x250403785250b0e 0x2f4122844d003a 0x37c0558411018e 0x126c286864901ce) (w 0x7c0e180e510c2 0x64527853d037a 0xae4012896712b6 0x2662040c2a5009a)) (q (w 0x259c040881b062e 0x6415282b9004a 0xae408a8966804b 0x3032040c0250032) (w 0x20415a895f0a1a 0x45c00b82a5004a 0x113413940258572 0x4941ac40818032))) (q (q (w 0x204017895f0d8e 0x39400c842f054a 0xae408b8017009a 0x24f200bc0250d12) (w 0x94040c87d0a86 0xbc1e7849b002e 0x39400c842f0652 0x7d204bc2b9009a)) (q (w 0x1494639890d069e 0x25c28e842f017a 0x39c06f80ab054a 0x10bc02682b9005e) (w 0x25e01280170032 0x172c28e85250add 0x39c06f80170156 0x25c1528a4f009a)))) (q (q (q (w 0x7422680188173 0x1bf44394125812e 0xf8409283170f2a 0x176c29e80b90ba2) (w 0x25c34e8a4f00f6 0x1a2400b85cb0b4e 0x39421782a5004a 0x21c200bc019009a)) (q (w 0x14941a881050896 0x6403082e9079e 0x2ac2e58017054a 0x9602680e701be) (w 0x9601280170349 0x5c1b882631805 0x9400c844f0032 0x5e00b801917de))) (q (q (w 0x14f403783610eb1 0x13406f80e71412 0x2d9c00b82b91292 0x141a012c0190572) (w 0xd0c2164097832a 0x1edc556876703ce 0x24ac2ee81ff0f7e 0x23d420a85a505f2)) (q (w 0xf841fc80f51112 0x24f41228587012e 0x4bc01380ef102e 0x31c00f8b4b0252) (w 0x254c458841111ce 0x70c072885d0936 0xd9c1b0806f054a 0x13406f80e71412))))) (q (q (q (q (w 0x9422789490c6a 0x300c2e580170032 0x3062012c019089e 0xdc401283830aca) (w 0x28241b3836100de 0x252402680df01ce 0x9600b8019089e 0x5c4a480831805)) (q (w 0x13406f80e71412 0x9e00c844f06ce 0x9c4af85250101 0x126c1b3802512ce) (w 0x70c2278a0910ba 0x39407382a50032 0x24d2012c04d01be 0x253429288750a86))) (q (q (w 0xa941b8806104e6 0x126c07380df0f8e 0x64217863f079e 0x9402480e510aa) (w 0x2412013c017009a 0x940248027089a 0x40a00bc019002e 0x21d442a801985f2)) (q (w 0xc5c45b805f0e02 0x182c149844b124e 0x98c48285cb1452 0xaac0248017089a) (w 0x32ec00b40258c5e 0x644294025804a 0x22dc02f870110e6 0x94492853f062e)))) (q (q (q (w 0x172c31780170356 0x98c1558a290c16 0x214a00cc44d0896 0x9642a88610bb6) (w 0x1244a682311281 0x6600c801712b6 0x9e1d083531895 0x15642128429048d)) (q (w 0x14f449a85870352 0x250c4938a4f003e 0x194c22580170092 0x6422682630d5a) (w 0x8ec0138676809b 0xc84192826d058e 0xbf4503898504d2 0x14f4078843105f2))) (q (q (w 0x104415580bd149e 0x194c10c85a704ae 0x5c22682630d5a 0x5c1498019009a) (w 0x9e14980168033 0x25344a086bb0445 0xd545aa404d9266 0xaac3b984830d1a)) (q (w 0x17e08b8049009e 0x1cb436981650295 0xb4c0c18a9515be 0x21cc2488853191a) (w 0x1860de8223124a 0x18442a809f1269 0x249465d892680c3 0x17c030c0610d76))))))))) (q (q (q (q (q (q (q (q (w 0x183c3168b7f046a 0x13451484550c16 0x18cc1558049002e 0x172c31d8019008e) (w 0x98c2e582ab0356 0x12cc3e0404d804e 0xe643cd816d0eaa 0x192c2d18a130f1e)) (q (w 0x6f4575886d0216 0x2404482855f0b4e 0x172c1558049002e 0x1dec293408184c6) (w 0x25e2d385491272 0x25c5c7833f1269 0x210c221834b0966 0x8d4346805f083a))) (q (q (w 0xc2423d84a51426 0x18cc02485250216 0x5c12b82630b96 0x9c02680810ca6) (w 0x18ec00c80470556 0x1a340838b8a80bf 0x17c03087730906 0x12400b804d0102)) (q (w 0x18ec00c80470556 0x13601382630b96 0x17e08383790175 0x18632986ad0239) (w 0x1844a085870f99 0xb4c0b987230fca 0x17c0558773004a 0x183c0d581210906)))) (q (q (q (w 0x9c02689f3149e 0x18cc00b82ab0092 0x172c31d8019008e 0x9e22e802584c6) (w 0x13617c8b6d16b1 0x1724192885510a6 0x124027801704a2 0xaac0d582ab022e)) (q (w 0x2502040c02506e2 0x25345d68325009a 0xaac02480170102 0xf440b3404d814a) (w 0x284c03880230b8a 0x29614984848103 0x854040878d0f8e 0xaec075805f03fa))) (q (q (w 0x52406c860f05ee 0x33a43268327064a 0x5c2e58251009a 0x45c024804f0556) (w 0x6402386330cd2 0xf44051404d8c76 0x7b412680230166 0xaac0d5402380e2)) (q (w 0x2142038c02506e2 0x1724149833d0bce 0x13c18c85e9124a 0xdc43198017022e) (w 0x124038864d004a 0x11c155802719d2 0x2d12013c63b0032 0x278c296881b0352))))) (q (q (q (q (w 0x134013894d1282 0xdc400b804900e2 0x287c2cb4027804a 0x33dc10e879301b6) (w 0x1d2c113404d9462 0x249c42a819303b2 0x12414985e7009a 0x11c0138371002e)) (q (w 0x9419e863b0032 0x1cb416982548103 0xc142538b5910a6 0x224c1fa88730a0e) (w 0x14fc0c9808b03b2 0x5c0408ca9124a 0x1934013802506e2 0x18ec00c80470556))) (q (q (w 0x66038802508ba 0x11ec063804909c1 0x32bc155801710fe 0x6431d81c3008e) (w 0x252c4458016804b 0x9425e86b50092 0x70c0238caf0cda 0x1212012c0190c76)) (q (w 0x1244a580170f2e 0x32bc1558a29127e 0x6431d81c3008e 0xaac2e581aa804f) (w 0x1dcc06c885e80e3 0x1c4241868d004e 0x28a4326860f00be 0x5c2e5802512d2)))) (q (q (q (w 0x32bc31982ab0092 0x18ec00c81c3008e 0x1e4c50f80b6804b 0x24fc17a87970f3a) (w 0x98c1b886a719d2 0x32bc4a58957004a 0x5c00c81c3008e 0x8fa00cc63b0092)) (q (w 0x50405040258d62 0x12416e4027885e 0x11241ca853a80bf 0x32744c5830f0c36) (w 0x16dc27483631772 0x17c48040718c6a 0xb340388a9d0c2a 0x24bc4b588990b6e))) (q (q (w 0xeac54e405f8092 0x188423e84791936 0x2a72038c5651132 0x2c4a040c4eb09ca) (w 0x1fba045c18b01f2 0x3122050c0190906 0x245a051c58d092a 0xf941ab40b38092)) (q (w 0x2ee2b28c128173 0x11144dd82c70ae5 0x161406d80ef0466 0x2db4345848505b6) (w 0x2ed405d8b1f037a 0x1f1419c868d08c6 0xe4419b833511ce 0x1e340d4838b072e)))))) (q (q (q (q (q (w 0x10243c040bb8542 0x282405d801681bf 0x1f2a073c68d142e 0x1f2423080eb800e) (w 0x119c10188b0820b 0xd1c19980ab06e2 0x10bc3468611009e 0x80a08ec3470666)) (q (w 0x22c41a3812586e2 0x2ac08e87c5089e 0x18441b9411d8666 0x45c00c804f1412) (w 0x1f2c0e18b3b0d1a 0x34d2094c791000e 0xe441c5839701ce 0x1e42073c7910252))) (q (q (w 0xe445da80e7020a 0x39e09483970716 0x2ee09480bb0f21 0x2ec4148caf0aa1) (w 0x1e441cb8d3501ce 0x2ee09483910716 0x296a073c40501e9 0x136c04040f588c2)) (q (w 0x41631b84548103 0x992094c3f107bd 0x1b8c093412b8c6e 0x51614982ce824f) (w 0x71a0a5c403057d 0xc3c617416589d2 0x5ae0248ce282cf 0x174a0b6c6a104bd)))) (q (q (q (w 0x1401141838aea 0x6561498cec8047 0x34a0d2c5b30381 0x36c0d640d38526) (w 0x40e08181c281b7 0xaa0d5c6b505e5 0xa4c05b402b9256 0x6e2a2801a816f)) (q (w 0xa078c29301e1 0x184c10b4003817a 0x50e0a180ba835b 0x3ac59d80bb002d) (w 0x255409b40bb8f22 0x4de31a8c3e81d7 0x1a3402782d906e5 0x113c3e28117023a))) (q (q (w 0x50c26c87b2809f 0x1ecc21e87c6823b 0x110431b863901de 0x7cc435811d178e) (w 0xa8405d804f066a 0x113c3e28557002e 0x117c3e5404f8f1a 0xc14327404f809e)) (q (w 0x13c00c8a088177 0x1f2406a80a4809f 0x6720a1c78d009e 0x1f240a187c70092) (w 0x11643e44143809e 0x28240558203009e 0x2ac36587c48157 0x9ea055c1431412))))) (q (q (q (q (w 0x2fa2027c0ab009e 0x186c58e419d880a 0x20ca0e0cc9d0b6e 0x24320e3c0490032) (w 0xe4c1c488b1065e 0x4400580aa839f 0x7646418193002a 0x84a055c63b06ee)) (q (w 0x113c02541df8b52 0x17ec1b7844083cf 0x9434980ef0966 0x1f6455683050c9e) (w 0x19043e7899b143e 0x2132012c5a70d62 0xc1434a41ed88c6 0x7d61ae84410966))) (q (q (w 0x322a05dc0ef0175 0x7e605d8981052e 0x266c28c85fb03e9 0x19043e887cf12f2) (w 0x5d419d82a10352 0x7e422084f1079a 0x24b4358855d124a 0xd7431c815f0d12)) (q (w 0x1a04163814483eb 0x82c2d281f98a62 0x18e434486950d32 0x7e20ffc56506ba) (w 0x7e62b2835d0c72 0x16ec2f281d30d05 0x194c498889903f2 0xc1450387f903fe)))) (q (q (q (w 0x1cb455684b302d2 0x106c05d843f124a 0x102c1f98d0909e2 0xd7431c815f0d12) (w 0x1c43a641d383ea 0x7d40e988e313a2 0x226431c835d0282 0x7d633e893083a7)) (q (w 0x7e635b805f1259 0x8820ffc2c702b1 0x81453342098fa2 0x19740a284290afa) (w 0x3f40db82fb124a 0x1b544bc828b0c9e 0x23743ec87d1155a 0x6de14b82571252))) (q (q (w 0xbbc38c84a10e6d 0x32c0468146840b 0x6dc1108931040a 0x18dc077810711c6) (w 0x5c5e0892d052e 0x57c233882f12da 0x24c417c8204811b 0x12344c086b716b2)) (q (w 0x249c1228a650e0e 0x292402e8141101e 0x24b431b81230872 0x2344384107852e) (w 0x5c5e081070216 0x236233882f12da 0x276450382091261 0x71449289b30cba))))))) (q (q (q (q (q (q (w 0x18ec44c82570ada 0x111430782a1125a 0x441d582850c6e 0x43405f844109d2) (w 0x24c2083c35f00de 0xff43e884770442 0x15b432e805b140e 0x18ec1508257124a)) (q (w 0x11143108447125a 0x13a400883ab0c6e 0x1bc1af80bf0882 0x2e140728107021a) (w 0x119c417808d018e 0x4ec062405b92da 0x2e14018898c811b 0x12b41b2837f0f96))) (q (q (w 0x13a41f9874708f2 0x2b940548b7f0a52 0xc631b8899153a 0x1a8c2d282f90659) (w 0x152c14d81bd059a 0xd2c1ae80ef124e 0x209c05f84e30cca 0x6bc0ee40c58c6e)) (q (w 0x2ab414682db05f2 0x142c0de81e10f52 0x404493834b0876 0xa6c1548039124a) (w 0x1d41a2808f0816 0x3bc08688e306aa 0xfec06286371132 0x2c8419589248073)))) (q (q (q (w 0x2b743fe408f837a 0x4241bc804f011a 0xd7431b82f90246 0x10dc44c835f06aa) (w 0x3945ac801681cb 0x3961ae8927105e 0x110c20e84790245 0xd5401c863701ca)) (q (w 0x1cc4417889906be 0xd74493834b011e 0x39623c814a811f 0x271c072816715dd) (w 0x11e41bf8345009e 0x1d1c22284411376 0xfec01c808f033e 0x20bc44c80c50062))) (q (q (w 0x16c4b6863708ce 0x18dc0b381c8811f 0x111422089bb00e2 0xe601c86370e8e) (w 0xe41af835d0395 0x8b42df8b9a8073 0x199402c835d039a 0xc420d882709c6)) (q (w 0x18dc02d808f0072 0xacc233882f12da 0xc400c892e8063 0x161c345862a8073) (w 0x7a449289310406 0x1661b88049124e 0x161c4388b730cd9 0x6f4069868b179a))))) (q (q (q (q (w 0x80c1538257124a 0xa441b88049124e 0xc4497805900b7 0x20bc18f8039105e) (w 0x2a2448940398072 0xc449780190072 0x12465e892e8063 0x1f4454a80168073)) (q (w 0x24bc0fc829b0c82 0x5d201cc0390092 0x17c2e182f102ee 0x59454e80391262) (w 0x25b42318901018a 0x214444c8049125e 0x29449240398062 0x249c00b80d900b3))) (q (q (w 0xe601c803110a2 0x28a202fc33d0bcd 0x24bc2868071854e 0x16401c882f08ce) (w 0x3444978049124e 0xc401c882f08ce 0x12405289268063 0xa8c1ad85268073)) (q (w 0x169c49488dd143e 0xf0413540598a92 0x312c338809b0bb2 0x1ed457686871586) (w 0x122c02c87df0e3e 0x6f449488dd0932 0x194c10c83d504ae 0x169c07882fd053e)))) (q (q (q (w 0xe449240598a92 0x354233892f0073 0x14341538648811f 0x24bc4898633011e) (w 0x23e08b84671512 0x12cc040827910e1 0x20bc00c820e8137 0x341409140c5811e)) (q (w 0x42c49289d108f2 0x22640e9814110e2 0x19043ec86d504ae 0x5c062855d052e) (w 0xc4499892d0d62 0x23c4178019125e 0x21c408585ee81a3 0x34449385a7004a))) (q (q (w 0xa5c32087cf143e 0x157449986b1002e 0x20bc00c892f125a 0x21c2012c031011e) (w 0x75c0be40bb8176 0x292069c44101a3 0x5c49282eb018e 0x396047882f018a)) (q (w 0x30640728565124d 0x20bc002806f06be 0x3960628025011e 0xb408585471a11) (w 0x18e42b28871009e 0x24cc0e9814106ba 0x6449780170062 0x314012808f105e)))))) (q (q (q (q (q (w 0xfc438402d81ca 0xfc1828194807f 0xe0401a89250202 0x5c018893300ea) (w 0x23c4178019125e 0xd60168927018a 0x2494080809b03e9 0x24cc0af83050a42)) (q (w 0x24bc00b82970062 0x26ec01689270032 0x1d1c30488e30882 0x20bc07280350f96) (w 0xcec6a6409b811e 0xeac1be805d124a 0x26c438808107f6 0x9401a88e30882))) (q (q (w 0x644978017052e 0x249c062808f105e 0x31c67b4025805a 0x1cc40108658806b) (w 0xfc1828b59139a 0x8740f1805d006a 0x14f40de89250352 0x5c14b80311266)) (q (w 0x23c4178019125e 0x2d6204dc02d124e 0x5c2a0850b046e 0x20bc00c892f124a) (w 0xd2c0168927011e 0xfa012c09b004a 0x87401a81e300ba 0x152c0de89250352)))) (q (q (q (w 0xb44938025060a 0x5c0188933052e 0x23c4178019125e 0x20bc00c892f12da) (w 0x21c0114025811e 0xb61658c248047 0x1634120872b070d 0x1734492403594c2)) (q (w 0x21e22f8024807f 0x1f643e78a1f016d 0x26e2328382811f 0x1f6455681bd1105) (w 0x13a05bc7cf143e 0x3160058011002a 0x892072c007010d 0x4062db8baf1522))) (q (q (w 0x41608281ef0469 0x21a083c44f02c1 0x3944478107020a 0x394447810709de) (w 0xc44011413b810e 0x8d420686750056 0x13bc65381ef02da 0x3474011c4d90d42)) (q (w 0x39444781070276 0x440a1402b810e 0x4ac005c00b002a 0x560f7801189de) (w 0x21c0f78011010d 0x262c455413b820e 0xa341a585a501de 0x13640de82ff016e))))) (q (q (q (q (w 0x2de3ec8aad003e 0x4ee09d80171a39 0x4ec5dc84d9020d 0x22aa0a1c0870056) (w 0x18d40e0853b00aa 0x327430d85b71316 0x167c2fa405589b2 0x1541b180c507fe)) (q (w 0xc3c127810700ab 0x21c2bd81430196 0xae015813b0b6e 0x3942f986ab04fd) (w 0x2444355890e8277 0x2d62015c02b01ca 0x252c43f8143860a 0xb4c0b9414792d2))) (q (q (w 0x20f4355883e8297 0x118c015415f81ca 0x19bc3a580c48057 0x484083416183b2) (w 0x312083c0870056 0x32e423a85070772 0x51c368894a82cf 0x2504052894c82e7)) (q (w 0xb640b986ab1922 0x141c06284a70766 0x4ec1298cb908ea 0x21c072888f080a) (w 0x57a015c1070056 0xac00b810708ce 0x24007804e8057 0x3e04980098026)))) (q (q (q (w 0x14ba009c45f0061 0xffc062403181ce 0x186c080875f0127 0x3962bd84d9193a) (w 0x2492080c26104f9 0x13bc08241078ed2 0x41600981e70026 0x8a09dc4a10d09)) (q (w 0x4c08280238242 0x16f4003801282bf 0xc3427e417382be 0x16844f6816501ce) (w 0x8843e88a951a3a 0x414150802b02e6 0x4160af801309b2 0x416082815f0a21))) (q (q (w 0x5c08281e70025 0xddc27780c4820b 0x4840828d1c82bf 0x14412c41058026) (w 0x79c22781051226 0x9240644051820a 0x19043ec86d504ae 0x273a064c29b0056)) (q (w 0x3e400181a70042 0x1c3c5ac8515037a 0x95c14d80fd0daa 0x4640014021955a) (w 0x7bc0624003807a 0x136431b86a30cca 0x4162338832807b 0x113c2e5803d02a1)))))))) (q (q (q (q (q (w 0x466028803d9946 0xbe4028803d0025 0x5ce12b826c807b 0x460f781210021) (w 0x4600880170209 0x32c54d830f00a9 0x46400885b70af6 0x7c0a88641016e)) (q (w 0x24015844f0026 0x4601e80510b96 0x5c418403d9042 0xf4072891480ab) (w 0x14f42ab8013089e 0x4602880090022 0x82009c2cb172d 0x444a0403d82e6))) (q (q (w 0x9bc158827080a3 0x32e3078684816f 0x24f2036c06d0fdd 0x17e40c940e5814a) (w 0x5aa049c093020b 0x13f4073828f035a 0x31208cc46d09b2 0x4620a8c3f70802)) (q (w 0x229c04941198092 0x24e26c811909fa 0x106c44686130271 0x4e623288308233) (w 0x124232804d1065 0x5de232882e82d7 0x172c101816b0271 0x16744aa82e28273)))) (q (q (q (w 0x33dc42a416b8012 0x1a2c419417d90a6 0x16140d3c8310092 0x124c40e82ef0d06) (w 0x24920d6c48708c2 0x1a5c024892719ee 0x12444b041ad835a 0x255c06a80b6835f)) (q (w 0xa8c38f8491036f 0x95c14f81f10292 0x152435a80f10606 0x33dc39e41c18b4e) (w 0x123c06a87251576 0x13dc25d8491036e 0x3c418181c1096a 0x52414f80bd04ae))) (q (q (w 0x15242d386b503e2 0x27c20dbc049180e 0xa54409802d05a2 0x6bc0db8a148383) (w 0x2461688090835f 0x124493842f00b1 0x20bc336892d184e 0x16609c81ad035e)) (q (w 0x4e64a089b910a5 0x2944a689b910a9 0x121c24980d50272 0x6fa09cc6290092) (w 0x18a409c883f1372 0x29449f4139890e 0x12460380d50922 0x16602c8139142a))))) (q (q (q (q (w 0x16441780d50071 0x24bc230883a8073 0x5aa01cc03900b3 0x242ce82ef01d6) (w 0x115c24f857081d7 0x2c0209cc0090b3a 0x2e7c0e0416b87b6 0x1cb45568a070ff2)) (q (w 0xf6467d83050996 0x24f20d6c6ad0ca6 0x2bdc62541af908a 0xb4000867103be) (w 0x1b543d18abb0122 0x2c5c3fc87f30fea 0x62a486ad0ca6 0x1afa016c5af0e5d))) (q (q (w 0x1eac27f881707c2 0x1ab42438465121a 0x257c00389650b0e 0x1ab41ec41b78352) (w 0x2c1401684ae837f 0xb2c16881b70966 0x1ab449e8a59108a 0x23cc4a989670ca6)) (q (w 0xe400389651076 0x3a0dbc15312be 0x484691400f855a 0x6de01c883b036e) (w 0x6dc691848713c9 0x21020dbc0391076 0x215c0d641c18936 0x122c24c885b10c2)))) (q (q (q (w 0x70405e80d50936 0x7062c18038835b 0x31bc0e084db0359 0x121c003807b0126) (w 0x20d6c039036e 0x220443a886d10ee 0x26a000c87b10d2 0x3540008afd037e)) (q (w 0x20e437f8b568003 0x157c0008833107e 0x12cc26d83e101ce 0x140418e85070cde) (w 0x124003807b035a 0x7c24381b70126 0x11a406240018072 0x424384cd020a))) (q (q (w 0x222a000c039036e 0x200201cc6b5097a 0x334215858b0006 0x1a2c5b680db0a2a) (w 0xa4c12b80a5032a 0x6a44a9842f0a16 0xa144dd80ca8007 0x5041ae89d108f2)) (w 0x5b45c0845d121a 0xbbc243810b199a 0x24000849310ba 0xf7)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,968357490822193205),(1,5030569932194450999687651416318005),(3,2072801),(4,163),(5,119860593524789),(7,9408956488507630747701),(8,2089081),(9,14020102025497213886517),(10,9408875429215654707253),(11,1253428),(12,2039961),(13,4685936921013209464885),(14,9187491968584946090036),(15,1843257),(16,71946919705895337673267071284368629784),(17,9408920468511134507161),(18,1835104),(19,69823399088004176815374468),(20,16980386007),(21,1056889),(22,2576175538829833547640355621912620),(23,139104865665144),(24,8302025744948517216415),(25,9002857885867223064628),(26,28135300469020532069232304747031263902934700802054),(28,4685981958111477800991),(30,4828530584129568374505546450015227317928058904),(31,8264722371503129886773),(32,38387305766268417840873500),(33,11437526295343452823559),(35,117658012811350),(36,2040039),(37,123709420413014),(38,572013784303476789),(39,9798992004),(40,8456708196),(42,6711312408),(44,136354475475064),(45,631424683932924680319777112089),(47,4612140922125685268509),(48,14020097521898995752989),(50,16711024665),(52,9408979020254428274903),(53,2832529515285346734117315665822652071532355716),(54,5030545197876110478451446763364472),(56,140204444647476),(57,923348437818286213),(60,136352864862328),(61,42041865998560712350729403999170830389),(64,1004420928095117408),(65,8892371098750474723463),(66,7674750854955835465861),(67,1835129),(69,1900524955237965905610580381951595615380185774592297721862),(70,7748474770410060284051),(71,1697915340547989557),(72,11363757330148387823636),(74,38365811920806453636391324482660539411576364630033),(75,4686036006804967374918),(76,549710364621833915466157047953),(78,828751402549518388),(79,38690238422648847967100957),(80,64987179224152602748035192),(81,314474553079782138637051363405),(82,56631627259924),(83,5030552625516973389041000359534712),(84,968387732626989209),(85,1121528813467713751),(87,555403963741229304007259558854074091192364),(88,16644636824),(89,136903559790678),(90,8892402627247810994377),(91,51177793118972444890362744494667038740),(92,807171061347527756911074664454),(93,767590530032685430334301143093),(94,67),(95,140202431144086),(96,1013431975708008605),(97,7464520991307166082714909465649176),(98,14631420108),(100,299613529878501848245185257478),(104,69521425883039244219572374),(105,69521425950593788385943702),(107,139103322169497),(111,8892235975917911089297),(112,86321663205428),(114,1116958685198196756),(115,123709689569481),(116,86321663090740),(117,1139543211641135261),(118,7646782895130054720405976321114141),(120,38690312196115996344827957),(122,13423018081),(123,117658347577367),(125,136901949628468),(126,1396146674166128647),(128,9002857887516893413428),(129,3210012722792241553437),(131,1072164286017085470802801262645),(132,905309847033135237),(135,8523395679379462021252),(137,7933050298088102748294),(138,16711024727),(140,8302021239695863947414),(142,4564094347064296982101503834390581),(144,140202833797321),(146,16711753840),(147,8302030241950000717958),(148,8781663607213298098318),(149,1148544363515273416),(151,138553566290076),(152,1032478867289171909012273487901),(153,14093889002893778731070),(155,9408924972110828871878),(156,631425893744305114524696158328),(157,626473226745220435059404144797),(158,75566055071188231870718099),(159,16711024737),(160,1040449724912705683),(161,1396185710385864735),(162,169331569164341),(163,93701123101156766030725173),(165,1387177408465379357),(166,9150598488687086116984),(168,123709689569425),(169,136349642858549),(170,1013431426018943109),(171,8191345248066774179987),(173,544756487405648520216740724872),(175,1148541614937555159),(176,132506252402845),(177,123709488234655),(178,1148544913002586313),(179,1067476821175042249),(180,9371954918371362455710),(181,1004416528169443464),(182,8855477608954727702660),(183,8560302679977648242821),(185,1387177408465379373),(186,72544072541028086879649945),(187,123155503644745),(188,4686036006804967432286),(189,9408956502255955337336),(190,8486204905270808903700),(193,33853944789819433645621292),(194,693263348105098293408602136584),(197,4612163433526550913045),(199,218259904036963),(200,77078171648469690242531448),(201,1121520016971981000),(202,468430992873865269),(203,1148557009912430780),(204,557140121105158536195325837469),(205,574474001627545014367587459225),(206,72846340961486832418758792),(207,1148536115768320153),(210,38690312250159191873593391),(211,1121479877347155992),(213,38387564200851428121821215),(215,614056949724002796992662536245),(216,1396198901773959218),(217,11544076420),(225,1015895),(227,16710942744),(231,74961592138863465278144584),(232,14020097521898996146236),(234,89464680084048367409373201),(237,37783433354930696478933021),(240,1612345848116297798),(242,8302003219252859027591),(244,140204713124024),(245,37480611392548597035008028),(246,109961632751644),(249,1013428126947205273),(251,13208422760010325221414),(253,1085498367919530129),(254,102266259734690),(255,990878240020267069),(257,16711024712),(258,77078356160951369401082004),(259,114856106900799831186776093),(262,9408956494008477646968),(264,14093889002891899265055),(268,38690312250158638963269679),(269,767615916330996509454077575193),(270,1337638915230441525),(272,1693422187489140792),(273,4722929494952386535477),(276,62871743390167550533894278),(282,131956026753228),(286,4612194983466175635509),(291,174245343525676030733549321496528544890900),(293,132503769120943),(297,1085491219684466847),(301,139104932773974),(304,12550823988),(307,13909313462567795408952),(309,770037394747716157782482468902),(314,520010609897469301121764702220846457192479),(316,38388007003775639509991455),(320,9002839868169239298100),(321,9002857882567748780084),(322,1067465825119158408),(334,5152123275532657663831170976514076),(337,15237587135462965567582),(339,16711622708),(343,131955757547545),(347,4722929499901396426781),(350,1013428127148531847),(352,7933032307332046069895),(353,905307647808536711),(354,172884213875450590446830789251276210470932),(363,76775681939149551442723022),(364,8892371098751414640836),(365,1396182408495415318),(368,103916399468596),(370,136352864600161),(371,12684861492),(373,968384431072116871),(376,139101979844796),(378,1603338098971279413),(387,463926290513338390),(389,871548477452536443168008413201),(390,1080987620459790493),(394,9150553418602596302968),(397,732891937394461595933020971029),(408,113945944516671206509568101),(420,13691822212),(422,123709018448029),(437,13134550210374361653293),(444,74357535124984168784773257),(445,1044956623545114822),(449,16107044936),(450,117661166649369),(454,8301958157964865118341),(455,4739428327414636689932714574414286855338229791),(469,1044947826982305928),(478,8855504629451168391316),(479,134705074331846),(481,316950433490178092240562528281),(482,2941237),(485,316951037953344632775013548088),(490,38388006967746289983545369),(494,8523395679381877997679),(517,8892371093253386739845),(521,1148550411231764639),(527,15101296735),(529,132506252460177),(537,14093884498193834237983),(540,72542965475144645926355090),(544,122060220711062),(555,139104395829405),(568,14020102025498287923291),(572,7785431311701242953865),(576,911162558709727166457323446351),(580,1010196854899879905402200621122),(592,1139542661952815261),(594,968387732828315801),(597,70126220946838673094656133),(603,107599010140684363212816437),(604,1040449725516685447),(607,2576128491667288936085707345477676),(611,136353804779640),(615,17614218290707897049534109230584676396),(632,628947897159989211547749826710),(641,1013430326641549469),(644,13135104154777997049892),(646,16712114228),(650,1396172513092214806),(651,132503500595252),(656,1144037465621373086),(658,905324690842787975),(659,1612349146718330950),(663,1013430876867526815),(666,8892375605649576943782),(668,196819964190821),(675,1108005919286091926),(679,4259926916280068514789496440593174179065659423),(685,124824616379946375282081811),(687,131956832010345),(688,7674750867053080780933),(692,38388007003777839204630584),(693,1612358493171146853),(699,4722911477255341801510),(703,14093884498194371297374),(704,115457138711704185628008527),(716,37480722248663321169739820),(737,1148557008704086178),(738,1085481869137510536),(742,581026481250803765),(743,1085495067304075437),(771,139102986592444),(783,9150598493085333971064),(786,122060220711091),(798,138546787024920),(801,1603338648727339013),(803,316950433490340223476616806445),(807,1396182409099517974),(814,11363649243757330972692),(819,85771907293237),(822,138555176222816),(823,123709756727453),(832,139103456428220),(837,59380540940341),(845,85772107948053),(862,1144050660901134433),(864,11437553313641474023449),(865,1040455223410835663),(867,1085468676138983476),(869,16711868468),(870,3514711),(873,3514653),(874,3547445),(877,2596428236965737314759492095311940),(884,3449113),(885,3514649),(886,3547417),(895,1080947483116707864),(898,3318049),(902,3481897),(903,3547433),(909,1842030525603495980),(923,9335133486166498844820),(927,126035128889807458127323172),(932,3318087),(934,8523395679379461947524),(945,1387141674337476628),(946,9408924972109151125670),(948,130879429445378483172081717),(949,232751467802116052264348237846),(950,3514709),(951,14093884498193834295327),(955,89464348029144242762154022),(963,15385129552409084207124),(964,3514721),(965,38690090808139122095718408),(972,3481957),(973,122060220211335),(975,170432825565231),(990,38388007003778938716012600),(992,314474553079809160784370073648),(1009,13422764137),(1011,132506252435657),(1015,9150292209824074612856),(1025,51177427936563469323099978281175384070),(1040,15436030057),(1043,140202431144134),(1044,1117012568181407864),(1051,32038969451238373051219972),(1058,38690238422648848235561013),(1061,1724912745901867030),(1084,6287861445940965769256792995545094),(1094,1108009218089869462),(1110,14020097521898996146268),(1140,89464347849000257130381348),(1142,11400641839687277518884),(1147,14020102025498287628341),(1148,1116979577059745815),(1150,138551887888505),(1156,945879886487989155487096758294),(1165,1139543211977023645),(1180,14093884498193834369118),(1186,38388007003775639510040632),(1198,93391585744695292663595016),(1209,14093889002893778599967),(1211,93701159967618915289726998),(1212,3416421),(1216,3383607),(1217,1720444885033295903),(1218,3416445),(1220,14093884498193834369086),(1226,11437373172956122226719),(1229,3383679),(1234,1013428127551529110),(1243,38388007003775639509966879),(1244,1148557009576755357),(1245,138003139313814),(1250,139104933036264),(1253,2548021),(1256,1040449725517078678),(1258,3449173),(1262,111225898279995991730552877),(1264,2596428236965737301223951181414420),(1266,132506252443849),(1270,1040455223679312073),(1277,7933005284632488460420),(1284,1116972980930379896),(1287,572013784303312944),(1289,101165338640517),(1293,9408979024645091754056),(1295,3383655),(1299,1819512527466643500),(1300,140204444647608),(1301,707149264204226696),(1303,5756073284213538881668),(1311,1040445326731427912),(1313,3121461),(1316,905307647808536721),(1324,16643924073),(1327,1387141674337476644),(1331,1783483730447679532),(1335,316951037953259041289195110438),(1338,1085494517682479238),(1340,1139531116677685405),(1341,1396149973103845414),(1345,38388006895662857221095455),(1350,11678310534),(1351,12752126013),(1354,15385161086949304737821),(1362,139654620971134),(1366,3547447),(1369,117657945710616),(1379,8117414155484079988869),(1380,1396172513494687769),(1387,1080950780511256639),(1388,38388006967746293204910118),(1390,132503634845858),(1404,1085494517682479270),(1411,1085498367650930864),(1413,999917328065093785),(1424,3481959),(1436,115154907193743536816971877),(1446,123314603042287727034376258),(1452,170431215026229),(1456,1396149973103616019),(1462,170980971159605),(1472,9150589481488032718968),(1476,38388006967745193223880735),(1480,11437260579666500247577),(1487,115457138711704186298810415),(1488,1040453574143393993),(1499,1720514704223068254),(1501,8781695141208057897161),(1503,114852675792889671651303469),(1505,1116978479696379925),(1508,118203875909655),(1513,9150301217023463555192),(1515,9335169515514481582200),(1516,9150598491985956544632),(1520,77078171598925696362324088),(1523,132506252443793),(1525,8892371093253386739848),(1526,9150670547930928717944),(1530,122408425186410819356295234),(1540,9408956494009484279928),(1546,1040453574143320214),(1548,1044945627757215876),(1551,1044949476451098822),(1553,9298239987020003795016),(1558,14093889002893778731102),(1566,111228886940776205038501992),(1569,981886983952621719),(1570,123709957988553),(1571,123708951306399),(1573,309517049787010571166598676524),(1579,128453091209504457470115888),(1586,63475626843488841006393312808362819646),(1601,132506252460233),(1618,1013430876867518665),(1629,563012082741321781),(1634,139104060407965),(1642,1108003719927685270),(1644,1878068121400131637),(1646,302086991293749620346058063892),(1651,1085495618804056136),(1657,9335151509363181977757),(1677,109961364316184),(1678,13423018105),(1681,136352864600089),(1685,2576123542325499852548789250588680),(1694,8781690632659889864870),(1695,9150157083690223968276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755172 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x5b2049c45d125d 0x38c3f7811f00d6 0x26e1ae86390142 0x1a1467986631885) (w 0x26c0ac83bd0872 0x2860a082ef1372 0x183c25c87ef0e6d 0x1ec049890d0142)) (q (w 0x24f452c80031292 0x257c249885d05de 0x25944978001090e 0x110c23f88288007) (w 0x61c40b407b99aa 0x3bc18a876b158e 0x1fbc0ac812d00f6 0x252431c86070972))) (q (q (w 0xc1425e82570d16 0x16144b3887d0526 0x115c662813901d6 0x24f4249885d05de) (w 0x424389650006 0xe4978491125e 0x406b849b12c9 0x534486407b8006)) (q (w 0x25944a9893d047a 0x21740b0895f01ae 0xe000800300f6 0xa03dc4db0a01) (w 0x299a000c0010032 0x312001c2cb05a2 0x25743b140938a8e 0x28616980cf052a)))) (q (q (q (w 0x32e0d485870589 0x3364d2888d0189 0x2b72067c00903f9 0x243a640db8012) (w 0x3ae00485c281c7 0x56a082c009021d 0x2423c410f8012 0x4b60048198823f)) (q (w 0x1b1a04ec0090139 0x2404c41398012 0x2600489fa8133 0x136400788f912ed) (w 0x1cb432989670c6e 0x259441d8a950786 0x95c0a98059000e 0x24f452c80ca801f))) (q (q (w 0x3c0a6885c8197 0x18c0c2400f80b2 0x28607980a080c7 0x3c356812112cd) (w 0x1c4b2895f00f2 0x272c28a400f80b2 0x25220acc0f30296 0x2840ac805d17d6)) (q (w 0x1c4b2885d02fe 0x94c43e840502a6 0x20ec02c8079001e 0x3e02c8079029a) (w 0x24ba03cc35d0955 0xf1432e40a185ca 0x21f20acc56b02a7 0x56e007810b0072))))) (q (q (q (q (w 0x217406c80e51291 0x12f4585887c830b 0x1cc41441878966 0x42c2528547145e) (w 0x9d443e419980ee 0x1e2418588170332 0x1c94393899b0f32 0xa4412b865d0e3e)) (q (w 0x1ad442e88f30002 0x66600781870352 0x42c2928a13009d 0x95c149865c835b) (w 0x1c944cd838e836f 0x21f418281b70e3e 0x6a40c38199035a 0x23cc35a893d14b2))) (q (q (w 0x217449780d912be 0x6140a0835d0c72 0x6420ccc00f0142 0xbc40ba83af075a) (w 0x59407588271052 0x6141ae819912ce 0x3ae00780a10cd2 0x217449e8293013d)) (q (w 0x6ba04fc95f0d76 0x27c4b241918526 0x73a04fc92f01d6 0x42c06840eb89d2) (w 0x12cc182887d03e6 0x266c4c4893905f2 0x1ab432986770fbe 0x44a4801512ce)))) (q (q (q (w 0x34600780d712ca 0x8c4b386ad035d 0x2594169801f01a2 0x2174007895f01ae) (w 0x7c0a540d1813e 0x66603087eb0daa 0x35c4b2812112ce 0x27c068800f12be)) (q (w 0x1f441b409f90ba 0x17c49e407d80fe 0x28406b8965003e 0x17e486885d001e) (w 0x27445f6811f17d5 0x50431c810b0a8e 0x3bc29a84f080ff 0x26041438289036a))) (q (q (w 0x36449e81b70e3e 0x21741498257060a 0x1fc43e86390aca 0x17c0c2835d12ce) (w 0x66a068c00f013e 0x1d94413862117da 0xd740688137826e 0x17c04f81850aca)) (q (w 0x102c50440d1801e 0x10140c281410106 0x3c04f805f01a2 0x24f417c819480bf) (w 0x18dc4a48965040a 0x31c072409f80be 0x2204fc09f01a3 0x396259818702ae)))))) (q (q (q (q (q (w 0x205c03b8089021d 0x1662044c3e107de 0x27742ec842905ea 0x1e4c3da80b70112) (w 0xe7407282a30e3e 0x259453c8bd71052 0xa4c12b814912a6 0xc0c17e815b0212)) (q (w 0x12942d3854901e2 0x3c02f803910fa 0x1f040518bf48113 0x15242d3824507de) (w 0x29240368b80816f 0x289c05b88170132 0xc0c04486530c8e 0xe4078887d05fa))) (q (q (w 0x95c2a4815b0526 0x17c4a988f30002 0x259c2d386bd001e 0x27a036c92f12be) (w 0x2264af89490a92 0x2244af82231279 0x1aec4a480a100da 0x284036895f0112)) (q (w 0x7aa036c949125e 0x6c10f820105fa 0x24f45078545032a 0x17c149814912a6) (w 0x259c0638d3e8113 0x151469540999292 0x48c02e893d0352 0x2a0c43e810b0132)))) (q (q (q (w 0xa4c49789670112 0x252400781bd04ae 0x173c2df80ce8113 0x2341bc80db160e) (w 0xbac0918a09083a 0x2fc084882901a2 0x3c1b8894901d6 0x28402f80890c6e)) (q (w 0x2db449e406d80da 0xa4c03680ef0a2a 0x136c069406d9292 0xbe4182887d0216) (w 0x257c35685a701e2 0x35c0b0896712ca 0x3c02f806d002a 0x53448689490a9a))) (q (q (w 0x2f6200ac05f00da 0x1b60f9807b06c6 0x19dc0c78b9f0005 0x2ab44c28cd90ff2) (w 0x110407782890e5a 0x1b0c1b184d7081e 0x95c35686530a3a 0x4c04586768007)) (q (w 0x2ab436a89850512 0x29bc3fc87f10376 0x95c35686530ede 0xc5ec841f060a) (w 0x259c43e8305047a 0x8c036801f12ca 0x254c479800101ae 0x17c050890d002a))))) (q (q (q (q (w 0x2840b0895f001e 0xbbc09d400380be 0x31c14280cb12ca 0x20a44b3860f023e) (w 0x67c4e889bb0872 0x408584a50a8e 0x541ae81410c72 0xc02f829312be)) (q (w 0x1fe42a74013801e 0xa243968aad12f2 0x296421c81a901de 0x26c0c38305127a) (w 0x50447989670d7a 0x24bc4af801506ba 0xc02f82570526 0x4e009887d001e))) (q (q (w 0x1cdc30384b90fdd 0xbbc00981650942 0x3c02f8003002a 0x91c47681b68047) (w 0x1cc40b406d8352 0xbac3bb8a09048a 0x1c2403680c70316 0x6a42c388450e7e)) (q (w 0x209c414893d14b2 0x259435d801302ca 0x254c00082930046 0xc1ae800f0282) (w 0x4e497895f002a 0xc009814d00bd 0x1a042f28bba8027 0x307c5f684a3198a)))) (q (q (q (w 0x15941ae82ef08ae 0x2ab40d884f08047 0x260c0da87f915f2 0xc141ae86391506) (w 0xe241f98c1e8113 0x8c4b2408b8aca 0x259c14982570112 0x4c03f887d00be)) (q (w 0x24bc0078003002a 0x15941ae81368047 0x20c0b78a0880bf 0x159402f802313da) (w 0xc0a0835d0026 0x20c2001c00f002a 0x3e0248833009a 0x1b5455681bd0435))) (q (q (w 0x145462b87308027 0xf840a880ef0dfe 0x207c26d816301a6 0x1ab407882f9060a) (w 0x64c2af80290cda 0x20e42d3882f003e 0x34a00ac0491066 0x20fa011c4db05f2)) (q (w 0xc07a8465002a 0x58c61e8322802b 0x19dc43682f9058e 0x1fac32983d501e2) (w 0x4c4878c230f7e 0x241c46a855f0052 0x241448585a71056 0x5448089110092))))))) (q (q (q (q (q (q (w 0x4e00180f50002 0x57a00ac0f50049 0x54024812b09b2 0xc00c80030026) (w 0x184521814a8027 0x1360a98538802b 0x95c440815910e5 0x95c026405f8526)) (q (w 0x3640f5404d8526 0x69c00d858b009a 0x3c441882fd0606 0x20cc41f85490b4e) (w 0xc0248461106a 0xa4c00983710706 0xc1c18d804c8037 0x6f42d381a9043a))) (q (q (w 0x20bc4938933124a 0x19b44e2853d0052 0xc31980490036 0xa4c00983710706) (w 0x2fd45a680a28037 0x11405c404d896a 0x9ac3c2851509f2 0x63402682a3012e)) (q (w 0x1c143a480b7002a 0x86417e8a270e36 0x169c32980f10c8e 0x20fc0de85490072) (w 0x10bc23088351066 0xe0c00180490002 0xa4c12b801306e2 0x1b201cc01b017a)))) (q (q (q (w 0x35449a85530b0e 0x39a022c2930092 0x5f402f81630cde 0x1241ea8015004a) (w 0x88c4a080d50526 0x561b88383008a 0x5441982231061 0x124000801b0072)) (q (w 0x4c1b883830006 0x25342e689408003 0xa401f8926802b 0x5435a86ad0cda) (w 0xe0c00180490002 0x292000c01306e2 0x20f40cb82ef0d36 0x1a2c2e682230b0a))) (q (q (w 0xe0c02488331062 0x1a402d401586e2 0x249200dc04903d2 0x48449340298242) (w 0x19b401485870d16 0xdc41c180490036 0x400a8461002a 0xc00c80030026)) (q (w 0x4e2e580648003 0x80c009800f107d 0x3e00085cb0006 0x3d40bb84d90155) (w 0x42e580030406 0x172c0018125001e 0x600180190002 0x4001c1c3123d))))) (q (q (q (q (w 0xe8c1cf86da801f 0x6e0c4811a802b 0x247a00ac3a90029 0xa641d800108a2) (w 0xe6000844b123d 0x10cc18282931095 0x131a01fc25701fe 0x66449740458002)) (q (w 0x4001895f0072 0x2592001c85d12ce 0x311c186404d800e 0xe449780450a02) (w 0x17e356819080b7 0x32c2c3802d13c1 0x17c16582d1127a 0x7c4a988f3018e))) (q (q (w 0xb601c892f0d5a 0x7fc09a81710871 0x129c016893d108a 0xfc43e805b0c3e) (w 0x11400f800f0d5a 0x257c000891f12ce 0xb60148039125e 0x205c4af82450006)) (q (w 0x10b4289893c80b7 0x76c66e87270eda 0x121c20880d90296 0x11400f825713ca) (w 0x194c42e82d3123e 0x24bc02d802f12ca 0xbe4b380010072 0x11401c8c83125d)))) (q (q (q (w 0x17c1a6861e80bf 0xe4497802f080a 0x29d202fc05b008a 0x1a6428f89490106) (w 0x336436687f9086a 0x10443968733155a 0x13cc07f8305132a 0x21f42648c830fce)) (q (w 0x246c4b2865300be 0x7c014805b005e 0x259c0228039125e 0x28aa017c001123e) (w 0x8ec04280a717a6 0x11403b8407005a 0xa401c892f005e 0xfc43e40038006))) (q (q (w 0x259c4af800f0006 0x187a001c001123e 0x320c5f385c50776 0xc0228077080e) (w 0xa401c892f005e 0x21f41828102801f 0xe4497801f001e 0x2174000891f12ce)) (q (w 0x9440b58bd8801f 0x11403b8c8313ca 0xe4497802f0006 0x24ba001c00f0052) (w 0x3e001803902f6 0x1b4c145807d029d 0x1c9c17d89810ab6 0x126c0a581030e3e)))))) (q (q (q (q (q (w 0x2594169841101b2 0x23cc12b80ff000e 0x7c000891f12a6 0x21f40c08039125e) (w 0x217440b800f005b 0x2b4029837e805f 0x4bc1dd83b30452 0x1dc2038507041a)) (q (w 0xa40178a1b001e 0x1141b88039125e 0x3114186400f8006 0xfe41a6402f8a02) (w 0x114007802f1812 0x3e0018039125e 0xc00784130059 0x217401c892f008a))) (q (q (w 0x199c02b82c2805b 0xeec1d9822901be 0x108c50d812f1812 0xb440b807713ca) (w 0x114209840506e2 0x24bc001800f0052 0x2f8464140298072 0xc007802913ca)) (q (w 0xe01c892f008a 0x20e2007c4591221 0x6441840298032 0xb6023882c8033) (w 0x448b8cbb1229 0x62017c0030092 0xbc22881c71976 0x96c49040198006)))) (q (q (q (w 0x6400180010386 0xa400082af0033 0x4c00cc0030032 0x172c08a40138006) (w 0xc000802d0032 0xe22f80018026 0x20f2009c0071241 0x444b44019800e)) (q (w 0xb600888808053 0x2ba017c0111265 0x118c00040398b62 0x440038932807f) (w 0x119c00040298052 0x11e0088922808b 0x16cc0dc81f70d21 0x14e00889108093))) (q (q (w 0x122202bc01110c1 0x464096405b892a 0x22b4213878680bf 0x19043e889850b0e) (w 0x4150802b0aba 0xdec1db815c80c3 0x31c34d82c7183e 0x5141ae856505b2)) (q (w 0x23c36a8833036e 0x20c42ab86410fb2 0x415088350056 0xfc022882b080a) (w 0x1140308018807f 0x14545e4852680c3 0x18441840658546 0x4441f803f1072))))) (q (q (q (q (w 0x2acc022882f0002 0x422f8001008a 0x116093813c807f 0xfc000810b0175) (w 0x42c252809280c3 0x1b6231886c80d3 0x21e432d82c90261 0x3f414480c901f2)) (q (w 0x1f4405e8257060a 0xa8432087d9155a 0x13a03bc0010056 0x9a03ac0750282) (w 0x21c2013c07500f2 0x401789270286 0xbe45478802805f 0x33140a389450122))) (q (q (w 0xb042f685eb02d2 0x31c60c834906fe 0x1b5455680bd05d6 0x1bc01d80050fb2) (w 0x11042598bb70a42 0x266c01f835f021a 0xac15086410f9e 0x28bc01dc0010022)) (q (w 0x1f3c4cd8a1f0092 0x3401582a10c82 0x1104259806f000a 0x401f835f021a) (w 0x1263b48050801b 0x1f444bc87d9001a 0xa8432087cf143e 0x2152006c0010056)))) (q (q (q (w 0x253403b879f0076 0x1f64556800d10ea 0x43422084b3176e 0x1f3c4cd803f06be) (w 0x4401582a10c82 0x15b460c400d8002 0x14037835f001a 0x36000803f0c76)) (q (w 0x2d643b4830510e5 0x1f6455680010542 0x1f3c50f87d112f2 0x401582a10c82) (w 0x1f6455680648077 0xa8432087cf143e 0x1962d380010056 0x6f40d188e914bd))) (q (q (w 0xec4ad802d0042 0x1c3c217803f022e 0x4432087d90daa 0x86000802b0542) (w 0x48c100805d0f15 0x13c52f80dd03d6 0x3bc07c810910f2 0x1e7c48488550086)) (q (w 0x8444c18077060a 0x21d44a68943097a 0x2f4017800d0042 0x1f6436a8aad007e) (w 0x4432087cf1336 0x36000802b0542 0x14086806b01c5 0x1422002c35d0c72)))))))) (q (q (q (q (q (q (q (w 0x6d443985370352 0x3bc32782db060a 0x22c1c084f10676 0x25e43ec8aad0aca) (w 0x1d41ae86390fa2 0xfc0008011000a 0x3054259854e800b 0x21c403081a9060a)) (q (w 0x141c18003124a 0x1f645568371017a 0x1f3c4cd87d112f2 0x401582a10c82) (w 0x117c4994005801a 0x160008011000a 0x12cc4f282070539 0x1f444c281611906))) (q (q (w 0xac15080110c82 0x112006c0050002 0x3340f280090c26 0x3042208109134a) (w 0x215432784b301de 0x250c03b83050ede 0x1f3c4cd806510ea 0x51c329800d0706)) (q (w 0xa8432087d9155a 0x35c00080110056 0x261b8803f000a 0x256c016803d1299) (w 0x10bc08b81470012 0x19043ec86d5155a 0x401582a10022 0x2601f800501ae)))) (q (q (q (w 0x320c041840b0239 0x39c01f81410002 0x1884632400d93da 0x3bc60a89d10966) (w 0xac53d864f036a 0xd7431c80010542 0x21cc25b887e8043 0x5d419d8021060a)) (q (w 0x2ab41b8800d0706 0x266c3e889790fb2 0xac15086410f9e 0x39c01f80d70002) (w 0x86002800913da 0x5d4028833b096d 0x84014800d0706 0x13d400489ed01ce))) (q (q (w 0x19043e88979000a 0xdc400082a10056 0x117c4924005807e 0x400285570013) (w 0xb5c0418026801b 0x320c20284d702ce 0x14f42ae8383001a 0x4008803f000a)) (q (w 0x41c493400586e2 0x1f444bc87d90006 0xa8432087cf143e 0x2532006c0010056) (w 0x6dc00440218092 0x31c00087d90daa 0x42c4e8811f0246 0x3401f80050282))))) (q (q (q (q (w 0x401582a10c82 0x3626d805e8013 0xac4a58a9510a9 0x15a013c0010542) (w 0x1942fd8029056e 0x19043e78a1f03c2 0x9c000802b0542 0xd2c1ae8383001a)) (q (w 0x13d406b81f304a6 0xac32087d10012 0x1408583710542 0x2004c001007e) (w 0x47c1d5400d9042 0x5041ae89d100d2 0x42c29e800d0c72 0x16004803f000a))) (q (q (w 0x51c06b8003005d 0x19043ec8aad007e 0x401582a10022 0x24c40118b588013) (w 0x42c00280031296 0xc492400d807e 0x287c3e889790ed2 0x3401f80d70f9e)) (q (w 0xa8432087d9155a 0x249a011c0010056 0x35c01180298006 0x1f64556803f001a) (w 0x401582a10c82 0xc1403640098012 0xbc0b0802716b2 0x2ab43e880050006)))) (q (q (q (w 0xac15086410fb2 0x3600486690002 0x2c2b4839d0305 0x1c6c27584e500b6) (w 0x15dc17c82fd01a6 0x6f45ac87690b02 0x25e400280bd0056 0x1f3c4cd8a1f0fa2)) (q (w 0x1b5400082a102e6 0x194c3ec8aad0f3e 0xe2011c03f0216 0x12cc040857f073a) (w 0xbe417e80d30e36 0x6f45ac87690aee 0x25e400280bd0056 0x266c50f87d1130a))) (q (q (w 0x415081730f9e 0x1f64556879f0daa 0x9a016c03f0216 0xc016892702c2) (w 0x3433485cb0fa2 0xac15086410012 0x25e43ec80210002 0x19043e78a1f0fa2)) (q (w 0x401582a10022 0x2d640328ad68013 0xa8432087d9155a 0x24ea006c0010056) (w 0x25e43ec876900ca 0x19043e78a1f0fa2 0x9e000802b0542 0x9c4a580d70051)))))) (q (q (q (q (q (w 0x312a013c009007e 0x3e401a856911ee 0x3f432784cb0986 0x250c4a383050ede) (w 0x261405e800d10ea 0x95c3e7899b0fa2 0x5cc556879f0012 0xa8432087d90daa)) (q (w 0x2601380010056 0x190403280230059 0x36000802b0542 0x2400684631209) (w 0x840008005004e 0x287c3e889790fb2 0xa8400886410f9e 0x2a2004c0010056))) (q (q (w 0x35c47e400d86c6 0x1401f8001004a 0x8e186807a8043 0xe0a010c0030041) (w 0x2a5423181ed02c2 0x1400082a10056 0xac15086410fa2 0x40018021004a)) (q (w 0xe3451f800a804f 0x16940b68d3d111a 0x4cc25981b501de 0xc144db8a7b0c9e) (w 0x1b40f6846300a6 0x1f645568005085e 0x2431c87cf1336 0x172c01f8003004a)))) (q (q (q (w 0x1f440108a95004e 0x4150802b0c82 0xe00180248017 0xc006802303d9) (w 0x2c01385cb152a 0x1f44002803f0042 0x401582a10c82 0x400287e30012)) (q (w 0x40258002800b 0x6000844f000a 0x17fc0fb868f050d 0x400b882c8007) (w 0x41708100800b 0x2e00082808013 0xa0a006c001054d 0x428640218002))) (q (q (w 0x9e00082608047 0xca014c0010a2d 0x4020402d8002 0xce00086ca805f) (w 0x7201ac00101f5 0x431e401d8002 0xee00080e08073 0xb9a01ec0010139)) (q (w 0x4074403f8002 0x10e00081388083 0x1c200bc001002d 0x402a40458002) (w 0x12625982788003 0x13a021c00d0085 0x311c06240418082 0xa345e48266809f))))) (q (q (q (q (w 0x6f4001899b0d2a 0x1f3c50f87d9155a 0x13e281804e8007 0x76415801d1219) (w 0x20ea028c66d12c9 0xcc4a440538066 0x15e059891e80ab 0x20fa023c047123d)) (q (w 0x13a008c83b0022 0x75440b404f869a 0x2401681b280b7 0xec0204009804e) (w 0x5c0438058804f 0x8201dc13f005b 0x11043128111004e 0x9e01d80248043))) (q (q (w 0x1ed440f803d0185 0x169c0de8a1f0356 0x40e385450ad6 0x5c35a85cb08c2) (w 0x9e013802d001a 0xf2c56c8243005d 0x194c2a281bd0532 0x169c2c38b3903a2)) (q (w 0x960138024805f 0x24f2013c4670001 0x2454013803b8066 0x422c8202807b) (w 0xf6013893d007a 0x346c05a80031065 0x9e43de84b30b4a 0x155c0158641060a)))) (q (q (q (w 0x5c01280191072 0x3472001c03d000a 0x14001881f04a6 0xe00b80251072) (w 0x14001801700a5 0x9200cc4670007 0x1c028402b8096 0x10601284f50032)) (q (w 0x2e84071879b0225 0x205c0b381fa8097 0x1bac29c80630b4a 0x2b2439887331642) (w 0x45c0a68bc3080a 0x146129887d01e6 0x12cc40b86e90129 0x12c1ce8be70236))) (q (q (w 0x67460f837b00ba 0x154673807906ba 0x5fc079830500a2 0x21745e1887d0936) (w 0xdc4202814d04a6 0x254c05e8117004a 0xf400180411a46 0x1582020c0330032)) (q (w 0x241894037806e 0xfc01a824b0052 0x247c0118689001a 0x13a004c0410032) (w 0x1040048385080a 0x2a004c0250006 0x78c08d81a1018e 0x1cc4399870d0dd6))))))) (q (q (q (q (q (w 0x6f456480670c32 0xc1400682030c92 0x8c43780f702fe 0xc00c891f00ae) (w 0x10c0208009109e 0x15140208019123e 0x6401e804100ae 0x64019895e8007)) (q (w 0x9400f8003123a 0x2600b881e8007 0x20d2005c0171039 0x113c0014019802e) (w 0xd600b883a8053 0x114400140298052 0x72014c029007b 0xc0128125089a))) (q (q (w 0xe01e80290c76 0x119c01280070071 0x1c019804c800f 0x22003c0250026) (w 0x8d401880c10092 0x5c4198ca513da 0x1c00185cb004a 0x5c05840098016)) (q (w 0x2f400c80ed0012 0x15742c383310c76 0x261401388ad090e 0xc00382210fa2) (w 0x1204267400988ce 0x22b45df87b5093a 0x2ce456c8471143e 0x5e42b581a5005e)))) (q (q (q (w 0x13d42d383cb037a 0x161c3568653004a 0x20da005c0030aa6 0x180c12e836b0c86) (w 0x1b045c88b6103a2 0x1fc45568979130a 0x12cc18289730ff2 0x121c01884ff10fa)) (q (w 0x254c00185530d5a 0x4e01280e70066 0x554546822f0251 0x41429782bd1a7a) (w 0x30b443e85a509b6 0x39c1ae86ad1712 0x1f7c4cd802513da 0xf7200ec003115a))) (q (q (w 0xc143608133036a 0x82013c0030d5a 0x9c43e8105006e 0xfc00e84b3077e) (w 0x27b4073835d0066 0x266c3f58aad004a 0x7600188ad0fbe 0x12c40da807300b5)) (q (w 0x136c082852f1a7a 0x2e24616887d0b4a 0xd42a986ad0cd2 0x1c3c4f680e706ba) (w 0x22b43ef899b0fd6 0x8600180250076 0x1cc02e801b102d 0x14bc19d84b106fe))))) (q (q (q (q (w 0x3bc43e842d020a 0x2e842208027081e 0x21745e180210966 0x1bb44cd89d5003a) (w 0x1fac3ef87e5155a 0xd740738013115a 0x5c334800313da 0xd44a9800b00aa)) (q (w 0x9405e803b0066 0x2401980351a46 0x4e0158009800e 0x14009800b00ad) (w 0x2446c89151232 0x1e012801f000e 0x70c0034009889e 0x1c22880348017))) (q (q (w 0x5425f40098012 0x2b6417e88ad177e 0xf2c28581a51672 0x161c2d381bd02f2) (w 0x400c81c70aa6 0x9400f80bd000e 0xc00586ad0ca6 0x114400340018012)) (q (w 0x5c41f40018002 0x5c41540038002 0x5c0008aa4800f 0x24090802c8013) (w 0x2422880468013 0x2600b80010022 0x2e00080331245 0x2400680231452)))) (q (q (w 0x4c22880028027 0x2400680231452 0xcc22680048007 0x5c0018011000e) (w 0xc05840058002 0x3c0054007802e 0x400380050006 0x38023008a)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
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
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  intro h20 h27 h32 h42 h44 h58 h59 h80 h96 h106 h114 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have good : Claims4 f s2755172 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3898,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1078 21),Z2052,(R u57 Z2926 57)⟩,⟨⟨Z262,Z3980,Z262,Z262⟩,Z1338,(R u101 Z2320 101),(R Z3207 u128 128)⟩,⟨⟨(R u27 Z532 27),Z4105,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u27 Z1570 27),(R (R (R Z2484 u80 80) u108 108) u128 128),Z3465⟩,⟨Z779,(R Z1868 u108 108),(R u101 (R u85 Z2745 85) 101),Z3752⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3920,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1133 21),(R u44 (R u42 Z2118 42) 44),(R u121 Z2942 121)⟩,⟨⟨(R Z350 u69 69),Z4004,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u20 Z1409 20),Z2359,(R Z3259 u128 128)⟩,⟨⟨(R Z612 u80 80),Z4131,(R Z612 u80 80),(R Z612 u80 80)⟩,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R Z2615 u59 59),Z3564⟩,⟨Z883,(R u37 Z1908 37),(R Z2802 u114 114),Z3786⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3940,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u20 Z1194 20),(R Z2218 u108 108),(R (R Z3074 u58 58) u59 59)⟩,⟨⟨(R u65 Z449 65),Z4040,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1490 85),Z2395,Z3318⟩,⟨⟨(R Z666 u69 69),(R Z4147 u114 114),(R Z666 u69 69),(R Z666 u69 69)⟩,(R u42 Z1729 42),Z2649,Z3602⟩,⟨(R u27 Z954 27),(R u37 Z1960 37),Z2849,Z3833⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3960,(R u20 Z155 20),(R u20 Z155 20)⟩,(R u121 Z1268 121),(R u44 (R u42 Z2236 42) 44),(R u121 Z3137 121)⟩,⟨⟨Z491,(R Z4087 u114 114),Z491,Z491⟩,Z1532,Z2418,Z3407⟩,⟨⟨Z730,Z4163,Z730,Z730⟩,Z1801,(R u20 Z2667 20),Z3670⟩,⟨(R u20 Z1012 20),Z2011,Z2884,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3905,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1103 85),Z2056,(R u121 Z2930 121)⟩,⟨⟨Z288,Z3990,Z288,Z288⟩,(R (R u27 Z1364 27) u59 59),Z2332,Z3211⟩,⟨⟨Z543,Z4109,Z543,Z543⟩,(R u96 Z1582 96),Z2488,Z3509⟩,⟨Z788,(R u101 Z1889 101),Z2765,Z3762⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3927,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1158 85),(R u44 (R u42 Z2132 42) 44),(R u121 Z2973 121)⟩,⟨⟨Z385,Z4008,Z385,Z385⟩,Z1436,Z2371,Z3263⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4135,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,Z1659,(R Z2620 u59 59),Z3570⟩,⟨(R u20 Z898 20),(R u37 Z1913 37),Z2812,Z3792⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3947,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u96 Z1216 96),Z2222,(R (R Z3101 u108 108) u128 128)⟩,⟨⟨Z465,Z4044,Z465,Z465⟩,Z1506,Z2401,Z3325⟩,⟨⟨Z671,Z4151,Z671,Z671⟩,(R (R Z1763 u106 106) u114 114),(R u20 Z2654 20),Z3645⟩,⟨(R (R Z984 u84 84) u91 91),Z1983,Z2858,Z3840⟩⟩,⟨⟨⟨Z163,Z3967,Z163,Z163⟩,Z1288,(R u44 Z2240 44),Z3158⟩,⟨⟨Z502,Z4092,Z502,Z502⟩,(R u96 Z1539 96),Z2425,Z3434⟩,⟨⟨Z747,Z4167,Z747,Z747⟩,Z1811,Z2690,Z3710⟩,⟨(R u21 Z1049 21),Z2028,Z2892,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3910 u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1108 85),(R u57 (R u42 Z2067 42) 57),(R u121 Z2934 121)⟩,⟨⟨(R Z298 u69 69),Z3994,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1394,(R u42 Z2341 42),(R Z3232 u59 59)⟩,⟨⟨Z556,Z4113,Z556,Z556⟩,(R u96 Z1589 96),Z2542,Z3517⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1894 101),Z2770,Z3774⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3932 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1168 85),(R u44 Z2179 44),(R u121 Z3027 121)⟩,⟨⟨(R Z404 u80 80),Z4012,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u21 Z1449 21),(R Z2380 u106 106),Z3269⟩,⟨⟨Z621,Z4139,Z621,Z621⟩,(R u37 (R u1 Z1678 1) 37),Z2641,Z3577⟩,⟨(R (R Z931 u84 84) u114 114),(R u101 Z1935 101),Z2823,Z3820⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3952,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u96 Z1228 96),(R u44 (R u42 Z2227 42) 44),Z3105⟩,⟨⟨(R u42 Z472 42),Z4048,(R u42 Z472 42),(R u42 Z472 42)⟩,Z1518,Z2409,Z3333⟩,⟨⟨Z704,Z4155,Z704,Z704⟩,Z1775,Z2659,Z3654⟩,⟨(R u20 Z991 20),(R u101 Z1988 101),Z2863,Z3859⟩⟩,⟨⟨⟨Z178,Z3972,Z178,Z178⟩,(R Z1312 u58 58),(R u37 Z2278 37),Z3178⟩,⟨⟨(R u27 Z515 27),Z4096,(R u27 Z515 27),(R u27 Z515 27)⟩,Z1544,Z2432,Z3452⟩,⟨Z763,Z1818,(R (R Z2697 u84 84) u114 114),Z3718⟩,⟨(R u85 Z1064 85),Z2042,(R Z2907 u128 128),Z3882⟩⟩⟩,⟨⟨⟨⟨Z35,Z3916,Z35,Z35⟩,(R u85 Z1112 85),(R u57 Z2080 57),(R u121 Z2938 121)⟩,⟨⟨Z331,Z4000,Z331,Z331⟩,(R u27 (R u20 Z1402 20) 27),(R u42 Z2346 42),(R Z3237 u59 59)⟩,⟨⟨Z567,Z4127,Z567,Z567⟩,(R u96 Z1637 96),(R Z2565 u58 58),Z3524⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1901 101),Z2778,Z3780⟩⟩,⟨⟨⟨Z87,Z3936,Z87,Z87⟩,Z1180,Z2209,(R u121 Z3039 121)⟩,⟨⟨Z429,Z4016,Z429,Z429⟩,Z1470,Z2389,Z3276⟩,⟨⟨Z648,(R Z4143 u114 114),Z648,Z648⟩,(R u101 (R u65 Z1704 65) 101),Z2645,Z3591⟩,⟨(R u20 Z943 20),(R u101 Z1939 101),Z2838,Z3828⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3956,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1242 57),(R u44 Z2232 44),(R u57 Z3117 57)⟩,⟨⟨(R u42 Z478 42),Z4083,(R u42 Z478 42),(R u42 Z478 42)⟩,(R Z1524 u32 32),Z2414,Z3351⟩,⟨⟨(R Z720 u80 80),Z4159,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1796,(R u20 Z2663 20),Z3661⟩,⟨(R u20 Z1003 20),(R u101 Z1998 101),Z2880,Z3864⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3976,(R Z188 u84 84),(R Z188 u84 84)⟩,Z1333,(R u101 Z2310 101),(R Z3183 u58 58)⟩,⟨⟨(R u27 Z524 27),Z4100,(R u27 Z524 27),(R u27 Z524 27)⟩,Z1553,Z2459,Z3460⟩,⟨(R Z773 u80 80),Z1854,(R u37 (R u21 Z2719 21) 37),Z3724⟩,⟨(R u85 Z1069 85),Z2048,(R Z2911 u128 128),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3899,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1080 21),Z2053,(R u57 Z2927 57)⟩,⟨⟨(R Z270 u5 5),Z3983,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1339,(R u101 Z2322 101),(R Z3208 u128 128)⟩,⟨⟨Z534,(R Z4106 u114 114),Z534,Z534⟩,(R u27 Z1571 27),(R (R Z2485 u80 80) u128 128),Z3467⟩,⟨Z781,(R Z1869 u108 108),(R u101 (R u85 Z2746 85) 101),Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3921,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1144 21),(R u44 (R u42 Z2121 42) 44),(R u121 Z2943 121)⟩,⟨⟨(R Z352 u69 69),Z4005,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1410,Z2365,(R Z3260 u128 128)⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4132,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R Z2616 u59 59),Z3566⟩,⟨(R u20 Z894 20),(R u37 Z1910 37),(R Z2804 u114 114),Z3787⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3941,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u20 Z1195 20),(R Z2219 u108 108),Z3087⟩,⟨⟨(R u65 Z450 65),Z4041,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1493 85),Z2398,Z3321⟩,⟨⟨(R Z668 u69 69),Z4148,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u42 Z1732 42),Z2650,Z3610⟩,⟨(R u27 Z956 27),(R u37 Z1969 37),Z2850,Z3835⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3961,(R u20 Z158 20),(R u20 Z158 20)⟩,(R u121 Z1271 121),(R u44 (R u42 Z2237 42) 44),(R u121 Z3138 121)⟩,⟨⟨Z496,(R Z4088 u114 114),Z496,Z496⟩,Z1536,Z2420,Z3408⟩,⟨⟨Z734,Z4164,Z734,Z734⟩,Z1808,Z2678,Z3686⟩,⟨(R u20 Z1013 20),Z2017,Z2885,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3906,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1104 85),Z2057,(R u121 Z2931 121)⟩,⟨⟨Z289,Z3991,Z289,Z289⟩,(R (R u27 Z1365 27) u59 59),(R u42 Z2335 42),Z3215⟩,⟨⟨Z545,Z4110,Z545,Z545⟩,(R u96 Z1583 96),(R u57 Z2490 57),Z3510⟩,⟨Z792,(R u101 Z1890 101),Z2766,Z3763⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3928,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1159 85),(R u42 Z2135 42),(R u121 Z2976 121)⟩,⟨⟨(R Z400 u80 80),Z4009,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u96 Z1439 96),Z2375,Z3265⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4136,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,(R u37 (R u1 Z1666 1) 37),Z2626,Z3572⟩,⟨(R u20 Z899 20),(R u101 Z1932 101),Z2813,Z3810⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3948,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u96 Z1217 96),(R u44 (R u42 Z2224 42) 44),(R Z3102 u108 108)⟩,⟨⟨(R u42 Z466 42),Z4045,(R u42 Z466 42),(R u42 Z466 42)⟩,Z1507,Z2402,Z3327⟩,⟨⟨Z694,Z4152,Z694,Z694⟩,Z1765,(R u20 Z2656 20),Z3649⟩,⟨(R (R Z986 u84 84) u91 91),(R u101 Z1985 101),Z2859,Z3841⟩⟩,⟨⟨⟨Z172,Z3968,Z172,Z172⟩,Z1305,(R u44 Z2242 44),Z3162⟩,⟨⟨(R Z507 u106 106),Z4093,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u96 Z1540 96),Z2426,Z3437⟩,⟨Z748,Z1813,(R Z2694 u114 114),Z3712⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2029,Z2897,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3913,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1109 85),(R u57 (R u42 Z2070 42) 57),(R u121 Z2935 121)⟩,⟨⟨Z305,Z3997,Z305,Z305⟩,(R u27 (R u20 Z1396 20) 27),(R u42 Z2342 42),(R Z3233 u59 59)⟩,⟨⟨(R Z559 u91 91),Z4124,(R Z559 u91 91),(R Z559 u91 91)⟩,(R Z1605 u91 91),Z2547,Z3519⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1895 101),Z2771,Z3775⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3933,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1169 85),Z2185,(R u121 Z3028 121)⟩,⟨⟨(R Z405 u80 80),Z4013,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u21 Z1452 21),Z2382,Z3270⟩,⟨⟨Z622,Z4140,Z622,Z622⟩,(R u101 (R u65 Z1692 65) 101),Z2642,Z3578⟩,⟨(R (R Z932 u84 84) u114 114),(R u101 Z1936 101),Z2824,Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3953 u114 114),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1231 u84 84),(R u44 Z2228 44),(R u57 Z3106 57)⟩,⟨⟨Z473,Z4049,Z473,Z473⟩,Z1519,Z2411,Z3337⟩,⟨⟨Z716,Z4156,Z716,Z716⟩,Z1782,(R u20 Z2660 20),Z3656⟩,⟨(R u20 Z994 20),(R u101 Z1995 101),Z2868,Z3860⟩⟩,⟨⟨⟨Z180,(R Z3973 u114 114),Z180,Z180⟩,(R Z1313 u58 58),Z2299,(R Z3179 u58 58)⟩,⟨⟨(R u27 Z518 27),Z4097,(R u27 Z518 27),(R u27 Z518 27)⟩,Z1545,Z2434,Z3454⟩,⟨Z767,(R u44 Z1833 44),Z2700,Z3719⟩,⟨(R u85 Z1065 85),Z2043,Z2908,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3917,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1129,(R u121 Z2102 121),(R u121 Z2939 121)⟩,⟨⟨Z333,(R Z4001 u114 114),Z333,Z333⟩,(R u27 (R u20 Z1403 20) 27),(R u42 Z2348 42),Z3255⟩,⟨⟨Z586,Z4128,Z586,Z586⟩,(R u96 Z1643 96),(R Z2567 u58 58),Z3525⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R Z1904 u69 69) 101),Z2793,Z3782⟩⟩,⟨⟨⟨Z88,Z3937,Z88,Z88⟩,Z1182,Z2214,Z3052⟩,⟨⟨(R u65 Z434 65),Z4036,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1475 85),Z2390,Z3278⟩,⟨⟨Z650,(R Z4144 u114 114),Z650,Z650⟩,Z1712,Z2646,Z3593⟩,⟨(R u27 (R u20 Z944 20) 27),(R u101 Z1940 101),Z2839,Z3829⟩⟩,⟨⟨⟨Z139,Z3957,Z139,Z139⟩,(R u57 Z1245 57),(R u44 Z2233 44),(R u57 Z3118 57)⟩,⟨⟨(R u42 Z479 42),Z4084,(R u42 Z479 42),(R u42 Z479 42)⟩,(R u96 Z1527 96),Z2415,Z3372⟩,⟨⟨(R Z721 u80 80),Z4160,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1797,Z2664,Z3663⟩,⟨(R u20 Z1006 20),(R u101 Z1999 101),Z2881,Z3866⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3977,(R Z190 u84 84),(R Z190 u84 84)⟩,Z1335,(R u101 Z2311 101),(R Z3184 u58 58)⟩,⟨⟨(R u27 Z528 27),Z4101,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u27 Z1565 27),Z2463,Z3462⟩,⟨(R Z774 u80 80),Z1863,(R u37 (R u21 Z2720 21) 37),Z3733⟩,⟨(R u85 Z1073 85),Z2049,(R u57 Z2923 57),Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3901,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1081 21),Z2054,(R u57 Z2928 57)⟩,⟨⟨Z284,Z3984,Z284,Z284⟩,Z1340,Z2325,Z3209⟩,⟨⟨Z539,Z4107,Z539,Z539⟩,(R u27 Z1572 27),(R (R (R Z2486 u80 80) u108 108) u128 128),Z3473⟩,⟨Z782,(R Z1870 u108 108),Z2753,Z3758⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3923,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1156 85),(R u44 (R u42 Z2128 42) 44),(R u121 Z2944 121)⟩,⟨⟨Z353,Z4006,Z353,Z353⟩,(R u96 Z1432 96),Z2369,(R Z3261 u128 128)⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4133 u114 114),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z2618 u59 59),Z3568⟩,⟨(R u20 Z896 20),(R u37 Z1911 37),Z2806,Z3789⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3942,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u20 Z1201 20),(R Z2220 u108 108),(R (R Z3099 u108 108) u128 128)⟩,⟨⟨Z455,(R Z4042 u114 114),Z455,Z455⟩,Z1496,Z2399,Z3322⟩,⟨⟨(R Z669 u69 69),Z4149,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1751,(R u20 Z2651 20),Z3620⟩,⟨Z981,(R u37 Z1970 37),Z2855,Z3837⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3962,(R u20 Z160 20),(R u20 Z160 20)⟩,(R u121 Z1280 121),(R u44 (R u42 Z2238 42) 44),(R u121 Z3143 121)⟩,⟨⟨Z497,Z4089,Z497,Z497⟩,(R u96 Z1537 96),Z2421,Z3427⟩,⟨⟨Z736,Z4165,Z736,Z736⟩,Z1809,Z2679,Z3707⟩,⟨(R u20 Z1014 20),Z2019,Z2888,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3908,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1106 85),Z2060,(R u121 Z2932 121)⟩,⟨⟨Z290,Z3992,Z290,Z290⟩,(R (R u27 Z1366 27) u59 59),Z2339,Z3220⟩,⟨⟨Z547,Z4111,Z547,Z547⟩,(R u96 Z1587 96),Z2511,Z3512⟩,⟨(R Z798 u32 32),(R u101 Z1891 101),Z2767,Z3769⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3930,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1166 85),(R (R u42 Z2142 42) u58 58),(R u121 Z2979 121)⟩,⟨⟨(R Z401 u80 80),Z4010,(R Z401 u80 80),(R Z401 u80 80)⟩,(R (R Z1444 u84 84) u91 91),(R Z2376 u106 106),Z3266⟩,⟨⟨Z618,Z4137,Z618,Z618⟩,(R u37 (R u1 Z1672 1) 37),Z2630,Z3574⟩,⟨Z903,(R u101 Z1933 101),Z2814,Z3816⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3949,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u96 Z1222 96),(R u44 (R u42 Z2225 42) 44),(R (R Z3103 u108 108) u128 128)⟩,⟨⟨(R u42 Z469 42),Z4046,(R u42 Z469 42),(R u42 Z469 42)⟩,Z1510,Z2404,Z3328⟩,⟨⟨Z696,Z4153,Z696,Z696⟩,Z1771,(R u20 Z2657 20),Z3652⟩,⟨(R Z988 u91 91),(R u101 Z1986 101),Z2861,Z3854⟩⟩,⟨⟨⟨Z174,Z3969,Z174,Z174⟩,(R Z1310 u58 58),(R u44 Z2243 44),Z3167⟩,⟨⟨(R Z510 u106 106),Z4094,(R Z510 u106 106),(R Z510 u106 106)⟩,(R u96 Z1541 96),Z2427,Z3439⟩,⟨Z749,Z1814,(R (R Z2695 u84 84) u114 114),Z3713⟩,⟨(R u85 Z1060 85),Z2030,Z2904,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3914,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1110 85),(R u57 (R u42 Z2074 42) 57),(R u121 Z2936 121)⟩,⟨⟨Z308,Z3998,Z308,Z308⟩,(R u27 Z1397 27),Z2343,(R Z3234 u59 59)⟩,⟨⟨(R Z564 u91 91),(R Z4125 u114 114),(R Z564 u91 91),(R Z564 u91 91)⟩,(R u96 Z1633 96),(R Z2562 u58 58),Z3521⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1896 101),Z2776,Z3776⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3934,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1170 85),(R Z2196 u59 59),(R u121 Z3036 121)⟩,⟨⟨Z406,Z4014,Z406,Z406⟩,(R u21 Z1456 21),Z2385,Z3272⟩,⟨⟨Z645,(R Z4141 u114 114),Z645,Z645⟩,(R u101 (R u65 Z1698 65) 101),Z2643,Z3579⟩,⟨Z936,(R u101 Z1937 101),Z2830,Z3826⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3954,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1235,(R u44 Z2230 44),(R u57 Z3111 57)⟩,⟨⟨(R u42 Z475 42),Z4079,(R u42 Z475 42),(R u42 Z475 42)⟩,Z1520,Z2412,Z3339⟩,⟨⟨(R Z718 u80 80),Z4157,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1785,Z2661,Z3658⟩,⟨(R u20 Z995 20),(R u101 Z1996 101),Z2873,Z3861⟩⟩,⟨⟨⟨Z182,Z3974,Z182,Z182⟩,(R Z1314 u58 58),(R u101 Z2304 101),(R Z3180 u58 58)⟩,⟨⟨(R u27 Z520 27),Z4098,(R u27 Z520 27),(R u27 Z520 27)⟩,Z1546,Z2435,Z3456⟩,⟨(R Z771 u80 80),Z1841,(R u37 (R u21 Z2710 21) 37),Z3721⟩,⟨(R u85 Z1066 85),Z2045,(R Z2909 u128 128),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3918,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1130 21),(R u121 Z2106 121),(R u121 Z2940 121)⟩,⟨⟨Z334,(R Z4002 u114 114),Z334,Z334⟩,(R u27 Z1404 27),Z2349,Z3257⟩,⟨⟨Z593,Z4129,Z593,Z593⟩,(R u96 (R Z1653 u80 80) 96),Z2594,Z3545⟩,⟨(R u85 (R u65 Z873 65) 85),Z1905,Z2794,Z3783⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3938,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u20 Z1188 20),Z2216,(R u44 Z3069 44)⟩,⟨⟨(R u65 Z437 65),Z4037,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1481 85),Z2392,Z3281⟩,⟨⟨Z651,(R Z4145 u114 114),Z651,Z651⟩,(R u42 Z1726 42),Z2647,Z3595⟩,⟨(R u27 (R u20 Z945 20) 27),(R u101 Z1941 101),Z2840,Z3830⟩⟩,⟨⟨⟨Z141,Z3958,Z141,Z141⟩,(R u57 (R u27 Z1248 27) 57),(R u44 (R u42 Z2234 42) 44),(R u57 Z3124 57)⟩,⟨⟨Z486,Z4085,Z486,Z486⟩,(R u96 Z1529 96),Z2416,Z3394⟩,⟨⟨(R Z723 u80 80),Z4161,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1799,(R u20 Z2665 20),Z3665⟩,⟨(R u20 Z1007 20),(R u101 Z2000 101),Z2882,Z3868⟩⟩,⟨⟨⟨Z258,Z3978,Z258,Z258⟩,Z1336,(R u101 Z2313 101),(R Z3205 u128 128)⟩,⟨⟨(R u27 Z529 27),Z4102,(R u27 Z529 27),(R u27 Z529 27)⟩,(R u27 Z1566 27),(R (R Z2482 u108 108) u128 128),Z3463⟩,⟨(R Z775 u80 80),(R Z1865 u108 108),(R u101 (R u85 Z2736 85) 101),Z3735⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2050,(R u57 Z2924 57),Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3904,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1085 21),Z2055,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z285,Z3989,Z285,Z285⟩,(R (R u27 Z1363 27) u59 59),Z2329,(R Z3210 u128 128)⟩,⟨⟨Z542,Z4108,Z542,Z542⟩,(R Z1577 u32 32),(R (R (R Z2487 u80 80) u108 108) u128 128),Z3508⟩,⟨Z786,(R u37 (R Z1888 u5 5) 37),Z2764,Z3761⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3926,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1157 85),(R u44 (R u42 Z2130 42) 44),(R u121 Z2945 121)⟩,⟨⟨Z378,Z4007,Z378,Z378⟩,(R u96 Z1433 96),Z2370,(R Z3262 u128 128)⟩,⟨⟨(R Z615 u108 108),Z4134,(R Z615 u108 108),(R Z615 u108 108)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z2619 u59 59),Z3569⟩,⟨(R u20 Z897 20),(R u37 Z1912 37),Z2811,Z3791⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3944,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1206 u32 32),(R Z2221 u108 108),(R Z3100 u128 128)⟩,⟨⟨Z459,Z4043,Z459,Z459⟩,Z1500,Z2400,Z3323⟩,⟨⟨(R Z670 u69 69),Z4150,(R Z670 u69 69),(R Z670 u69 69)⟩,(R (R Z1762 u106 106) u114 114),Z2652,Z3644⟩,⟨(R (R Z983 u84 84) u91 91),(R u37 Z1972 37),Z2856,Z3839⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3964,(R u20 Z161 20),(R u20 Z161 20)⟩,(R Z1282 u91 91),(R u44 (R u42 Z2239 42) 44),(R u121 Z3144 121)⟩,⟨⟨Z499,Z4090,Z499,Z499⟩,(R u96 Z1538 96),Z2424,Z3430⟩,⟨⟨Z740,Z4166,Z740,Z740⟩,Z1810,Z2681,Z3708⟩,⟨(R u20 Z1015 20),Z2025,Z2891,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3909,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1107 85),Z2064,(R u121 Z2933 121)⟩,⟨⟨Z291,Z3993,Z291,Z291⟩,(R (R u27 Z1367 27) u59 59),(R u42 Z2340 42),Z3226⟩,⟨⟨Z551,Z4112,Z551,Z551⟩,(R u96 Z1588 96),(R Z2537 u114 114),Z3515⟩,⟨Z830,(R u101 Z1892 101),Z2768,Z3773⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3931,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1167 85),Z2170,(R u121 Z3026 121)⟩,⟨⟨(R Z403 u80 80),Z4011,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1447,(R Z2377 u106 106),Z3267⟩,⟨⟨Z619,Z4138,Z619,Z619⟩,(R u37 (R u1 Z1677 1) 37),Z2639,Z3575⟩,⟨Z926,(R u101 Z1934 101),Z2815,Z3817⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3951,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u96 Z1223 96),(R u44 (R u42 Z2226 42) 44),(R (R Z3104 u108 108) u128 128)⟩,⟨⟨Z471,Z4047,Z471,Z471⟩,Z1517,Z2406,Z3331⟩,⟨⟨Z697,Z4154,Z697,Z697⟩,Z1773,Z2658,Z3653⟩,⟨(R u20 Z990 20),(R u101 Z1987 101),Z2862,Z3858⟩⟩,⟨⟨⟨Z176,Z3971,Z176,Z176⟩,(R Z1311 u58 58),Z2276,Z3173⟩,⟨⟨Z512,Z4095,Z512,Z512⟩,(R u96 Z1542 96),Z2430,Z3451⟩,⟨Z762,Z1817,(R (R Z2696 u84 84) u114 114),Z3715⟩,⟨(R u85 Z1062 85),Z2031,(R Z2906 u128 128),Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3915,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1111 85),(R u57 Z2076 57),(R u121 Z2937 121)⟩,⟨⟨Z309,Z3999,Z309,Z309⟩,(R u27 Z1398 27),Z2345,(R Z3236 u59 59)⟩,⟨⟨Z565,Z4126,Z565,Z565⟩,(R u96 Z1634 96),(R Z2563 u58 58),Z3522⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1898 101),Z2777,Z3778⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3935,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1171 85),Z2207,(R u121 Z3037 121)⟩,⟨⟨(R u1 Z408 1),Z4015,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1462 21),Z2388,Z3275⟩,⟨⟨Z647,(R Z4142 u114 114),Z647,Z647⟩,(R u101 (R u65 Z1703 65) 101),Z2644,Z3589⟩,⟨(R u27 (R u20 Z941 20) 27),(R u101 Z1938 101),Z2837,Z3827⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3955,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 (R u27 Z1239 27) 57),(R u44 Z2231 44),(R u57 Z3112 57)⟩,⟨⟨Z476,Z4080,Z476,Z476⟩,(R Z1521 u32 32),Z2413,Z3341⟩,⟨⟨(R Z719 u80 80),Z4158,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1787,(R u20 Z2662 20),Z3660⟩,⟨(R u20 Z1000 20),(R u101 Z1997 101),Z2874,Z3862⟩⟩,⟨⟨⟨Z185,Z3975,Z185,Z185⟩,Z1320,(R u101 Z2307 101),(R Z3181 u58 58)⟩,⟨⟨(R u27 Z522 27),Z4099,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1551,Z2437,Z3458⟩,⟨(R Z772 u80 80),Z1850,(R u37 (R u21 Z2716 21) 37),Z3722⟩,⟨(R u85 Z1068 85),Z2046,(R Z2910 u128 128),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3919,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1131 21),(R u121 Z2109 121),(R u121 Z2941 121)⟩,⟨⟨(R Z349 u69 69),Z4003,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u20 Z1408 20),Z2358,(R Z3258 u128 128)⟩,⟨⟨Z594,Z4130,Z594,Z594⟩,(R (R u96 Z1654 96) u128 128),Z2606,Z3563⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1907 37),Z2795,Z3784⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3939,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u20 Z1189 20),(R Z2217 u108 108),(R u44 Z3071 44)⟩,⟨⟨(R u65 Z443 65),Z4038,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1487 85),Z2394,Z3317⟩,⟨⟨Z656,(R Z4146 u114 114),Z656,Z656⟩,(R u42 Z1727 42),Z2648,Z3598⟩,⟨(R u20 Z946 20),Z1958,Z2841,Z3832⟩⟩,⟨⟨⟨(R u20 Z151 20),Z3959,(R u20 Z151 20),(R u20 Z151 20)⟩,(R u57 (R u27 Z1251 27) 57),(R u44 (R u42 Z2235 42) 44),(R u121 Z3132 121)⟩,⟨⟨Z488,Z4086,Z488,Z488⟩,(R u96 Z1530 96),Z2417,Z3401⟩,⟨⟨Z724,Z4162,Z724,Z724⟩,Z1800,(R u20 Z2666 20),Z3668⟩,⟨(R u20 Z1011 20),Z2009,Z2883,Z3873⟩⟩,⟨⟨⟨Z261,Z3979,Z261,Z261⟩,Z1337,(R u101 Z2317 101),(R Z3206 u128 128)⟩,⟨⟨(R u27 Z531 27),Z4104,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1569,(R (R Z2483 u80 80) u108 108),Z3464⟩,⟨Z778,(R Z1866 u108 108),(R u101 (R u85 Z2742 85) 101),Z3737⟩,⟨Z1076,Z2051,(R u57 Z2925 57),Z3897⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
