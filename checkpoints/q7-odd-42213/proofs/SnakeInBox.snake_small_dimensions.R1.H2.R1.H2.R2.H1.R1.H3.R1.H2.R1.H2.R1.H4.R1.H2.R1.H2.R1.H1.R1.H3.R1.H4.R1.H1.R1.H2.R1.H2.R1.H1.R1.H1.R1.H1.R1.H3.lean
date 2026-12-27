import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2753261 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 14227767331) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128655344124076) (lf 51132995510293) (lf 16980598971)) (node (node (lf 112710479126669) (lf 14227955796) (lf 112710479126669) (lf 112710479126669)) (lf 12752142502) (lf 68725987057741) (lf 3244303)) (node (lf 1677910037) (lf 46734412161093) (lf 1892455) (lf 3539285)) (node (lf 6509830161) (lf 1679555) (lf 13503584176538449985582) (lf 92368640737296))) (node (node (node (lf 9463472261) (lf 126455112319016) (lf 9463472261) (lf 9463472261)) (lf 3288719375) (lf 103366625961301253300994070) (lf 1153060609606910172)) (node (node (lf 7674638256168252833928) (lf 139653010145376) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8389107771) (lf 69825498701911) (lf 3178789)) (node (lf 50029859676187) (lf 8412634141899923931268) (lf 1044962122311188646) (lf 3490145)) (node (lf 55528894308389) (lf 7315628109) (lf 1071986469257216176) (lf 98966247473176))) (node (node (node (lf 13355786375) (lf 139650057355316) (lf 13355786375) (lf 13355786375)) (lf 11879702673) (lf 48934106505241) (lf 1153061709118554302)) (node (lf 29139004465157) (lf 851282596235411612) (lf 140202699579599) (lf 3424565)) (node (lf 121508719763613) (lf 127008023109831) (lf 128108608430249) (lf 3309933)) (node (lf 10846892702916925472774) (lf 14966972615) (lf 111830139851395718072385586) (lf 98966515908636))) (node (node (node (lf 110512261111943) (lf 16913031292) (lf 110512261111943) (lf 110512261111943)) (lf 4094074901) (lf 15101272217) (lf 2105569)) (node (lf 117110136316053) (lf 1144019321196232862) (lf 15504023779) (lf 3490121)) (node (lf 999903581552459918) (lf 99135754527527676485877768) (lf 2056427) (lf 3375485)) (node (lf 128104447402149) (lf 14027432081) (lf 7986798679) (lf 10603749406)))) (node (node (node (node (lf 1204359) (lf 15435874339) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 102762974708232082422267924) (lf 9372081034554964132026)) (node (node (lf 113809185431687) (lf 123159664394326) (lf 113809185431687) (lf 113809185431687)) (lf 335897) (lf 105181121517887267174711324) (lf 3408153)) (node (lf 84628054144109948558278664) (lf 46734143692805) (lf 61029808136231) (lf 3473751)) (node (lf 88521357598865) (lf 1794255) (lf 17114718415) (lf 116557896908816))) (node (node (node (lf 11074117765) (lf 139649252048936) (lf 11074117765) (lf 11074117765)) (lf 11879702695) (lf 122610110882003) (lf 1153060608667254972)) (node (node (lf 1812127763) (lf 138553766936676) (lf 1812127763) (lf 1812127763)) (lf 8389107765) (lf 69825498701855) (lf 3424553)) (node (lf 87421711769747) (lf 47834058006599) (lf 57731273498697) (lf 3391845)) (node (lf 95119098552453) (lf 14832771277) (lf 974965) (lf 116558433779736))) (node (node (node (lf 1122313) (lf 14228676692) (lf 1122313) (lf 1122313)) (lf 11879653521) (lf 53332287234073) (lf 2105473)) (node (lf 83417800140907063963435012) (lf 8523341883) (lf 8265145767599913156766) (lf 3375425)) (node (lf 8117414157133615939724) (lf 8486430125394151096454) (lf 15638241449) (lf 3285391)) (node (lf 127004935774343) (lf 16040714383) (lf 1859795) (lf 116558702215196))) (node (node (node (lf 110511187370117) (lf 117661166649416) (lf 110511187370117) (lf 110511187370117)) (lf 103915996995749) (lf 8255135771) (lf 3219847)) (node (lf 117110136283269) (lf 499761) (lf 107598678076773038304280644) (lf 3260747)) (node (lf 2214846489) (lf 119310502125705) (lf 13429720636300764741676) (lf 3473789)) (node (lf 1044931881915957412) (lf 5839167571) (lf 2097368) (lf 117658348077086)))) (node (node (node (node (lf 1089541) (lf 98967321215016) (lf 1089541) (lf 1089541)) (lf 11879686309) (lf 121510599237781) (lf 114852675792889672658419772)) (node (node (lf 26939175854089) (lf 15772336214) (lf 26939175854089) (lf 26939175854089)) (lf 8254873627) (lf 139103053717709) (lf 3293467)) (node (lf 119307817394313) (lf 97926681079912863791333380) (lf 108203214755541699262988326) (lf 3440987)) (node (lf 123705863938193) (lf 1053962173398220994) (lf 16040960233) (lf 126453501706256))) (node (node (node (lf 1105927) (lf 116560312827956) (lf 1105927) (lf 1105927)) (lf 16040452263) (lf 122060287959238) (lf 115457138711704186634616894)) (node (node (lf 945853788618653843) (lf 138553901154406) (lf 945853788618653843) (lf 945853788618653843)) (lf 68723570810909) (lf 69825364418591) (lf 3309867)) (node (lf 981886983818403986) (lf 56629748359175) (lf 1621353597059760168) (lf 3359079)) (node (lf 125905424130181) (lf 1695823) (lf 1007735) (lf 126454038577176))) (node (node (node (lf 40134925950981) (lf 15033983072) (lf 40134925950981) (lf 40134925950981)) (lf 1482931) (lf 123709622509721) (lf 8658067553)) (node (lf 99516339626131) (lf 69823216607263) (lf 106389051217826615441096736) (lf 3547567)) (node (lf 86441664369572614550798350) (lf 44535120453701) (lf 15638012073) (lf 3359091)) (node (lf 1035923583082487942) (lf 53331750395977) (lf 8389566565) (lf 126454307012636))) (node (node (node (lf 110512261177481) (lf 13422649416) (lf 110512261177481) (lf 110512261177481)) (lf 99517749035156) (lf 1810525) (lf 3326211)) (node (lf 47830836387863) (lf 581699) (lf 128108474425509) (lf 3178833)) (node (lf 6509830175) (lf 128106595131529) (lf 15906676909) (lf 3383707)) (node (lf 483375) (lf 5839151123) (lf 2056315) (lf 10604077086)))) (node (node (node (node (lf 2483134469) (lf 116559507521576) (lf 2483134469) (lf 2483134469)) (lf 15906218149) (lf 990909030104334484) (lf 114852675792886373586534460)) (node (node (lf 7674566190327676371080) (lf 126458870415456) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16845889723) (lf 53332690034775) (lf 3522845)) (node (lf 118757524668552) (lf 125908377247941) (lf 127008828350631) (lf 3318163)) (node (lf 319523) (lf 7315529805) (lf 17248886993) (lf 85772107743256))) (node (node (node (lf 2617368583) (lf 126455917625396) (lf 2617368583) (lf 2617368583)) (lf 3288702993) (lf 48934106603593) (lf 141304358887615)) (node (node (lf 46732801122323) (lf 17046683755) (lf 46732801122323) (lf 46732801122323)) (lf 103915996946589) (lf 140202833862863) (lf 3326257)) (node (lf 33537319477269) (lf 118211393167559) (lf 1908967) (lf 3506535)) (node (lf 810742502202318980) (lf 7449731143) (lf 1007699) (lf 139648178307096))) (node (node (node (lf 84122371432583) (lf 15436636262) (lf 84122371432583) (lf 84122371432583)) (lf 1466515) (lf 15101272277) (lf 17249067233)) (node (lf 99516339658901) (lf 12819226783) (lf 141302345490653) (lf 3375433)) (node (lf 999887088878043278) (lf 44535120437257) (lf 1007723) (lf 3252619)) (node (lf 7046766601) (lf 123709085573265) (lf 7852564533) (lf 139648446742556))) (node (node (node (lf 15944059559941) (lf 117661971955796) (lf 15944059559941) (lf 15944059559941)) (lf 12752142502) (lf 68725718605909) (lf 3514795)) (node (lf 10256524826167014998022) (lf 1630403) (lf 1062977070778040484) (lf 3391829)) (node (lf 53328528777233) (lf 8560262142083443769480) (lf 1957999) (lf 3539327)) (node (lf 1925293) (lf 14698602707) (lf 8523833435) (lf 11274616867))))) (node (node (node (node (node (lf 1106053) (lf 14362001443) (lf 1106053) (lf 1106053)) (lf 1417261) (lf 102762974726248130400632900) (lf 17114816731)) (node (node (lf 918828892453707908) (lf 15772319828) (lf 918828892453707908) (lf 918828892453707908)) (lf 434217) (lf 68725987057693) (lf 3293455)) (node (lf 1677910025) (lf 55530505183301) (lf 61029942616135) (lf 3359063)) (node (lf 88521357631641) (lf 1794253) (lf 17114718439) (lf 98965710602256))) (node (node (node (lf 10000343173) (lf 11275165736) (lf 10000343173) (lf 10000343173)) (lf 7449485359) (lf 103367511432038939215151126) (lf 1153060609606910140)) (node (node (lf 1204243) (lf 126459138850916) (lf 1204243) (lf 1204243)) (lf 68723570860085) (lf 53332690001951) (lf 3227941)) (node (lf 10404224882845128286226) (lf 8412670170696942895236) (lf 1071984270166769830) (lf 3514795)) (node (lf 55528088969221) (lf 7315496973) (lf 1153052362329948336) (lf 10201096216))) (node (node (node (lf 11208351879) (lf 13422362691) (lf 11208351879) (lf 11208351879)) (lf 97318390276241) (lf 53332287332425) (lf 1153061709118423230)) (node (lf 46731190509573) (lf 1135011022429913260) (lf 122609976598687) (lf 3506485)) (node (lf 6936696433977169445004) (lf 118211393151111) (lf 1908965) (lf 3342701)) (node (lf 11745435815) (lf 16040714439) (lf 2056419) (lf 10469531676))) (node (node (node (lf 84122371432581) (lf 17046683715) (lf 84122371432581) (lf 84122371432581)) (lf 3557072917) (lf 14564270233) (lf 3162371)) (node (lf 99516339626117) (lf 516157) (lf 1053968771944571074) (lf 3162443)) (node (lf 1318945) (lf 99135754527527676485861384) (lf 1941613) (lf 3391869)) (node (lf 128104984289447) (lf 14027399313) (lf 17248887001) (lf 13087522846)))) (node (node (node (node (lf 1597575) (lf 1925155) (lf 1597575) (lf 1597575)) (lf 7315234853) (lf 102762974726246480931749908) (lf 2072701)) (node (node (lf 96217938927759) (lf 125358687682646) (lf 96217938927759) (lf 96217938927759)) (lf 171527303921688) (lf 123709890977949) (lf 3522841)) (node (lf 88520954912905) (lf 55530236715013) (lf 108203214782563847118798918) (lf 3490135)) (node (lf 123705863954585) (lf 1925327) (lf 17114718383) (lf 117657408552976))) (node (node (node (lf 11074183301) (lf 12080144436) (lf 11074183301) (lf 11074183301)) (lf 12819243183) (lf 119311441748167) (lf 2089087)) (node (node (lf 5570224147) (lf 139653278580836) (lf 5570224147) (lf 5570224147)) (lf 8389107757) (lf 69825364451415) (lf 3195179)) (node (lf 102815008792731) (lf 56630151028807) (lf 57731273498665) (lf 3424613)) (node (lf 125905692598437) (lf 14832738501) (lf 1007733) (lf 117657945423896))) (node (node (node (lf 40133852209159) (lf 14362001475) (lf 40133852209159) (lf 40133852209159)) (lf 797232803100295312) (lf 14564384981) (lf 70927023841377)) (node (lf 86321931657363) (lf 8523341871) (lf 9371954918371161129118) (lf 3408193)) (node (lf 1302559) (lf 8486466154191170060422) (lf 1908937) (lf 3309935)) (node (lf 11745419399) (lf 1712209) (lf 1859763) (lf 117658213859356))) (node (node (node (lf 110512261111941) (lf 123158724870216) (lf 110512261111941) (lf 110512261111941)) (lf 103915996881045) (lf 104576584825608357357961242) (lf 3227907)) (node (lf 7822122132367603810436) (lf 11806492702015303843872) (lf 107598678076773038304280612) (lf 3293515)) (node (lf 53328528793625) (lf 128106595147913) (lf 13429788191944845393964) (lf 3506557)) (node (lf 1044928033423917192) (lf 6107603027) (lf 1900760) (lf 123155906297886)))) (node (node (node (node (lf 872488965) (lf 11274838056) (lf 872488965) (lf 872488965)) (lf 12685025453) (lf 990910679573217476) (lf 114852675792889672658288700)) (node (node (lf 44531361882121) (lf 138552827412566) (lf 44531361882121) (lf 44531361882121)) (lf 12819341499) (lf 139103053717661) (lf 3326235)) (node (lf 87971199090824) (lf 112713432342661) (lf 128108608643239) (lf 3178845)) (node (lf 1008894837821505688) (lf 1679437) (lf 17248936173) (lf 15771762704))) (node (node (node (lf 1543577607) (lf 117659824472116) (lf 1543577607) (lf 1543577607)) (lf 12819226767) (lf 122060220809414) (lf 115457138711704186097745982)) (node (node (lf 1220629) (lf 139653412798566) (lf 1220629) (lf 1220629)) (lf 103916399665309) (lf 105785658223678075989245982) (lf 3326251)) (node (lf 981886983952621714) (lf 56630687948871) (lf 15638257893) (lf 3408231)) (node (lf 99517413499013) (lf 5436465223) (lf 974931) (lf 10201423896))) (node (node (node (lf 40133852274697) (lf 15301640259) (lf 40133852274697) (lf 40133852274697)) (lf 12550840499) (lf 14564384969) (lf 17249067261)) (node (lf 117108525670547) (lf 12819325087) (lf 106390194929471084095537184) (lf 3178821)) (node (lf 86441664369572614550765582) (lf 57729259987013) (lf 893035) (lf 3391859)) (node (lf 1384489) (lf 53331750363153) (lf 8389566549) (lf 10469859356))) (node (node (node (lf 110512261243017) (lf 15772221512) (lf 110512261243017) (lf 110512261243017)) (lf 846776247694688404) (lf 53332555817045) (lf 3350935)) (node (lf 47830433718279) (lf 680003) (lf 128108474179749) (lf 3211601)) (node (lf 2214830105) (lf 7969930299079227113608) (lf 16980484301) (lf 3408255)) (node (lf 10994736881380318609442) (lf 14430150867) (lf 8523849851) (lf 15771877406)))) (node (node (node (node (lf 2483200005) (lf 117659019165736) (lf 2483200005) (lf 2483200005)) (lf 12684992653) (lf 990910679573102740) (lf 141304224768221)) (node (node (lf 7674638247921714299016) (lf 15033262176) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 9224227824150620029082) (lf 69825498701915) (lf 3359007)) (node (lf 118757994471560) (lf 125907840311429) (lf 131407143297191) (lf 3375457)) (node (lf 417827) (lf 5436448781) (lf 17248886961) (lf 86871619387416))) (node (node (node (lf 2617434119) (lf 12080472116) (lf 2617434119) (lf 2617434119)) (lf 3288670225) (lf 48934106603545) (lf 141304358756543)) (node (node (lf 46731190542357) (lf 17047576702) (lf 46731190542357) (lf 46731190542357)) (lf 139100905971885) (lf 140202833862815) (lf 3309875)) (node (lf 85837127663781805736280084) (lf 127008023060679) (lf 15638257833) (lf 3260777)) (node (lf 1026919682631073957) (lf 7449731087) (lf 1007667) (lf 86871887822876))) (node (node (node (lf 92918464454791) (lf 1925187) (lf 92918464454791) (lf 92918464454791)) (lf 1482805) (lf 14564368585) (lf 17249067233)) (node (lf 117108525703317) (lf 17114325167) (lf 9445746397716005126304) (lf 3408201)) (node (lf 999903581619609754) (lf 99135754527527676485877828) (lf 1941739) (lf 3449251)) (node (lf 89464347790445215167578120) (lf 14027448465) (lf 7852433461) (lf 10603487262))) (node (node (node (lf 9887797121270329483268) (lf 123159530176596) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1556658) (lf 53332555767885) (lf 3547567)) (node (lf 10256777027746147745798) (lf 1728707) (lf 1044961022799544484) (lf 3424597)) (node (lf 6509830173) (lf 8560262142083443753096) (lf 69826438291535) (lf 83572547584016)) (node (lf 1532079) (lf 14430134419) (lf 8523833403) (lf 12080021539))))) (node (node (node (node (node (lf 1204357) (lf 15033172003) (lf 1204357) (lf 1204357)) (lf 3288703013) (lf 102762089264516544363790356) (lf 17114816699)) (node (node (lf 9961593105863934074886) (lf 138552693194836) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 434201) (lf 68725718556749) (lf 3178773)) (node (lf 2214797333) (lf 42336097181701) (lf 57731273252903) (lf 3408215)) (node (lf 88521357631633) (lf 1925325) (lf 16040911055) (lf 13087408144))) (node (node (node (lf 11074084997) (lf 15771959336) (lf 11074084997) (lf 11074084997)) (lf 7449468967) (lf 103367511405016791359471638) (lf 1153060609606779068)) (node (node (lf 1543675923) (lf 15301697636) (lf 1543675923) (lf 1543675923)) (lf 4094074925) (lf 69825498701903) (lf 3326245)) (node (lf 10404369013426366930962) (lf 8412670172895966150788) (lf 1071983720075411622) (lf 3539297)) (node (lf 88253503491431971867082756) (lf 100344827939109294114897932) (lf 1153052362061512880) (lf 13087473688))) (node (node (node (lf 13355835527) (lf 13423370312) (lf 13355835527) (lf 13355835527)) (lf 11879686313) (lf 53332287332377) (lf 1153061708313116862)) (node (lf 46732801187861) (lf 1135011022429847708) (lf 140202699514015) (lf 3227961)) (node (lf 8117288054694580748428) (lf 127008023044231) (lf 15638241449) (lf 3211631)) (node (lf 11342766215) (lf 13893165199) (lf 2056403) (lf 13087506460))) (node (node (node (lf 92918464454789) (lf 17047249022) (lf 92918464454789) (lf 92918464454789)) (lf 33538661720085) (lf 8265118743802991411352) (lf 3187075)) (node (lf 117108525670533) (lf 4228358177) (lf 1876069) (lf 3195211)) (node (lf 2214846493) (lf 128106595147973) (lf 68726792429645) (lf 3416479)) (node (lf 128104447402121) (lf 15101206673) (lf 17181769944) (lf 109961766567966)))) (node (node (node (node (lf 1597587) (lf 16912449571) (lf 1597587) (lf 1597587)) (lf 7315365933) (lf 102762974726248130400518164) (lf 68727732019293)) (node (node (lf 113810124972175) (lf 126458199326806) (lf 113810124972175) (lf 113810124972175)) (lf 4228358203) (lf 139103053766869) (lf 3244315)) (node (lf 119307817394325) (lf 55531042086981) (lf 108203214782563847118798886) (lf 3539287)) (node (lf 88521223381137) (lf 1794243) (lf 140203773452495) (lf 123154966773776))) (node (node (node (lf 13221666949) (lf 13087703092) (lf 13221666949) (lf 13221666949)) (lf 12819226791) (lf 122060287959250) (lf 115457138711704186634747998)) (node (node (lf 12013707411) (lf 15435915366) (lf 12013707411) (lf 12013707411)) (lf 8389107741) (lf 69825364418639) (lf 3244331)) (node (lf 102814874558611) (lf 56630687899719) (lf 57731273269289) (lf 3457381)) (node (lf 99517145063557) (lf 15906480325) (lf 958563) (lf 123155503644696))) (node (node (node (lf 40134925950983) (lf 14362894422) (lf 40134925950983) (lf 40134925950983)) (lf 1466419) (lf 119311441764505) (lf 8658083965)) (node (lf 99516071190675) (lf 8523341855) (lf 1843297) (lf 3506497)) (node (lf 52228882915351) (lf 8486466157489704943750) (lf 1908905) (lf 3342703)) (node (lf 15503581351) (lf 53331750412361) (lf 1728691) (lf 123155772080156))) (node (node (node (lf 92919001391241) (lf 125357748158536) (lf 92919001391241) (lf 92919001391241)) (lf 103366241173668) (lf 14967087323) (lf 3252619)) (node (lf 7822230218758660702340) (lf 1597507) (lf 107598678058756990325784612) (lf 3342667)) (node (lf 2214846481) (lf 128107132035269) (lf 16980484325) (lf 3539325)) (node (lf 1044931881915957384) (lf 5704933395) (lf 17181769944) (lf 125354929586206)))) (node (node (node (node (lf 2483101701) (lf 13087604776) (lf 2483101701) (lf 2483101701)) (lf 12684992677) (lf 990910679573217428) (lf 114852675792889672121417788)) (node (node (lf 44533509398541) (lf 139652339056726) (lf 44533509398541) (lf 44533509398541)) (lf 12685107379) (lf 9298167940976811278492) (lf 3391773)) (node (lf 972865490711117960) (lf 125908377215173) (lf 131407277777063) (lf 3277149)) (node (lf 1008894837821505680) (lf 5436448837) (lf 17248936113) (lf 138548129792016))) (node (node (node (lf 2617319431) (lf 123157382692916) (lf 2617319431) (lf 2617319431)) (lf 16040583343) (lf 1777753) (lf 115457138711701987074490430)) (node (node (lf 46730922074131) (lf 16912449643) (lf 46730922074131) (lf 46730922074131)) (lf 139100906021045) (lf 140202833862875) (lf 3211569)) (node (lf 1286173) (lf 56630687883271) (lf 15638257893) (lf 3424615)) (node (lf 125906229502117) (lf 6376005711) (lf 974899) (lf 15771828248))) (node (node (node (lf 40134926016521) (lf 15302418532) (lf 40134926016521) (lf 40134926016521)) (lf 12148170899) (lf 119311441666201) (lf 17249067261)) (node (lf 117110136283283) (lf 17114325179) (lf 106390194929471083827036192) (lf 3227973)) (node (lf 122608365609119) (lf 57729796874311) (lf 909419) (lf 3424627)) (node (lf 22542605918217) (lf 12396576851988690042896) (lf 8389566517) (lf 15771861020))) (node (node (node (lf 7379454317793297612932) (lf 138551887888456) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 103366241058964) (lf 68725987057755) (lf 3416479)) (node (lf 47830836371475) (lf 811075) (lf 130307497435301) (lf 3293521)) (node (lf 53328528777241) (lf 8560226109437932765320) (lf 16980484269) (lf 3441023)) (node (lf 1433773) (lf 14698586323) (lf 8389615707) (lf 138549069316126)))) (node (node (node (node (lf 4630683653) (lf 123156577386536) (lf 4630683653) (lf 4630683653)) (lf 15906349229) (lf 1761367) (lf 141304224653501)) (node (node (lf 7674638256168252850316) (lf 15772418144) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1548349) (lf 53332690034719) (lf 3408159)) (node (lf 972865490711117960) (lf 125908377182341) (lf 1071984270166999238) (lf 3408225)) (node (lf 811043) (lf 6241755205) (lf 1153052362330144976) (lf 10200834072))) (node (node (node (lf 4764917767) (lf 15772057652) (lf 4764917767) (lf 4764917767)) (lf 11215841098488869093392) (lf 53332287348809) (lf 140204578693311)) (node (node (lf 46730922074117) (lf 139654889193596) (lf 46730922074117) (lf 46730922074117)) (lf 139100905971869) (lf 122610245099679) (lf 3375413)) (node (lf 85837127663781805736230924) (lf 118210990497927) (lf 15638257865) (lf 3178861)) (node (lf 1026915284316102788) (lf 14027448519) (lf 811091) (lf 10469269532))) (node (node (node (lf 92919001325703) (lf 1925315) (lf 92919001325703) (lf 92919001325703)) (lf 33538661834773) (lf 14564368537) (lf 2105597)) (node (lf 99516071190661) (lf 17114325151) (lf 1859683) (lf 3424585)) (node (lf 8191210140627843104910) (lf 99135164195684672269221896) (lf 1958123) (lf 3187075)) (node (lf 97318121824421) (lf 14027432137) (lf 8523800679) (lf 92369580261406))) (node (node (node (lf 86321394720901) (lf 125358553464916) (lf 86321394720901) (lf 86321394720901)) (lf 1458342) (lf 68725987057749) (lf 3383707)) (node (lf 1253401) (lf 1859779) (lf 1062975421309026468) (lf 3473749)) (node (lf 2214797329) (lf 12175328519692063703106) (lf 69826438291503) (lf 85771570872336)) (node (lf 1925295) (lf 8043744303020015894674) (lf 17114833147) (lf 1597475))))) (node (node (node (node (node (lf 1597573) (lf 15301640227) (lf 1597573) (lf 1597573)) (lf 3288702989) (lf 102762974726248130400632852) (lf 16846119099)) (node (node (lf 87420906365063) (lf 139652204838996) (lf 87420906365063) (lf 87420906365063)) (lf 3557105689) (lf 68725718556701) (lf 3211543)) (node (lf 1677893641) (lf 55531042054213) (lf 61029808365607) (lf 3424599)) (node (lf 123705863954589) (lf 1695939) (lf 16040911023) (lf 109960827043856))) (node (node (node (lf 13221568645) (lf 138549740404776) (lf 13221568645) (lf 13221568645)) (lf 7449600047) (lf 103367511432038939215052822) (lf 1139548160517701820)) (node (node (lf 1812111379) (lf 15772450916) (lf 1812111379) (lf 1812111379)) (lf 4094074909) (lf 53332689936415) (lf 3309863)) (node (lf 10404369013426501148690) (lf 1630279) (lf 1908841) (lf 3375461)) (node (lf 99517413531813) (lf 14027432133) (lf 1153051262549885104) (lf 109961363914776))) (node (node (node (lf 13356032135) (lf 14227767363) (lf 13356032135) (lf 13356032135)) (lf 11879686289) (lf 48933972287513) (lf 1148555359906676926)) (node (lf 46732801122309) (lf 1564735) (lf 9371954918371161194702) (lf 3350935)) (node (lf 8117414157133615939732) (lf 7896134315035445444742) (lf 15638241481) (lf 3244399)) (node (lf 15503532199) (lf 16040845519) (lf 2056371) (lf 109961632350236))) (node (node (node (lf 92919001325701) (lf 116561655005256) (lf 92919001325701) (lf 92919001325701)) (lf 93091568025196665124454420) (lf 1794139) (lf 3195139)) (node (lf 117110136348821) (lf 516129) (lf 59930430971973) (lf 3244363)) (node (lf 53328528793629) (lf 110514274869385) (lf 68726792429613) (lf 3441021)) (node (lf 792726454291169416) (lf 1728595) (lf 2097384) (lf 116558836432926)))) (node (node (node (node (lf 106662426886276) (lf 17046683683) (lf 106662426886276) (lf 106662426886276)) (lf 7315234829) (lf 121510330785941) (lf 114852675792889672658419804)) (node (node (lf 927837191354310790) (lf 14362173526) (lf 927837191354310790) (lf 927837191354310790)) (lf 4094124083) (lf 123709890863261) (lf 3277083)) (node (lf 119307280490633) (lf 55531042021381) (lf 108202919607636519910162470) (lf 3391835)) (node (lf 123705863938201) (lf 1925339) (lf 9372022478413690945710) (lf 125353990062096))) (node (node (node (lf 13221798021) (lf 109963242962996) (lf 13221798021) (lf 13221798021)) (lf 11745419407) (lf 118761685926086) (lf 115457138711704186634747966)) (node (node (lf 14161191059) (lf 15772467302) (lf 14161191059) (lf 14161191059)) (lf 68723570810925) (lf 52232641437727) (lf 3260715)) (node (lf 120409073885339) (lf 47833655336967) (lf 57731139051561) (lf 3506533)) (node (lf 125906229469349) (lf 14832738445) (lf 958547) (lf 125354526933016))) (node (node (node (lf 40133852209157) (lf 15033172035) (lf 40133852209157) (lf 40133852209157)) (lf 11289668610479358230546) (lf 15101272279) (lf 8658083937)) (node (lf 117108257235091) (lf 69823216705567) (lf 106390194929471084095537232) (lf 3522881)) (node (lf 86441664369572614550798358) (lf 1646665) (lf 15638012073) (lf 3482023)) (node (lf 15503515783) (lf 53331750412305) (lf 137454121795762) (lf 125354795368476))) (node (node (node (lf 110511187435657) (lf 126457259802696) (lf 110511187435657) (lf 110511187435657)) (lf 103366241173652) (lf 14967070875) (lf 3293443)) (node (lf 47830433718291) (lf 565315) (lf 107598678076771388835266596) (lf 3391821)) (node (lf 53328528793617) (lf 119310502109321) (lf 15906676941) (lf 3359103)) (node (lf 1044931881915941000) (lf 6107619411) (lf 17181769944) (lf 126454441230366)))) (node (node (node (node (lf 4630585349) (lf 109962437656616) (lf 4630585349) (lf 4630585349)) (lf 11611185293) (lf 972894631594852500) (lf 114852565098911132447113276)) (node (node (lf 6493974569610265067656) (lf 125359358771296) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16845873339) (lf 1826911) (lf 3440925)) (node (lf 118757994471572) (lf 125907571875973) (lf 128108608413863) (lf 3211615)) (node (lf 303139) (lf 6241787981) (lf 17248919729) (lf 139647641436176))) (node (node (node (lf 1543626759) (lf 125356405981236) (lf 1543626759) (lf 1543626759)) (lf 1450033) (lf 53332287348821) (lf 141304358985919)) (node (node (lf 29139004465171) (lf 16913358972) (lf 29139004465171) (lf 29139004465171)) (lf 139100906021021) (lf 123710025162911) (lf 3309873)) (node (lf 51129237069845) (lf 98531217785703672605851654) (lf 128108608659625) (lf 3457383)) (node (lf 125906229436549) (lf 7449747535) (lf 1007715) (lf 138548666662936))) (node (node (node (lf 40134926082057) (lf 15435874371) (lf 40134926082057) (lf 40134926082057)) (lf 1532083) (lf 14564384921) (lf 2105599)) (node (lf 86321931657349) (lf 140200551866527) (lf 106390194929469984315408416) (lf 3342663)) (node (lf 855771900802187406) (lf 57729796874309) (lf 876643) (lf 3506547)) (node (lf 2751766537) (lf 14027448521) (lf 7852564565) (lf 138548935098396))) (node (node (node (lf 1155085) (lf 139651399532616) (lf 1155085) (lf 1155085)) (lf 12819259559) (lf 53332555816989) (lf 3449251)) (node (lf 47830836371463) (lf 1614019) (lf 1062977070778040516) (lf 3375445)) (node (lf 2214830097) (lf 8560262138234951729288) (lf 139104127590573) (lf 3506559)) (node (lf 1532077) (lf 14295916691) (lf 8389615675) (lf 139648580960286)))) (node (node (node (node (lf 4630814725) (lf 125355600674856) (lf 4630814725) (lf 4630814725)) (lf 3288719399) (lf 103367511432038939215151174) (lf 141304224522429)) (node (node (lf 7674638256168252850312) (lf 138553498501216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4094124085) (lf 53332690001999) (lf 3522847)) (node (lf 1269787) (lf 7822338331541218279556) (lf 1071984270166999206) (lf 3440993)) (node (lf 1351717) (lf 7315497029) (lf 1153052362330144944) (lf 92369177608216))) (node (node (node (lf 11208302727) (lf 138550545711156) (lf 11208302727) (lf 11208302727)) (lf 11879702697) (lf 53332287348761) (lf 1153061709118554334)) (node (lf 46732801155093) (lf 139100905906333) (lf 140202699612319) (lf 3391797)) (node (lf 88521223397517) (lf 127007083520135) (lf 15638257833) (lf 3195245)) (node (lf 1368103) (lf 14966989007) (lf 679987) (lf 92369446043676))) (node (node (node (lf 110511187370119) (lf 16912449603) (lf 110511187370119) (lf 110511187370119)) (lf 29140480991253) (lf 15101272265) (lf 17249050849)) (node (lf 117108257235077) (lf 140200551768223) (lf 6913040483) (lf 3457353)) (node (lf 999903581619609742) (lf 99135754527523827993837576) (lf 1925347) (lf 3219847)) (node (lf 92919941079177) (lf 123709085556881) (lf 8523800663) (lf 98966650126366))) (node (node (node (lf 95118293082253) (lf 126458065109076) (lf 95118293082253) (lf 95118293082253)) (lf 1556646) (lf 53332555767837) (lf 3178765)) (node (lf 13745439023113) (lf 1613893) (lf 1062977070777794724) (lf 3490133)) (node (lf 6509830169) (lf 1695949) (lf 13503516619794991923246) (lf 86871082516496)) (node (lf 1925307) (lf 1744981) (lf 16980599003) (lf 13422362659))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22fe196843d083d 0x38c0d982b904e9 0x2306128827a8367 0x108a461c5f30c61) (w 0x16e420148c587d2 0x16e431848c78c1e 0x1d9439448c98b66 0x109c2d984209197)) (q (w 0x109e251843f0843 0x1b64466c7710e05 0x23463b28762919f 0x235630788d38e3a) (w 0x159424088d789a6 0x236e118828091b3 0x147a46ec2db0c82 0x22404d48df8b96))) (q (q (w 0x1882470c3910106 0x10e420348e38bfa 0x37400748e587d2 0x1dc43b748e7819a) (w 0x18c4475c76111d3 0x177c258861311db 0x95c09848ef8be6 0x3c4213413184b2)) (q (w 0x210432988e2884f 0x137c28548f1907e 0x20bc22d883091e7 0x1174231886691eb) (w 0x1e9c22d87a891ef 0x118443548f791ee 0x117c3d648f988c6 0x1a5247dc8f90f4e)))) (q (q (q (w 0x38420a46958eca 0x17be2a885ee91fb 0x23fe38187710ded 0x1b92480c7650d95) (w 0x17f431249038ebe 0x241e3b8871a920b 0x242e26a89098ede 0x1702486c8ff0811)) (q (w 0x1c223a8c67d0ea2 0x9fa487c7370e9e 0x195c2f4491185ba 0x24562de84ec9227) (w 0x1be248bc2dd04f5 0x246e38e89198eca 0x1344483c9070e05 0x247e483841e923b))) (q (q (w 0x1c82490c1c70a41 0x135436689238e46 0xa44093492585d6 0x1d6c37d429188d2) (w 0x4f4205869708d3 0x24a62fe8622924f 0x802495c33d0861 0x24b60d381af114e)) (q (w 0x17b207cc68701f1 0x3843e4492f8a96 0x3643ef49318f82 0x60c0ac49338306) (w 0x24d62a885ea82b3 0x24de42080e1110d 0xdf435887190dd5 0x71413e493983e6))))) (q (q (q (q (w 0x24f606a800e9277 0x9ea49fc1a704e9 0x16bc2064941858e 0x19cc3594405880a) (w 0xfcc20a46b383e6 0x25160e2827e9287 0x44a4a3c71d09ad 0x96413d49498196)) (q (w 0x253615e86249297 0x20c24a7c1830229 0x24c649880d901b6 0xde24a8c25104dd) (w 0x8024a9c377074e 0x1d9435f49558422 0x118c22b88688d7f 0x1cb43a786fc92af))) (q (q (w 0x256e276840912b3 0x9ba4aec91b09ad 0x70c13f495f857a 0x258e16a820092c3) (w 0x1bfa4b2c95d0819 0x11f43db49678e46 0x63c0c187ea92d3 0x25b63b8873092d7)) (q (w 0x17e4318496f8e4e 0x25ce2e6827c92e3 0x163a358c6b103e5 0x9140f749758786) (w 0x1f8e3f1800e92ef 0x257a4bcc4830279 0x1d6c3b3495f84a2 0x24f6074893c92f7)))) (q (q (q (w 0x16824bec5170bd5 0x110c442497f8ac6 0x110c418498190ea 0x23ac3084983905e) (w 0x261632b888691d7 0x173a4c3c6570f71 0x110c3d449898c36 0x110c40c498b8f4e)) (q (w 0x24043b1498d902e 0x263e05981189203 0x17aa4c8c0d70239 0x265628b8993886a) (w 0xf04263c46f098d 0x173a4cbc15f02ae 0x116c2f549998c0e 0x17924cec5171337))) (q (q (w 0x5c43cd499f8cba 0x268e32b85e49343 0x1dd44d2c75b0e0d 0x26a63ad86dc934f) (w 0x26b61b089ab8e3e 0x60402a89af89aa 0x26ce2fe863e9363 0x26d616782d103e5)) (q (w 0x1ab44dbc7590cd5 0x13dc3d749b98002 0x26f630485ce9377 0x26fe15a82bb0401) (w 0xb340b189970f35 0x1c7c46184d5058e 0x1b7433e86770ede 0x1334193835b0db2)))))) (q (q (q (q (q (w 0x1eac25085df0c56 0x47c0b1815c9383 0x11d41f7846b09a6 0x1d1433486e506fa) (w 0xb34165857f0f36 0x1dd4461862d058e 0x1e8c3d987110e3e 0x47e2f984a10bbe)) (q (w 0xdf400089b70dcd 0x1441f780ab02bb 0xd7c20f8421009a 0x47c33b86dd0e0e) (w 0x1e7419389c107a2 0x12842ef87a30f66 0xb2c2bf40518f56 0x1c462f988c30c5a))) (q (q (w 0x57c0b081850261 0xb4c4de413184f6 0x3dc3cd813104ee 0x1e8c3ce87b50002) (w 0xba42b186108263 0x7c3d781db09ee 0x19f43b081310616 0x1d1433587110ede)) (q (w 0x1b9437386690cda 0x16bc1f780ab06fa 0x1c1c20f842107ce 0x47c3bd86770d52) (w 0x6fc1e883d306b2 0x177c31587a30f66 0xbfc3db85f30942 0xd844d4811e803f)))) (q (q (q (w 0x183a00bc017060a 0xe741cf867d0ec2 0x1b9c388837d0ede 0x19ac334866d0e8a) (w 0xfbc05581310cce 0x1e8c3d983e70b5e 0x1edc2f985df0c56 0x47c1ce84ce8157)) (q (w 0x1c1c33e86770e36 0x1dea0b0c4a10e06 0x107c4d884210156 0x14400f801702c2) (w 0x1eac25085df064e 0xb8c30840178f6e 0x19d43b787631186 0x135438d871d0cfa))) (q (q (w 0x2c200fc5f30302 0x35412a8083027e 0x1d40dc809f0136 0x1dec0558011001e) (w 0x165c1f385af003e 0x107c21085630ae2 0xbfc0b084f709f6 0x1924023832705f2)) (q (w 0x1ebc3db84a10bbe 0x7e3d3879f0a5e 0x1c7c08f8481099d 0x7641ae40518942) (w 0x7c02886770dba 0x1edc32487a7064e 0xa64304401f8f3e 0x14612c85cf04f6))))) (q (q (q (q (w 0x19ac0988011001e 0xfc41be86e70cda 0x107c21083e707de 0x47c3bd86770e0e) (w 0x5c00f83d107a6 0x1ecc3da83270f3e 0xe241bf87a70f46 0xf041de83c50762)) (q (w 0x192402382f9068e 0x1eac25085df0c56 0x140432e81c70f6e 0x26744be844b0bce) (w 0x5e28b8519132a 0x135c00fc8d30c25 0x2ae3ac86e680eb 0x261a08fc25104e1))) (q (q (w 0x5e28b85e7002e 0x177c098c4a1083d 0xc1c2b189ba827f 0x1d84201860f05fe) (w 0x107c381867d0dee 0xfa42ef84a10be6 0x1b6a0b0c47d0ba6 0x261a0dcc6f90eca)) (q (w 0x1ea432487b702c2 0x146428b865d064e 0x2620b0c017132a 0xafc10041db8102) (w 0x68427642b7856e 0xc16484863085d3 0xd6616684a909aa 0x1b8a1cec6730ce1)))) (q (q (q (w 0x19c61be867f0eba 0x1ca420185bd09d1 0x802339c6750df2 0x9c413782d3042a) (w 0x1e8233fc2511182 0x12a43cd867f0506 0x1b9433487450e22 0x16cc1f580b306fa)) (q (w 0x1ed42808403080a 0x174c32487a30f66 0x1dcc32b87b908fa 0x38c068800e8cd3) (w 0x1e6412886a984de 0xa7415482ad0f42 0x181c12b85ce8e23 0x15c41c8820107f2))) (q (q (w 0xc1c3d784f70ade 0x19a2303c7b505fe 0x1d8c33a83d1079a 0x184c3b386770df6) (w 0x17cc32485d30e22 0x19a623e86570f72 0x19a41ae81d906b5 0x1d8c33a86db0c0e)) (q (w 0xc9c17c87110c26 0x265428c8517008e 0x174c3d583410c92 0x1e7c00b87a908fa) (w 0x1ee42f98161038e 0x73432e87b70cae 0x766466876082c3 0x802303c7230e15))))))) (q (q (q (q (q (q (w 0x38c4af466984ae 0x184c17288c28e53 0x1c6c3b0877509a6 0x1c0c383867d0cee) (w 0x174c23e82e5883e 0x1edc2ef84a10be6 0xfa432b865d0f72 0x5843d3833b0f56)) (q (w 0x5c3d48995064e 0x177c17240178c92 0x11f42e985f307d2 0x48e053812282c3) (w 0x101a172c5ff0b9d 0x17fe2ed847f018a 0x5c3b7c5170bcd 0x25f63a2857e802f))) (q (q (w 0x13b2469c8d309ad 0x1e7a4d8c1a10a5e 0x247c26949b78506 0x26ee2b784f6923f) (w 0x134a00fc01f09a5 0x5ac21389bd920e 0x181630282009383 0x1a2a4e1c7230dc1)) (q (w 0x71c40c467b8cf6 0x271618384028d17 0x1d9a4e3c0bb0f81 0x183c20289c988d2) (w 0x13e427d856305fe 0x16e420349cb8ba6 0x1d9c37f89cd8c26 0x1b0436186770cf2)))) (q (q (q (w 0x19b433580008cf3 0x19e62e986788cdb 0x1b0633b86fb080d 0x177c20388ff0261) (w 0x14bc1af46ff87d2 0x4ae095815a939f 0x19f438d810509a5 0x128437f81310e06)) (q (w 0x2662082c3e90bbe 0x8041c8813187f2 0x15be2ad85710ade 0x20da33ec057139d) (w 0x1d324ccc82f060e 0xf2c4bf49cf8d66 0x1c743b384d70c1e 0x1be437d86750cee))) (q (q (w 0x183a4e8c47d0ba6 0x19a413d49d3873e 0xc1c40f49d5839a 0x15ba4ebc1c7102e) (w 0x15c40e689d504ee 0x275c27b856f8ab6 0x145c17c82ff0512 0x275e1a0833b0a32)) (q (w 0xc7c1c1838500a1 0x13dc27c802f001e 0xbe42f5842b0ade 0xcec28c8517008e) (w 0x18ac30583ff0682 0x276601783228adf 0x20dc408852f06b5 0x184c14e8951105e))))) (q (q (q (q (w 0x19d433b87630dba 0x2fc26b871d0e3e 0x27442d084050796 0x80236ec47d0ba6) (w 0x173c46085610532 0x10120ddc1bb04a2 0x11f44e886dd0166 0x6ee10881ba8dbb)) (q (w 0x1e0a4edc25104d9 0xaa441789dd87a6 0x1bec33b87670c26 0x11f42e98965081a) (w 0x277e1448810881b 0x84c4ed840d017e 0x173a206c17f048e 0x275412b89e18532))) (q (q (w 0x20924f1c1cd0402 0x6ec20689e30512 0x145c193842b0dba 0x19244ca85190a36) (w 0x7340e3817f0676 0xa240e388108377 0x145c0dd85ea881b 0x6ee2b789d70be6)) (q (w 0x19fc2e7829905c1 0x14640e682511182 0x13a429788108857 0x10ac4178837038e) (w 0xf9c2de80b30e56 0x1d9c20184050cee 0x158c2cb860f13a2 0x15bc14281bb0ab6)))) (q (q (q (w 0x146c28b817f13ae 0x1dbc3248017132a 0x174c19d85f30c56 0x26e40f941bb88fa) (w 0x15be0da89da8857 0x20a22cbc9ab09ad 0xa1440846778512 0x26e632b88408dbb)) (q (w 0x101a356c6ad03e5 0x71c41449d19392 0xd7a4ebc6570512 0x1b9c1be49e580ae) (w 0x5c0dd89d693cf 0x67c13a41bb8ede 0xacc10049d789da 0x16e430949e98572))) (q (q (w 0x1be43b1840313d7 0x26ac1ad46758cea 0x16f44eb476389ae 0x22a432988aa93af) (w 0x195c32e88bc93db 0x27c623f896493df 0x1f1a4f9c8cb0db5 0xac13749f58176)) (q (w 0x27e610a826e93ef 0x16924fdc65d0edd 0x19742f349fd8cba 0x1b7e3a786de93ff) (w 0x10224e3c0bf138d 0x16ec31841b98372 0x1a2648c86889403 0x2501c47b0805)))))) (q (q (q (q (q (w 0x209a331c6650cc6 0x28160e386658512 0x6ee00b81bb13f6 0x1aa612889e90d51) (w 0x582502ca05002d 0xb1c46041618942 0x270625189c0940f 0x101a302c5610c09)) (q (w 0x73435446898d12 0x2826144881a8d53 0x6ee00b81bb038e 0x1f74505c2dd1181) (w 0xa2436e8829141b 0x6ec4e08105038e 0x1dbc2e9847d0c92 0x5c4ca8327140a))) (q (q (w 0x12844de813e820b 0x41632e81048377 0x4fa36ec5fd0c81 0x4142f349bd87d2) (w 0xb244e741058a2e 0x18b431882270afe 0xf9c0dd88289383 0xa5c14985cf0c8e)) (q (w 0x8540ba84830402 0x1aa408f826f0f7e 0x11c19382f904a2 0x20944ca85190a36) (w 0x281638d84d28d53 0xd1c1e081cd0d51 0x145c2f5844b1036 0xbe4023893d002e)))) (q (q (q (w 0x209c3b78649133a 0x20a2354c9fb038e 0xc7427d493d8cae 0x27ee22585ea933b) (w 0x1aa600b82890d51 0x1aa43458289002d 0x125c2164105820a 0x108448384d48d17)) (q (w 0x283e123809c8d53 0x9ec0fb86370c11 0x171c2e2856113c6 0x206c25088288b8b) (w 0x2c609480b09423 0x284e1fb825901a6 0xa14082840d002d 0x197441f4017802e))) (q (q (w 0x80414988c0820b 0x73408f826f042a 0x4142f3440d84a2 0x1dc436c41058a2e) (w 0x414473840c942b 0x115c23183470716 0x145c02382f90bd6 0x11fc37f4105802e)) (q (w 0x19741418826942f 0xa0c40d4a198bce 0x285e2ed8a169437 0x1f5a50ec2831031) (w 0x115c2f54a1f88fe 0x71c28b8a189443 0xff42e74105820a 0x285e0628a169433))))) (q (q (q (q (w 0x4b6094812d05c1 0x17aa511c65d1109 0x118c2f54a2588ba 0x11fc4ae85fe944f) (w 0x62408d495d87d2 0x28ae0c181169453 0x17541548171003d 0x28be1418828945b)) (q (w 0x26c2518c67904cd 0xf540ce8801060e 0x1cfc37a81f30ad2 0x1d2c3af87190d56) (w 0xb441db857f0e8a 0xe6410682a302de 0x133c318862d0aa6 0x1dd4307861309a6))) (q (q (w 0x1d6c3b0871b0e4e 0x108438187070ee2 0x12a42f985d50bbe 0xac40b3801e8733) (w 0x9dc50c41678baa 0x60c0ac89970252 0x115c50d46f585f2 0x5c28b81c70bd6)) (q (w 0xd1a3a5c4a10e7f 0x6744e74997944e 0xedc11385c10afe 0x154c10682a304ba) (w 0x184c267862d1186 0x1c6c3ba87570c1e 0x1dc43ad87230ec2 0x1bfc38187070e16)))) (q (q (q (w 0x17542ef83e9137a 0x1cfc106c47d0be6 0x265419385010e96 0x7a385c1050c92) (w 0x1f2424182b102f6 0xf041e285c50dea 0x115c23183470712 0xbe451285eb0fce)) (q (w 0x133428c8517008e 0x19243058017132a 0x4142f981050baa 0xfcc21643c58e16) (w 0x5c28b8a248b8b 0x1bd451088788deb 0x145c38583c50942 0x128410643c5802e))) (q (q (w 0xbe41c589968deb 0x26d410189d48e17 0x1c8c3bb88c3058e 0x25f239fc5df0e42) (w 0x18b4461875f05a2 0xdf43ba86e505a3 0x1c1c24084750eb6 0x177c2f984210732)) (q (w 0x12a410688471102 0x12041e884ce8733 0x19ac3ac86e706fa 0x14400780110002) (w 0x1c1c09f83e707de 0xb3431887750eb6 0x12a42f986490c16 0x200442388810bbe)))))))) (q (q (q (q (q (q (q (w 0xb42028c0f701ea 0x1cfc39186ab0eee 0x219c1cc80510e42 0x83444088011032) (w 0x146419385010bbe 0xf1425481050be6 0x71c4ca86490e16 0xd1c1d88389144a)) (q (w 0x5c28b85eb08c6 0x28b2028c04705f2 0x2894028887908fa 0x192400b89950a2e) (w 0xf1425481050be6 0x14600b85171442 0x107a106c1c7145d 0x14410642d1934a))) (q (q (w 0xdf4481871680a3 0x1cc08e420d8966 0x195c028439988c6 0x5c28b8a2080a3) (w 0xc9c0b089b88763 0x20c40828649132a 0x20cc28b8017144a 0xb12028c0510762)) (q (w 0xe2c2064105842a 0x239c2f58463068e 0x11c17c83b100a2 0x5e3b780170a2e) (w 0x17b2028c45d0bc9 0x11842f543b188c2 0x5c33088a0878b 0x2724201440d8ede)))) (q (q (q (w 0x105a259c3070c32 0x1dc4393451987e6 0x1dbc32b840c8bcb 0x12c41668630881b) (w 0x1b9e4e486128cd7 0xac4062848711ca 0x8bc04747078baa 0x1c5e10881bc8e17)) (q (w 0x1082390c54b0bd5 0x1cfe220832d0962 0x179a3a5c25104f9 0x113c2f4476f8a86) (w 0x240e045809e91cf 0x1dd24bec487080d 0x11642f449958eb6 0x26c633085e6932f))) (q (q (w 0x7dc17049b58a72 0x138429049b983ea 0x25ec39549cf8a6a 0x9444fb89da92f7) (w 0x286633088e693ef 0x101a516c3fb085d 0x1ce2519c8c511fe 0x1a2408447238e46)) (q (w 0x28d62eb84088d13 0x184a51bc5470bd5 0x28e624389d193a2 0x17a2370c7230dc1) (w 0x28ee22c87238cc2 0x7dc12981bd04d9 0x28fe3b28732947b 0x24e2520c04704f9))))) (q (q (q (q (w 0x1442521c57b0afa 0xbc0de4a458b7a 0x292622f892e948f 0xd7a525c5390bd9) (w 0x138428f48cf919e 0x293e29e85ea949b 0x9ec528c22d03a1 0x46a529c5cd12e6)) (q (w 0x29045284a55807e 0x2946217827d04f6 0x10e447288ff0849 0x295e1f485e1065a) (w 0x37408e802504e1 0x296633085ec823b 0x1c9c1af81d709d9 0x75e39887710db2))) (q (q (w 0x296e20589c90c2d 0x21ca395c75b0e55 0x25642744a5d8a96 0x26564ca873492b3) (w 0x1be239bc74f0e6d 0x10e42044a3f947e 0x297e1a783e91332 0x2642530c54b10cd)) (q (w 0x145c13e499180d2 0x6fc13e4a63885e 0x1cb63a7872c94cb 0x1d3e08d8023022d) (w 0x292a533c5350bd5 0xa4c0824a4b8cc2 0x292a082c27104de 0x171c1374a4b88c2)))) (q (q (q (w 0x1146228811a94d3 0x109427685e50e05 0x179626f832d060e 0x105a381c22b12a9) (w 0x2724307495581c2 0x29b61f9895494d7 0xd8a1cec39d0001 0xfc13e4a6f80aa)) (q (w 0x73c13e4a718236 0x29d62ef866a94e7 0x74253bc29305c1 0x190413c858b0b06) (w 0x107c0a6813a94f3 0x1d943ad87050d2e 0x23ba0a6c6f90df6 0x1be63268697859a))) (q (q (w 0x6f237dc2db12c5 0x121c3094963804a 0x29f60fd82c494f7 0x1b9a53fc1b704e1) (w 0x2372373c5f30c9a 0x8b413e48dd8bfa 0x804540c2511182 0x2a1615d82b51507)) (q (w 0x29da541c6011505 0x9c253bc8c11502 0x6e41af49f993f2 0x2a1e163827e8373) (w 0xa5c2e74a89837e 0x121c2e986f89517 0x1b443674a8d855a 0x1de4547c2eb0d9f)))))) (q (q (q (q (q (w 0x9fc117815e9523 0x2a141374a9385b2 0x1bec4604a9584a2 0xcb426f8510952f) (w 0x19ac4d384229533 0x17cc32689a78962 0x19fc53b4a9b8bbe 0x2a76128826f1502)) (q (w 0x184a54cc5e11531 0x1c8a54fc5f30c9a 0x23744df4aa188c2 0x181432048dd84a2) (w 0xfc02180969547 0x2a9e05785ce954b 0xc1c3988a1506bd 0x175c0eb47319532))) (q (q (w 0xcb426f8a99060e 0x26d42a187b10f5e 0xc07541d78a4e 0x29940eb4a158012) (w 0x10d422c88fb0f52 0x94426685e70bd2 0x1cd20ebc2891542 0x19840eb47358eb6)) (q (w 0x75c50c87aa83af 0x9ea0ebcaa10512 0x3144be4aa984ae 0xfa45194aab8bb6) (w 0x14962bc85249467 0x107a556c027082d 0x12c41684aaf865a 0x1b4434f42d18eea)))) (q (q (q (w 0x23ae47588c28d3f 0x18ba558ca6314a1 0xa243d04ab38be6 0xa0c0eb8aa1156b) (w 0x19ae2f9866a83af 0x1914321858b0c09 0x22c415687d0956f 0x21d415687c69573)) (q (w 0xdf405586d49577 0xc1c45440ab8622 0x85c0de46d590ea 0x10c38540298052) (w 0x18262b086088e17 0xd322c7c55d0b1d 0xbe41a4434d85f2 0x138e17e84e28693))) (q (q (w 0xff21a3c2f9068d 0xbdc19243fd85f6 0xc7e17b831e864b 0xc8a190c2f70641) (w 0xbe41a5432385ee 0x25d62ae89748697 0x29b24ecc2f713b1 0x19845244a6d889a)) (q (w 0x15ae2a9856a9493 0x7022b4c5530ad1 0x66c12741c18332 0xc461778310849f) (w 0x69219bc2f1066d 0x15542c041a5832e 0x15fe2aa857e8b03 0x2a624dec4371379))))) (q (q (q (q (w 0x178445f4a998a52 0x2af622985ea917f 0x25f239fc0f10e7d 0x177c335497d8ba6) (w 0x1bfe21b86fe8cd7 0x25720b0c43702c1 0x174446c495d886e 0xd66327835891b3)) (q (w 0x59a37ac4370de9 0x155452141678906 0x19fe540867e9487 0x2382388c7a50e21) (w 0x17842f248e18016 0x19be33780008bcb 0x7ca000c6670001 0x1abc0f946678d56))) (q (q (w 0x93e35d824e83e7 0xdf2355c6e306f9 0x1ba41be46af8dca 0x1b8e375837c8d77) (w 0xe921bec6ed06f9 0x1c3c23543a58dde 0x1b963a985c088d7 0x1702374c7550b81)) (q (w 0x1dc434d45c18eae 0xe963b283a48d37 0x1b92235c76508d5 0x1d6c37446e58eca) (w 0x1a6636886988dd3 0x2355c75d0d55 0x1d7c33340018ebe 0x1abe3af86ae8ccf)))) (q (q (q (w 0x1b12351c7590d45 0x1d2439d46c58eb2 0x7ce3a481f28da3 0x1a0a35dc7490d75) (w 0x1c6434846838e32 0x19be38c866e8d23 0x1a92371c7190dc5 0x1b1c34946a58d8e)) (q (w 0x1ae636386b88d27 0x3a363c85d001d 0xbec0074387870e 0xbde17b800e85f7) (w 0x3a375c7fd001d 0xbe400742ed85da 0xbf617e800e85f3 0x3a1c0c381001d))) (q (q (w 0x2054007438d871a 0x1bbe42a800e8ddb 0x3a387c845001d 0x218400747199092) (w 0x1d26432800e8e77 0x3a3a9c84d001d 0x1e94007475590b2 0x1d66428800e8eaf)) (q (w 0x3a3adc82d001d 0x1f14007475d8f0a 0x360068390801f 0xe42003c0070721) (w 0x1934335400b8016 0x58632781608723 0x285a335c9d504fd 0x5c41ac475f886e))))))) (q (q (q (q (q (q (w 0x1bd632586f486b3 0x17923b2c00311c1 0x27e44b145e58a52 0x41413c477184e2) (w 0x2aac0a68a568f0b 0xcb41f480c50562 0x954138414d890e 0x1bec13d47a5835e)) (q (w 0x33c06f86ec8f8b 0x20bc19688388ffb 0x22ac1838876902b 0x9440d68270905b) (w 0xaa415687c0908b 0x25cc0e282fa9093 0xc3c03c8926909b 0xb5438148518bae))) (q (q (w 0x237c0f681eb04f2 0x21560e385830a76 0x53621c85e10299 0x9f242cc1c70a3d) (w 0x8cc04b485d954a 0xac13648618456 0x572432ca3d04a6 0x1012470c3ed07d6)) (q (w 0x165c1b149278176 0x100c05989d68b2f 0x246446585d7080a 0x275622585e892c7) (w 0x6f24ebc5fd0c85 0x9b4137802b0432 0x285e31486250b8e 0x2196129886504dd)))) (q (q (q (w 0x1c624b8c49b12e1 0x12742694a3d81a2 0x25c448484d294af 0x134a555c4730936) (w 0x11cc52b4abf8936 0x23a4464840694af 0x134c38e871b1232 0x180630086249583)) (q (w 0x105223bc477157d 0x1f40504abf81d2 0x21c03f809680fb 0xb3e16786309587) (w 0x135a047c3c9011d 0x184445a4ac588fa 0x183a563c5530ab2 0x130c2184ac98ab2))) (q (q (w 0x2b362fb86129597 0x2b3e17982ef0805 0x154c355873d0ad5 0x1bc239ec2090ad7) (w 0x26ca378c3d50d56 0x155c27549b38caa 0x2b262a98ac889d7 0x1442566c2a11599)) (q (w 0x13a2568c03b007a 0x4940a84ad389be 0x2b5e1d0873c95ab 0x2b662ac85550c59) (w 0x2b421d0c3a109d1 0xf8c1ba4adb89be 0x2b762b1862087c7 0x13aa56fc05706c1))))) (q (q (q (q (w 0xbc17b44eb8aa6 0x2b8e26f875095c3 0x1c006800b0ddd 0x2b9e074873a95cb) (w 0x10c2574c2c70c61 0x155c2744aeb892e 0x15d44944aed8aa6 0x3417c4aef8576)) (q (w 0x1b8c3a0856895e3 0x2bd63a6857e95e7 0x147a57bc2ab0855 0x1d4a2c3c587039a) (w 0x224400680070016 0x13544d5836295f3 0x26ae19e842e86c7 0x195457786fb0c85))) (q (q (w 0x26b426b4aef8bfa 0x2bee1f58402935b 0x18ce31a85b10c65 0x2654319463591d2) (w 0x2bfe185835e95fb 0x13a2580c8e90c61 0x15941ca860f12f6 0x1ccc2884b038ba2)) (q (w 0x2c1e225842c960b 0xeac1904b0987e6 0x354585c415082e 0x139c3074005800a) (w 0x27dc0de44e78806 0x17cc00f4b0d93b6 0x2c46254864b161f 0x230431ec63d0b9d)))) (q (q (q (w 0x17a429c842909c6 0x2c4e12886570bce 0x230453b89b91619 0x157c21485ce94ef) (w 0x195c58985e90ac2 0x170c28f442984a2 0x14e432b85830c7e 0x18fc2e1851c9627)) (q (w 0x14e45898583002e 0x126c37145c38cae 0x126c4f34b13894a 0x18d438d4b15894a) (w 0xfcc22584148c6b 0x2c663298928962f 0x18942b184710ce5 0x134a58dc5fd1632))) (q (q (w 0x11f45604b1d88fa 0x2c8624184d2963f 0x2c8e4b1829d0ce9 0x2c9607380e9001d) (w 0x2bc258dc5d71635 0xdda578c339067a 0x2c924a9c953064a 0x246c2024b2581aa)) (q (w 0x2ca62af84e2964f 0x101a595c0d5082d 0x2cbe2698b2d9236 0x47c4ed82bd01d5) (w 0x134c484862c9663 0xfc19283729213 0x17cc3164b3385f6 0x80416b8640966b)))))) (q (q (q (q (q (w 0xb5e12382410c0a 0x2cde2b9849111c5 0xb7e2c582df0c81 0x9ba59cc8dd1619) (w 0x179a59dc0e713d2 0x152c4cd4b3d8cae 0x188c10c89da967f 0x194c2fe88dd1672)) (q (w 0xb5e16b85a49673 0x13a22d2c0bb12f9 0x2d062e883030aca 0x16e439789670805) (w 0xe542b28b0309d2 0x159418688c6872b 0x231e46889190ba2 0xece1db83b30a15))) (q (q (w 0x2c8a2c0c7450b01 0x17441ca4b038ba2 0x2c8e0e18278872b 0x10125a1c20b0349) (w 0x147a5a2c30f017a 0x2d1e315851d081a 0x18225a4c2a90c21 0x17a25a5c6370532)) (q (w 0x150c40f4b4d88ae 0x2d4606c895e969f 0x20a5a9c45b125d 0x8604e809f0042) (w 0x17a25aac65f0bd1 0x17c3764b578cb2 0x264408b811b0196 0x2d6e19d8a2c96b3)))) (q (q (q (w 0x2d525aec03f0dd9 0x1043fe4b5f88c2 0xfcc08b811b085e 0x2d8e29c882096c3) (w 0x9445b2c1051181 0x16dc2de8a5a96cf 0x102e4b3840a94b7 0x185c27485b90e5e)) (q (w 0x2d7230bc5d114b6 0xf4c3c04a5b84b2 0x2da6024805906c2 0x1ff25b5c32d135d) (w 0x14943194a7194e2 0x1c6c19688e91042 0x128421e84d5135e 0x2db632485e88a4b))) (q (q (w 0x244c4144b6f8a4a 0xb1c0bc83d316de 0x10440b827f0f02 0x12402f803f00b2) (w 0x29c440d811b0b96 0x1ff4550881d16c2 0x289429380db0f7e 0x149c5124179822e)) (q (w 0xcb408c804906be 0x299c38f88211352 0xd3c21e832109a6 0xeac23882ff02c6) (w 0x2892538c417082a 0x205c08c841706e2 0x5e4550881d14e2 0x9f401f811886e3))))) (q (q (q (q (w 0x17341fb86ed14e3 0x296c488437186e2 0x28443ee89170232 0x1074550881d0946) (w 0xf04236800c96c3 0x10bc216804105f2 0xfcc20b83ab0232 0x20941b8881b162e)) (q (w 0x171440d437196da 0xdc61b8849716c2 0x2ab25b0c4970b89 0x1f7448b81190b9a) (w 0x2d8440d8a110946 0x2dbe1b88aa1103a 0x105c5b8c0270231 0x2d8a5bac37116e7))) (q (q (w 0x1c6c4668b63917e 0x192440e843d09a6 0x134c483842296ef 0x2dee2a5881696f3) (w 0x2dc420d847116ee 0x58c1f385e9144a 0x2dbc1b881791542 0xfcc5b94b6f96ea)) (q (w 0xdc61b88b6f1036 0x20c11585990135 0x26e40ca82e10706 0x9fc31d81550996) (w 0xd0c023804504ae 0x116217842d1482 0x20a441385d9153d 0x150c32b865d103e)))) (q (q (q (w 0x10f4269871d11a2 0x206c5bd82a702c6 0x207451280450107 0x37c0bc810b1542) (w 0xdc406d87bf0ffa 0xfcc0418a248217 0x2a8440e85e90216 0xdc406d87bf02f2)) (q (w 0x2d844898a108107 0x112085caa1103a 0x19742f4404587e6 0x120c1a1c82702f3) (w 0x1efc550881d0106 0x2db4085837101b6 0x128c216881a8107 0x1d3c52d410b892e))) (q (q (w 0x1f7448b89110236 0xdc640d8a110946 0x1efc062847f1581 0x296e2a185ea8ffb) (w 0x110c269847d0685 0x11f415489cc96c3 0x246422183430bb6 0x5c45b0871d11a2)) (q (w 0xcc40ae4b6f96da 0x17ac29389af0656 0xc1c40f8a671042 0x186433a85f5073e) (w 0x5e4413847d0c26 0x634024878107a6 0x31c08b81190f7e 0x2cc06282610172))))))))) (q (q (q (q (q (q (q (q (w 0x2d8438e88d116de 0x208c40987f90886 0x2db404188190bb6 0x576550881d02e2) (w 0x574130c721102d 0x2dbe4b9842e82bb 0x29044b9840d14a5 0x12a440d85cd0862)) (q (w 0x57424b84a30216 0xd22085caa1103a 0x294c21683c10e42 0x46a0aec017008e) (w 0x9ec0aa874f16ba 0x10c4516842f0b9a 0x104376415d82ba 0x9640aa874f0236))) (q (q (w 0x25cc13e827f085a 0x1bb20aec15d16de 0x1d3c08d881716d2 0x1c240c18b590dbe) (w 0xfa43af841f0f7e 0x1ff2206c5df086e 0x1d7e2ed81630306 0x1e041e981810a49)) (q (w 0x12402f8059102e 0x1d7c3a7811b0dda 0x17ac293840d064e 0x28442e58259058e) (w 0x244413e827f1052 0x57440d843716da 0xb1c5608828881b 0x9ec48b847f02f6)))) (q (q (q (w 0x1bb406580ad0f7e 0x46c08b803f0166 0x10dc5b683710e9e 0x268c50840ad9036) (w 0x1c7440b84d30a96 0x17fc4ae891907a6 0x6243df878108fe 0x103405681630306)) (q (w 0x57440d83e9086e 0x20745b6810b0fba 0x20c40c85db1542 0x46412887708107) (w 0x2b6041881101b2 0xc1c1e98b03128d 0x149c23e854b102e 0x2b652d80ac8217))) (q (q (w 0xd220aec18d022d 0xfec217842d0782 0x10360c4811686e3 0x24f2292c0591451) (w 0xd0a3afcb610952 0xc1c3af871d1606 0x152c40c8817131a 0x11fc5a685eb0a4e)) (q (w 0x1efc52d881f02f6 0x20740418811015a 0x9821a1c8191542 0x1c7448c8403060e) (w 0xfa421b84a309a6 0x5ec23f83431036 0x1efc52d881f0bae 0x2064550881d015a))))) (q (q (q (q (w 0x37406686ec8687 0xd0c3ee8525081a 0xd0e04188110f02 0x263440f810b104d) (w 0x20642a5854302f2 0x2a8440e817b0bd6 0x20c40880ad0f7e 0x2a12056cb6d0686)) (q (w 0x42e0418811104a 0x255410c84f5148d 0x9d42e385cd0c46 0x2b4070810b04de) (w 0x2542085c0831022 0x20c40880ad01c2 0x9c45388ae08687 0x23f420d85cd07ee))) (q (q (w 0x38408583430c3e 0x42e0418811015a 0xd0e01784f30379 0x2d9a206c5431449) (w 0x45c1a1841b0282 0x27e4138826f144a 0x204405680e104a2 0x2832041c10b0106)) (q (w 0x282c40840ad8946 0x2b60568a108217 0xc4633186d30621 0x6f227ac8d30c31) (w 0x1d7e13886d393f2 0x20a056c0ad1035 0x16ac31847fd88c6 0x23f652288be91a7)))) (q (q (q (w 0x13e249ec5c704f5 0x2d8a4a3c571036a 0x177c3188775134a 0x17f42f388290c9e) (w 0x22fa4aec3e90be2 0xc1c33988210e0a 0x207c29385390bae 0x158c238856d0bce)) (q (w 0x2574311c6230c4a 0x117440d881907d2 0x10d4550881d08ae 0xb1c3fe88170106) (w 0x257629c85e68ce7 0x206449e83e90c45 0x207422b845d1036 0x205c04184351542))) (q (q (w 0x18fa311c6730ffa 0x17f458c85e70b22 0x188c24b84571422 0x188e0418aa1103a) (w 0x19ce204826309d9 0x24f628e80170a3d 0x175c48c88cb0ce5 0x188e32e86228ce7)) (q (w 0x27124c6c2d904f5 0xb7432149c58bae 0x284425185fd0fba 0x1074550881d092e) (w 0x28a63398704941b 0x207c45f830709be 0x149c29c85431042 0x205c21a881d0bce)))))) (q (q (q (q (q (w 0x29160418aa10ffa 0x291e45f88ff1389 0x14e42a18821103e 0x1efc23f85e716b3) (w 0x28345228811057a 0x10d4550881d0cba 0x188c3fe88170106 0x283622e88188c47)) (q (w 0x2832311c0830c46 0x188e041862307d2 0x20c31184571035 0x283646684228c47) (w 0x247a522c6570edd 0x2b43ee8b5d82e2 0xfa432884351416 0x58441485e108fa))) (q (q (w 0x206c3fe8817065a 0x209c550881d08ae 0x20c22e88190c46 0x2d861ab8510815b) (w 0x1c6c30984cf0b6e 0x233446886750e6e 0x174c45f87050e12 0xcb42f0847d07d2)) (q (w 0x2d9e32b864296c7 0x171c0df8b63092e 0x1f7416e891704fe 0x584414865102e2) (w 0x2d9a5b4c821065a 0xb7448b8b678b8e 0x125c25187dd16db 0x20441548b69123e)))) (q (q (q (w 0xcb40b08829015a 0x194421a88210bc2 0x117440c847d07d2 0x209c04184571036) (w 0x20743fe88170c46 0x170c50840ad9542 0x20c22b8497015a 0x13da5b4caa1103a)) (q (w 0x158c5b8c53509c2 0x271430c82ff103e 0x174c48c88d10cea 0x1efc06c895096e7) (w 0x188c413829d055a 0x2dde2ef88c296eb 0x2d642f386571052 0x1c743b984d305ce))) (q (q (w 0x194421a8b7516e6 0x117440c847d07d2 0x209c04184571036 0x20743fe88170c46) (w 0x2dd65b480ad1542 0x20a42c1865705ad 0x1e043ee8b5916ee 0xf2c1e9817105ce)) (q (w 0x1c743b984cf09a6 0x2dd440882a916e6 0xfa423e80ad16d2 0x115c22e881b1032) (w 0x205c31188270ca2 0x207404184350ffa 0x2c72041c8251542 0x112413040ad888a))))) (q (q (q (q (w 0x986041879f086a 0x120c3df8a811675 0x206413084d305af 0x5fc412871d015a) (w 0x1e7c142881104a2 0x8d446d42618106 0x94441282d68c47 0x20c3cf82851022)) (q (w 0xa14540881085af 0x29e23fec0830f3e 0x174454f88290cae 0x29fc100881f052e) (w 0x27dc07489f9020a 0x1efc156860b0006 0x236e41282511676 0x2a9408480910f01))) (q (q (w 0x1f740c980f102a6 0x2ddc11b8829122e 0x19ec34f88e905d6 0x134c392871b0d9e) (w 0xb1c13e84cd087e 0x234446d80d50dda 0x414059813d00ee 0xab40bf860b1182)) (q (w 0x9443fe8b3b0f7e 0x1e7c1428811104a 0x98434a82d70106 0x1a561f9842e8123) (w 0x2904048881b0896 0x230408280d50dda 0xb5c3fe8b3b11b6 0xa144088251104a)))) (q (q (q (w 0x234430580830f3e 0x3ac082409184c2 0x18f216bc0030012 0x206c0da84331652) (w 0x20a41f383e90df6 0x276c0598ac1080e 0x73c16b89e904de 0x2304540827d058e)) (q (w 0x2464305817f104a 0x11f42e9844504c2 0x94452080911032 0x20c3cf82851022) (w 0x1efc06886ec85af 0x184c14e82ad13ee 0x174c05984070b72 0x9bc4f481048c7b))) (q (q (w 0xb5c4608a810c7a 0x24440c844508fa 0x182c130891911a2 0xa144088251104a) (w 0x2312048c0830f3e 0x209454a42618bc2 0xa144088091104e 0x1bb216bc0830f3e)) (q (w 0x27da31ec0e901aa 0x2444138825150a 0x20c3cf82851022 0x2b042ef88d28f03) (w 0x114c329881b1052 0x23a429e85eb0bce 0x278a3fec4d30e36 0xc1c40f81b509c2))))))) (q (q (q (q (q (q (w 0x246420287fd102e 0x11fc4ed84d30e3a 0x1efc16389bf03a2 0x2bc4608a8104fa) (w 0x11143c086ed01a2 0xb5c059863d1032 0x2044128817f104a 0x209c041879f050a)) (q (w 0x73c4e747818122 0x2b042ee88d28ffb 0x230454b82c71052 0x134c38d88e9104a) (w 0x29040da87fd1042 0xb2421547fd84a2 0x101c56083ed0596 0x2d142eb82031052))) (q (q (w 0x1ff440f8b0d1672 0x2094269871d1232 0x5fc41188130ff2 0x9ac05984450062) (w 0x24441383ff1662 0x20443c080090006 0x10ae041879f050a 0x189a3fec65d142d)) (q (w 0x2a0410082990ada 0x189e3fe8825036a 0x2304135842b08e2 0xa1440883ff1662) (w 0x20c3cf8091104e 0xb5c3c080090006 0x1e0632e876e8857 0x17f432988dd0c49)))) (q (q (q (w 0x1c6c2dc8a0c8ffb 0xd662ef84d506b2 0x2a044df862713b5 0x23040488827104a) (w 0x20c3cf82851022 0x13c428984e28c4f 0x186c4ed85cf04fa 0x103c2f585e90c3e)) (q (w 0x206416b86270822 0x209404888270856 0x1e7c142881104a2 0x150c59c40918106) (w 0x19442f38829104e 0x204404886490c9e 0x20c3cf8825050a 0xb5e4b68a988123))) (q (q (w 0x134a207c307124d 0x138449e4305860a 0x82c2b544118a6a 0x1084487850a8417) (w 0x138e2a589fa8857 0x2ce2278c5471579 0x204441488270f02 0x2094142864f0ca2)) (q (w 0x42a289c0830f3e 0x42e041879f050a 0xa7415c89790f7d 0x6940cf801913b6) (w 0x1a6439686a109da 0xe5438086fd0d56 0x27e40598965080a 0x1bec23e83070406))))) (q (q (q (q (w 0x206c58488c11032 0x1f74251849d094e 0x137c2e888170216 0x207c293854b086a) (w 0x179c2f488271042 0x195c57785c3148a 0x125c4118813104a 0x9440bf85130122)) (q (w 0x20c3cf82851022 0x190c31186048217 0x293a0d2c6fb0c8a 0xc1c4ad439588a6) (w 0x175c26f8529093b 0x67c0da881f094f 0x3ac40b82b913b6 0x112c22983e71032))) (q (q (w 0x10c42198821086a 0x240018a41039e 0x2cc128827d0106 0x25f42e986e68a27) (w 0x26fc3df88270906 0x1bb44fb81b3053a 0x111421983e7015e 0x18f40e88819002e)) (q (w 0x2cc16982010a26 0x2a7454088c104fa 0x20a450884a90fba 0xa1440882510216) (w 0x125c041879f104a 0x41c4b240178122 0x8a40e840918b2e 0x42e4ca862e820f)))) (q (q (q (w 0x1b7c1af81030849 0x102437b86fd119a 0x67c2f2410387d2 0x40c0598101023e) (w 0x17841f485d7060e 0xae42b74101865a 0x205c0808b4e8207 0x10d44cb881908be)) (q (w 0x2074473881b0bd2 0x20442f38527002e 0x20e041879f050a 0x207404189b51041) (w 0x111c2074083802e 0x10c425b8a768453 0x103e1288a41089e 0x5c40e86610105))) (q (q (w 0x110c1838404802f 0x12de0e3827c8107 0x144e2a8853f0691 0x15ae23e85d3159d) (w 0x10122b7c54d03dd 0x24ba2e1c0bb08fe 0x5ec0dd461b88c6 0x5ec269461f88fe)) (q (w 0x10dc250864f08fe 0x18f606e82ec8c4f 0x191226dc3e509b5 0xbb2350c5890972) (w 0x4623cfc00d000e 0x131432247bf80e6 0x23344de47dd8b12 0x115c201884b0dee)))))) (q (q (q (q (q (w 0xbbc17982f1086a 0xbd417782e891a7 0xba42a1885285d3 0xbcc20186fd0e5a) (w 0x236e29385db05de 0x10ba16fc5fd05bd 0x268a493c42d0782 0x1b4089495b8a96)) (q (w 0x194c4eb49798312 0x273e22285c2932b 0xeae20a83ab082d 0x2c1a4f1c24903d9) (w 0x5c42694a0d8982 0x19644734a178ca2 0x293e32c85e691cf 0x15aa53cc44f14b1))) (q (q (w 0x160c5a34a8591fe 0x2a16542885e952b 0xdea577c4631269 0x1e7a583c32507ae) (w 0x168a3cfc85b0016 0x15342f64b1d8456 0x2cc62f987508bdb 0xbb25a3c3f90859)) (q (w 0x19842f64b4f819e 0xba62ec82e896b3 0x2d3a5b4c90b0c65 0x195416f4b4f81be) (w 0x2dce25184d285bf 0x250e070844d1285 0x9f23d2c0cd0f49 0x71c0f54b7584b2)))) (q (q (q (w 0x2df602f811a96f7 0x1364022c0450235 0x136634a8b090082 0x13ec31c82190cd5) (w 0x13845b884110bce 0x177c42b88630a6a 0x115c427884b0bc2 0x2dc652d885b08c2)) (q (w 0x44a5bfc57109fd 0x19543104b818166 0x13da2b6c5fd0ada 0x172c32186470b26) (w 0x1f8416e89170b8e 0x107c43184970946 0x191e17982f1027e 0x2e0e431816110bd))) (q (q (w 0xbc45c2ca450f02 0x1e045428646970f 0x213c42588470a86 0x2dc4230845708ba) (w 0x17a2323ca5b086a 0x24443f04a858ca6 0x1f8643184a3037e 0x2b725b8c45d0bd1)) (q (w 0x175c56784e908e2 0x211c2b5885f0bfa 0xbd4177865716e2 0x1b9256ec7270dee) (w 0x20ac2f88b8984be 0x158c0cf811f0c42 0x13b423880b310be 0x2b3c204856b09d2))))) (q (q (q (q (w 0xbcc5b888470bae 0x9ea567c2f505de 0x17cc16386e5049a 0x197442f85d116ee) (w 0x181c3bb8acf0c92 0x218c250813f0e0a 0xbc437b872715ba 0x2b3e2f082f505e6)) (q (w 0x4fc20f87e10a21 0xbc456788cd12da 0xbd62f082f505e6 0x211c421854b1449) (w 0x2e0a3f0c437087a 0x118c2f781790cae 0x28944218813108e 0xbd429385290a56))) (q (q (w 0x17aa17ac7e105e2 0x2b7642b8acf8a72 0x11f44698b3d10c5 0x175c56e89ff10be) (w 0x215c29c8a25108e 0x234e323885305ea 0x236c06b847f0f85 0xbb41b588130232)) (q (w 0x145c02383490a26 0x17ac216842f0782 0x23042e682591056 0x144e22b827f04f6) (w 0x55431d83bf0995 0x2df4495833d06e6 0x29440e883f900be 0x8b413b853d126a)))) (q (q (q (w 0xdce22b85eb0bd2 0x236c0bc847d10bd 0x17ac46dc54d1026 0x2e0e469884b08ae) (w 0x7841b8863d023d 0x18f622b81c7038a 0x29dc21881550235 0x74432b8a41007e)) (q (w 0x2e2e116827708ae 0x2e0c415863d0a72 0x13342f485eb06e6 0x191c423851308ae) (w 0x20aa289c8d31096 0x9f412885eb11b6 0x212c22b88470a26 0x13645a7451391a6))) (q (q (w 0x105c20980df01b6 0x115c4ea8a2507e6 0x102a26cc8d31096 0xba43e1872f08fe) (w 0x20ac17680b301ae 0xdac12882590232 0xbcc21789ab14a2 0x204c29385d705de)) (q (w 0x25cc1b9827a86d7 0xe5449a836b0b9a 0x191c42984cd0bd6 0x210c469884b08ae) (w 0x136442385130886 0xdac550884e86d7 0xdce070827086d7 0x3844fc8a971539)))))))) (q (q (q (q (q (q (q (w 0x9c01681188817 0xfc0208b6e89b3 0xe0e1c184ca8a27 0xd9651683650bd5) (w 0xdfc31d81550995 0x25cc59985e904f6 0xdb42e683f307f2 0xcf44958b7d0a8e)) (q (w 0xd941768abd1356 0x10d41b582ed89b2 0xd943f0884a86cb 0x144c0224365909e) (w 0x28944ea8b4f01b6 0x110c423836b09b2 0xd94421843d1096 0x1e7a022c435109e))) (q (q (w 0x11458b83ab08da 0xfcc216842f0782 0x10f4221884b108e 0x10d442783651086) (w 0x2892022c4350e46 0xa0c40983658a9a 0x20ac128840a86db 0x5e21b6c85b06da)) (q (w 0x296c191440b88ba 0xdb41b5854789b2 0x14e417a88568c7b 0x217c3c089ff10a6) (w 0x18f4230884f0ad6 0xdb4423804512ce 0x215c42a88128c8f 0x47c41582f505d2)))) (q (q (q (w 0xc8c4ec8027005a 0xdb41b5885b10a6 0xbc409f8863148a 0x191c397804505e6) (w 0x213c230863c85d3 0x27fa174c2e90c7b 0x15ac42f86478a72 0x211c0228a4b109e)) (q (w 0x1c8e382891906da 0x1e0417ac2f510a5 0x211c022856b10be 0x1c8c42b863d06da) (w 0x11617487051232 0x11442584570a8d 0xbb2022c36d06d6 0x114524836b08c6))) (q (q (w 0xbb6524804485d3 0x213c17482f51095 0x118c51b42e985da 0xbb41748adc85db) (w 0x17aa022c04508c6 0x214a174c0450a4e 0x204a17ac529170e 0x2764297802716f6)) (q (w 0x149c1b588530646 0x118c42182f510ae 0x115c4258461109e 0xdb4423804505d2) (w 0x1184425884f170a 0x211c17882e908ae 0x1cc08d404586da 0xbd62b884f885d3))))) (q (q (q (q (w 0x47a191c2dd0501 0x1ac0f5436b835e 0x1c006871886db 0x1c622a3c8830016) (w 0x28822b5c0cd01ba 0x7541af463d8a86 0x235a391ca99065a 0x174c325847d0be6)) (q (w 0x1f8632580ac8f3f 0x142c28882250381 0x214e27089209027 0x215612880e704e1) (w 0x234e23e85f31211 0x236e0c081710efd 0xe72484c17f1341 0x19d249ac0b9018e))) (q (q (w 0x343ab49a188fa 0x26ae3da80070016 0x8024ecc6fb0db9 0x188410e8a2d8526) (w 0x8c0f34a4b8c4a 0x5bc26a4a518056 0x3744fc416f87a6 0x214e29b885295bb)) (q (w 0x12842e086071189 0x66c1f484370bbe 0x198440245c1833a 0x17961f485e49667) (w 0x29244cb87ff1002 0x10825a7c1970cc2 0x2dee1968a99121e 0x20045bd8b3f0ffd)))) (q (q (q (w 0x2d3c40284a10b82 0x7a2e0c1990be6 0x1ef25a7c483055a 0x120c3de4b7d9676) (w 0x248c4ed84d30572 0x230c1008777034e 0x2a043ed82c705a6 0x10fc40580f11182)) (q (w 0x193c0bf84a10bbe 0x10825c1c289002e 0x269429f8523064e 0x230c2e087751012) (w 0x9e440382c70ba2 0x39c31181c306d6 0x120c40087bd1676 0x94440584d30fc2))) (q (q (w 0x5fc25085df087e 0x2e0c14480170c9e 0x120c0e18b7c8a47 0xb1c1718a9f04f2) (w 0x108c46188010b5e 0x234446688e9118a 0x2e0c291871d0e36 0x177c21f82511016)) (q (w 0xa2400b864f0942 0x170606e8a7e8a47 0x9b437d81a71671 0x9444058a81137e) (w 0x2a9e14c8aa696fb 0x71c10086eb1652 0x94440581a7038a 0x2e16144879c9707)))))) (q (q (q (q (q (w 0x115c56084a11005 0x11fc2eb8179086a 0x2014400864f02f6 0x1ef45c28b5f01c2) (w 0x201c3fc80b3058e 0x9b4407827d1706 0x2a044df826f13ee 0x2df65be82511016)) (q (w 0x1fe45be80d91709 0x9bc4fb827d1706 0x202c54089bf04da 0x1fe25bec78104a2) (w 0x2df44604b858512 0x111459985e896fb 0x2cc44074b87886a 0x3c448b87da9663))) (q (q (w 0xfa42918689101e 0x94408280b302e6 0x121c5c385d31182 0x27a43de8b7d101a) (w 0x2d82291c80b1502 0x10cc2e184d7064e 0x125c4b684691246 0x2b043b087670ed6)) (q (w 0x195c40785dd153e 0x148c40184530ffe 0x19240248661100a 0x15342f585e703de) (w 0x20042e98b87090e 0x6740cc80d5015e 0x84c14e82c7101a 0x5cc1498201042a)))) (q (q (q (w 0x27a408280b30f7a 0x2df4540880b1182 0x94413e81c71012 0x15be011856e8a47) (w 0x9f40e285230dd6 0x2df412889e9020a 0xa4c10082150426 0x2e144058a811182)) (q (w 0x2e140d78b828a47 0x9bc4fb826d04fa 0x230454082510a46 0x1184328880484db) (w 0x2df440686490bd2 0x1c12291c26d0f3a 0x201c45f83071606 0x149c29c8a451012))) (q (q (w 0x1ffc25183e908fa 0x10d423188011006 0x179c2f48b71169a 0x1f6c2918b7d101a) (w 0x148e136879d1416 0x6642f0832d0a21 0x195c29145c3833a 0x2c0e2308b568a47)) (q (w 0x9b43ce8523100a 0x9b4550879c8a47 0x255622e895496c3 0xf9c17f83071002) (w 0x66c46586e509da 0x23025c1c19d032e 0x115c5a68b6f1716 0x170c2888803064e))))) (q (q (q (q (w 0x1ffc2e88b830e66 0x15342a1854b100e 0x1e740ce81990a4e 0x2df440685f304da) (w 0x148c40788090bba 0x1ffc19681608b87 0x115c23188011006 0x20242e185eb144a)) (q (w 0x9b43ce8b7d101a 0x2d844028523101e 0x1bdc05988e48b87 0x177c1f48751153a) (w 0x200c3ff85d308fa 0x289422b84631002 0x674405819b0bd6 0x203c2f9826d0f3a))) (q (q (w 0x20145be880d0a46 0x9b62e1853916c2 0x65c291c30709d9 0x37442245c3833a) (w 0x202e0e68a4c8ea3 0x9c2422c5731251 0x160c36e49298b9a 0x293657e850c8b07)) (q (w 0xc7a57ec54d1679 0x15343fc4b61875a 0x2e0e2a685ea96fb 0x2e162f984a10c59) (w 0x135a5c3c0670dd5 0x1740894b8b87a6 0x19c12c86ea971b 0x71c5c6811304fa)))) (q (q (q (w 0x2e341a7841d0696 0x9b414287fa8697 0x1fea5c7c79d0dd7 0x1fe25c8c26d0506) (w 0x1bac5c8879d06ca 0x19c0d481ee9723 0x2e465c888009727 0x170a5cac5391449)) (q (w 0x201c4048a9912de 0x152c2a185390ffe 0x28c22e1c5270332 0x66c15880c5090e) (w 0x9b43fd85d5032e 0x65c0cd8a30972f 0x65e13687fb0baa 0x194440285c30761))) (q (q (w 0x9b43fd85d50c92 0x170e2e185e68763 0x2e4413687fb0baa 0x1bdc32b8b309463) (w 0x6740cd847d138a 0x2ccc13687fb0baa 0x28c45c883e90872 0xa0c3df87f88337)) (q (w 0x11f421b81970166 0x1ffc2318661100a 0x9b43fd82a90336 0x66e5188b910762) (w 0x247c404832710a5 0x60c3ed84a316c6 0x1ffc1f4819902c6 0x1ef40cd880705da))))))) (q (q (q (q (q (w 0x11f414187f9172e 0x10d41548461100a 0x9b43fd8b910762 0x44c0948b86833b) (w 0x203c3ed82dd02b6 0x2d8c0b084970946 0x2e344298809065a 0xa0c3fc819d0696)) (q (w 0x1ef423e81970166 0x10d42308b97100a 0x9b43fd82a90332 0xbb43ff8b910762) (w 0x201c52d819b100e 0x170a0cbcb8f0336 0x66613687fb0bb6 0x6620cdc2830ff1))) (q (q (w 0x6660cb880d0cba 0x1fec1428a250f39 0x6760cc880104da 0x20340cc840b1001) (w 0xa1c5be4197832e 0x9b43fd81970f3a 0xe5c2444197833a 0x67632b895c8333)) (q (w 0x177c40785e11012 0x14e454a4197832e 0x1bac510879c8697 0x66c0cb88030a9a) (w 0x1b720cbc26d0ff6 0x1143d1419b8b16 0x9b632a8582808b 0x2d6a1d8c0e10ad5)))) (q (q (q (w 0xfcc506448988aa 0x160e24288c68ad7 0x2e121b8c00906e1 0x10e42f245c38c96) (w 0x19d62e986748bcb 0x532061c0c310a1 0x12841ac414d8bb6 0x1bae21e8b6286b3)) (q (w 0x4023cec6531635 0xfdc00241018a52 0x170e2ef85c2800b 0xd622f2c5d70bc9) (w 0x111c08043598c9e 0xddc01689528203 0x1ef62ee8a4c8f47 0x1efe239847b06f9))) (q (q (w 0x137c0d085d909d9 0xaf4534894c8fb7 0x10223fcc49301ce 0x65c18847fb9712) (w 0x136e32d84da8623 0x2a623ffc54d13fd 0x1c8c2764801947e 0x25b436f872d1007)) (q (w 0xfa44e286f70dfa 0x20162eb84df0872 0x11041f880ef0849 0x179a403c5e1065a) (w 0x15240f448098a9a 0x184c4e4897c901b 0x203e2e985bb0b7e 0x214601784f30641))))) (q (q (q (q (w 0x137c463c32d0a15 0x28364538ae4929b 0x18a2518c5fd0b9d 0x70215dc5750576) (w 0x7140f54035806a 0xcb4212462980ba 0xfe42194a3f8bc2 0xdf423c8402949b)) (q (w 0xc460cb839d0622 0x246424289d30805 0x7457b49d391a2 0x246420384030c26) (w 0x322534c19711a2 0x3260cb86630d0a 0xdca331c0cd022d 0x2252342c0e10da6))) (q (q (w 0x1fda369c4a90946 0x1b4e36987e90942 0x28b254ac2ab0c25 0x5140a382330436) (w 0x10c20a2c15b02b2 0x1042184159808e 0x13541cb84d282b7 0x27060cb89c08437)) (q (w 0x2516c1971485 0x65c4704001832e 0xe760cb839c91c3 0x19ba336c1970cd9) (w 0x65c358466f832e 0x1ace0cb86b28d63 0x199a356c1970d59 0x65c0f94667832e)))) (q (q (q (w 0x24e60cb893883e7 0x28020cbc1971269 0x15242f545b58b6a 0x27f62a689fc926b) (w 0x2806225845d0f55 0x28040bc83650f6d 0x102431e86d49487 0x2b963db8893110a)) (q (w 0x290c1a785ab13fa 0x8e41ea857f117e 0x1abc49c86f30e8a 0x135410d83cb076e) (w 0x8dc02285550af2 0x7140f643d58446 0x15344c946f380ba 0x1b2c17583d51487))) (q (q (w 0x1afc46689671246 0x23240b886bd0d86 0x17ec4b888c30c66 0xb3432784a90c62) (w 0x21e422b87a887ab 0x280409285ff0d7b 0x54c0a8813f0152 0x1c6c34f8919119a)) (w 0xeec26a87250e3a 0x17ac2bf83cf0772 0x17ec4b886331192 0x54c4a90c62))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(2,8412688192242479177875),(3,1053962173398220933),(5,1053962173398220935),(6,1053962173398220947),(7,702641815212294172),(11,1376296),(15,21270183535851542438757256940415844384),(16,515044718053547161499015979150),(20,125355601207437),(26,1324083581899038729),(34,548888),(40,140753059356825),(58,21270183535851542438748247541600976928),(62,62870636594536924620849285),(65,102762421346446116274118676),(71,1076455979057537158),(72,1427405601006142763248360267896271204685971481),(84,157164066306884974027716770923666329837642106313832516781561020433),(85,2150183033198643116711202311913476),(86,871548477895258300936567914521),(88,7748434239113395339411),(97,2048751176628746425861783922286597),(100,163423802254450952530827460612),(124,14462382474972792766470),(128,54707693821752551148167193),(129,125906229502109),(130,9298019300196190748820),(131,1035925232349929606),(133,108505815248920068880187454),(142,7969808689242353901701),(143,12148048020),(145,10404224882845128286229),(149,8191210155471317229725),(150,9371806272641328963731),(152,1017933926738911410),(159,103367843486943064869191750),(162,4746633559128757341112566428147860),(166,2535556242401824443232662807896093),(172,999917878961823879),(173,999917878961578119),(174,972863841443676305),(176,4686035998007800537158),(179,2596457951153051749317209468690461),(183,871548476862227118710610714641),(188,2072792),(203,15089819494550180372486),(204,105181121517887267174752284),(205,1153061709319487663),(206,2089191),(210,9445881512302029979820),(217,99517413433477),(220,19275915527383199544317861489042161672),(221,2596462895357238023783994054197280),(224,1324083581899038726),(235,1843241),(236,3121495),(237,62871706505693199774892168),(249,1806001728584532012),(261,37480722203628425615786021),(262,2555846082063747991168796903096350),(269,106390194929471083827011616),(276,102762421323924269040902169),(295,1819486138784964626),(304,103366958029716727928627222),(310,140204712976574),(328,1270082716897075218),(347,1139539361270186141),(349,1153060607593193645),(359,945824880326280696910781571103),(360,948300457841202021045948170271),(363,15237474531176885067814),(367,140204712517791),(370,1139534965237235890),(372,972888031773327513),(374,15369576601),(378,1044961022799356068),(379,108311694327940),(380,109411205955716),(381,116008275722372),(382,124804368744580),(386,21270224100671354205007912149505785888),(392,2084287482279466971426255273293812275740530572418982395908),(399,954875284611965060),(400,1026932878649892996),(401,140199679279263),(402,1026937276964839556),(411,12027736546106405347334),(417,1049447026616762533),(419,963883583378350214),(420,1035941177416278150),(421,17114652898),(422,1035945575865442438),(428,314466089676631058704939343894),(433,21269757543346214365297005674463756296),(434,14295572633),(437,125906229469332),(438,8560194566646207381637),(440,1035946675981058195),(441,959366238378950809),(446,15053020595190753755202),(448,112709740839044),(449,9371954918370355814558),(451,113809252466820),(454,120406322233476),(456,1720444885033213983),(458,15503909065),(460,905316444572688532),(462,1842008532686258180),(464,881448370657337264750505599044),(466,126034501605920164077404172),(469,972894631594926228),(472,815235655193903188),(473,108203214755541699263078479),(482,15571099801),(490,63476904481759382324417567767973265428),(497,8560194582591139094664),(510,981902380739747986),(514,12544200349672429617172),(517,16980287641),(518,15369674905),(519,76775202274254689955807367),(520,130857387728993),(528,12617996333166656798742),(531,12618009843414641926169),(532,1148543264272081077),(533,19608344260406572436277187413438677014),(552,1013428124397019272),(564,3449173),(565,126035018123768025208995866),(571,871548477969045275582340005917),(580,1040449724912705683),(590,19275915559573569796066474858685693972),(595,255046176716743414041964478484),(601,174245343403981572204612874850092739797052),(603,15503605929),(611,9371954918370892693659),(620,118760477499525),(621,9408852909568585629841),(625,14430150857),(627,4237604393010014409053639395205983208064327762),(629,13134604256868827963428),(632,15369691337),(634,21270183520993844115684454984462073888),(649,118761685328007),(652,972895731307806868),(657,881448370657337264749968695332),(658,972864940955279495),(675,981901280825409620),(692,1639370194458083372),(693,140202162692303),(694,140204712960220),(695,792726454156828805),(703,1648378493358686254),(704,1765480330611507246),(705,126035239624313445773123661),(707,127558852821167),(711,1144045712428351662),(715,21269757543345609902387198359876403208),(722,102763306749625409193877529),(730,14093889002891697963059),(736,1031423832416788613),(737,14093884498193632993367),(738,122060287959253),(754,31133566489239492302766102),(758,17181638825),(759,140751985516713),(767,102762273731957281459183645),(768,1153060607593251003),(770,140204578291884),(771,3514711),(772,1144052860663316666),(779,63140865368410444705342629295335899156),(781,17181515929),(783,2596462895357090445326705238786077),(785,16040476847),(787,12987079838376353505309),(788,1044928033289609351),(793,14093889002892771967038),(794,13023977846617617973310),(798,15369691289),(803,2072807),(817,972877036053012627),(818,138549740404761),(819,1769972931565568044),(820,128654874362028),(821,128658364154028),(822,1787965337157812228),(823,1823994134176776196),(824,9924825742699498405954),(825,8458022326779910829354518493823029),(826,1032480683002335215376782622780),(827,139649252048921),(828,765085634516693075998571724820),(829,3547417),(830,812119194395110487953636663321),(831,128655008456852),(833,3318031),(834,68916630846258663591714948),(836,19275672138467955724088101795205906440),(837,118761685925983),(840,3318043),(841,3350811),(842,118761685950662),(843,316951038064038601418009444383),(844,3547421),(845,3383583),(847,3547423),(848,1153061707440578750),(849,3252517),(850,3350821),(852,2596388618048038957796489825615894),(853,14352044320389790793794),(854,1783483730447679532),(855,14499618272979467206722),(856,1819512527466643500),(857,1842030525603495980),(860,3350833),(861,14794766178158820032578),(862,977397673143992344),(864,127243722573444371188432916),(866,3252537),(867,129202415255684),(871,3547457),(872,3285353),(873,1144031963700273247),(874,9298185943824139460677),(878,1153061709319880894),(879,3481929),(880,2941257),(881,14942340130748496445506),(882,126035018231867610875183154),(883,12581251484149852373052),(884,127243944051482240049889330),(885,21270183488804078437557643516723036198),(886,756685010740740136),(887,1026900988382969956),(888,262470492148165809933201719312),(889,1044931881915850887),(890,314474552673922235021151223861),(892,38388006981251043833643039),(893,140203437580460),(895,314471832406338143370275766292),(897,1053947328648847525),(899,316950433490317721422740758557),(901,113260906135695),(903,900800198816596040),(904,684620819028484120),(907,1026918033095172228),(908,954843394345042004),(912,1769673),(913,487338849888236706186831970438570788069413),(916,139100368904325),(917,3449189),(918,3481957),(920,17282053283483569983597810652654387208),(922,3449191),(923,3481959),(925,1134987379439861884),(926,37480722203628425615786033),(927,103367843513964111937658905),(932,1143994578694602878),(933,1482918),(935,118757994471557),(936,99517144965253),(937,963850593599782998),(938,1035908187637710950),(939,684627416702812184),(940,1008886589873487968),(941,810728206269186100),(942,657604719426961424),(943,8412530547011919970436),(945,21269757543345609902387198360010915872),(946,38884340957047103400135936313234882695),(951,2097381),(952,8412530547011919970441),(960,2072805),(962,9297974262549844295828),(974,8458396230614276645553104921206852),(975,314474552895283167754157989920),(977,574473094970082794893888102536),(978,1031423831812808851),(990,2596462899286689726949350430982182),(991,123314344747336099095494722),(994,140203437473964),(1005,107598235332395619655786537),(1006,1153061706232479903),(1008,871548175663803397279274237977),(1009,711649014467035166),(1020,1153060607123431581),(1021,4650168178185767948605416452004964240816775205),(1022,1148557008905666741),(1023,2072745),(1024,12581143384562709635110),(1025,32705069114394032561562431790843370025581464289321),(1026,2109625644956638050465994297081897),(1027,12618036865012607426579),(1028,2097321),(1029,1071984270167023791),(1030,1031421083033845924),(1031,2596457942085776020266373943107604),(1033,7261830582517546880698291272876038),(1034,8486403092793753395252),(1046,9371972920119111884869),(1058,1153061709319610556),(1060,98966516506685),(1062,116009819324548),(1064,1049450876786745509),(1065,127008962560169),(1066,117110136406173),(1068,1071984270166999209),(1070,6567833611745679736967),(1072,7047444454062500708488),(1074,1026924081684324520),(1119,103366958043230825345597513),(1120,1556661),(1121,115457138711705835902058558),(1122,103367511432038939215175702),(1123,886400735498763035597200875593),(1124,14093889002891698135102),(1125,3416421),(1126,3383639),(1127,103669226351078687398985736),(1128,3416445),(1129,21270224108098994920349051613742800928),(1130,106692426510490925729153116),(1131,21270183535851542844599138460688384032),(1132,2596457951153199336783898911285280),(1133,86871083065377),(1134,9445881522748195840181),(1135,1071984270166614182),(1136,262468981064678267941168398340),(1137,1153061709319864540),(1138,102762974726247580644745236),(1139,17114603735),(1140,3383679),(1141,21270224108100204141402147512174231612),(1142,115154907256800529340940350),(1143,2596462903820604222816333502840863),(1144,8707854093673433104436),(1145,108203214782563847118823494),(1146,977380080823631924),(1147,119302649348120),(1148,119307280056392),(1149,119303454654488),(1150,487341176321185540725606491530273262977062),(1151,2810197),(1152,3121473),(1153,62870636662092569238446216),(1154,1153061709319733436),(1155,2892119),(1156,86871619936289),(1157,115759370031484459931009056),(1158,103669669072943054303297556),(1159,2941271),(1160,17114120351),(1161,2089176),(1162,107598678058756989319151652),(1163,17114218655),(1164,3416405),(1165,2892117),(1166,103668968123693699798007840),(1167,21270041497080665636292930020198367264),(1168,1044962122311188649),(1169,3514721),(1170,2596388618048038926261396158414880),(1171,118761685926095),(1172,116010624778388),(1173,999917878962102407),(1174,6863004042621361627236),(1175,17181638857),(1176,689132662241525788),(1177,5940558740998611959838),(1178,15369699497),(1179,9371635122109512581172),(1180,262470492037476332793191841836),(1181,11946762375),(1182,1071984270166999137),(1183,846776247359185044),(1184,1458239),(1185,990910129817165977),(1186,12752068743),(1187,1044961022799421613),(1188,720662262310920328),(1189,1556627),(1190,886400735498763035597402202185),(1191,7969709598505209856136),(1192,12617949332),(1193,574473094970082794893887996036),(1194,959382182505652377),(1195,119307279974472),(1196,103065206253218178899132484),(1197,17114529993),(1198,2097383),(1199,139100368904340),(1200,12752117929),(1201,8458230324885248585012813404741700),(1202,21270000932260853722454807573319385108),(1203,3514709),(1204,9297843613625530097688),(1205,725165861937872926),(1206,3383655),(1207,2941285),(1208,115457138711701986202050622),(1209,1728678),(1210,1144045712428294318),(1211,1044930232648499336),(1212,761195758468890769),(1213,3121509),(1214,102763306749625409193877524),(1215,1071984268623085677),(1216,9298113886230101631065),(1217,7822320306140880773172),(1218,141301472280660),(1219,141297445748760),(1220,9482765988852080984242),(1221,7822320290747717984280),(1222,11946811551),(1223,118757524570133),(1224,7969898751339095335045),(1225,1900633),(1226,140204712902846),(1227,17181712597),(1228,8412616116498780954676),(1229,15571001545),(1230,8560320698775009263749),(1231,16980443352),(1232,8458081755156015568616188358983740),(1233,17114661080),(1234,3449175),(1235,2596462902913983627067259292475414),(1236,3449161),(1237,981897982155882520),(1238,21269757543345609902387198360010620936),(1239,21269757543346214365297005674597974024),(1240,1900769),(1241,140204713033950),(1242,1892577),(1243,92369177714712),(1244,139650795937950),(1245,1044961022799618244),(1246,12618144956902162473030),(1247,1139539361270243502),(1248,63473233261632646914864927428114497580),(1249,3514697),(1250,102762421323925919114084425),(1251,810733700538114069),(1252,3121493),(1253,315820090238240890759275090892326087335956),(1254,63145226135999178799854289615189409812),(1255,12544222866020157857817),(1256,21270183535851542254262790756862754836),(1257,8458081755156237015113465793757261),(1258,17181630677),(1259,1153061709319749822),(1260,9445881522748464644268),(1261,12617949348),(1262,6641476438213530296372),(1263,98967321215001),(1264,1017928977325973682),(1265,1044928033423761544),(1266,812120101089475198925517692953),(1267,14610298737421724516418),(1268,1053946228801650845),(1269,114852675792886372512718908),(1270,1157550457016516708),(1271,17248010364),(1272,21270000932259644685932203904264806420),(1273,2924873),(1274,7379400237759766667285),(1275,12617949317),(1276,99517749108884),(1277,15571017941),(1278,1139541561568526505),(1279,2072808),(1280,119311306506264),(1281,841834289141892124979080306756),(1282,124524082223690521716129824),(1283,1482815),(1284,117659019165721),(1285,17114243231),(1286,1026940575633997924),(1287,7674624745369370738828),(1288,9371909852130196578344),(1289,117108659953811),(1290,954848893111279751),(1291,106390084249006641838227487),(1292,1843415),(1293,117659019165749),(1294,116559507521589),(1295,9297861642867715055701),(1296,15571017881),(1297,141301472264276),(1298,15571001497),(1299,15570903193),(1300,6957124016109687217982421898657845),(1301,972864941223780500),(1302,314470321470415540720478142508),(1303,139649252048949),(1304,1148557008368713906),(1305,2393611563733162676467502080507924),(1306,102762421305909871135719444),(1307,15369699529),(1308,21270183535851542106675325717560139796),(1309,1843413),(1310,64079746868077093224218708),(1311,103366958002694580072947734),(1312,13356122247),(1313,1384537),(1314,2089189),(1315,17115859209289541455071325853751853129),(1316,1843401),(1317,77380587633866128682901678),(1318,122060489285830),(1319,17114661089),(1320,792726454291046533),(1321,126457998540934),(1322,972869339471618183),(1323,871548476862213607912533917727),(1324,15571099864),(1325,1876184),(1326,15772491848),(1327,6896583820305423996690734640431124),(1328,128107332403272),(1329,8597223188624259563698),(1330,1458215),(1331,15504023768),(1332,2556298354554948778808792042913017904899554999952411344902),(1333,103065649051647038205034588),(1334,968391031027835033),(1335,812120101089506725772176728081),(1336,972875386315767943),(1337,15503605895),(1338,14093889002893577216031),(1339,1144039661825753246),(1340,15571099863),(1341,940873120095352198416231268381),(1342,1135011021691650204),(1343,1031423832416747653),(1344,1482927),(1345,1139548710138978476),(1346,17114833112),(1347,1359935),(1348,516135),(1349,1017928977191755954),(1350,4686035992510107738141),(1351,15975456862673662509088),(1352,14130782455302707347488),(1353,122057536045215),(1354,114852675792889672658288685),(1355,140203437498540),(1356,13208332683068834390054),(1357,38388006855147505152417814),(1358,139653681684628),(1359,14020097521899197399100),(1360,1843353),(1361,9445881514498905718956),(1362,6494006103054195196039),(1363,8338788611661828890771),(1364,1556667),(1365,2596462901704283057712883156107296),(1366,7969952822021810364549),(1367,846786653983331405525146026057),(1368,8597155634079757385896),(1369,115457138711705835902189630),(1370,98966247473193),(1371,1153061707239112876),(1372,1135033560404377661),(1373,1135017067729715261),(1374,15571017929),(1375,8117540287063797440645),(1376,174245675710953281637096638110207630901268),(1377,435807185773826451725500874887),(1378,871548477895258297638033424416),(1379,14020660473501886275644),(1380,14020102025498824892508),(1381,972895730905170079),(1382,14020102025498824769595),(1383,1892568),(1384,108203214755541699262603271),(1385,107598678076773038438522948),(1386,389329884951174371177438968872876080513038),(1387,37480722217145821701881905),(1388,14093889002893308944478),(1389,108203214755541699463929863),(1390,815249400700018821),(1391,812120101089506725772310945817),(1392,108312969494662),(1393,1022575349041176428840361803826),(1394,462825893994709584631034667059037264347156),(1395,76170185763930494244798588),(1396,115459463005963822713192542),(1397,118761685827679),(1398,13134604256868827963460),(1399,13490266265),(1400,70730204196258027646017668),(1401,269902968788186869195566759980),(1402,1837529677708247086),(1404,981902380337037398),(1405,102762974726249779869425732),(1406,2089129),(1407,812120101569158100485777981445),(1408,124826313813717562738589758),(1409,17114603673),(1410,125732639139953822296227878),(1411,4706083593994918282795631124742276),(1412,14899929301),(1413,68916741670855888258367620),(1414,1026924081281597608),(1415,21270224108098389977810386484313161760),(1416,2576175539736011340464119670374431),(1417,122408425186410819356295234),(1418,119688342092277903713206338),(1419,120960709206164),(1420,140204713017532),(1422,9445804952206936891567),(1423,174245675893542010698222668063445778432020),(1424,871548477895258300936769241117),(1425,104465551450281),(1426,959366236432547868),(1427,13023815695588877959188),(1428,15436906723),(1429,7969952822025031950483),(1430,106691983639995675218427924),(1431,21270000932261458332952081026183856148),(1434,115457138711705835902189662),(1435,1153061709319676109),(1436,9408979016955758813352),(1437,8634035592734449189021),(1438,2089192),(1439,1745097),(1440,107599010100150317097787465),(1441,10773389459995748507652),(1442,102762421323925919113617413),(1443,122060489294039),(1444,114852675792889672658419765),(1445,1157563659545428159),(1446,17181630617),(1447,2596457951153752739106110197465117),(1448,139100368904345),(1449,17181614281),(1450,16980386008),(1451,17114603736),(1452,15101264041),(1454,21270041497080665636292930020198367263),(1455,16980385945),(1456,1067469673342738564),(1458,1135006623846334612),(1459,140202632265907),(1460,2596462899286431431994423353262112),(1461,174241853916794075156342745694657713537032),(1462,17114579103),(1463,118761685827750),(1464,17181614233),(1465,871548476862218111512295505951),(1466,1360019),(1467,115457138711705834291388478),(1468,21270041497080665636292930020198055958),(1469,255046176938117856474140295190),(1471,1044961020786090148),(1472,87971198992405),(1473,1769641),(1476,8458066897759923964227587458506773),(1477,871548476862218111511355981841),(1478,761196308224704647),(1481,8560081978854747611269),(1482,15503892633)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753261,get4 s2753261 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753261 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf3e47b88bf10f1 0xf3a35fc7bf1581 0x1ea21e7c45d08ae 0x23dc1e788bf1402) (w 0x1c6c46686bf0bd6 0x2a42bd8a2d0436 0x25c44648171047a 0xa0c14280450b56)) (q (w 0x199c3a286b50d66 0x155411181f30d1e 0x12a431885fb0c66 0x290c2a682cd0c9e) (w 0x5c1ea8267040a 0x16ac2da82850506 0xb3432784a90c62 0x8162a680168153))) (q (q (w 0x1ffc3db43cf8506 0x288c2f343d588ba 0xf3c1eac5eb07aa 0xa0c00b82851186) (w 0x16d6166864f0952 0x21d457283511379 0x10241ff87b708c6 0x10d449289ff086a)) (q (w 0x246436488cd050a 0x17ac32782eb0d96 0x18c42d588c31192 0x2a42da854d0c9e) (w 0x12a40b88283002e 0x237c13e40a9859a 0x66435d871486a3 0x54401b839c8b6b)))) (q (q (q (w 0x30409b80b7029e 0x53c01b8150816f 0x3060cb8125006f 0x1c4c05b81990172) (w 0xedc1be86ab0d26 0x155426984d50436 0x1b3449186c90d36 0x4de1418016816f)) (q (w 0x1f3a0ccc46d0995 0x19bc3584667926a 0x294053814e8d57 0xdf434980c0814f) (w 0x3ee07d814e8183 0x3ea0a7ca43026d 0x43468687024a 0x30207dc0450cda))) (q (q (w 0x1c6c26a821b076e 0x155438688cd0d3e 0x1d1a060c0b9018a 0xee4197857f0cda) (w 0x1efa343c8bf027e 0x1c6c26984d5076e 0x15540cb80fb0d36 0x31c05c80c5008a)) (q (w 0x1b44183853081f7 0xcc347836106ba 0x26a401b8153024a 0x1354392871f0d3e) (w 0xee41dd83b70af6 0xe9438e40338952 0x81c10d83d10602 0x7cc35d87bf0412))))) (q (q (q (q (w 0x22a2103c68f0d26 0x27f43db88930c7a 0x100456b83cb09de 0x232c38d84d309aa) (w 0x49401b869d0d36 0x1a1c07d8033040e 0x8dc2aa85791192 0x31c05c80c50446)) (q (w 0x12a431980450182 0x1bc411c89388067 0x1eda01bc4d50436 0x255c2f540fb93fe) (w 0x12a446180fb040f 0x5421aec2cd0c9e 0x1a7c0928239010a 0x1c94340868d0d5a))) (q (q (w 0xee401e80370cda 0xcc1ae813f0846 0x230c2aa88c90a9a 0x31411185b70b56) (w 0x11406080c70172 0x18cc4b886310bf6 0xb3432784a902e2 0xde50086bc8067)) (q (w 0xbac019854d07a9 0x1141418137016e 0x230c3198171050a 0x12a431885fb12e2) (w 0x53c05482cd0c9e 0x17aa019c0a904c6 0x14fc1a840a98a7e 0x115c5c140b7838e)))) (q (q (q (w 0x2dc44687b10183 0x17742ef86330af2 0x193c2548033050a 0x7ba019c137059a) (w 0x13a205bc55100e6 0x295c23e83070e7a 0x15a410f8a98824b 0x1ae43a087ab047a)) (q (w 0xdf4371820913f6 0x11f423a86110f52 0xf3407d85d50be6 0x264c26a821b02de) (w 0x5463d980450952 0x266c3d4847d01f5 0x1dcc46881510f4e 0x1ddc49187750e6a))) (q (q (w 0xa141e7828305d6 0xb3401987790d9e 0x134a0a8c64f02e2 0x2b5210fc64f1326) (w 0x1d5c0f882210146 0x1a4c35c805b047a 0xf341e9837d0ef6 0x1ea4104899b0f4e)) (q (w 0x59c23e84750c22 0x11425485d50be6 0x135410d80fb0f66 0x7b40f480251326) (w 0x1a7c0a887b1038e 0x4dc1e7821f0506 0x1b3c1758237050a 0x248c32782cd0ef2)))))) (q (q (q (q (q (w 0xcc3b988d10eee 0x16820a8c4a902e2 0xbc1928975075a 0xdec1bc81c70386) (w 0xbb403980b703da 0x252205bca2508c6 0xf4c3eb8795031a 0x221439d887508fe)) (q (w 0xf2c05b8a2513fe 0x8dc0f681c50c56 0x14a426f812483e3 0x22c445485db079a) (w 0x6c44ff888510ea 0x7bc0f681c703e2 0xa1410f80451196 0x2dc10d8a250ee6))) (q (q (w 0x1ddc49184d50796 0x4dc1e781510952 0x1de436782eb046e 0x193c0b882cd0066) (w 0xf4c3ca41258c56 0x1b44ff81f190ea 0x13541e580b7024a 0x54425487771246)) (q (w 0xbac11b8137079e 0xb3401987790d9e 0x496315864f02e2 0x7b404f83c90e15) (w 0x1e242d0806d031a 0x1f24433856307a6 0x17cc0b3847d0c22 0xf2c05b81250baa)))) (q (q (q (w 0x4dc10f862b09aa 0x1ddc49182eb046e 0x52c254877311a2 0x1b3c1e78151144a) (w 0x5c416680330ef2 0xce1e789930c9e 0x168205bc58f0b41 0x2af2092c2190422)) (q (w 0x113c5aa41518aa2 0x128421b8ac082cf 0x87e33987328433 0x88624c8473165d) (w 0x1d6211cc4df0939 0x227400680070016 0xd461ce837c864b 0xd761e6832906b5))) (q (q (w 0x7a21b0c17b1641 0x12ca1bcc1ed004a 0x407c43a58ba2 0x7d40fd82c08003) (w 0xede05280c881f3 0x19a21dcc5df12e1 0x9fc13d83c98386 0x9fc1e487c4879f)) (q (w 0xf5618083508793 0xd1a24ec47d142d 0x38408b44b38082 0x20940eb889c89df) (w 0x163e516862e8a63 0x2bd2334c9190805 0xb418f46738d66 0x156c2b086208d03))))) (q (q (q (q (w 0x1a3606b81128d0f 0x167234dc1d7002d 0x167644e866107ca 0x157c2ad855d127a) (w 0x35c06582f88d3b 0x92a08ac18d022a 0x1a760fe81f90d3a 0x1a72342c2510d09)) (q (w 0x24b427c469d8a72 0x156c0ff81fd114e 0x157442c46ad8abe 0x25cc21646b58abe) (w 0x1a7429d86b48d73 0x1aee3a5883c8d3b 0x22da35ec2850f69 0x21cc196816113fe))) (q (q (w 0x115c23188831122 0x1afe34e88af144a 0x1afc3da82850d75 0x1ab2361cb3d1176) (w 0x21cc142883d0202 0x117c44187b51122 0x227422c8461089e 0x1b0e34e88af0d86)) (q (w 0x22da366c6611139 0x1b0c2f546878d0e 0x1b462508b6a8d87 0x1afc385c2890f69) (w 0x167436185eb104a 0x1b0c125855b0aba 0x24e2125c1fd03f2 0xc1c3ed459d8556)))) (q (q (q (w 0x1b0e19688fc8d7f 0x1a1e238847d0d0d 0x92e1258b3d1175 0x1aea389c0cb12f1) (w 0x2d343da46bb826e 0x1aea38ac8250512 0x1a52125c24b0a9a 0x10ba35dc1d1008e)) (q (w 0x25b43614725808e 0x77427c46c3919a 0x92c2af855b03c6 0x1d1602383488e7b) (w 0x1b1c07187ff0589 0x276c08f85cf015e 0x7fc2b081f904a2 0x71412581dd0abe))) (q (q (w 0x10dc26941dd8496 0x78c51041ff88fa 0x78c2f547478496 0x137c10f47798496) (w 0x229c29483071532 0x10d4231873d10e6 0x1d1c44883e90ef2 0x1a744578a251106)) (q (w 0x20f412581e3037e 0x77441e86bd03ba 0x20120f1c13703bb 0x1c541fe421f8a5a) (w 0x157c2b082510b9e 0x74400481e3107a 0x1a7412581fd03ba 0x1c2a35ec3ff071e))))))) (q (q (q (q (q (q (w 0x1af42cd85eb08ae 0x20f412885cf07fa 0xe3c2b083ff03c6 0x74400488250abe) (w 0x1a7412581fd03ba 0x166c512870a83c7 0x77441281e31106 0x1a7622586ba8497)) (q (w 0xa2435dcb710f69 0x20940f188830496 0x15742cf41dd83ba 0x19740f1c1dd0ab6) (w 0x167e32b81e28497 0x5841968a2710e5 0x22bc45b8a251106 0x1574125855f127a))) (q (q (w 0x167c45d8a211122 0x1a9a35ec1e30d9a 0x1c2e40986cd8cde 0x13c02b896d01de) (w 0x1b4438d86a90096 0x135426f832d0a52 0x177c25088af0796 0x21cc49e817f0b42)) (q (w 0x27ec4cd889d1122 0x157c2ad855d08b2 0x78c32481dd10b6 0x10d445d86bd0f6a) (w 0x1774555858e8abf 0x2b3454f8a9505c6 0x1c6c468858311d2 0x16841e584d70e3a)))) (q (q (q (w 0x156c2ae817f08fa 0x17cc32481dd10b6 0x209435a88af1176 0xb8e45b85d10512) (w 0x113c43981011121 0x220c171889d08be 0x1ad435688af0abe 0xa241428825107a)) (q (w 0x92c0f185eb086a 0x4062cf86bd0f6a 0x231a0f1c6bb1105 0x269439a88bf0b7a) (w 0x177425085c30eea 0x13a44f9835a8497 0x105c06d849485c7 0x1534412455f8826))) (q (q (w 0xb74264458f8202 0x15742b086410c7e 0x1586266838f0716 0x26a44de8adf03c5) (w 0x149c38d871f119a 0x167e21e858f0202 0x133c0bf868703c5 0x1284327859f09aa)) (q (w 0xf2c21e85611176 0x7742ad855d0b46 0x22bc52e8891065a 0x74c29881010a72) (w 0x163c0e987150b1e 0xaa4586883c83bb 0x163c0e981f9053a 0x197445b81010a86))))) (q (q (q (q (w 0x136419041e383ba 0x120c3ea80db0836 0x178c2a5838508e2 0xa243da81611106) (w 0x22dc32b88bb065a 0x774330889d0cba 0x29742a18539115e 0x45a0fcc1010b1e)) (q (w 0x58c0bd87d501b6 0xa243da81f9003e 0x10f40b0888303c6 0x29742c7832d0942) (w 0x178c3248539115e 0x22ec2f98661113a 0x197445b85d10cae 0x4042a188a703ba))) (q (q (w 0x78e144858e81b7 0xd8408d81830fa9 0x10bc49183490082 0x125c26586310eee) (w 0xfcc34e8b09150e 0x74c1c7838b03fa 0x178c324854b0b1e 0x22bc2ee8661113a)) (q (w 0x22ec2f981010a72 0x77432e88b70cae 0x78c3da80db1122 0x1c744b1883c83f3) (w 0x7c269829d0552 0xd221c2c47d0ba2 0x10b421885cd1482 0x1b1a298c38b092e)))) (q (q (q (w 0x1fcc29283710e9e 0x58c0c081710f26 0x4042f1854b0a72 0x22440ee8661113a) (w 0x156e0f187b501b6 0x7e444183070709 0x150c4538a5d0a4e 0x22dc45d85f30c92)) (q (w 0x36c44885310cba 0x178c32b8661113a 0x40429c854b03ba 0x55413f41f98ab6) (w 0x10bc1a480410236 0xfcc34e8b090996 0x1ed40fc84431106 0x227406d889103c6))) (q (q (w 0x7742f186570cc2 0x7f452e85390a96 0x74c080838f0716 0x125c0ac40db8b1e) (w 0x7764e489c48203 0x8242b441e38c1e 0x13b45a184e883f3 0x12942bd862c83fb)) (q (w 0xc1c23c8afa8413 0xe2e1f8866c870b 0xe3e07780f30739 0x1ac21f8c47b09ad) (w 0x274a274c2cb0592 0x19c346453187d2 0x157623881468ab7 0x24522b0c027063d)))))) (q (q (q (q (q (w 0x964058458f860e 0x167e22685c48163 0x171607180d10ddd 0x57c021822f03a1) (w 0xc8e0c3832305ba 0xe8618683a10805 0x1912191c4bb0645 0xe1419b45e38cb6)) (q (w 0xcde1ce86d706fa 0x21021cec5670c21 0x93a308c7df122e 0x14c41be424f8cde) (w 0x191625584ad0be6 0x2a5a1cec2ab0739 0x282c3f2468781b6 0x1a7602f873a8d1b))) (q (q (w 0x1482354c0db1505 0x2ba413d46ad839e 0xb3e2fd82ce8d6b 0x18c235dc5f906f9) (w 0x27622fdc5fb051a 0x36c37d46bd81b6 0x121423c89e68d8f 0x100c1cf86188da3)) (q (w 0xc4633686d10622 0x15a236bc18b0f75 0x36c100439f873e 0x15a606d87648403) (w 0x19fa335c0db0cd5 0x36c15b467f81b6 0x1bee06d89e8856f 0x26fa381c0db0e05)))) (q (q (q (w 0x36c54e471581b6 0x1d1e06d88dc8e7b 0x1a3a7c0db0f89 0x36c005400781b6) (w 0x3606d800c8017 0x2ce23b2c0db1675 0x36c3fe477981b6 0x1ed606d8af08f27)) (q (w 0x292a0d2c0db0349 0x36c0a247bf81b6 0xf3e06d83ce828b 0x206dc0db0791) (w 0x1d6a000c045014a 0x282c3ec43c9800e 0x3dc1db47c58f76 0x3439d47d5808a))) (q (q (w 0x1fce47f8a3e8fb7 0xf26006800b0791 0xbd62a281ab05e9 0x15162a281ab16fd) (w 0xb7448b85c70c85 0x20963638ab68ffb 0x1bb6003800d0dd9 0x204a41ec1a70d0d)) (q (w 0xaa430c485995a2 0x9444fc81a490b7 0x1c00587da90e7 0x220e19784248fb7) (w 0x9fa448c4df09d9 0x3143d0489d85b2 0x1f32453c9c70f32 0x36a36bc96b0dae))))) (q (q (q (q (w 0x1bec49f40db8d8e 0x2052457c2db0d8e 0x1d6245bc32710a6 0x80245dc0cb01ae) (w 0x102246ec23f048a 0x3dc44148fd832e 0x23fe0d789da9107 0x245616c82d30401)) (q (w 0x2492c251096d 0xf1c2644001818e 0x238a264c9d70dba 0x69c4ed48e38aea) (w 0x34005800e925b 0x4a40a2493f800e 0x3440718756828b 0x17d423549498f32))) (q (q (w 0x25ce128893a88d7 0x1bb24bac1c50e75 0x11fc3ec46ed8016 0x172c29d8920937f) (w 0x172c49049c7896e 0x22722a0c541096e 0x254438a889d8386 0x1c5448a896093a7)) (q (w 0x27a646e81ec93b3 0x2c8a184c30907a9 0x27621eac6fb122a 0x9443db895113f2) (w 0x22a44af87ce92a3 0x25464a8879a93b3 0x23fa4fec91504fd 0x280645188b10e2a)))) (q (q (q (w 0x7260e4853703d5 0xe8229bc2270afd 0xe86465891909be 0x44a2bfc8b71331) (w 0x285e05980c50dae 0x12dc1b4825713d1 0xda62a781c70a82 0x4ae48a812b0401)) (q (w 0x19b436845418a8a 0x802336c0b9018e 0x233c20f46d19552 0x13ac45248cf865a) (w 0x45a4f4c19f035e 0x45a0c7c18f08c2 0x9443c2418b8316 0x1f7c1e2811f03c2))) (q (q (w 0x62e30584610316 0x19fc3f543c5831e 0xf521e2c3c5106a 0xf56128826f13f2) (w 0x9d40d389151181 0x2a623c2ca930df6 0x26c2525ca3f121e 0x292441749b18a92)) (q (w 0x26c4525883694af 0x191436d49b19072 0x3fc1c7830906be 0xcb44d880ff81e6) (w 0x20ac25684ab07d2 0x191641c80bd016a 0x12dc13e81bf14ae 0x128425883c50f42)))))))) (q (q (q (q (q (q (q (w 0x2cc24b81870f0a 0x154422f85ea94af 0x1ddc283862e94bb 0x28fc38286070dca) (w 0x3fc41c85df1362 0x9fc16389b5102a 0x17cc25684ab07d2 0x20bc05e80b51056)) (q (w 0x71c32240ff94ba 0x297441780ff037e 0x1e143d08a57049a 0x128425883c5030e) (w 0x1f7a07fc0b3092e 0x229a126c62b0e7a 0xf1412680ff0cfe 0x3fe05984a10962))) (q (q (w 0x1eb41ea80bb0f99 0xf1407f88350fd6 0x3fe25884a10166 0x1e14126c7ff107d) (w 0x257c3fa43c5830e 0x274c44f44ad8fbe 0x12b41e288350a0f 0x12b6059867e878b)) (q (w 0x19164538b5f107d 0x1eec5af80bb12a1 0x2cc32284ad0fea 0x20d428387ea895b) (w 0x12c407f83c5095a 0x3fe24b80b30942 0xb7432185c70c21 0x61c3c288410cb2)))) (q (q (q (w 0x2a0437d41878296 0x28fa1e2c25104de 0x20542f088f3121e 0x1482256c34f1072) (w 0x117c2f745079482 0x17be2a48a4e88bf 0x9f441c81bf1495 0x14fc2564785896e)) (q (w 0x171c31f8a4f0af2 0x63c3d080f10f0a 0x117c41785ef106e 0xf1442087df0cb2) (w 0x22820c3c3e9030e 0x70c13c82db0da6 0x9441ea826f0df6 0x1e162a88b3c87ab))) (q (q (w 0x1f7c16e8b670c21 0xf5442088350946 0xf5624b841d030e 0x18463ec80bb0f71) (w 0x6924a8c0b30e79 0x9444fc89510cae 0x229a4e9c4970166 0x2db43ef4a579606)) (q (w 0x210452b88350946 0x125c07f83d513a6 0xa8453440ff8166 0x7c2be871d014a) (w 0xfa446981ff16f2 0xcd423e85f30bbe 0x189c44f43d582c2 0x18ac4a849d38fae))))) (q (q (q (q (w 0x2a0e40a841e94af 0x1ac44d880f30cdd 0x9fc10181bf038e 0xb1c16582c9079e) (w 0xcdc41b466f9056 0x3cc45b832d0652 0x14c44d288c5083e 0x2ddc3b987751232)) (q (w 0x2f452e882f0cde 0x17cc0c787a1016a 0x177c07f80b307d2 0x295c1268a571056) (w 0x5fc1cc87a0831f 0x20e440a83d502c6 0x271c0b0882b0166 0xd8a19bc161064e))) (q (q (w 0x1240c089af0afe 0x60c4bc81130f06 0xcdc1264363905e 0x295c07f818f106a) (w 0x1914546818a831f 0x62e45387c10166 0x2464577857f0805 0x11fc0bd871d0376)) (q (w 0x229c0c588350c4e 0xfa452b818f0f82 0x27e434389508317 0xd20c7c0b304a2) (w 0x233c112804b0d9a 0x20e425685e11496 0x2d405e80f11056 0x293c230853f0f42)))) (q (q (q (w 0x1f7c417899916ae 0x196425d883708be 0x74c1f481870bde 0x108201ac8410166) (w 0x246446684030afe 0x11f424e871d0e36 0x27741b140b587d2 0x19a20c3c82f12f2)) (q (w 0x12743ea871d003a 0x9341f4847d016a 0x3f457781870fbe 0xd441a81350166) (w 0xffc2328b82816b 0xd405a8785083a 0x3fc0c5818f1082 0x196423085ec806b))) (q (q (w 0x12cc0e440b5914e 0x214c0d5858d068e 0x22fc4cc88390822 0x36c48c88cd0806) (w 0x2bbc38e871b105e 0x20d423f817b09a6 0xd43e088a7016a 0x3fc0c5818f1082)) (q (w 0x2a6a01ac3e9083a 0x1bec49640b581e2 0x2cb207fc2d9122a 0x61e1f4862708fe) (w 0x62e2f982ad1471 0x8620c7c8dd14a1 0x27820e4c17f08fa 0x38c170884d05fa)))))) (q (q (q (q (q (w 0x71439e80ff01a2 0x18ac4608a8104fa 0x20f44ed40ff84a2 0x9f40e286fb0e92) (w 0xf1406880e31502 0x1f6a07fc25101fe 0x61c0c5832516be 0x3c1c68381070e)) (q (w 0xb861f480dd019a 0x1f34192c6611011 0xfa40c587990392 0x61c192889e866f) (w 0x173a19bc3370fae 0x69c59480af0d52 0x27dc4ed88ff01d6 0x1cf417083370e2a))) (q (q (w 0x2a0413e82c7038a 0xffc31589251182 0x3ae07f8251006a 0x109403d83290ce1) (w 0xe8c2d885f5041e 0x1dac09e86130c32 0x259c0298699119a 0x25f434487010dee)) (q (w 0x1f444378173090e 0xb861f488570f62 0x1f3c33385ef08c9 0xcde20e87c71496) (w 0xd8e13787150209 0x1a3c286822303e5 0x184c56682910b6e 0x25b43b582eb0276)))) (q (q (q (w 0x1bdc4b386cf0d32 0x25f40a585e10e02 0x26e44598173090e 0xfa43dc87d9117a) (w 0xb820f9c203058e 0x7bc09e85510026 0x1a2438080490d32 0x5cc078848712fa)) (q (w 0xfa43d887ef0fa2 0x88e23e8b788027 0xcdc52e87cd0946 0x1eec3cc80f102d2) (w 0xa462f083e907fe 0x17ac0f7836f08c9 0xb862a485ef09fe 0xfa40098a390521))) (q (q (w 0x21d40788a4a8027 0x1edc45888a90fea 0x18dc2f385510026 0xb8459485cf0be2) (w 0x33405781f305ba 0xfa420e83ff0146 0x17c4571401384a2 0x28342f0880f0dee)) (q (w 0x121c4be84fd0b9e 0xe1c17b87550e76 0x3c17e838d0702 0x9f40e283e9109a) (w 0x84c10e80130ade 0x9ac14987150402 0xd8c0df8925053a 0x9444608a8104fa))))) (q (q (q (q (w 0x80455387488027 0x23fc0d38b2901b6 0xd8c00989f713b6 0x2304540827d038a) (w 0xd407f80eb124a 0x29744cc401384a2 0x15441b640a38bde 0x3fe192883481d7)) (q (w 0x24120f9c81502c2 0x20d423e883f0ca6 0x11c448c84090146 0x17841308a330e0a) (w 0x60c5c640a387d2 0xa4625981ec84d7 0xf0c100824506d2 0x237c49085eb046a))) (q (q (w 0x95c2e5827f0a7e 0x72407f423584fa 0xb1c01a826b0f42 0x7ca19bc01304fe) (w 0xcdc3ad81a901d6 0x9fc13e8259122a 0x3ae20e8013046a 0x1e844d28aef1505)) (q (w 0xe4425880b50eea 0x177c1f480eb0fbe 0x3ae20e8013046a 0x58408d84611069) (w 0x60c3ad881500ba 0xe4206bc0d715de 0x20543ef82d185a2 0x63c0768aef01ae)))) (q (q (q (w 0x8d43ff883f01d6 0xfa420e83ff0bbe 0x4c13e825704b2 0x15444cc840881af) (w 0x1c140f4880d1232 0x28c13082150426 0x15e425640a387d2 0x297441b863f105e)) (q (w 0x128c41a85ef0cb2 0x1f7c1f480a3092e 0x15dc52f40a39072 0x11f448c88f1107e) (w 0x5c448f870508e2 0x2c0c41a84a3117e 0x1e84577882f102a 0x20e42f080a301e2))) (q (q (w 0x28e3ef884107d2 0x14fc46f86390bcd 0x210406d89110146 0x9f413f85c701ae) (w 0x297a06bc013006a 0xba2075c8371002 0x63e0b180ed88c6 0x20544d881611069)) (q (w 0x71c0df83e9105e 0x5fc250822284c3 0x2bbc52e87a1106a 0x20e42f083e904c2) (w 0x71c0f94223838e 0x29a438e41f38026 0x11f405682cb0592 0x3bc07984a10392))))))) (q (q (q (q (q (q (w 0x29743d0883502fe 0x17cc11181f315de 0x4c415803507d2 0x3be00980d7049a) (w 0x14442db84dd1395 0x11f420386f712da 0x179c41a8653107e 0x3ac2a485ef0356)) (q (w 0x17841f4882f102a 0x36c3c280eb9072 0x6fc0e380ef1082 0x35e009803501ae) (w 0x28a077c18701fd 0x9f406d89110b8e 0x6fc07540a39082 0x3bc42080db0146))) (q (q (w 0x1f0407788410f0a 0x67401a801301ae 0x35c3e080ef1082 0x4e5218013006a) (w 0x22a201ac36b13b1 0x23fc2e240a38ffe 0x2a0413e81c50df6 0xd61288135006a)) (q (w 0x15344ff832513a5 0xcb428887391246 0x2a0413e8a01037e 0x9442d68035124a) (w 0x35e2d485d30bae 0x1d443d2862905f9 0x197c30e846509f2 0x6bc47f85e70bd6)))) (q (q (q (w 0x35c43688750a92 0xffc2e985d7083a 0x1c6c2508b0081af 0x23fc38a89d3113e) (w 0x230454082c70146 0x175c06b8a5d006a 0xd62d485ab0ba6 0x1c542f381e113b5)) (q (w 0xb82051c8a913da 0x84c10e81ef021e 0x1c5437d82c5117a 0x6bc47f85eb0526) (w 0x9f4051854906d6 0xd412888c11502 0x175c2e9841d07fe 0x4e00985d3049a))) (q (q (w 0x2de201ac1811715 0x2712051c4a302e2 0x2b0a06bc3e90fe6 0x77430940eb80b6) (w 0x3ce2308b5881df 0x9d207fcafd1179 0x2c1a0e4c0d90df6 0x27120eec34d06fe)) (q (w 0x243c4a641e19236 0x88e2a6899e83e7 0x13ec27c802d16c1 0x3ae12180ea84c3) (w 0xb1607180d10e75 0x1ee2170c16b16f1 0x29243d342e9948a 0x10ec21b84390f5a))))) (q (q (q (q (w 0xd8e4ac8402866f 0x183a170c4a305c1 0xd8c4b385b70ed6 0x175c2b2830d0806) (w 0xda6324880886c7 0x194407f40138026 0xdae57e884081ff 0x179438289190ff5)) (q (w 0x10e42ed83e9147e 0x13b21b6c4df060e 0x232c372840904be 0x8e212fc5db1232) (w 0x7ac1be819f032e 0x2b4402483b3037e 0x1ccc1af835b1532 0xdb4196825f0db6))) (q (q (w 0x4c2ed83e909be 0xa420cbc3070872 0x95c46f83c311ba 0x8e60e384b7138e) (w 0xddc1bd83bd0699 0x8d60e3823484bf 0x25da148c2850025 0xdbe2a281ab06de)) (q (w 0x4ae11f82450255 0x1faa1bbc915079d 0x7a1bdc8a11536 0xe6605181710b62) (w 0xef654f81d91189 0x1b4c1cc87f70bbe 0xfa420e837b08fa 0x11f425083bc86f7)))) (q (q (q (w 0x285c0c586d68733 0x21ac47d80730236 0x8d42f9889906da 0xfa420e88971142) (w 0xaa41bd814b01fa 0x2bbc43b418b8bb6 0x8d445980d706db 0x62c23e83991156)) (q (w 0x176c32482a9083a 0x178411a88b28317 0x21aa1bdc41d0bbe 0x121423c819715de) (w 0x101a0cbc0fd008a 0x21ac2348073142e 0x2a7c07786f90ece 0x8d42f98899032e))) (q (q (w 0xfa420e88971142 0xdec00982a90bb6 0x231c1128a98832f 0x8d41ae88b31272) (w 0x26842b386db0e66 0x16dc2f985f50bee 0x10740778307074a 0xd8c1bd80130bb6)) (q (w 0x1b021aec3e908fa 0x2a7c01e87670002 0x176c1f481610066 0xdb21b1c47d0552) (w 0x22ac07e804506ba 0xdec0c5819706c6 0x3f400982a90c92 0xd8c1cc418b8a9a)))))) (q (q (q (q (q (w 0x62e330818a832f 0x12dc13f863911bd 0x128c5ae435d838e 0x62e32b818a86c7) (w 0x19841b6c2850f59 0x65a1ccc18b0026 0x261c0cbc2a90bb6 0x261a1dec013050a)) (q (w 0xe6414283bd0bbe 0x22fa0c5c0130316 0x137c1f483071452 0x3b443a43999152) (w 0xcc3fa81830732 0x7cc45f43998942 0xef652082f883e7 0x28b40f98aef10e9))) (q (q (w 0x1f5c1cc82a5053e 0xfa423f847b08e6 0xe6625088a910be 0x1bfa1e1c3e9148d) (w 0x46405987a3064e 0xf0c43a846300e6 0x128411a88b10732 0x10741ff88bd0a9a)) (q (w 0x198444f80130bb6 0xd721ccc18b1152 0x195c1cc435d8a7e 0x22f41ae88b08733) (w 0x62c1cc85df0bc2 0xe6414887b68733 0x156c3ac418b8316 0x1fac4b5826b028a)))) (q (q (q (w 0x285a0a2c4970962 0x181c02487770722 0x10040a2841f119e 0x2cc19683e908e2) (w 0xbfc549854084d7 0x11a420f8403092e 0x1d9c3f5896b119a 0xfa454f86f90ec2)) (q (w 0x22ec09586f28523 0x12c40a287eb12d6 0x15141e7412b892e 0x102431882ff058e) (w 0x1c1430389190eee 0x11c4135812b083e 0x1c1c19687cd0522 0xaa42ed83e911f2))) (q (q (w 0x4ae2f985490bd6 0x2d43f5836f06ed 0x226409584650f5a 0x10741ff88a1046a) (w 0x15242f5864907d2 0x19840c58013148a 0x177c57e88a08257 0x2c12095c6610256)) (q (w 0x20344d084dd037e 0x15c40d582ff09f2 0x5162a482450a8a 0xddc3fb86d316b9) (w 0x8e4459832d028a 0x19241f4841d10ee 0x2bbc522847d0a92 0x65c0c582a90bb6))))) (q (q (q (q (w 0x516009812b050a 0x96427d83170ead 0xb7448b89450b96 0xc42135c0db0356) (w 0x23444d08407003a 0x3d407b83331232 0x1274051891f0e3a 0x9ac484879b0946)) (q (w 0x1ee41a7835d0f62 0xffc0cb814508ca 0x13942ed83e9083a 0x11f42a485eb0552) (w 0x62c0958285008a 0x4ae00986490cc2 0x62c0958a4506f5 0x7bc02488ce8257))) (q (q (w 0x9142a281ab05fe 0xa9451641458bc2 0x5c401982cf0436 0xb1c3fa83b90c66) (w 0x1ddc0a283cf06ee 0x4fc46686070e36 0x152432488bd0942 0xcb42f0885f113e)) (q (w 0x51617688750cae 0x10740a282351161 0x19840c5801307d2 0xa143db41458256) (w 0x4ae0958013028a 0x10e443585511325 0x2024330812b086e 0x1fb419683628257)))) (q (q (q (w 0xcd41998350828b 0x5600a835e8317 0x13220cbc53b0471 0x1974095421b8d8e) (w 0x4ae3ff812a8473 0x1892135c907117d 0x259c2ff4291856e 0x7860f084ce859f)) (q (w 0x275a188c3d314dd 0xd462fe8641078e 0xafc15b86c70335 0x1b7c39b88028337) (w 0x137c38287091196 0x20dc4cc813f0bae 0xd3c1f48811106a 0x2664402413f865a))) (q (q (w 0x5a15bc34f106e 0x74413e4287850e 0xc261778308857f 0xc5e18b81b709f5) (w 0x27fa1aec2411205 0xa0c417836f8a96 0xe662c886bc86f7 0x5a1dcc1730f99)) (q (w 0x15d41cc437b86f6 0xb2451643998cba 0x2ba21e2c6310c5a 0xe6447843c791d2) (w 0x4fc15b884108e2 0x149c29c82831072 0x19741bd860b0bce 0x161c100413f899a))))))))) (q (q (q (q (q (q (q (q (w 0xa0c34d8834856f 0x5c32e876f027e 0xdee48a866a827f 0x2b621eac5e1155d) (w 0x2454368440191d2 0x4ce23781328823 0x238220fc2510b81 0x114064442585e6)) (q (w 0x117e2f0894c8193 0xd82237c52f0d7d 0x1141db43618ca2 0x8262ee8208876f) (w 0x2d221c2c5d70709 0x175442d447b8baa 0x35e21c80d6890b 0x66a000c0bf0001))) (q (q (w 0x5c41ac40bf8caa 0xd662e989a08337 0x2aa256c5e10d85 0x10dc0c340ab85de) (w 0xbbe21b83c2830f 0x62a07fc64f01fd 0x192c469418b85e2 0xf0e2f0842a85e3)) (q (w 0xb82110c3ef0441 0x14a439142e1887e 0x12ce56c89c08857 0x265a1e2c5dd0789) (w 0x14a422f44bb8cbe 0x3ae0c280ea88bf 0x88210fc307043d 0x3c41704221886e)))) (q (q (q (w 0x13761838a3485c3 0x2c6227ec36f10ed 0x1de43a386c70aee 0x14c6128865304f6) (w 0x6e437b81d505ad 0x6e62eb84dd094e 0xd3c1f488ab105a 0x13f43c0852d065a)) (q (w 0x4fc29888b31052 0x175c0c341d58c8e 0x13f61b787a685af 0xdbc43682d70f8d) (w 0xa243c084fd16a2 0xa2447d817889fb 0x13f60ea813f09fa 0x226445182d70fa1))) (q (q (w 0x14ee32e861a85af 0x187a27ec4fd002d 0xfa444b87cf0c9e 0x14fc18381b88a7f) (w 0x149c5a882d7065a 0x10740bc85e708ca 0xd3c3c0865d07d2 0x5c34d864707fe)) (q (w 0x1ffc09f81d509fa 0x756294812a8373 0x21aa16bc3370371 0x1a6c21b84390a76) (w 0x88a16bc1b905ae 0x6e616b81b9086a 0x88e0bd817f0f31 0xb5e21d84370f59))))) (q (q (q (q (w 0x10741ff846502f1 0x4fa19bc53b06de 0x6e60dc80b30e7a 0xdbe21b843910d5) (w 0x21920dcc3370372 0x1de409f42b5856a 0x4fe0dc8a450372 0x4fc21a892f06dd)) (q (w 0x1e9a09fc1b90ca6 0x1a6c09f41b993ea 0xcde07889a6827f 0x9ea09fc7ff027d) (w 0x180410044fd8b96 0x343f1453b8e2a 0x4dc55a80168a7f 0x123424886ec8a83))) (q (q (w 0x154634186a68923 0x27a2b7c02b0835 0x236046815f077e 0x1d6a115c22b0401) (w 0x14f44cd40d381a6 0xa4624982908aef 0xc64005800d05ed 0x13144d94319863a)) (q (w 0x33c06f87588927 0x21e0438098898b 0x57a04cc64f1081 0x22c0468157098e) (w 0xb0414a8a308117 0xfd42b688e31652 0x162435e408d891a 0x9b404684c882af)))) (q (q (q (w 0x1efc1418490811b 0x107405f80f9011a 0x173a0afc5fd099a 0x2bf40af4295852a) (w 0x15d4246821a82bf 0x10740af8b190c4a 0x168a0afc5fd099a 0xb0210dc5750426)) (q (w 0xd44149821b017e 0x57c2c489b3077e 0x15d40ab815e817f 0x2fe32480bf1632) (w 0x162c31282910119 0x17f426486dd091a 0x26cc1df821a811b 0x1efc24683c90b12))) (q (q (w 0x2cdc2fe80f90582 0x15d41488b190526 0x2342fe86c705b6 0x1334324841d017e) (w 0x80417d8294811b 0x2ca400680070016 0x265413687dd097e 0x18943df82df0bfa)) (q (w 0x2cdc2fe856d11c6 0x162424940bf85be 0xf24404813681f3 0x2cdc05f848d01f2) (w 0x2dc2046c08d0c92 0xa1c4db40bf8c92 0xda40468099017e 0x2dc429887b8811b)))))) (q (q (q (q (q (w 0x26429886768133 0x1ffc3278649011a 0x25b45328a98811b 0x3e614487ac817f) (w 0x1924404881d16e2 0x20c2046c4bb011a 0x221c2988157943a 0x23409f887b0c9e)) (q (w 0x23634d86491012 0x2320afc2bb0a75 0x221a046c6491012 0x15cc010421b948a) (w 0x9b60b88b728043 0x1cf2143c2410401 0x14dc316429181c2 0xb0646483d4852b))) (q (q (w 0x20ba120c2410115 0x23a416043518d1a 0x117c45642c1919a 0x8942c043698aaa) (w 0xda422f8a990d5e 0x123619689e4877f 0x29d425885b907a9 0x2162248c8e9119a)) (q (w 0xf7400344938d9a 0x13c57f43d787ae 0xcb4403870a87bb 0x12ee0fd815e8963) (w 0x12c2263c40b0a81 0x1c6c264c8cd12da 0x26bc26a804b009e 0x14de19685e1087a)))) (q (q (q (w 0x134c2388a8102bd 0x128412880bf0e36 0x1e640bd843d0132 0x2345b887ad0f5e) (w 0x5a04cc4c70ff2 0x197404c84c78512 0x2dc414487b08133 0x26632e80991042)) (q (w 0x14ee3d38289102d 0x1a6c32e809916e2 0x6043be40998c8e 0x10fc3d3456d82f6) (w 0x67445c4575887a 0x195c5a9457f915a 0x112422288711102 0x1cb43b4847a8b03))) (q (q (w 0x15642a981a109d6 0x18ec49541a18ba2 0x1d2c54088c103a2 0x2d3432481a11076) (w 0x22940a888230a56 0x2a1445a850105da 0x10bc3a2827e8343 0xfcc5b8856b0c76)) (q (w 0x21c422188810b3e 0x1ecc21a85010342 0x15fc45c888f0b02 0x13ae2a583488343) (w 0x223c0d088e71135 0x3a453f41a19172 0x15fe32b89d48ad7 0x11c423e87931169))))) (q (q (q (q (w 0x291404188a48b03 0x11a40d289f90166 0x2b2446b8767092e 0x15642a985d30ca2) (w 0x2c622c0c58104a2 0xe662f387470732 0x195c1cc85811169 0x114c22588711102)) (q (w 0x282c3f8816b1226 0x239c44d82851076 0x1ecc0d088b9111e 0x68432b8b4c8343) (w 0x11ea0d0c88f1172 0x18ca23dc5590aa6 0x9fc35c82c7092e 0x163622b81788b03))) (q (q (w 0x1c941e0851709d5 0x17342f5842d085e 0x2202275c45704f6 0xfcc2e88aed060e) (w 0xe5453188a510e2 0x149c3de88ad14ce 0x18cc3b988cb0aae 0x115c2f586490aaa)) (q (w 0x13ac13b82c7037e 0x143a2c8c58d116a 0x145c45685dd0216 0x10c419385eb0a4e) (w 0x15643248591092e 0x6fc22b85570aaa 0x42e5a684eb058e 0x16043b988d108f5)))) (q (q (q (w 0x9445a6883b0c92 0x163445a810b04fa 0x226a085c55508ae 0x226a0b3c1670c9e) (w 0x59c45a864b1432 0x11ee1838aec82cf 0x223a275c2891045 0x23fc452450f9432)) (q (w 0x11f414480831046 0x9bc059865d116a 0x2204229887104a2 0x149c4fd85eb0bce) (w 0x145c4f484ea8a2f 0x18bc3b989191196 0x15644ed88c1058e 0x10043b045178aaa))) (q (q (w 0x23443ff8ac68803 0x18ba2abc29d0ee6 0xa2441185571282 0x9442aa85590a2e) (w 0x24942754517911e 0x13ae28b85dd115a 0x22d44fd85d31101 0xa2441187ff0a9a)) (q (w 0x59c3d9888f09d6 0x20ea0b3c89b111e 0x1ecc2878167050a 0x42e44781a10216) (w 0x21fa03dc3a300f5 0x23dc25082350582 0x3f421a803708ae 0x6862a689a282cf))))))) (q (q (q (q (q (q (w 0xe8e0be81690efd 0x13ae418813f1065 0x151a287c30715a5 0x186228bcaf9027e) (w 0x29da2a3c6150b56 0x1bea298c14b0a62 0x9bc3b8802910c2 0x1f24498818d04e2)) (q (w 0x1c6c0b783610f12 0x10f4251827b017e 0x194443e825104b6 0x5bc550887a82df) (w 0x5be43f8531110a 0xa74156893104dd 0x18f453b453184b6 0x29542abc63b02aa))) (q (q (w 0x2d341d88159038a 0x566128827d1182 0x5644fc86c70e79 0x3f443c80371182) (w 0x244c39e415984a2 0x10f42568a048ab3 0x12845118a610906 0x58c4c285270c92)) (q (w 0x6fc0e78a5510fe 0x156449883b104fa 0x94412d85e90bd6 0x12b60ac8aa110f6) (w 0xec44fc86c71545 0x9440e781cd0a2a 0x15342a1816e8a2b 0x1d2c32b85e70a2a)))) (q (q (q (w 0x56412889170fce 0x145625680fd11ee 0x15661b089310e79 0x96c32584910e36) (w 0x1ffc0b744918942 0x21ec24888850f02 0x23dc21a81591542 0x12b428a888701fa)) (q (w 0x288c0af416f90fe 0x134c1b08471110a 0x24c4160817b0e36 0x9ec4c6867f058e) (w 0x21fc0b787e70c9e 0x23dc21a825104b6 0x21ec44384a101fa 0x12b428a81591542))) (q (q (w 0x19fc0e783b082df 0x1562248c25104fa 0x22141c887771246 0x128421a825b0c8e) (w 0x5644438aa110f6 0x12443f384ad0a2a 0xa9c019415982de 0x20c45c18a1c82df)) (q (w 0x5640ab449182b2 0x124422b8463032e 0x65e154803282af 0xf341e885b5123d) (w 0x66c32789711192 0x1ddc0b882cd0722 0xe4625184210c0e 0x20c444287ff1439))))) (q (q (q (q (w 0x1ff444344ad82b2 0x12844c284970942 0x20c40e98a1c8a2b 0x2e4c38c455982b2) (w 0x9ec1e78259048a 0x1c621e7c54d128a 0x9dc46e86f306f2 0x86a13bc25904ae)) (q (w 0x14a438d887d02ce 0x55c43f89af09aa 0x1f9a0b3c3cf058e 0x17aa10dc4a30a2a) (w 0x23a0b3c54d02ce 0x85c050809b0312 0x1e2403681ef024a 0x21f2047c3cb07a6))) (q (q (w 0x12405f81ef0356 0xcb426a81670e36 0x86c21e815710fe 0x9f40e281c3011e) (w 0x20642a683cf04ee 0x1c4c3c4408f8ab2 0x5c40c087c90fce 0xcc3f340bf82f6)) (q (w 0x20c406d8377110e 0x156c38c412582b2 0x58c0bd80bf0f92 0x2fc122808e817f) (w 0x20c432882a9024a 0x9f40e284ad02b2 0x20642a683cf04ee 0x29842f5408f8ab2)))) (q (q (q (w 0x21ec07e808f11ee 0xdc248408f9542 0x1ea2047c0fd011e 0x206205fc08f050a) (w 0x13342328b830512 0x23c3d4841d069e 0x4940eb887a824b 0x494192887a82af)) (q (w 0x2da092c1571032 0x1eaa05bc37f074e 0x195c30d41579412 0x59e18c832082b3) (w 0x85e1d9832b06b5 0x182210dcb27099d 0x11e430942778712 0xd6e17c84328643))) (q (q (w 0x2421d3c44b082d 0x2c9420c40918892 0x17a21d9c4710906 0x78a1e7c2511312) (w 0x11742af41e38ba6 0x79e0e281e68923 0x12b606680dd0ea5 0x1d4a267c0e104dd)) (q (w 0x105a28ac06300b2 0x9d420bc3ab10a2 0x16ec2df89d084eb 0x99e2e9867904ce) (w 0x22f2136c43704d9 0x156e09f855988fa 0x2464465858f0805 0x152c13a455f8bae)))))) (q (q (q (q (q (w 0x117426785cd0bd6 0x4740a08b6484eb 0x9a4205845d0ebe 0x17aa0a0c40d04ea) (w 0x8540a0841b0686 0x24dc1b2845d04ea 0x12c20a0c841110e 0x23344b689c307ba)) (q (w 0x178426f87270e5e 0x132210ac441065a 0x13e027804b0bc2 0x14c0e085510109) (w 0x29c36640538096 0xe408483dd0382 0xeec029867b0dbe 0xb1c112869f02a6))) (q (q (w 0x2dec1e1870d0e12 0x5ac078842704f6 0x9441bb87f70da6 0x218c26f8529065a) (w 0x22ac42081d30f72 0x228422d8877086a 0x221c225889508b2 0x22cc22582348073)) (q (w 0x6bc0d38b830072 0xe60a08841110e 0x14e1e8848109ad 0x27ea042c6770f71) (w 0xe404240a78a86 0x75c45040398282 0x426017856e810b 0x22f20a0c4bd168d)))) (q (q (q (w 0x28ba046c08d0ca2 0xfcc1d3415386ca 0xbc01583a682d7 0xa143dc402f87e6) (w 0xe6443803902a6 0x21da0a9c3f71655 0x70621a84430e42 0x8964438b3f10ed)) (q (w 0x2ac412881371081 0x10f444a89fb07e6 0x221c21a8a43044a 0x117408b41c18382) (w 0xfdc06a8414844b 0x114c2a5899e84d3 0xd0e220848c84eb 0xe9e1bf83890929))) (q (q (w 0xeee32584a1161d 0x1a1e1c4451589 0x1052213c7b50672 0xffc23884831262) (w 0x177c2f986b4891b 0x20dc10f8838892b 0x20e410f882e8963 0x4c40885390a96)) (q (w 0xffc13a84ea8993 0x2d4a13ac82f107e 0x20bc41f84cf8cba 0x20fa13ac2751062) (w 0x1ffc04c45518f02 0x13ac13a834f0aa2 0x2a213ac83f083a 0x9344ef40a988ae))))) (q (q (q (q (w 0x9342c687a0849b 0x93613a8833107e 0x14b428886e10cf9 0x2724114427589be) (w 0x174c1f48b2e89d7 0x114c4ad455188fa 0x29140ce84b08adf 0x160654888c28963)) (q (w 0x5fc3d08457168d 0x164625e87de8b1f 0x12f625e84c30791 0x26ca1bfc37f0705) (w 0x82a1c1c5890982 0x232c291850f0742 0xc061808a028743 0x1f214ac2950c61))) (q (q (w 0x1094201407d80ca 0xfa417040bd817a 0xe2c4f342e188fa 0xe2e250857b117e) (w 0x1a5206fc0df1559 0xd9c0b344258082 0x2c5c0b583ab08da 0x249c020875b019e)) (q (w 0xfcc58480df085e 0x15fc42040cf889a 0x1f04498894e82cf 0x5ac0cc841482d7) (w 0x9fa0b5c3ff1262 0x174454f8761078e 0x20e43a288370bba 0x17ac5ca854b0a86)))) (q (q (q (w 0x17cc55088350ca2 0x18ac0b582ad049a 0x125c41a848d02ce 0x2c24550842f124e) (w 0xfcc22680cf049a 0x59e5c18540819f 0x394069416b819e 0x89c2fd859c81a7)) (q (w 0x3962f98631166a 0x5aa020c041010d 0x3643d3416b8896 0x8aa1e3c82f0f8e) (w 0xefa109c2930426 0x5ec5a7422b8a02 0xfbc56d838a877f 0x13b41ea84210616))) (q (q (w 0x232c4d287351682 0x12842ee87730eea 0x92c19684df0ba2 0xc2c00a446d8a52) (w 0x2d0401d83ef0716 0x2a641ea845f0842 0x1284196846d0a52 0x26a44d287731196)) (q (w 0x5626f87750e6a 0x1424210c9bd11ed 0xa3c127445f934a 0x184c132801b014a) (w 0x11f419a84070dd2 0x23dc28583e9118a 0x128421a85f3008a 0x1dcc46889190bbe)))))))) (q (q (q (q (q (q (w 0x1dd422f8735134a 0x1414210401b8c96 0xa3c12e824e84cb 0x1ba4309830f014a) (w 0x11f419a84ed080e 0x142c00d83e9118a 0x11422f826511ee 0x10d42e8864b0be6)) (q (w 0x232c48c85df0942 0x1cd44d2877311a2 0x32200dc4df0eea 0x29412e830f0272) (w 0x101c37484030c26 0x7fc462847d066a 0x174447b851107d2 0x1dcc4688919086a))) (q (q (w 0x248c3ba8735134a 0x139a052c4df0eee 0x29447b83e908fa 0x174432585f30036) (w 0x24642ef84a1086a 0x5200dc77311a2 0x114280801b06d2 0x6e3ba8735086a)) (q (w 0x1ab2052c06d13c5 0xa4c1374139867e 0x2be05788c104a2 0x2bc2e782991181) (w 0x1f22057c25109c2 0x251c10041ff855a 0x1d2c05784e1039a 0x13e410e8272815f)))) (q (q (q (w 0x98453f421d836a 0x2a2a127c1b7062e 0xe24139820107fa 0x13e41a382610ae2) (w 0xbe400181b7062e 0x147c28e880b039e 0x976057825109c2 0xb4130813905ed)) (q (w 0x13840da821d09f6 0x141a016c0af04a2 0x4e612884e1039e 0x13dc10ec5930bcd) (w 0x138409c82f704cb 0x1384127825d015e 0x26ec005413984a2 0xa642e783f50632))) (q (q (w 0x94428d83470502 0x13842c389470402 0xbda127c5850272 0x99212ec4fb133a) (w 0x14840e7825d15c2 0x4e405784e1049e 0xbe40db825c849f 0x138428f851d039e)) (q (w 0x9920e7c139015e 0x4e40e7824f062a 0x87428e413989c2 0x6dc57082f909ee) (w 0x73e27080af04ba 0x1a10ec3450d59 0x99417b831b0b0a 0x73401682010262))))) (q (q (q (q (w 0x2bc12885210a3a 0x138409c821d039e 0x1c09882b6839b 0xbe40db84fb0636) (w 0x73c0578251005a 0x7341a084e1043a 0xfe4172402d8272 0xb6299802c815f)) (q (w 0x9444fc874f0e79 0x1e340b687ea8263 0x6de3a1839e8273 0x7361f5847908d5) (w 0xa420e7c2570e05 0x64426d424f9416 0x2f605e84048323 0x9765bb82271669))) (q (q (w 0x1ea132c901153d 0x193c046407b841e 0x34e07380d2811b 0x292139c5d708f5) (w 0x175c28740a58a9a 0xa663298398851f 0xd0a15bc5d70a45 0x110c18042e58a5a)) (q (w 0xc3e2aa86728603 0x154205bc3ad016d 0xc1c2af4315886e 0xc6632883be862f) (w 0xcda0f9c5e103e5 0xe5c2da431b8bbe 0xcde3268580866b 0xe42027c057009d)))) (q (q (q (w 0x2b640724057887a 0x121c373897c81cb 0xc7c01381ee867f 0xdf42558294863f) (w 0x29f214ac6bb0e9a 0xbec217434183ea 0xf441f8434385f2 0xd1e2a18a78868b)) (q (w 0x258417ac2f50401 0x95c17a436989fa 0x95c1b442f58b96 0xa34187436984f6) (w 0xfa44868a3e851b 0x75c1928826861f 0xe5e31d827a8723 0xe6606e80cd0e75))) (q (q (w 0xbb41cfc2890f6d 0x14ac29688a910ea 0x4dc41f43ad904e 0xeb445888a9005a) (w 0xa2451387b6875b 0xeb42978875077f 0x289a1d6c527104e 0x1a434e43f18a7a)) (q (w 0xff62d5830487eb 0x3643eb818702f6 0xe4444f84370166 0x117e06c8a1f0843) (w 0x1f5c235c0d90261 0x119410f846d88fe 0x22a42a588b110ea 0x1dbc2f385e912ba)))))) (q (q (q (q (q (w 0xe4444f83ff083a 0xe8223cc24d104e 0x175c382857b08e6 0x137c45f81f3043e) (w 0x14e42a188b11152 0x209c21b83e910be 0xe4444f84a1075a 0xe44236889e83e7)) (q (w 0xe8421081308743 0x7cc2f584651282 0x9441ff841d10ea 0x12842ef8649049a) (w 0xe4444f847913de 0x7cc2a583be83e7 0x12fc32141f3904e 0xa0c0f943a18c06))) (q (q (w 0xfc04b41f3904e 0xeb6021824700fe 0x2cc06581870fad 0x176c0898391113e) (w 0xac08941878f6e 0x1edc036824903de 0x61c4ba81f30a9a 0x1edc0f9806d014a)) (q (w 0x23f414a402b93de 0x26f445f832906a6 0x246446688e90602 0xf4c26a871d0e36) (w 0x177c2ed843707d2 0x9ac26a41878942 0x8d443a81f11162 0x10dc1f4841d01da)))) (q (q (q (w 0xac0f98391113e 0x227c32489ef0942 0x7ca015c7b70722 0xd5426840ed9012) (w 0x2464466871d137a 0x9ae25084370dee 0xd4c1ab891d1379 0x10dc1f4826b0806)) (q (w 0xac076426b8942 0x22a40ea88b08057 0x564522819d10ea 0x6760f987b7116a) (w 0x7cc45a823901d9 0x66c07b818681db 0x1e540f887f50c9e 0x11fc3eb818d0306))) (q (q (w 0x217c45a887504d6 0x176c1c8889f086e 0x67445e80ed144e 0x1edc0f9854d0056) (w 0x3b60e381f28057 0x14a445481ab06ed 0x63c43a80ed1162 0x22d40f9812b0f6e)) (q (w 0x227c01581710fea 0x29412481ef0722 0x1edc0c0879500da 0xac1c8889f03e6) (w 0xae14281f30a9a 0x862052c10f0261 0x12842ef843707fa 0x11fc16287d681db))))) (q (q (q (q (w 0x9f416381c501da 0xe4444f80ff1182 0x9440f98afd117a 0x5fc059802b049a) (w 0x2bf439e8391113e 0x3b60f9802b049a 0x1edc4a0845f0e79 0x177c07f825101da)) (q (w 0x93457e88bd0942 0xe4444f802b03e6 0x3b601f827e8057 0x38406f80251251) (w 0x27e43a7829081bf 0xef207fc0e104a2 0x4ae12880dd019a 0x221401580c11125))) (q (q (w 0x150c36a40c181fe 0x260423f84970436 0xfd43eb815b03e2 0x2cc06c839900b2) (w 0xe4444f81170236 0x192451084570cc6 0x22140158893169a 0x155c218405981fe)) (q (w 0x115c098812b1182 0x22140158893169a 0x16602c80c101fe 0x165a060c6d309a5) (w 0xf4c18380550a5e 0x222c14487ab12ae 0x184a07fc4350302 0x5fc1e1415b8be2)))) (q (q (w 0x11f40b58830830f 0x66e1238286831f 0xcfa0cec3250d35 0x9343e08849114e) (w 0x163c0b8859083ab 0x1f60c2807c83e7 0x6160b884a90609 0x260c22480cf0f41)) (w 0x63c12640cf905e 0xc7c19d106a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3136185199805092503558),(2,8412688192242479177875),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(9,6235476935654773530676),(10,521333690152874486443726084411374659248194),(11,1376296),(13,7768700182563646550120300613918744),(15,21270183535851542438757256940415844384),(16,5132036476173130536090726915252366),(20,125355601207437),(21,138546787311701),(22,15504023733),(23,118211795525765),(25,572010483016966175),(26,106390194929469984315351057),(27,119302783664152),(28,139649050722388),(32,62871485144765414771884167),(34,548888),(39,8376892688969767052955846304800777),(40,140753059356825),(41,871548477895258297637496496160),(43,1416257950998119805750919322542443248906108950),(44,138550613057660),(58,21270183535851542438748247541600976928),(61,1207024624592855044),(62,62870636635070421584191621),(65,102762421346446116274118676),(66,139646433230889),(67,62870046294216368882516103),(69,42207532655818064223487422742966444168),(70,139646634565719),(71,14228332628),(72,174243847779070161529230150028392522842137),(76,9335079439123485098071),(81,2596440612436530886939045869641750),(82,119309159571593),(83,15369691349),(84,127008022798489),(85,262473514794756239832910438404),(86,871548477895258300936567914521),(87,1139534965237276850),(88,945843343459516563),(90,38388006855147505152417817),(91,76775349870719781284741294),(94,462803294968578417144156475555498315423750),(95,14227767349),(96,7140037118708706059433119064981536),(97,2048751176628746425861783922286597),(100,15717068780756244143063044),(103,7933000770583138082868),(105,959353042293014580),(107,31133566511758590756855830),(109,17114169513),(111,7969952806079227306117),(114,519972726879302071166366421863002574176317),(117,6383334645262242160775),(118,12751806599),(119,174245343525695836867151463478174633500732),(121,15100879001),(124,123155503644713),(125,127553550385176),(127,37887399692631120809693652312010334225),(128,972895728220299359),(129,125906229502109),(130,9298019300196190748820),(131,1035925232349929606),(132,990910679572848773),(133,876630),(138,65289336770480575704268934),(142,7969808689242353901701),(143,12148048020),(145,10404224882845128286229),(146,116554071703625),(149,109413554921621),(150,9371806272641328963731),(152,1482900),(153,1004404982089474194),(155,1376309),(156,1008893187614048289),(159,16979255381),(160,120411020517535),(162,2542500032358426583181740416766181037637779529),(166,2535556242401824443232662807896093),(167,729141),(168,14430052521),(169,972894630655205523),(171,117659019706454),(172,17114407065),(173,114857213705444253357539388),(174,972863841443676305),(175,1153060607593193646),(176,4686035998007800537158),(179,14496989336),(181,118211795648564),(183,572010482547023901),(188,2072792),(194,2596462902913983667602405120786463),(195,106390195055573522459525145),(197,262474421489161483201370275844),(199,118209580343348),(200,9408852909568585605265),(203,572025878662783007),(204,9371954918371362455710),(205,12483698833),(206,225),(208,17114529961),(210,1153061707239014572),(217,99517413433477),(219,1837528578062327852),(220,7379400274594278998037),(221,2596462895357238023783994054197280),(224,139646433239129),(228,815247201072816281),(230,15385147559110341468186),(231,105015374389413),(234,3651220011893424855772845614710836),(235,1843241),(236,3121495),(237,62871706505693199774892168),(238,315820256432433954840263435291243008016516),(240,21269696696117403557895721817414959177),(241,21270183535849124734682970873263702089),(243,792726454156722311),(248,9298059812248247607377),(249,8080642277167224750113),(252,1639370194458083377),(254,59156568563266547544185103954687098884),(255,954848891298807869),(256,12483674284),(258,1908776),(259,127553617182792),(260,115457138711704185628008527),(261,37480722203628425615786021),(262,2555846082063747991168796903096350),(265,12819341489),(266,59318908937546827281852354479853346822),(267,59489605733910268203474826212166672452),(270,1044962122311327879),(271,31133566511758590756855849),(272,316947712484904400320446332948),(273,85772108308513),(274,117108727029908),(276,102762421323924269040902169),(277,59485508650031222213458178638443257922),(282,15503900841),(288,5152286701149666038394333502251144),(293,314474552969101674194794111049),(294,12080611380),(295,117110136365209),(302,945824880326294207709663911983),(303,574473699433001609407595872390),(304,70126147164364328548991125),(306,11843381721201470308412),(307,2596457942085776020266374077382676),(308,990910679572979859),(310,106390194929469984248340511),(313,13134563722822712729673),(314,19608202276107172244603082199141761049),(315,1144052860663226554),(326,33551454981412405991817260),(327,107598382910852910686052425),(332,17114833077),(346,1139536062601142440),(347,107598235323386772274618404),(349,1153060607593193645),(351,1035925782508404870),(352,8376952117345392167870998744997950),(359,129660873218382780596396061),(360,314474553264177512983009214495),(363,1008889885388103765),(367,140204712517791),(368,316950433342788805929654804505),(369,19275996696640531701773554442528407620),(370,99135717629532080812924953),(372,125904282959896),(374,15369576601),(375,255046177048825345263880806473),(376,2576175540340953888138649257287712),(378,125906095292585),(379,108311694327940),(380,109411205955716),(381,116008275722372),(382,124804368744580),(384,102762974748764479068676169),(386,21270224100671354205007912149505785888),(388,262470492295739760873408970758),(391,2353014556271264705351282738774036),(392,812120101421584147895967621137),(394,316950432568012044034971533332),(395,1032473428561973812063675949092),(396,37783433390982036238041117),(397,316951037953232033437070909465),(399,574468258824028433212132106404),(400,940873120095352198416634126396),(401,77077507516114300250087581),(402,1843369),(410,2515281262251981731508037960089628),(411,314474553264204520835401515040),(415,2576175539735679267542296971943956),(416,138551150108828),(417,972895726811005060),(418,871548476862200095463847829536),(419,15369773271),(420,1035941177416278150),(421,17114652898),(422,1035945575865442438),(424,1148527860974518302),(428,1032480683002357733374919475260),(429,8191322758105445482628),(430,7674633752569565028488),(432,12987070831177568550941),(433,2596440612436530886939045869961247),(434,14295572633),(436,15369486505),(437,98967388930100),(438,123155503644725),(439,1008916273667170389),(440,1035946675981058195),(441,959366238378950809),(443,11544109215),(444,1044931881915957381),(445,15503556767),(446,15053020595190753755202),(447,1144037465621373086),(448,112709740839044),(449,140204712845519),(450,102763306808175503287689289),(451,113809252466820),(453,31241013746371141844342455478259598410942477549572),(454,120406322233476),(455,15089828501747556081668),(456,16913277052),(458,15503909065),(459,141304358756530),(462,114852675792889672658362413),(463,138548666662953),(464,1153061707037786271),(465,86871082541081),(466,21270183501184687682448588200282234940),(467,1135030266232430748),(469,972894631594926228),(470,6383325638612743233671),(472,815235655193903188),(473,527425932573040667241065750621),(475,15717068780757343856017412),(476,1008892084880678937),(477,2576175539736011340464121482543136),(478,109413353537668),(482,63473233261632646361408555423021678636),(483,7379368705414207340568),(484,981897982156111924),(487,9335070436323350954165),(490,103366958029716727928602697),(491,119860794826885),(494,812120101569158100485778120709),(497,8560194582591139094664),(504,15503794329),(512,14056995514745889841246),(514,12544200349672429617172),(517,16980287641),(518,15369674905),(519,76775202274254689955807367),(520,11678351519),(523,70427898945374174726889620),(527,125906229338245),(530,972895731307323527),(531,981902929958609095),(532,1148543264272081077),(533,59489605696771159777096836939048624165),(552,1013428124397019272),(564,3449173),(565,12147990681),(567,107598198429891477224464425),(571,871548477969045275582340005917),(578,14020102025498287898677),(580,1040449724912705683),(584,623989487689469876103349305497),(585,3991994021096221501340137090350087105826308100),(586,115458983390617906465980503),(590,106390084249006641569767455),(595,255046176716743414041964478484),(598,7896021699202881994838),(600,631403825092019367975697416233),(601,7748197419632891469097523026182188),(603,15503605929),(605,1153060607593242805),(606,8228216242956611608628),(610,8265100695865148883040),(611,1376281),(612,4726247128105353543147823689277492),(615,16980287689),(620,118760477499525),(622,102762421305909871135760404),(625,14430150857),(628,1819524075560099884),(629,115153910974974218081640473),(631,972894629648400537),(632,15369691337),(634,21270183520993844115684454984462073888),(638,1859774),(649,118761685328007),(650,7895895594564756512854),(651,9335034403677772824780),(652,972895731307806868),(658,972864940955279495),(664,6678523079537558454333),(667,11693172877610167120034341264119918854024563261465),(669,109962438312008),(671,65894058146376852752597022),(672,12080971928),(674,125907236135081),(675,14020102025498287898684),(684,9372080965826292457557),(685,9371513496330056687701),(686,6936696433977169444957),(688,954875284611965065),(692,4422080338314117699579800034803847),(693,1031441424804364421),(694,85771571437601),(695,17114521801),(698,900803494868099159),(699,15503892681),(705,126035239624313445773123661),(707,127558852821167),(710,16980304025),(715,21269757543345609902387198359876403208),(722,102763306749625409193877529),(737,14093884498193632993367),(738,8412530535465772695652),(753,1148548761964495038),(770,140204578291884),(772,1144052860663316666),(776,9371648634557662142485),(779,63140865368410444705342629295335899156),(781,17181515929),(785,16040476847),(793,14093889002892771967038),(794,13023977846617617973310),(798,15369691289),(818,138549740404761),(822,2535563671855448907461402336337926),(824,9924825742699498405954),(826,1032480683002335215376782622780),(831,12148007060),(832,954875284611965077),(834,8412674663849263308932),(835,17114243244),(836,19275672138467955724088101795205906440),(837,118761685925983),(840,3318043),(841,3350811),(842,118761685950662),(843,316951038064038601418009444383),(844,3547421),(845,1843368),(848,1153061707440578750),(849,3252517),(850,3350821),(853,262463237744553761983627837444),(857,1842030525603495980),(866,3252537),(867,17114325164),(871,3547457),(873,1144031963700273247),(874,9298185943824139460677),(879,3481929),(881,14942340130748496445506),(885,21270183488804078437557643516723036198),(887,1026900988382969956),(888,262470492148165809933201719312),(890,314474552673922235021151223861),(892,38388006981251043833643039),(893,103915996954781),(895,314471832406338143370275766292),(897,105015844151461),(899,316950433490317721422740758557),(903,900800198816596040),(904,684620819028484120),(906,139100905971886),(907,1026918033095172228),(908,954843394345042004),(912,1769673),(916,139100368904325),(917,3449189),(918,3481957),(920,17282053283483569983597810652654387208),(922,3449191),(923,3481959),(925,1134987379439861884),(926,17047134356),(927,103367843513964111937658905),(930,1035941177416278183),(932,1143994578694602878),(933,1482918),(935,17114218668),(937,963850593599782998),(938,1035908187637710950),(939,684627416702812184),(940,1008886589873487968),(941,810728206269186100),(942,657604719426961424),(943,8412530547011919970436),(945,21269757543345609902387198360010915872),(946,959366238379032733),(951,2097381),(952,8412530547011919970441),(956,1148557008502694056),(960,2072805),(974,8458396230614276645553104921206852),(975,314474552895283167754157989920),(977,574473094970082794893888102536),(994,815237302916988956),(1005,1135026966690889852),(1006,1153061706232479903),(1008,871548175663803397279274237977),(1009,711649014467035166),(1020,1153060607123431581),(1023,2072745),(1033,7261830582517546880698291272876038),(1034,8486403092793753395252),(1042,140754602934444),(1046,9371972920119111884869),(1058,1153061709319610556),(1060,98966516506685),(1062,116009819324548),(1066,117110136406173),(1070,6567833611745679736967),(1072,7047444454062500708488),(1081,1153061707239039124),(1089,846786653429897554816993058823),(1096,107598678058758090038738980),(1102,11745435807),(1111,9408699764637844086932),(1117,8264848494286016135264),(1119,103366958043230825345597513),(1120,1556661),(1121,115457138711705835902058558),(1124,14093889002891698135102),(1125,3416421),(1126,3383639),(1128,3416445),(1130,106692426510490925729153116),(1132,2596457951153199336783898911285280),(1133,86871083065377),(1138,102762974726247580644745236),(1139,17114603735),(1140,3383679),(1141,21270224108100204141402147512174231612),(1142,115154907256800529340940350),(1143,2596462903820604222816333502840863),(1145,108203214782563847118823494),(1146,977380080823631924),(1147,119302649348120),(1151,125906699329705),(1156,86871619936289),(1157,115759370031484459931009056),(1160,17114120351),(1161,2089176),(1162,12819202207),(1163,17114218655),(1164,3416405),(1167,21270041497080665636292930020198367264),(1168,1044962122311188649),(1169,3514721),(1170,15503630505),(1172,116010624778388),(1176,689132662241525788),(1177,5940558740998611959838),(1178,15369699497),(1180,262470492037476332793191841836),(1181,11946762375),(1182,1071984270166999137),(1183,981897982155915292),(1185,990910129817165977),(1188,6678405983748827086872),(1189,1556627),(1193,574473094970082794893887996036),(1194,959382182505652377),(1195,119307279974472),(1197,17114529993),(1198,2097383),(1199,139100368904340),(1201,8458230324885248585012813404741700),(1202,21270000932260853722454807573319385108),(1203,3514709),(1204,9297843613625530097688),(1206,3383655),(1207,2941285),(1209,12148088967),(1212,761195758468890769),(1213,3121509),(1215,1071984268623085677),(1221,7822320290747717984280),(1222,11946811551),(1223,118757524570133),(1224,7969898751339095335045),(1228,8412616116498780954676),(1229,15571001545),(1233,17114661080),(1234,3449175),(1236,3449161),(1237,981897982155882520),(1238,21269757543345609902387198360010620936),(1239,21269757543346214365297005674597974024),(1242,1892577),(1244,139650795937950),(1247,9371648620262064889941),(1249,3514697),(1250,102762421323925919114084425),(1252,3121493),(1254,63145226135999178799854289615189409812),(1255,12544222866020157857817),(1261,12617949348),(1269,114852675792886372512718908),(1272,21270000932259644685932203904264806420),(1273,2924873),(1276,99517749108884),(1277,15571017941),(1278,11544084639),(1279,2072808),(1283,1482815),(1284,117659019165721),(1285,17114243231),(1287,7674624745369370738828),(1288,9371909852130196578344),(1289,117108659953811),(1290,954848893111279751),(1291,46246430547039911959314453),(1293,117659019165749),(1296,15571017881),(1297,141301472264276),(1298,15571001497),(1299,15570903193),(1301,972864941223780500),(1302,314470321470415540720478142508),(1307,15369699529),(1309,1843413),(1310,64079746868077093224218708),(1311,103366958002694580072947734),(1312,13356122247),(1314,2089189),(1316,1843401),(1318,122060489285830),(1321,126457998540934),(1322,972869339471618183),(1324,15571099864),(1325,1876184),(1330,1458215),(1333,103065649051647038205034588),(1334,968391031027835033),(1336,972875386315767943),(1337,15503605895),(1338,14093889002893577216031),(1339,1144039661825753246),(1340,15571099863),(1341,940873120095352198416231268381),(1344,1482927),(1346,17114833112),(1348,516135),(1351,15975456862673662509088),(1354,114852675792889672658288685),(1356,13208332683068834390054),(1359,14020097521899197399100),(1360,1843353),(1362,6494006103054195196039),(1365,2596462901704283057712883156107296),(1369,115457138711705835902189630),(1372,1135033560404377661),(1373,1135017067729715261),(1374,15571017929),(1375,8117540287063797440645),(1381,972895730905170079),(1382,14020102025498824769595),(1383,1892568),(1385,107598678076773038438522948),(1390,815249400700018821),(1395,76170185763930494244798588),(1397,118761685827679),(1399,13490266265),(1401,269902968788186869195566759980),(1406,2089129),(1412,14899929301),(1413,68916741670855888258367620),(1416,2576175539736011340464119670374431),(1417,122408425186410819356295234),(1418,119688342092277903713206338),(1422,9445804952206936891567),(1423,174245675893542010698222668063445778432020),(1426,959366236432547868),(1428,15436906723),(1431,21270000932261458332952081026183856148),(1434,115457138711705835902189662),(1438,2089192),(1439,1745097),(1442,102762421323925919113617413),(1445,1157563659545428159),(1446,17181630617),(1448,139100368904345),(1460,2596462899286431431994423353262112),(1462,17114579103),(1463,118761685827750),(1464,17181614233),(1466,1360019),(1467,115457138711705834291388478),(1468,21270041497080665636292930020198055958),(1472,87971198992405),(1473,1769641),(1476,8458066897759923964227587458506773),(1482,15503892633)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753261 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24cc0c2c2cd0309 0x7442ee8a7114aa 0x9ec11685391072 0x28845b7842f0b9a) (w 0x63c0ce88350ca2 0x93442085f31706 0x20d418c87c10a82 0x17cc24b8b83033a)) (q (w 0x21040b588310ba6 0x152c5104219849a 0x86406784450f42 0x67441a816b1062) (w 0x17341cb85e88433 0x2cba10cc219085e 0x1a441f581cd0246 0xa8415584e9145a))) (q (q (w 0xc6418282f10e3a 0x17cc32884d3003e 0x50a091c5dd0ba6 0x4a40658147075e) (w 0x21240c189910eb6 0x230a0a3c24d053a 0x25b447485111512 0xcf40a38a9f0ec2)) (q (w 0x137c2958123019e 0x1944415883b0bba 0x2e0c408818f106a 0x174c10c8327092e) (w 0x934420816b1062 0xdfc0a5839302ce 0x3220a3c913033a 0x68c1af83ed009a)))) (q (q (q (w 0xc5c4d489c50106 0xc6438e871f1232 0x33c4cc852f09a6 0x67441a8651105e) (w 0x139412685d3031e 0x23cc2b28a2c809b 0x1cd45668a950c1e 0x230c3b9877511a2)) (q (w 0x12f423387df059a 0x17742958147084e 0x20ac026833b1072 0x63c0ce88350ca2) (w 0xc9c24b8b831022 0x20c42e985f30432 0x934489884102d6 0x452026c16701fa))) (q (q (w 0x50a037c33d00de 0x4a40658675053a 0x18c1af875b0db6 0x20d432881150092) (w 0x104193824d033a 0x20bc06789990a5e 0x1f041f0808100de 0x5ec1e484cb0f06)) (q (w 0x1340b181f30302 0x63c0ce883509ca 0x8641e08b831022 0x59c489816b1062) (w 0x10452d88368083 0x17345208a528083 0x2e0c29c842d0862 0x2042020c5eb0082))))) (q (q (q (q (w 0x20ba026c2891706 0x60c112406f8e42 0x20e400a8a750fbe 0x20ac41d85f3172a) (w 0x10f43e0824d0ca2 0x20d4020883300de 0x1e844988831033a 0x195c5b840c9809a)) (q (w 0x20c406488410197 0x1322026c04d0f42 0x13423e85eb0a4e 0x104419824d1076) (w 0x296c41b819d106a 0x3262e883ba809b 0x150c32b88371082 0x10441985eb0bd2))) (q (q (w 0x13424182ad02f6 0x10f40ce8835049a 0x67441a80411066 0x12c4417404180de) (w 0x20c423e84571066 0x20d4126804108ba 0x741db404d833a 0x269447284030846)) (q (w 0x12cc3b987751232 0xcb43ef837b0406 0x6141978329102a 0x177c25081610632) (w 0x20bc21a86510be6 0x93423e85d301fa 0x20c41f4819d106a 0x10422b883308ba)))) (q (q (q (w 0x13457e8810803b 0x204200ec01d1082 0x1363d08289046a 0x271420186b3036d) (w 0x2cd431985b30596 0x2464474893d0af2 0x1c6c15082ab0a72 0x2b43cf801f0e3a)) (q (w 0x10421a86511076 0x174c0ce883502fe 0x1be12685f31062 0x1d6a056c71d0689) (w 0xddc5ba824506f2 0x8742a08539038e 0x1bc25487df0a72 0x1e84020844b031e))) (q (q (w 0x20bc420819d106a 0x1502037c34b009a 0x7403785cb096e 0x75403e884c80df) (w 0x10421a83e707f6 0x18241c4834880fb 0x1e0c03e85cf0866 0xf2c1e981f7048a)) (q (w 0x1504048893b06ee 0x14a42e88b290c16 0xffc23289990c56 0x20bc00e87a102fe) (w 0x11f40c287df106e 0x10d403788390bba 0x93432885f30082 0x2b203ec19d106a)))))) (q (q (q (q (q (w 0x125c03e40918b06 0x11f40c280910246 0x10d4328882b1076 0x1e840bf882f0082) (w 0x20dc0ce8835003a 0x20e42ee824d0be6 0x5424a407d80de 0x20c40b588330942)) (q (w 0x1944415883b00fa 0x10d4126819d106a 0x1bc41c882f0082 0xcac3b1407d906e) (w 0x25b411540ad879a 0x8540fe40cf8db2 0xb941af83dd0096 0x137c2e8882b019e))) (q (q (w 0x10d40bf8529015a 0x20d412686510082 0x159417140cf833a 0x247a08ac5d107a2) (w 0x33a091c49907de 0x2b408a837d0d4a 0x14a426f882b1076 0x10d40bf85e10246)) (q (w 0x20d412686510082 0x13c38d40cf833a 0x127c1e684d3135a 0x1502027c52909be) (w 0x210400e812995fa 0x12c48c80bc8287 0x19440c385970e3a 0x1f40a1414782fe)))) (q (q (q (w 0xd7c4f981fc80fb 0xdf402583310d4a 0x20ec5a28385017a 0x24426f85d11056) (w 0x10d40bf8529015a 0x20d412686510082 0x1774286404b833a 0x15e40f48841037e)) (q (w 0x67c2d385a10cae 0x1cb456984ed0ac6 0x12c37b86fd12da 0xa24408854d0492) (w 0x51c1e583d30f06 0x20c44cc8091015a 0x194441d844b031e 0x1e840bf8041086a))) (q (q (w 0x17440ce8835003a 0x20dc29484df049a 0x12e0378839105e 0xeec250801501c9) (w 0x13c09180cf017b 0x5fc328882b1076 0x14a408a85e10ba2 0x20d4020843509be)) (q (w 0x2b4a067c24d033a 0xf142b3839d12f6 0x19442f984a1002a 0x2102072c5290ba2) (w 0x11d407281298252 0x20ac41d8115019e 0x1e840208435049a 0x137c0ce8835003a))))) (q (q (q (q (w 0x205441788370a52 0x1bc41c804b1066 0xe2c0ec839c819f 0x128400a824b078a) (w 0x34c01881430be6 0x11d424184190f82 0x1944415883b08e2 0x9342e88435106a)) (q (w 0x173403788390a52 0x12c232883300fa 0xbfc00e8041033a 0x20dc067830b0606) (w 0x194405e4015905e 0x4a42f085d102fe 0x20ec00a804f0246 0x10d412686511056))) (q (q (w 0x743d0817f0082 0x178440a819d106a 0x1bc41c804b1066 0x20bc41b80cf0606) (w 0x1d6c50987c0802b 0xc7418281c50906 0xbd42a282c704fa 0x194444e837706d2)) (q (w 0x10421a819d106a 0x20d4250824d0be6 0x120c02b404b833a 0x12c3ef80f1030a) (w 0x291442085f30a82 0x20542f0846507fe 0x1944415883b083a 0x20bc0208435049a)))) (q (q (q (w 0x20d400e87a102fe 0x540378839033a 0x91405b831e8097 0x22741bb81ab0a8a) (w 0x17740c287df0a92 0x10d432888410be6 0x1bc41c819d106a 0x20cc225818f002a)) (q (w 0x2bf412680410096 0xbc200ac01d0a82 0x178425081610a06 0x4c21a817f06d6) (w 0x118c3d082891022 0x23d40ce8835049a 0x542298833069e 0x13200ec83b0082))) (q (q (w 0x10400a845308c6 0x2dda00ac01d1072 0x20404e401d858e 0x12e27f888a8083) (w 0x2212026c0d515cd 0x9441b9404f88fe 0x224c015888480af 0x1f623e840680df)) (q (w 0x2062f9864b11d5 0x27632584a10629 0xa8c113803d0d55 0x2e40638305055e) (w 0x17cc1dd82f116f2 0x128404e85df0376 0x11f41f485db0c96 0x9a408482fa817b))))))) (q (q (q (q (q (q (w 0x1643db40cf882a 0x396503830481a7 0x3c623e84830f91 0x1ba08ac1370029) (w 0x4a62f58a2508ae 0x14d42c382f5096d 0xa1400a414389c2 0x59e04787a8828f)) (q (w 0xb400a8143026d 0x4a609487b6805b 0x227a0a1c4491315 0x4fc444416b8722) (w 0x4960928866831f 0x47a0d1c2ab0d65 0x110c0f041b7833e 0x8d4054836c8377))) (q (q (w 0x3e2054c283103a 0x33407c41cd81ba 0x4c453981cd0eb2 0x54492881d04a2) (w 0x49443c40a98152 0x174c2e8887c824b 0x2a64da80a8839b 0x6ee1f484a10375)) (q (w 0xbe20eac0e70261 0x248410e859506f2 0x25740548539127a 0x172c25b41d996ea) (w 0x78611a81d983b2 0x170c12e828d0c25 0x259c474876b16ee 0x78c4e285670dee)))) (q (q (q (w 0x177c0dd83e9079a 0x11f42f985d10942 0x14e451041bb8886 0x94411a811483c7) (w 0x542568130822b 0x29cc0f181c7026e 0x4560f1811504fa 0x7ce3d582351411)) (q (w 0x16f405981b709d9 0x11a439589c50106 0x29cc38886130ece 0x14bc144854104a2) (w 0x2a423e895d0c92 0x17cc00b83070ba6 0x7660e381d8836f 0x7de40f82890f5d))) (q (q (w 0x7dc1ff8143036d 0x2a408a81f303b2 0x7cc0ec853b005a 0x27ec40c4115822a) (w 0x50e08a85390512 0x14e40a189fb02cd 0x7820a1c157022a 0x2e540474157838e)) (q (w 0x45608a81570286 0x197444981e3073d 0x24940a3414392ba 0x78c3db8143104e) (w 0x257432e81151126 0x45420e8234822b 0x14e409486650287 0x4da0a3c95d0cba))))) (q (q (q (q (w 0x75423241438286 0x14e42f580a9099a 0xc643e3846b02af 0x1074016886d0ba2) (w 0x17cc08a80a90942 0x542f58435028e 0x4c20dbc5390286 0x6ec18c87cf0b8a)) (q (w 0x2e5453981670ba6 0x1924016850101fa 0x2a408a84a112ba 0x10d412881470be6) (w 0x14e40a180150bd6 0x29cc59241b7836e 0x3920ddc2510262 0x55c11181bb0906))) (q (q (w 0x17ac21a81b708ca 0x51c2f98143002a 0x45420e84a10bbe 0x192405484cd0a72) (w 0xa243d540e592ba 0x50e2508a11022b 0x50c18c85a90609 0x120c11a88c1058e)) (q (w 0x195c32480a902f6 0x3942bb806f0be6 0x28f20a3c95d0cba 0x2c7c0abc7c901c6) (w 0xb1c059894902fe 0x23040988a730286 0x195c32480a9046a 0x17ac21a814704a2)))) (q (q (q (w 0x1bc0e683f10a72 0x15dc4ae865d072a 0x20a1c02d01ca 0x10dc2038423007a) (w 0x65c2ef83e902c2 0x81c3d5403d88fa 0x51c250803c828f 0x1d843b388cd08d2)) (q (w 0x2fc23e82850c26 0x1bc2f981cd0552 0x2fe0a88136807b 0xf40a1801501ca) (w 0x19240548539005a 0x3941a7895d0cba 0x14e44cd8143002a 0x2494414403d81ca))) (q (q (w 0xf41428289002a 0x1d22072c95d0cae 0x4c456e8a73019a 0xdec09b801504a2) (w 0x1c7413687f7046a 0x156c1f489c51232 0x118c047889510ee 0x7043248b9503c6)) (q (w 0xf401688ab0152 0x23e4ae8acf0cae 0x1ee2054c2890f71 0x195c01e808f01ca) (w 0x10dc03e403d92ba 0x4fc01585d307d2 0x3962e980ee811f 0x52077c18f10f5)))))) (q (q (q (q (q (w 0x17cc0c2414384de 0x258c14e8358828f 0x5ec4f8415188fa 0x3a40848928831f) (w 0xab43e541b7957e 0x111422488668377 0x116c2258868838f 0x219c229887883ab)) (q (w 0x18d426941d583aa 0x10dc23e840283b3 0xa5c30441e187d2 0x7ce277801483c7) (w 0x2b2a0fbc3b30029 0x39c00a42078672 0x162c58e864081cf 0x48e23a8122842b))) (q (q (w 0x5206cc0d90029 0x17740a342199182 0x86e32b8872828f 0x1d7a10ec2550029) (w 0x6dc49485eb09e6 0x89620a85cd0836 0x89e2fa8475003d 0x1f7211ac9190601)) (q (w 0xb741d042398cae 0x24fc15687da8497 0x1c043b689cc849b 0x1a6409e42558ba6) (w 0x5212ec48704aa 0x69c00a42698572 0x9ae1388014834f 0x520d9c1b30029)))) (q (q (q (w 0x38c00a40e181c2 0x346068801481c7 0x52066c0cd0029 0x37400a40d581aa) (w 0x3a6074801481bb 0x520d6c1ad0029 0x94c00a425184a2 0x9be159801484a7)) (q (w 0x520d7c1af0029 0x96c16141b5836a 0x9c615e801484b7 0x52143c95f0029) (w 0x19fc00a428d93b6 0xa5639480148523 0x5214bc6fb0029 0x282c00a411f823e))) (q (q (w 0xaae53680148547 0x52157c9f90029 0x1c5400a4105820a 0xae639e80148567) (w 0x5215ec6870029 0x47400a42c39502 0xb164b18014823b 0x52171c7710029)) (q (w 0x10a400a4005800a 0xbc63b2801485cb 0x5217acb250029 0x1de400a42f994ee) (w 0xc0e20780148603 0x52081c1030029 0xdcc00a430b8762 0xc7e4a18014863b))))) (q (q (q (q (w 0x52194c8550029 0x1fe400a42bb8576 0xcbe34280148657 0x52198c41f0029) (w 0x1d2c00a433996a2 0xcf64a480148677 0x521a2c8ff0029 0x1f1400a4349915e)) (q (w 0x7260e480148697 0x5215ac2b50029 0x57c00a43538976 0xd56298801482bf) (w 0x5214cc2990029 0x25cc00a435792aa 0x54e0a9801486bf 0x521b4c3cf0029))) (q (q (w 0x93c00a41318262 0xdae2b58014849f 0x5202cc0590029 0x4ac00a40a5814a) (w 0x37e06f80148257 0x5202bc0570029 0x12b400a40d381a6 0x136026801486e7)) (q (w 0x520abc1570029 0x54400a40cf819e 0x6de0db801482a3 0x5210dc21b0029) (w 0xf443f4015844a 0x46c02f8372844b 0x19b42044377822e 0xdee059897886f3)))) (q (q (q (w 0xe1600580070a7d 0xe2621d83e90b49 0x185a0d1c2a10345 0xa862e88ad312f6) (w 0xe2e2d785b90631 0x29ea015c13f0055 0x9aa09fc5d30562 0x99417542b18166)) (q (w 0xe461fb8b0a84cb 0x1e2a1c9caef10d1 0x11a401a808306f6 0x1fa433a87670e3a) (w 0x11f422183070c26 0x225443c85f3032e 0x17641c981a106ca 0x222432889351116))) (q (q (w 0x224a0d0c2a91542 0x6860d083658ffe 0x7bc328819f04cd 0x1ffc2a682491126) (w 0x31623f82a7018a 0x11f40cf8b8104cd 0x224c0f786510552 0x6343ff854d0492)) (q (w 0xdc03680c50f96 0x22240d0843501fa 0x11f41b240c59542 0x2a8444480fd006e) (w 0xbfc02542a78342 0x1c7448c8675138a 0x13d401a85b90ac6 0x176c32882a900ea)))))))) (q (q (q (q (q (q (q (w 0x15240d583d30302 0x246406d89c51116 0x16e42f9871d112a 0x19441548075006a) (w 0x10d415387ff1126 0x3f40d080370bb6 0x3143c583d30302 0x12e55088890726)) (q (w 0x4c4128893b06e5 0x1cb4448404b8096 0x6340b787ca818b 0x1cbc4e183110f16) (w 0x222c18382b908de 0xdc4ab810d0a4e 0x5e44ff8781086a 0x222401e888d01fa))) (q (q (w 0x18ac025881b1542 0x21a44ab895a81b7 0x225450d829882df 0x36e025889301b6) (w 0x94408682af0e9d 0x12c32b8a1b0bd2 0x6360258a1a821b 0x68621a849d006d)) (q (w 0x6842f5854305f1 0xb3446187771246 0x52c369804b01fa 0x192c01e888d0bba) (w 0x2a84444810d112a 0x86206dc18d01b6 0x177409b8337058e 0xf4446810d112a)))) (q (q (q (w 0x6243c5823b02c6 0x60c0dd804b1036 0x992086c0db0fd2 0x86443c82c70ba6) (w 0x8ec0b18137049e 0x12c40d81890f16 0x1f2c24186510376 0x1fa455088890306)) (q (w 0x2db444a413781b6 0x125c06d87e9026e 0x11bc159410d821a 0xc4436d88cb0f3a) (w 0x222c21a8037060e 0xb7c0b78a850a4e 0x193c44a89ff0f02 0x222401e888d01fa))) (q (q (w 0x1e2c025881b1542 0x224c06d87e90312 0x11fc07f4137821a 0x3f40bc816f806e) (w 0x60c3e58aa11112 0x1e2c09b810d1126 0x206c06d87e90312 0x43444987810096)) (q (w 0x4360bc889281b7 0x20c09bc19f0561 0x6862218919062e 0xd7401482b30519) (w 0x134c1e586d30142 0x2940d0871d09ae 0x5bc3c5819b04a2 0x110c06d817b08fe))))) (q (q (q (q (w 0x206c2968b7110f2 0xad4445803d111a 0x2a84444864f0096 0x21a407e8781112a) (w 0x28632e818d0c36 0x1f2a132c18d0671 0x224c08682650142 0x12c44987810602)) (q (w 0xdc00a40a1831a 0x120c23e893110f2 0x2a8444480fd08e2 0xdc0f940158096) (w 0x43606d80fd10f2 0x145208bc0db022d 0x56a0f9c2e3043a 0x218439686410ed2))) (q (q (w 0xa7414b88910b16 0x9ac0a1819f0052 0xc1c3c581f304a2 0x195c522888b01fe) (w 0x14b400a865101b6 0xf4446804b1036 0x174c5508889022e 0x63406c80a1021a)) (q (w 0x50c4c6829681ff 0x540a387e901b2 0x22343288443031a 0x9445508889007a) (w 0x63408680ff112a 0x63412840ff8142 0x27c021833a821b 0x69410d824706e6)))) (q (q (q (w 0x135c24b83cb014a 0x6843c5871d06c2 0x222c43c843502de 0x195c5228b710bd2) (w 0x5432880db01fa 0x12c40d852d031a 0x5ec050803d111a 0x2a8444480ff0f96)) (q (w 0x4dc15b409f821a 0x47419740a58106 0x1cac0528879006e 0x174454f876708d2) (w 0x222407e888b09be 0x63400a80db1542 0x2234025881b0a5a 0x25c3c540a5807a))) (q (q (w 0x1dc54782370476 0xdc12a825d0086 0x2cc0878373086a 0xb1c08285eb04fa) (w 0x3f405282190a86 0x182c06d804b1036 0x6ec0c680150ca2 0x3fc3e5817b0142)) (q (w 0x22540868aa11112 0x255c1bb4015813e 0x63406d801510d2 0x15c40da84fe802b) (w 0x1de32d86a08097 0xcfa04bc44b02f1 0x9cc452409f8ba6 0x38409840a190e2)))))) (q (q (q (q (q (w 0x14a406286fc814b 0x3162eb8083060e 0x28da06dc0230a31 0x5a07fc7a711ee) (w 0x17d4190410d868a 0x476149825a822f 0x1be209bc529051d 0x13c3eb415b88e2)) (q (w 0x5408a404f81e2 0x5be3ff8016822b 0x7bc00b418d822a 0x6960d780168343) (w 0x6be066821d04d5 0x110c18383d312c9 0x94c14d41f38bae 0x7860f0802a8437))) (q (q (w 0xc1210ec935002d 0x1bfa11dc5f30c96 0x91e01585d301e2 0x5a02ec05d002d) (w 0xf41b840f381e6 0x1a5212dc45704a7 0x7ac00b4265877a 0x120c0ba807483d7)) (q (w 0x9ae01e888c82eb 0xd2c139c0d90261 0xa8c484428f8c56 0xa3e0bd8171051e) (w 0x26ac020c3df0081 0x8bc2f184b50972 0xa0408381d10462 0xb6c15f429b84a2)))) (q (q (q (w 0xa6e3cc82510536 0x1fc146821110b9 0x84612886c704d2 0x1dc1f281db0015) (w 0x1814100821b025e 0x10c0e58297075a 0xa6c1088281007e 0x1eb40b1879904a2)) (q (w 0x5b43bd8165051e 0x86203bc2a30f36 0x4be3cc833d0692 0x1b1c12181a703cd) (w 0x4bc0e2805b04f2 0x5940b6877b00ee 0x1de12882a30f36 0x1f3400984510f95))) (q (q (w 0x1fa2097c7c90fa6 0x1fc43f3801308a2 0x149c09781650fd6 0x69c0f7831d0392) (w 0x58c12881f50486 0xa8c14782bd00da 0x19c089412f80ee 0x1f8a0e5c16301ba)) (q (w 0x4c20b6c75d02da 0xa8c0e5816d019a 0x4be03b812f06be 0xcec0e8846114a9) (w 0x58c0b287eb0586 0x4bc03b82a3051e 0x36423087cc82db 0x74401f8a550226))))) (q (q (q (q (w 0x4bc0b682c30676 0x1de0b1828f00ee 0x5cc0b482a30f75 0x1041c2412f80ee) (w 0x8c42f184b50972 0x74408382db045e 0x58c13e82510646 0x94409783230746)) (q (w 0x283a020c07702d2 0x123c00583d90112 0x642044c07f0916 0x1fc04481490266) (w 0xc8c36382d504d2 0x10410c800904a2 0x58c12883230746 0x1f8a020c12f00ee))) (q (q (w 0xd240e281b301a2 0x86448b827d057a 0x5a4128812f0082 0xa8c3f5404180ee) (w 0x1dc0b4817f0082 0x1fac0b487ac8083 0x5ec00740779212 0x5c43dd400f8eb2)) (q (w 0xee43d6408982f6 0xf402041078446 0x27e156809e8083 0x245410c412f87d2) (w 0x4e646d81388267 0x15b43c681770f99 0x18c01282c30392 0x2a840b180dd0226)))) (q (q (q (w 0x37602082b880c7 0x3bc444812f00b1 0x10d422b814990f6 0x384066800f0a4a) (w 0x5dc3c680dd0166 0x1fac45082730f9a 0x3760318aa10082 0x1f2c1e3832d048d)) (q (w 0x14943e8845708c6 0x15b43ec800f14e6 0x38406689310112 0x10412880b301b2) (w 0x5ec0318aa101fa 0x3e02080dd0572 0x18e12882c305e1 0x5c43e680d90571))) (q (q (w 0x104550800f02ca 0x21e01f8086801f 0x2263bd817f0f19 0x3360be81810f59) (w 0x1d6414687031549 0x38c068829700fe 0x9f4161891505a6 0x37612882190572)) (q (w 0x3ac55287170519 0xcf414b810300fe 0x9f4161891501c6 0x3740bf82190572) (w 0x4d4020816304a2 0x3c066808900ee 0x129c524878680ef 0xc0c3c583e90876))))))) (q (q (q (q (q (q (w 0xa343c781c5033e 0xa5c08187890eba 0x2cc07180e701a2 0x1e4413e82c3122a) (w 0xe8c01e82190572 0x1dc020825102fa 0xcf40e2869a81bb 0x94406e82b904fa)) (q (w 0x1dc09a800f0082 0xbe4014808681bb 0x1984192876f03a2 0xb0c14b828d07ca) (w 0x58c128803d04fa 0xa606e80770082 0x10415c8a3b1429 0x1060078029020e))) (q (q (w 0x9f4161832503a1 0x104083803d04a2 0x131a007c00f0052 0x1cea014c7f50ffe) (w 0x1e0404c40418816 0x1de39d845b0ffe 0xbf403b83690825 0xa1439d82fb05ee)) (q (w 0x1cea020c0410eae 0x1060208753012e 0x1d5a03bc54f002d 0xa243ab4087850a) (w 0x5c32e8b4d012f 0xe3402085170ffe 0x10639d83870702 0x55a04cc1c71315)))) (q (q (q (w 0x115410340dd85ea 0x41e1c4802a81d7 0xaa044c0cd0111 0x27401540cd82c2) (w 0x45e2e98116813b 0xaa0abc7070055 0xc5401541618dea 0x5b6170802a82d3)) (q (w 0x1f20b9c651030d 0x534015407d8ba6 0x5de1548354829b 0x2420bec439061d) (w 0x193c0c240918886 0x61e2a98af2830b 0xaa0a3c651028d 0x2f401541918dd6))) (q (q (w 0xfa421b82ce817b 0x17cc325813f0ed6 0x18345c4413f8056 0x137c2f080d7026e) (w 0x1b7c21580170026 0x139405087090e6e 0x232c448817d069e 0xfa421c8a3f0e0a)) (q (w 0xc1c01585d30a52 0x28612280168027 0x5a06bc1a9002d 0x152400b417d834e) (w 0x6a61248016834f 0x5a0d9c23f002d 0x1c400b406d80da 0x1ce039801680e3))))) (q (q (q (q (w 0x5a033c067002d 0x16c00b406580ca 0x186030801680b7 0x5a0d6c1ad002d) (w 0x70c00b41c783ca 0x6ae0d580168387 0x5a0d8c1b1002d 0x77c00b406b80d6)) (q (w 0x7160e280168393 0x5a0e5c1e9002d 0x74c0e8401783da 0x6f60e981bc83a3) (w 0xf8a0e9c1a509f5 0xada038c07700e2 0x76e26f8a9912de 0x179a0efc46312a5))) (q (q (w 0x93406441e5840a 0x94417881f70dde 0x10430582f7034a 0xe1c1c6838105f6) (w 0x10fc0bf81c3050a 0x198432b87590e92 0x8144fd875303ca 0x74e0d381d28193)) (q (w 0x1d220f3c2050bd5 0x1c3c19680cd167a 0x79c22b84630ea6 0x3cc3ac84910e32) (w 0x10430582f7040a 0xe341c082fb0eaa 0x291437741e9807a 0x11f4066821f0e92)))) (q (q (q (w 0x1d643878719065a 0x1184231845d0ea6 0xf43aa804108ae 0x7be2f581ed83d2) (w 0x1d620f6c1ed0685 0x1d4c10f8aa108fa 0x1041ab871903da 0xf417d875505ee)) (q (w 0x1c3c2a186ef03d2 0x7a414181ef0a96 0x27ea043c08703d3 0x299413a41ed840a) (w 0x9443b786ef060e 0x1d5c21d85e1010e 0x1c3c196866103d2 0x79401e87551492))) (q (q (w 0x11940f341ef8cc2 0xffc20e81e9069e 0x296c37741e783de 0xd3c23281e7043e) (w 0x107401e875503d2 0x7bc3ac847d07fe 0xa740a141e78082 0x1d2404e83bb0166)) (q (w 0x174c0438251167a 0x152c020847d0876 0x1d640f3817f0e1e 0x79e0f4875703de) (w 0x1d5c2f382890409 0x74406441ef83d2 0x78c13c81fb051a 0xe342e78b4b0c12)))))) (q (q (q (q (q (w 0x9440f7865705f6 0x182c17e81e70e32 0xf40f487570082 0x125c1ad40c9810e) (w 0xc1c0a8871d0fc2 0x1c3c29485e70c92 0x1bbc01e875508a6 0x10d417b82fd03a6)) (q (w 0x1d244fd87190bd6 0x1d640bf8041167a 0x1d4c043820514f2 0xbec0f487570192) (w 0x1040f480968083 0x10204bcb750083 0x2840d040c9838a 0x2840d9820083a7))) (q (q (w 0x78e23e84848367 0x19c02e81c7012d 0x121c18382a0812f 0x79e21a8912838f) (w 0x17341fb8a710081 0x7be1028a2483d3 0x6ca0fbc0770bd5 0x7ee13e801704ae)) (q (w 0x38402b81e9082d 0x56c44441e98bd6 0x5dc3f5802f0212 0xffc127805703d2) (w 0x9440f388a1086a 0x26e42b481948213 0x10c41fc815506fe 0x36409581d1085e)))) (q (q (q (w 0x46c10c82c30676 0x21ec1b788890232 0x227c44b85d10212 0x152c2a1859b0b32) (w 0x17ac2f48179040a 0x79c21a803d029e 0x3a4017811e829f 0x150c0028265005f)) (q (w 0x111c43d85eb04a2 0x10d443584411112 0x10d439041558f5a 0x1eb4142814f02aa) (w 0x9c06d414f829e 0x13141b68152804f 0x14640a780270eb2 0x94c34a8367086a))) (q (q (w 0x53c01384250eb2 0x10d42894027886a 0xa0c08f40db829e 0x104012802300ce) (w 0x8e06d814f04b6 0x2dd413d822d03a1 0x1d64244802584b2 0x53c011807300d2)) (q (w 0x7dc07c802381b6 0x8c3d6844710d6 0x8e013887b086a 0x9e14482ed0f59) (w 0x9c1b7840d10f5 0x1eb401188971112 0x102c07740278512 0x36e14487ad0046))))) (q (q (q (q (w 0x17c03480250eb1 0xa0c084405f807a 0x53c02f836f10f6 0xa243d680231112) (w 0x9c06d889f0ba2 0x21ec2628390804f 0x1cc033875906de 0x22240a7843500ba)) (q (w 0x21aa02fc0270046 0x10d43d6844103ee 0x8e01380231112 0x9c011821d00bd) (w 0x1cc443d4023886a 0x25c13e8a25037e 0x174033875904b2 0x14a419680230092))) (q (q (w 0x7aa013c03d1132 0x25b454c81bf040a 0x129c26e819f0dee 0x8c1f481190166) (w 0x225c013803d1132 0x7bc43d4049843a 0x5243e640498092 0x17e01180b301b2)) (q (w 0x1572024c04910d5 0x26e409688ef023a 0x70c1638a451142 0x53413e827b0f9a) (w 0x1b43ac813904b2 0xf444c811100ba 0x174c20e80ef10d6 0xaa40d385e70c92)))) (q (q (q (w 0x21ec01587eb0262 0x252a034c04908ba 0x7141758759058e 0x6840f58163046e) (w 0x179c32480690226 0xac09882a9034e 0x1a6024845d10f6 0x12bc18483790ce9)) (q (w 0x28fc1ea811701ea 0x233448c88d11106 0xaa403486c90d96 0x8c44d884f0262) (w 0x21ac01e88990bc2 0x21ec01585d307d2 0x179c324804908ba 0x532034c7eb034e))) (q (q (w 0x22ec08687cd02ca 0x7ac27e81c50426 0x1a408782610342 0x21ec435803d1132) (w 0x69c3f5804908ba 0x9f40e7801680d3 0x70c100409784fe 0x1b1c12b827f01b7)) (q (w 0x6ac03440ef8e9e 0xfa416888a101de 0x12422e887b0056 0x22642f0886b065a) (w 0x1a63f58023007a 0x31c084c96d0925 0x5f415b84a70e4e 0x44629484df033e))))))))) (q (q (q (q (q (q (q (q (w 0x444089c20503a5 0x9c00980f701ea 0x22840778069112e 0x8c42787eb05a2) (w 0x2264435832d0bc2 0x21ec1f4802b007a 0x322034c04908ba 0x3de48b891104b2)) (q (w 0x44610280a10395 0x2c208ec0f700d1 0x15c43e684f90b92 0x9c08f889702ae) (w 0x1d641028113021e 0x19342f98111038a 0xac435811d1142 0x1a4024845d10f6))) (q (q (w 0x2c60e18410804f 0x9c4fe802700d2 0x4253402780d2 0x10444b80310026) (w 0x245412882590356 0x2264011827f04fa 0x67c0a583e9007a 0x285c25388968003)) (q (w 0x724058817d0356 0x52c013819f0002 0xf444c802300d2 0x117443d83e910d6) (w 0xec08440018092 0xadc0ed80b90e4e 0x137c2948013094e 0x67c0d681b1112e)))) (q (q (q (w 0xcb42f08023109e 0xfa401e889910d6 0x44024845d10f6 0x44c07740118002) (w 0x178401182d11142 0xac01e8899065a 0x2c40f5401387d2 0x1fac013c2050226)) (q (w 0x117443d886b0026 0x4400080670092 0xc26c825e8003 0x1dc039803d083a) (w 0x77a008c00108c6 0x8740e28a2503ba 0x118c03b8073007a 0x1dc03981eb0027))) (q (q (w 0xec00980968077 0x403980770022 0x152c5134001883a 0x4e14180008023) (w 0x87c24382730f99 0xa64065889f10f6 0x21ac000803d1132 0x225a008c0130022)) (q (w 0xae2008c011148a 0xee008801381c2 0x107401d805f0261 0x414180111142) (w 0xee0d2811e8023 0x21aa024c1c50675 0x21ec4d2899b0e7e 0x2d453a83e90eea))))) (q (q (q (q (w 0x192401e88990046 0x2cf445085f30bce 0x443d68289040a 0x1a60be813280bf) (w 0x1f3406a812f10f5 0xb0c0e282970082 0x2284128802304fa 0x2cc1468205167a)) (q (w 0x17c3f58069023e 0x443d682850512 0x2d609787cc8163 0x2c407480e310f6) (w 0x1fac034811f0166 0x81459e88a100be 0x1eb414282890046 0x1dc4cd405f8022))) (q (q (w 0x17c0b7889e80d3 0x17e00887ad0512 0x1860e2806103f5 0x72a058c2051679) (w 0x2aca05cc2790426 0x852065c2cb0afa 0x211431082b30752 0x82a077c5fd0ae6)) (q (w 0x137c09b8891042e 0x2c00680408213 0x19c403d4007800e 0x4ec09e81210032) (w 0x17403380868017 0x25c06b80c8801b 0x17600888888033 0x246446889eb00f9)))) (q (q (q (w 0x1743d6406788fa 0x113407083aa80bb 0x26fc443407b87e6 0x80c12b80da80fb) (w 0x2af2043c27b04fe 0x60c08d409780ee 0x3612d800d0193 0x12941e6857b16d1)) (q (w 0x36e0d385e681af 0x221c14280371345 0x11f4102841d03da 0xb1c04384e8821f) (w 0x1ea401b800c810f 0x7b402787e7050a 0x5bc20e810f032e 0x1cc064400d88fa))) (q (q (w 0x13c3f382850f52 0x114c087819713f6 0x8140b7847d001a 0xa1451087b6801b) (w 0xa0c0b7800d040a 0xf40048024801b 0x36006836c8013 0x9614182051441)) (q (w 0x81452c400d801a 0x34141844f0193 0x43e02d8040801b 0x245420881c304fd) (w 0x22c423e887e8223 0x46e4b487a88227 0x82208ec559110d 0x1a08fc3cd1216)))))) (q (q (q (q (q (w 0x8d449c41218282 0x35c2dc871d0afa 0x134c0ec82a5053e 0xcc16681851556) (w 0x176c2ee81710952 0x13fc05b856081af 0x2842b881ab0342 0x1e6c08880a183ea)) (q (w 0x29c3d4809901ae 0x1e9c3dc87ad0c9e 0xa1402287b30f62 0xa0c2a18347007a) (w 0x10141318890814f 0x2a7c3b384690e56 0xc1c0b787b70552 0x17640f687a90132))) (q (q (w 0xf43d887a70a52 0x35c53c87ac81af 0x81414287b90f5e 0x360068283014e) (w 0x2fc00682830161 0x1b4045400d804a 0xcb429689ae804b 0x90202ac05507a6)) (q (w 0x60402a406d85b2 0x120c1c5891e80ab 0x11243d5408b82f6 0x1ee2053c57510d2) (w 0x1eaa05fc8ab05da 0x63444940d7802a 0x119410e87ae8223 0x4be17687b2825b)))) (q (q (q (w 0x1042099c4a5023d 0x6a40d0806d0032 0x64032810e8033 0x19621f80228033) (w 0x1c1a6831306e9 0xf5c11c800300d6 0xf412582dd01ee 0xf840034003840a)) (q (w 0x1b624c822680d7 0xf43d88a2510fd 0x4a207bc205050a 0x43e32e8205050a) (w 0x660b180190111 0x4a63cd81970f6d 0x20419b801b03f1 0x1b8c3a080871186))) (q (q (w 0x48c1dd81330902 0x1e6450985eb0032 0xaa42ea80450f66 0x43c250808b0be6) (w 0x133410285e70bc2 0xa1406b808d065a 0x661028a25001a 0x3da046ca250f71)) (q (w 0x8140b3808d0032 0x28940944019850a 0x179c32e808d0032 0xa0c142820502ce) (w 0x127c11540198162 0xa0c00c40f78932 0x43e03487a68033 0x641028285144a))))) (q (q (q (q (w 0x66141828502ce 0xa1402e84590191 0x6402e81d7001a 0x1ea2064c00d050a) (w 0x17406482851542 0x6600682850032 0x104448a81a90049 0x58c0c087ef0f22)) (q (w 0x28445980bd032e 0xac1ff8045148a 0xd3c00680d70032 0x1ec44568205099a) (w 0x22ca064c285007a 0x228c07285f3167a 0x11f41f4803d0192 0xac1548651040a))) (q (q (w 0x3414280d70032 0x6fc36981908193 0x172c13d827d122a 0x121417f856309ee) (w 0x194423e88d10cea 0xf4050802b0552 0x324102834f07fe 0x64006828501ae)) (q (w 0x6a40c480248253 0x1b4c3cb8411122a 0x1c1438e88bf006a 0xf445580a10252) (w 0x1944102847d07d2 0x32419680cd0056 0xd3c142812d01ae 0x3400c83ff099a)))) (q (q (q (w 0x8aa012c205167a 0x126424f85650e66 0xc1c17783a506b2 0x32419680cd004a) (w 0xfa402286510552 0xa1406b802b08fa 0x961418019001a 0x792064c66101b5)) (q (w 0x9402e80db8cc2 0x1740eb800d050a 0x960068285004a 0x1c423482ff03c1) (w 0x2a7c19380890ece 0x17423e80cd017a 0x1e9c3d985db008a 0x6401580250552))) (q (q (w 0x2924006828501ae 0xa1401287a700e3 0xa0c14287af05d2 0x1e9c03887b88113) (w 0x78a038c025050a 0xc342b281e11392 0x33601586510bb6 0x5a407a80c70315)) (q (w 0x1b425180a306c6 0x33400189090f36 0x176c02e847d0ca2 0x17843d387b307d2) (w 0x94154803d0f62 0xa1406b80190056 0x1c432b8089001a 0xa1401287a71492))))))) (q (q (q (q (q (q (w 0xbb445140038506 0xc012803d10de 0x564522886c80e3 0x2a7c17388ec8113) (w 0x1142f984a1017a 0x1944154847d0bb6 0xa1406b80190056 0x2fc43b40a3801a)) (q (w 0x21c409788a4817b 0x178404480bd0146 0x3414280d700e2 0xc0088003004a) (w 0x1c6006828501ae 0x1fbc3e887a31455 0x584019813f064e 0x21bc459846300e6))) (q (q (w 0x4401283ff007a 0xaa403884e50006 0xa1406b80190056 0x42019c205001a) (w 0x35c2f080030146 0x1fda038c00d050a 0x67c38e802704da 0x11f42ed826700ce)) (q (w 0x1cc01586510552 0xc008802510ee 0x3414280d70032 0x21dc2318073131e) (w 0x1c2012c003004a 0x942508a9f0802 0x11f42ed80330bc2 0xc00886510552)))) (q (q (q (w 0xa1406b80190056 0xa0c0588283001a 0x1ea2001c0031542 0x8c16b843d021e) (w 0x3414280d70006 0x814001843514b2 0x10dc51281668023 0x81400880f30002)) (q (w 0xc006828501ae 0x128c3cd40018506 0x115407581208007 0x4600080a4801b) (w 0xec1b580d50081 0x6600082510092 0x132004c00904c9 0x43401d80b9038a))) (q (q (w 0x40d381a504a2 0x1e0400887b70512 0x4e0008012804b 0x72c0f5821301d9) (w 0xce0d38027838a 0xdc06b80090439 0x4128836b07fe 0x9442258008809b)) (q (w 0x18c3cc40098002 0x291404684a10116 0x3fc21e832d0a86 0x75c02e865107fe) (w 0x94128836b0012 0xf420687b10bc2 0x400c8289009a 0x406c815c8013))))) (q (q (q (q (w 0x9601581108033 0x862026c00104d1 0x40a140638002 0x1ce00080e680e3) (w 0x3a2044c00101a9 0x4145408d8002 0x29600082508147 0x6d205ec00104dd)) (q (w 0x413840c78002 0x3560008286819b 0xa42073c0010519 0x414a40e98002) (w 0x3b6000829681d7 0xaba079c0010555 0x408240f58002 0x41600082b281ff))) (q (q (w 0xb12087c0010585 0x400241218002 0x4a600082e4800b 0x40a097c00105e1) (w 0x418f41038002 0x4e600083288267 0xcaa09ec0010575 0x4198413f8002)) (q (w 0x50e00083508283 0xae20a4c0010675 0x419e414b8002 0x53e0008352829b) (w 0xa620a9c00102bd 0x409841558002 0x55e000824e8263 0x1620acc00103f9)))) (q (q (q (w 0x409540598002 0x37e00080de8257 0x34a02bc00100ad 0x406e40d38002) (w 0x33e00080ce81bb 0xc2a068c00101a1 0x40a8415b8002 0x36600080d882a3)) (q (w 0x6da070c00101c1 0x4071415d8002 0x12e000804a81c7 0x3a0afc0010349) (w 0x40be400f8002 0x58e00081e882c3 0x3ba0b2c001035d 0x408640ef8002))) (q (q (w 0xee000803a821b 0xba024c0010091 0x403d402f8002 0x1ee07180408003) (w 0x2322071c44f0439 0x8720b8c3e70d16 0x56a0bcc00908ca 0x57c00487a90066)) (q (w 0x2e2019c03b021a 0x221408281c3034e 0x4340af80a50012 0x8041498062820b) (w 0x195c0e1815b8142 0x69c2f384f10172 0x57c01680a50012 0x414012817b821a)))))) (q (q (q (q (q (w 0x5040b28040820b 0x13c40ad414182be 0x69c09a8341148a 0x240248141029a) (w 0x182c01d810d005a 0x2fc096415b820a 0x5340648a45013e 0x69c21a80270282)) (q (w 0x56c06b83e9043a 0x57c00484e50066 0x41401d80b3021a 0x51c20887e68067) (w 0x10d4050888701e2 0x8742788a4510f6 0xb4004887f01c6 0x9c06e81350682))) (q (q (w 0x43401d815f034e 0xb1c03140a18c16 0x3c4250823b01c7 0x291421a887b110e) (w 0x21e42f0821d0192 0x9c06e81350142 0xb4004887f034e 0x3c086803b02be)) (q (w 0x11140114027820a 0x273c03c80aa8143 0x1d9c1cd84690de2 0x2a7c1da849b04ba) (w 0x7c085884b0f96 0x139404e847d00ea 0xec059810d053a 0x9c2e98033001e)))) (q (q (q (w 0x1d608285f302f6 0x2cc03a80b51111 0x179c32480a10076 0x3b407e8179069e) (w 0x9c0bd80b90386 0x2940af81050066 0x61a03ac10d034e 0x1dac1cd8547041e)) (q (w 0x1c744b3849f02e6 0x23c036816904ba 0x225403e87d900ce 0x3b403a88631142) (w 0x291405c86490386 0x2427281a70bce 0x43414e815f014a 0x174c007803b0166))) (q (q (w 0x9c050817b020a 0xa24013c0c90066 0x1aa019c00902ce 0x296a01dc09b07b6) (w 0x11f40a34067886a 0x18f43dc87b10f5a 0x34c019802d148a 0x2452033c0670f02)) (q (w 0x243cd8a150206 0x52408781d10c7a 0xb403380630262 0xd1c0138289004e) (w 0x2cbc059813080cf 0x174c23e865100d7 0x59c01583e9086e 0x3c004805d0946))))) (q (q (q (q (w 0x9c0eb806701ae 0x1c2036c0270512 0x9a03ac0b3053a 0x7a033c067022a) (w 0x128404e847d00ea 0x17c01585f3014a 0x150c33085eb086a 0x19342e9800f0ede)) (q (w 0x7e03380330056 0x39c3408213016d 0x245407480c70096 0x139405f827b131a) (w 0x291401680a50012 0x29143fb82890a86 0x2600f806d004e 0x113426c800d1615))) (q (q (w 0xfcc07080f30002 0x23402040018012 0xa74090400d8112 0x9e059814a803f) (w 0x14a015c0d100f5 0xb62e8856511aa 0xc342b28a6b139d 0x422019c4830ba2)) (q (w 0xac0a540418a52 0x12e31580498092 0x14e31580730295 0x19e2f980e30609) (w 0x39c0b0891500c5 0x1c7423b804080db 0xf444b686df0e5a 0x63c37b86fd1232)))) (q (q (q (w 0x2ec4e785d70bba 0x217c45887d702fe 0x288c36a88a910ea 0x24324803d01a6) (w 0x2c5436280a28083 0x1e9c3cc80910632 0x10d402280370f5e 0x3c2f9810b08a6)) (q (w 0x9dc3a240758012 0x173c03181490526 0x1fb41f3806d0866 0xc640a3809f092e) (w 0x1f3c45180bb014a 0xf4594862b10fa 0x240e685f3009e 0xc1c294815080db))) (q (q (w 0x1f243e387d10e3a 0x240e6831909a6 0x32c101823c80f3 0x1b3c474891505d6) (w 0x1d8403180870d6e 0x2a7c58983d30eda 0x1f9c2ee802d02ea 0x211c0ea87c903fe)) (q (w 0x12a40e6810b044a 0x10d422985f300f2 0xbaa016c009007a 0x1bc436782c7012a) (w 0x97412a803300c6 0x2aec0dc87c702ea 0x56203dc00f1086 0x1d9c234872b168a)))))))) (q (q (q (q (q (q (w 0xdf435181a3153e 0x1f6252849b162a 0xbcc3e182ad01c9 0x1f43b980ca810f) (w 0x177426f852902a2 0x13ac54f407d860e 0x1f455c87d10113 0xb403d8091010e)) (q (w 0x1b403c849b094a 0x13c01e800f00ea 0x17cc0858453086a 0x114c0208009039a) (w 0x179c2f58649086a 0x12c10289fb1442 0x9f40e2800c805b 0x1b605280e90083))) (q (q (w 0x49c04a82c905d5 0x4ec37883ed0d26 0x8a42d2837d04ba 0x1b443c80330176) (w 0x5d458884770182 0x248c10485eb086a 0x1b3c34c88e908d2 0x1db43b087670ed6)) (q (w 0x6ec2e88483153e 0x1f2c32782230be6 0x9ac445888f0f56 0xb44258111002a) (w 0x2431582050096 0x7e00f8674802b 0x1f3415684870111 0x1eb4229886b0096)))) (q (q (q (w 0x27ec51085eb10f6 0x222444b85d1040a 0x5bc00a816b0012 0xa2400987a6802b) (w 0x4e00a862b09c6 0x409983a70331 0x29401782648003 0x2422580050896)) (q (w 0x1c82002c013069e 0x3640a5401388a6 0x4040e8402d8c56 0x23a40a482c71186) (w 0x184c3b08063021e 0x17cc23e802d1576 0x1e9c22b858d10ea 0x193c14485dd0bae))) (q (q (w 0x4c436886f10ce 0x240028015007a 0x1fc526803a805f 0x11c021877b0336) (w 0xb4c48a81d1007e 0x18c0a4810f0622 0x19c3cd86db092e 0x46c0698147003e)) (q (w 0x14ac327834f0132 0x17743d487af060e 0xce004803d0f62 0x6f406284710279) (w 0x3ac07380b3033e 0xcc066865d01aa 0x1ea43d787b1001e 0xb400a803d0512))))) (q (q (q (q (w 0xce0048005005e 0xb1c0958aeb0475 0x177400780630296 0x110c07e80d30c56) (w 0x1dcc16381708077 0xc1c00f80e500c6 0xec4518ab9007f 0x149c22b81670886)) (q (w 0x34c2f9804f0c92 0xf45108b4d0cba 0x74201dc00901fa 0x5240a5810f142a) (w 0xbc019803b0c56 0x160028015007a 0x1400a802d01f1 0x60008b08805b))) (q (q (w 0x443d8487007d 0x19242f982ad10d6 0x2d342c680590a96 0x8c31584571442) (w 0xf444c88970a56 0x1401687cd002a 0x1400a80f90012 0x408a80148003)) (q (w 0x294087812e8003 0x197402880fa800b 0x560b380d3040a 0xfbc2fc831b0051) (w 0x4d4097833505b2 0x16c00b4023814a 0x8c07f800d038a 0xb040d4871b09a6)))) (q (q (q (w 0x14dc16381f1079a 0x137c43a852904f6 0x193c0bf80a500d2 0x22a445a885f1162) (w 0x1074012803d0942 0x1940b78009040a 0x107401280150002 0x5bc03740158002)) (q (w 0x56000841d002a 0x17ac13d801b0039 0x12843d787b1014a 0x2894004864b007a) (w 0xcb40454017840a 0x2445187cf10da 0xc439a8812803b 0x2ddc00686a70eea))) (q (q (w 0x48c16380ff0dc6 0xcb413d811f09be 0x1f1c3e887d30a52 0x174446c83190f86) (w 0x1a402980a5003a 0xf425085df02fe 0x5c32585f30c16 0x54000801700ca)) (q (w 0x177c0078066801b 0x10dc23e864b0942 0x188c4bf401782ce 0x2f407680810366) (w 0x37200ec0a5053a 0xf2c00e807100c2 0x2ddc3bb892309aa 0x192c00084a10bbe)))))) (q (q (q (w 0x1f240528205039a 0x27200ec0e30012 0x492011c62b004e 0xc640bf8023003a) (w 0x7342f984a1083a 0x24000801700ca 0x1e9a006c015001a 0x10f426780158816)) (q (w 0x64c01085a2802f 0x24540cd86230466 0xf2c09e814f02a6 0x1c6c26984d508e2) (w 0x29413d82c70582 0x15409f800f0ef6 0x5420587b10cba 0x12840698017099e))) (w 0x193c01e800d0002 0xac00d0512 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15033426006),(1,5829855727768268627992),(2,1745053),(3,14631420108),(4,229),(5,212523987742980980700956184073507477238047535863595024),(6,123153825931304),(7,33),(8,1745049),(9,1761481),(10,1008923423043190881),(12,118757793144977),(13,7768700182563646550120300613918744),(15,8458081755155572864775017063948356),(17,572010484829167648),(18,14362312789),(21,10537312390),(26,106390194929469984315351057),(27,119302783664152),(28,139649050722388),(30,231),(32,117109934956584),(34,548888),(36,17046937640),(38,12684992669),(43,14295531673),(46,123159664394264),(47,15033172055),(48,127556838809640),(49,190),(51,2596462903820678032314476782092320),(52,14295834664),(53,2596435660676447550409189578391584),(57,14295474325),(59,15638011944),(65,102762421346446116274118676),(66,139646433230889),(69,2596457949944125929702582576005149),(72,316950432715599506323481894944),(75,14430052392),(82,179),(83,963880281621405785),(84,139648178307113),(86,21269757558202401678696264630700376096),(87,1139534965237276850),(88,2089000),(97,2048751176628746425861783922286597),(98,255046177048816334215395442708),(103,8117540287060777271430),(105,16912449560),(107,14362001432),(109,1843240),(111,972894627769163909),(112,14295441557),(115,1540260),(116,1302676),(119,140754603188429),(122,11946795156),(123,59485508650031222471748629415198269506),(131,1531271707766267929),(133,876630),(137,9298194957618987671645),(139,14020102025497146990652),(141,9298113859840010592280),(142,9372081013107238641757),(148,140203035189463),(149,13355917461),(155,13134568225872584286281),(156,14295531677),(161,140201154904094),(162,2542500032358426583181740416766181037637779529),(165,2080916),(168,8458081755155572864777765843017796),(170,2089213),(171,14295490713),(174,120960776315013),(177,972894630923411588),(179,14227767320),(182,38689980096166527360032793),(183,2072616),(185,12987070831176964505625),(187,801724854700769341),(206,225),(222,1026915284114505769),(224,139646433239129),(227,20771378191899166632367094494142898196),(230,125358553669749),(235,1843241),(249,2596398522475195170491200480378897),(251,14497161256),(258,1908776),(262,2555846082063747991168796903096350),(271,31133566511758590756855849),(272,316947712484904400320446332948),(276,102762421323924269040902169),(298,1069618884180896623623756283924),(302,2596457940876739407581917187571724),(309,14362132566),(310,106390194929469984248340511),(392,812120101421584147895967621137),(396,37783433390982036238041117),(432,12987070831177568550941),(446,15053020595190753755202),(449,140204712845519),(455,15089828501747556081668),(685,9371513496330056687701),(695,17114521801),(710,16980304025),(776,9371648634557662142485),(836,19275672138467955724088101795205906440),(843,316951038064038601418009444383),(844,3547421),(888,262470492148165809933201719312),(918,3481957),(1042,140754602934444),(1046,9371972920119111884869),(1139,17114603735),(1147,119302649348120),(1161,2089176),(1163,17114218655),(1164,3416405),(1203,3514709),(1296,15571017881),(1336,972875386315767943),(1428,15436906723),(1438,2089192),(1439,1745097),(1446,17181630617),(1467,115457138711705834291388478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753261 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x33c3f284710d2d 0x15c538817702ae 0x21b407085d1014a 0x107421a843d014e) (w 0x5e004864b07fe 0x3840b180df0231 0x5740de401d88ba 0x2ddc07a84710036)) (q (w 0xb1c039813900ce 0x29418c827b0f32 0x1ebc3d8800f0ba2 0x177c59f8017003a) (w 0xf400680010942 0x2400a864b0be6 0x8a00ac00d0512 0x41448167001e))) (q (q (w 0x2006c015001a 0x52a000c00d00be 0x2006c0a50082 0x2940574001833a) (w 0x19541c180ef000e 0x127c199808a800f 0x118c0fb40158ca2 0x2405888aa802f)) (q (w 0x1a443b401b8002 0x760588001110e 0x1dc07480610055 0x24c1c786888043) (w 0xe6c378837d0186 0x246412e871d02e6 0x41c15680150442 0x1fdc01087d90c22)))) (q (q (q (w 0x19441f485e102da 0x9444a87b9023a 0x25c00b816f0382 0x22e4459886310ee) (w 0x175c1ff800f007a 0x2c4000801b003a 0x40068886802b 0x45c106400d8162)) (q (w 0x259c34c876b0016 0x8a406281c704aa 0x1f6430887b9055a 0x3dc44a80491442) (w 0x1c74399803509a6 0x19240488151015a 0x5bc2f388bd023a 0x110c1ff800f040a))) (q (q (w 0xd3c41688631172 0xf44598529001a 0x2400080151156 0x36c450400d8162) (w 0x360588001001a 0x1ee4443803900ad 0x23dc48940158002 0x560068289002a)) (q (w 0x3400080570151 0xa00bc0010072 0x1e64031808b05ba 0x1432885e1065a) (w 0x17a40698435006e 0xf432b81550f62 0x5c00a80110f5a 0xc144800c8007))))) (q (q (q (q (w 0xc14481668007 0xe00681d7001a 0x4ac218400587fe 0x1f641b084970296) (w 0x1c7418887970032 0x21dc416801f0db6 0x22f408e80130c92 0x1ee42c68b4d08ae)) (q (w 0x22cc29582890382 0x3400088ab007a 0x21400280090006 0x34a008c00d0002) (w 0x1e62009c7ad0ca2 0xa7402681370016 0x1bf407386990e5a 0x2b4041819f0e02))) (q (q (w 0x24418380c503e6 0x34c009879b0236 0x1eb43d787b10f4e 0x3d40598289008a) (w 0x42c21a88250a4e 0x17a448b81290bce 0x1c5a680a5001e 0xf459486570ade)) (q (w 0x140018011083a 0x44473800d0012 0x3400080a8800f 0x21dc2a585eb08c6) (w 0x2254450855b043e 0x1c01e88ab1166 0x24000800d0006 0x42a58b3c8003)))) (q (q (q (w 0x29448b81448017 0x17841f4843710da 0x1aa008c0030012 0x87c0a1800f0946) (w 0xfa4328847d0022 0x73406b805d086e 0x2c0008007004a 0x24002800d0006)) (q (w 0x3f423285e8801f 0x432b8007001e 0x1fba007c0050016 0x54448b871d04da) (w 0x10dc05283070a5e 0x21bc45181130ca2 0x2c007889904d6 0x94305803d0002))) (q (w 0x340028003000e 0x681d70012 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h75 h81 h91 h96 h120 h122 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753261 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3995,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2135,(R u121 Z3138 121)⟩,⟨⟨Z288,Z4118,Z288,Z288⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2343,Z3385⟩,⟨(R u28 Z568 28),Z1723,Z2594,Z3715⟩,⟨(R u32 Z797 32),(R u101 Z1890 101),(R Z2830 u56 56),Z3900⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4027,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1132 21),Z2192,(R Z3205 u122 122)⟩,⟨⟨Z405,Z4140,Z405,Z405⟩,(R u32 Z1504 32),Z2388,Z3488⟩,⟨Z622,Z1761,(R Z2644 u123 123),Z3762⟩,⟨Z898,(R u37 Z1913 37),(R u120 Z2908 120),Z3923⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4049,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u120 Z1218 120),Z2232,(R Z3259 u123 123)⟩,⟨Z476,(R Z1547 u96 96),Z2425,Z3566⟩,⟨Z713,Z1808,Z2683,Z3816⟩,⟨(R Z957 u27 27),(R u101 Z1995 101),(R u57 Z2929 57),Z3944⟩⟩,⟨⟨⟨Z177,Z4100,Z177,Z177⟩,(R u28 Z1300 28),(R u124 Z2268 124),(R u124 (R u120 Z3307 120) 124)⟩,⟨Z501,(R Z1603 u96 96),(R u121 Z2516 121),Z3658⟩,⟨(R Z776 u75 75),Z1843,(R u101 (R u85 Z2746 85) 101),Z3873⟩,⟨Z1019,(R u120 Z2053 120),(R u57 Z3013 57),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4003,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1080 21),Z2141,Z3155⟩,⟨⟨Z333,Z4124,Z333,Z333⟩,(R u32 (R u28 Z1411 28) 32),Z2354,Z3433⟩,⟨Z587,Z1727,Z2613,Z3721⟩,⟨Z808,(R u101 Z1895 101),(R u120 Z2840 120),Z3907⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4033,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1156 85),Z2197,(R Z3210 u122 122)⟩,⟨⟨(R u1 Z417 1),Z4146,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1513 32),Z2392,Z3510⟩,⟨Z645,Z1770,Z2650,Z3776⟩,⟨Z921,(R u101 Z1933 101),(R u57 Z2914 57),Z3929⟩⟩,⟨⟨⟨Z141,Z4082,Z141,Z141⟩,(R u120 Z1227 120),Z2241,Z3264⟩,⟨Z480,(R u32 Z1557 32),Z2430,Z3614⟩,⟨Z721,Z1814,(R u124 Z2688 124),Z3823⟩,⟨Z972,(R u101 Z2000 101),(R u121 Z2942 121),Z3950⟩⟩,⟨⟨⟨Z182,Z4104,Z182,Z182⟩,Z1319,(R u37 Z2296 37),Z3320⟩,⟨Z505,(R u32 (R u28 Z1617 28) 32),Z2562,Z3666⟩,⟨(R u32 Z783 32),Z1853,(R Z2776 u56 56),Z3877⟩,⟨(R Z1037 u92 92),(R u57 Z2067 57),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z3971⟩⟩⟩,⟨⟨⟨⟨Z35,Z4017,Z35,Z35⟩,(R u85 Z1103 85),Z2156,Z3180⟩,⟨⟨Z359,Z4128,Z359,Z359⟩,(R u21 Z1467 21),Z2372,Z3447⟩,⟨Z609,Z1735,Z2618,Z3737⟩,⟨Z818,(R u101 (R Z1904 u69 69) 101),(R u120 Z2886 120),Z3911⟩⟩,⟨⟨⟨Z88,Z4039,Z88,Z88⟩,(R u85 Z1168 85),(R (R Z2221 u75 75) u123 123),Z3234⟩,⟨⟨(R Z455 u75 75),Z4152,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1519,Z2401,Z3524⟩,⟨(R Z669 u69 69),Z1775,(R (R Z2669 u56 56) u60 60),Z3784⟩,⟨Z925,Z1958,(R u57 Z2919 57),Z3933⟩⟩,⟨⟨⟨Z157,Z4086,Z157,Z157⟩,(R u121 (R u91 Z1265 91) 121),Z2256,(R u32 Z3280 32)⟩,⟨Z491,Z1573,Z2457,Z3620⟩,⟨Z748,Z1819,(R u124 Z2693 124),Z3833⟩,⟨(R Z985 u81 81),Z2022,(R u57 Z2951 57),Z3954⟩⟩,⟨⟨⟨Z186,Z4108,Z186,Z186⟩,(R (R Z1338 u92 92) u122 122),Z2329,Z3327⟩,⟨Z519,(R u37 (R u1 Z1672 1) 37),Z2571,Z3689⟩,⟨(R u32 Z787 32),Z1860,(R u120 Z2792 120),Z3881⟩,⟨(R u21 Z1050 21),(R u57 Z2080 57),Z3105,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4023,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1109 85),(R Z2168 u122 122),Z3184⟩,⟨⟨Z401,Z4134,Z401,Z401⟩,(R u85 Z1488 85),Z2383,Z3458⟩,⟨(R (R Z615 u75 75) u92 92),Z1755,Z2636,Z3756⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1908 37),(R u120 Z2902 120),Z3918⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4043,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u32 Z1196 32),Z2225,Z3246⟩,⟨⟨Z469,Z4160,Z469,Z469⟩,Z1543,Z2416,Z3551⟩,⟨Z683,Z1796,(R u124 (R u120 Z2678 120) 124),Z3791⟩,⟨(R Z930 u81 81),(R u37 Z1970 37),(R u57 Z2924 57),Z3939⟩⟩,⟨⟨⟨Z172,Z4090,Z172,Z172⟩,(R u121 (R u91 Z1277 91) 121),(R u124 Z2261 124),(R u124 Z3296 124)⟩,⟨Z497,(R u91 Z1596 91),Z2464,Z3652⟩,⟨(R Z772 u75 75),Z1831,(R u37 (R u21 Z2720 21) 37),Z3854⟩,⟨(R u28 Z1009 28),Z2046,(R u57 Z2955 57),Z3960⟩⟩,⟨⟨⟨Z258,Z4114,Z258,Z258⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2335,Z3337⟩,⟨(R Z533 u27 27),(R u101 (R u65 Z1698 65) 101),(R Z2589 u122 122),Z3708⟩,⟨Z792,Z1869,Z2806,Z3886⟩,⟨(R u85 Z1064 85),(R u121 Z2102 121),(R u57 Z3117 57),Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3997,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1076,Z2138,(R u121 Z3143 121)⟩,⟨⟨(R Z298 u69 69),Z4119,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u32 (R u28 Z1405 28) 32),Z2345,Z3388⟩,⟨(R u28 Z573 28),Z1724,Z2600,Z3716⟩,⟨Z804,(R u101 Z1891 101),(R u120 Z2837 120),Z3901⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4028,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1133 21),Z2193,(R Z3206 u122 122)⟩,⟨⟨Z406,Z4141,Z406,Z406⟩,Z1507,Z2389,Z3491⟩,⟨(R Z639 u5 5),Z1762,(R Z2645 u123 123),Z3763⟩,⟨Z899,(R u37 Z1915 37),(R u120 Z2909 120),Z3926⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4079,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1220,Z2234,(R Z3260 u123 123)⟩,⟨Z477,(R Z1548 u96 96),Z2426,Z3569⟩,⟨Z718,Z1809,(R u124 (R u120 Z2684 120) 124),Z3817⟩,⟨(R u91 Z967 91),(R u101 Z1996 101),(R u121 Z2939 121),Z3947⟩⟩,⟨⟨⟨Z178,Z4101,Z178,Z178⟩,(R u28 Z1302 28),(R u124 Z2269 124),Z3317⟩,⟨Z502,(R u32 (R u28 Z1607 28) 32),(R Z2537 u81 81),Z3661⟩,⟨Z777,Z1844,Z2753,Z3874⟩,⟨Z1022,(R u120 Z2056 120),(R u124 Z3095 124),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4006,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1083 21),Z2142,Z3158⟩,⟨⟨Z334,Z4125,Z334,Z334⟩,(R (R u28 (R Z1418 u27 27) 28) u60 60),Z2359,Z3439⟩,⟨Z602,Z1728,Z2615,Z3722⟩,⟨Z810,(R u101 Z1896 101),(R u120 Z2841 120),Z3908⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4036,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1157 85),Z2198,Z3211⟩,⟨⟨(R u1 Z421 1),Z4147,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u32 Z1515 32),Z2394,Z3519⟩,⟨Z647,Z1771,Z2651,Z3778⟩,⟨Z922,(R u101 Z1936 101),(R u57 Z2915 57),Z3930⟩⟩,⟨⟨⟨Z150,Z4083,Z150,Z150⟩,(R Z1229 u96 96),(R u124 Z2252 124),Z3267⟩,⟨Z486,(R u32 Z1562 32),Z2432,Z3615⟩,⟨Z724,Z1815,(R u124 (R u120 Z2690 120) 124),Z3824⟩,⟨(R u91 Z979 91),Z2011,(R u121 Z2943 121),Z3951⟩⟩,⟨⟨⟨Z183,Z4105,Z183,Z183⟩,Z1331,Z2299,Z3321⟩,⟨Z507,(R u32 Z1630 32),Z2563,Z3668⟩,⟨Z784,Z1854,(R Z2777 u56 56),Z3878⟩,⟨(R Z1039 u92 92),(R u57 Z2070 57),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4020,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1104 85),(R Z2164 u122 122),Z3181⟩,⟨⟨Z366,Z4131,Z366,Z366⟩,(R u85 Z1475 85),Z2374,Z3449⟩,⟨(R (R Z612 u75 75) u92 92),Z1751,Z2624,Z3742⟩,⟨(R Z826 u96 96),Z1905,(R u120 Z2887 120),Z3913⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4040,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1169 85),(R (R Z2222 u75 75) u123 123),Z3235⟩,⟨⟨Z459,Z4153,Z459,Z459⟩,Z1532,Z2408,Z3525⟩,⟨(R Z670 u69 69),Z1782,(R u120 Z2674 120),Z3786⟩,⟨Z926,(R u37 Z1959 37),(R u57 Z2921 57),Z3934⟩⟩,⟨⟨⟨Z159,Z4087,Z159,Z159⟩,(R u121 Z1268 121),(R u124 Z2257 124),(R u124 Z3291 124)⟩,⟨Z492,(R u91 Z1591 91),Z2458,Z3632⟩,⟨Z749,Z1821,(R u37 (R u21 Z2710 21) 37),Z3835⟩,⟨Z989,Z2029,(R u57 Z2952 57),Z3955⟩⟩,⟨⟨⟨Z187,Z4109,Z187,Z187⟩,(R Z1339 u122 122),Z2330,Z3328⟩,⟨Z521,(R u37 (R u1 Z1677 1) 37),Z2583,Z3690⟩,⟨(R u32 Z789 32),Z1866,(R u120 Z2793 120),Z3882⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2093 121),(R u57 Z3106 57),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4024,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1110 85),(R Z2169 u122 122),Z3187⟩,⟨⟨Z402,Z4135,Z402,Z402⟩,Z1496,Z2385,Z3460⟩,⟨(R (R Z616 u75 75) u92 92),Z1757,Z2639,Z3758⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1909 37),(R u120 Z2903 120),Z3919⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4044,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1199 32),Z2227,Z3247⟩,⟨⟨Z472,Z4161,Z472,Z472⟩,Z1544,Z2418,Z3560⟩,⟨Z694,Z1799,(R u120 Z2680 120),Z3797⟩,⟨(R Z931 u81 81),(R u37 Z1974 37),(R u57 Z2925 57),Z3940⟩⟩,⟨⟨⟨Z173,Z4092,Z173,Z173⟩,Z1288,(R u124 Z2263 124),(R u120 Z3298 120)⟩,⟨Z498,(R u91 Z1597 91),Z2485,Z3653⟩,⟨(R Z773 u75 75),Z1839,(R u101 (R u85 Z2736 85) 101),Z3861⟩,⟨Z1012,(R u120 Z2047 120),(R u57 Z2956 57),Z3961⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4115,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2340,Z3339⟩,⟨(R Z536 u27 27),(R u101 (R u65 Z1703 65) 101),(R Z2591 u122 122),Z3710⟩,⟨(R u32 Z793 32),Z1870,Z2823,Z3895⟩,⟨(R u85 Z1066 85),(R u121 Z2106 121),(R u57 Z3118 57),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3999,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1077 21),Z2139,(R u121 Z3144 121)⟩,⟨⟨(R Z323 u5 5),Z4122,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u32 (R u28 Z1406 28) 32),Z2346,Z3412⟩,⟨(R u28 Z577 28),Z1725,Z2604,Z3718⟩,⟨Z805,(R u101 Z1892 101),(R u120 Z2838 120),Z3905⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4029,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1142 21),Z2194,(R Z3207 u122 122)⟩,⟨⟨(R u1 Z408 1),Z4142,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1511 32),Z2390,Z3496⟩,⟨(R Z643 u5 5),Z1763,(R Z2646 u123 123),Z3764⟩,⟨Z904,Z1931,(R u120 Z2910 120),Z3927⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4080,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u120 Z1221 120),Z2236,(R Z3262 u123 123)⟩,⟨Z478,(R Z1550 u96 96),Z2428,Z3583⟩,⟨Z719,Z1811,(R u120 Z2686 120),Z3820⟩,⟨(R u91 Z970 91),(R u101 Z1997 101),(R u121 Z2940 121),Z3948⟩⟩,⟨⟨⟨Z179,Z4102,Z179,Z179⟩,Z1305,Z2271,Z3318⟩,⟨Z503,(R u32 Z1609 32),Z2541,Z3663⟩,⟨(R u32 Z780 32),Z1847,Z2770,Z3875⟩,⟨Z1025,(R u120 Z2057 120),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4013,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1085 21),Z2143,Z3166⟩,⟨⟨Z335,Z4126,Z335,Z335⟩,(R u21 Z1449 21),Z2361,Z3445⟩,⟨Z604,Z1729,Z2616,Z3724⟩,⟨Z814,(R u101 Z1898 101),Z2849,Z3909⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4037,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1166 85),(R (R Z2219 u75 75) u123 123),Z3232⟩,⟨⟨(R u65 Z440 65),Z4148,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u32 Z1516 32),Z2399,Z3521⟩,⟨Z650,Z1773,Z2657,Z3780⟩,⟨Z923,(R u101 Z1937 101),(R u57 Z2916 57),Z3931⟩⟩,⟨⟨⟨Z151,Z4084,Z151,Z151⟩,Z1235,Z2253,(R u32 Z3268 32)⟩,⟨Z488,(R u32 Z1563 32),Z2435,Z3618⟩,⟨Z737,Z1817,(R u124 (R u120 Z2691 120) 124),Z3825⟩,⟨(R u91 Z980 91),Z2016,(R u121 Z2944 121),Z3952⟩⟩,⟨⟨⟨Z184,Z4106,Z184,Z184⟩,(R (R Z1336 u92 92) u122 122),(R u101 Z2304 101),Z3322⟩,⟨Z509,Z1659,Z2565,Z3670⟩,⟨(R u32 Z785 32),Z1856,(R u120 Z2790 120),Z3879⟩,⟨(R Z1040 u92 92),(R u57 Z2074 57),(R u124 (R (R Z3103 u92 92) u123 123) 124),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4021,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1107 85),(R Z2166 u122 122),Z3182⟩,⟨⟨Z369,Z4132,Z369,Z369⟩,(R u85 Z1478 85),Z2379,Z3452⟩,⟨(R Z613 u75 75),Z1752,Z2627,Z3746⟩,⟨(R Z827 u96 96),(R u37 Z1906 37),(R u120 Z2894 120),Z3916⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4041,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1170 85),Z2223,Z3236⟩,⟨⟨Z463,Z4158,Z463,Z463⟩,Z1533,Z2411,Z3546⟩,⟨Z671,Z1785,(R u124 Z2675 124),Z3787⟩,⟨Z927,(R u37 Z1960 37),(R u57 Z2922 57),Z3935⟩⟩,⟨⟨⟨Z160,Z4088,Z160,Z160⟩,(R u121 Z1271 121),Z2258,(R u120 Z3292 120)⟩,⟨Z495,(R u91 Z1592 91),Z2460,Z3635⟩,⟨Z760,Z1824,(R u37 (R u21 Z2716 21) 37),Z3837⟩,⟨Z992,(R Z2034 u56 56),(R u57 Z2953 57),Z3956⟩⟩,⟨⟨⟨Z191,Z4112,Z191,Z191⟩,(R (R Z1340 u92 92) u122 122),Z2332,Z3331⟩,⟨Z525,(R u37 (R u1 Z1678 1) 37),Z2586,Z3694⟩,⟨Z790,Z1867,(R u120 Z2794 120),Z3883⟩,⟨(R u85 Z1060 85),(R u121 Z2096 121),(R u57 Z3111 57),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4025,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1111 85),Z2170,Z3199⟩,⟨⟨Z403,Z4136,Z403,Z403⟩,Z1500,Z2386,Z3462⟩,⟨(R Z617 u92 92),Z1758,(R Z2641 u123 123),Z3759⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1910 37),(R u120 Z2906 120),Z3920⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4045,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1205 u56 56),Z2228,Z3253⟩,⟨⟨Z474,Z4167,Z474,Z474⟩,Z1545,Z2421,Z3563⟩,⟨Z697,Z1800,(R u124 Z2681 124),Z3810⟩,⟨(R Z932 u81 81),(R u101 Z1985 101),(R u57 Z2926 57),Z3941⟩⟩,⟨⟨⟨Z175,Z4094,Z175,Z175⟩,Z1294,(R u124 Z2265 124),(R u124 (R u120 Z3301 120) 124)⟩,⟨Z499,(R u91 Z1598 91),Z2488,Z3654⟩,⟨Z774,Z1840,(R u101 (R u85 Z2742 85) 101),Z3866⟩,⟨Z1016,(R u120 Z2049 120),(R u57 Z3010 57),Z3963⟩⟩,⟨⟨⟨Z284,Z4116,Z284,Z284⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2341,Z3341⟩,⟨Z565,(R u101 (R u65 Z1704 65) 101),(R Z2592 u122 122),Z3712⟩,⟨(R u32 Z794 32),(R u37 (R Z1888 u5 5) 37),Z2824,Z3896⟩,⟨(R u85 Z1068 85),Z2112,(R u121 Z3132 121),Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4001,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1079 21),Z2140,(R u121 Z3150 121)⟩,⟨⟨Z331,Z4123,Z331,Z331⟩,(R u28 Z1408 28),Z2348,Z3424⟩,⟨(R u28 Z579 28),Z1726,Z2607,Z3719⟩,⟨Z807,(R u101 Z1894 101),(R u120 Z2839 120),Z3906⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4032,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1144 21),Z2195,(R Z3209 u122 122)⟩,⟨⟨(R u1 Z411 1),Z4143,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u32 Z1512 32),Z2391,Z3505⟩,⟨(R Z644 u5 5),Z1765,Z2647,Z3775⟩,⟨Z920,(R u101 Z1932 101),(R u120 Z2911 120),Z3928⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4081,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u120 Z1224 120),Z2238,(R Z3263 u123 123)⟩,⟨Z479,Z1553,Z2429,Z3613⟩,⟨Z720,Z1813,(R u124 Z2687 124),Z3821⟩,⟨(R u91 Z971 91),(R u101 Z1998 101),(R u121 Z2941 121),Z3949⟩⟩,⟨⟨⟨Z181,Z4103,Z181,Z181⟩,Z1313,Z2276,Z3319⟩,⟨Z504,(R u32 (R u28 Z1612 28) 32),Z2553,Z3665⟩,⟨Z781,Z1848,Z2771,Z3876⟩,⟨(R Z1036 u92 92),Z2064,(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),Z3970⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4015,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1086 21),Z2150,Z3179⟩,⟨⟨(R Z352 u69 69),Z4127,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1452 21),Z2370,Z3446⟩,⟨Z606,Z1732,Z2617,Z3735⟩,⟨Z816,(R u101 Z1901 101),Z2858,Z3910⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4038,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1167 85),(R (R Z2220 u75 75) u123 123),Z3233⟩,⟨⟨(R u65 Z441 65),Z4149,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1518,Z2400,Z3522⟩,⟨Z654,Z1774,Z2663,Z3782⟩,⟨Z924,(R u101 Z1940 101),(R u57 Z2917 57),Z3932⟩⟩,⟨⟨⟨Z156,Z4085,Z156,Z156⟩,(R Z1256 u27 27),(R u124 Z2255 124),(R u32 Z3274 32)⟩,⟨Z489,Z1569,Z2456,Z3619⟩,⟨Z747,Z1818,(R u120 Z2692 120),Z3830⟩,⟨(R u91 Z982 91),Z2020,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3953⟩⟩,⟨⟨⟨Z185,Z4107,Z185,Z185⟩,(R (R Z1337 u92 92) u122 122),(R u101 Z2317 101),Z3325⟩,⟨Z516,(R u37 (R u1 Z1666 1) 37),Z2566,Z3672⟩,⟨Z786,Z1859,(R u120 Z2791 120),Z3880⟩,⟨(R Z1041 u92 92),(R u57 Z2076 57),(R u124 (R (R Z3104 u92 92) u122 122) 124),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4022,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1108 85),(R Z2167 u122 122),Z3183⟩,⟨⟨Z400,Z4133,Z400,Z400⟩,(R u85 Z1482 85),Z2382,Z3454⟩,⟨(R (R Z614 u75 75) u92 92),Z1754,Z2630,Z3752⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1907 37),(R u120 Z2900 120),Z3917⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4042,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1182,Z2224,Z3241⟩,⟨⟨Z465,Z4159,Z465,Z465⟩,Z1536,Z2415,Z3550⟩,⟨Z678,Z1788,Z2677,Z3789⟩,⟨Z929,(R u37 Z1961 37),(R u57 Z2923 57),Z3938⟩⟩,⟨⟨⟨Z161,Z4089,Z161,Z161⟩,(R u121 (R u91 Z1274 91) 121),(R u124 Z2259 124),(R u124 (R u120 Z3295 120) 124)⟩,⟨Z496,Z1595,Z2461,Z3651⟩,⟨(R Z771 u75 75),Z1830,(R u37 (R u21 Z2719 21) 37),Z3840⟩,⟨(R u28 Z1003 28),(R u120 Z2043 120),(R u57 Z2954 57),Z3959⟩⟩,⟨⟨⟨Z247,Z4113,Z247,Z247⟩,(R u91 Z1378 91),Z2333,Z3333⟩,⟨Z530,(R u101 (R u65 Z1692 65) 101),(R Z2588 u122 122),Z3707⟩,⟨(R u32 Z791 32),Z1868,Z2797,Z3885⟩,⟨(R u85 Z1062 85),(R u121 Z2100 121),(R u57 Z3112 57),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4026,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1130 21),Z2191,Z3200⟩,⟨⟨Z404,Z4139,Z404,Z404⟩,(R u32 Z1501 32),Z2387,Z3467⟩,⟨Z618,Z1760,(R Z2642 u123 123),Z3760⟩,⟨Z883,(R u37 Z1911 37),(R u120 Z2907 120),Z3922⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4048,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u120 Z1215 120),Z2230,(R Z3258 u123 123)⟩,⟨Z475,Z1546,Z2424,Z3564⟩,⟨Z699,Z1801,(R u124 Z2682 124),Z3811⟩,⟨Z936,(R u101 Z1986 101),(R u57 Z2928 57),Z3943⟩⟩,⟨⟨⟨Z176,Z4099,Z176,Z176⟩,Z1296,(R u124 Z2266 124),(R u124 Z3302 124)⟩,⟨Z500,Z1599,(R u57 Z2490 57),Z3656⟩,⟨(R Z775 u75 75),Z1842,(R u101 (R u85 Z2745 85) 101),Z3868⟩,⟨Z1018,Z2052,(R u57 Z3011 57),Z3964⟩⟩,⟨⟨⟨Z287,Z4117,Z287,Z287⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2342,Z3372⟩,⟨Z567,Z1712,(R Z2593 u122 122),Z3713⟩,⟨(R u32 Z796 32),(R u101 Z1889 101),(R Z2829 u56 56),Z3897⟩,⟨(R u85 Z1073 85),Z2117,(R u121 Z3137 121),Z3993⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
