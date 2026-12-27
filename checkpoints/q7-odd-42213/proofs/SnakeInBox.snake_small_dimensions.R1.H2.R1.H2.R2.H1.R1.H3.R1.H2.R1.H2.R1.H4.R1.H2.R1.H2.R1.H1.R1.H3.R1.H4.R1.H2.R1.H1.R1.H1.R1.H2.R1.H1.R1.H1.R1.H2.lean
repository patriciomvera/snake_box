import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2687977 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473789) (lf 57349) (lf 57349)) (lf 6641602578041397330052) (lf 1646665) (lf 136904835670185)) (node (node (lf 110511187370117) (lf 15771861020) (lf 110511187370117) (lf 110511187370117)) (lf 3288719399) (lf 16040845519) (lf 9445818464106941382832)) (node (node (lf 14295474309) (lf 15436415016) (lf 14295474309) (lf 14295474309)) (lf 169328817643556) (lf 6376104027) (lf 3547567)) (node (node (lf 35736342749209) (lf 16107724912) (lf 35736342749209) (lf 35736342749209)) (lf 106115691307167) (lf 12986944728738600517712) (lf 3227975))) (node (node (node (lf 4630585349) (lf 105562780467216) (lf 4630585349) (lf 4630585349)) (lf 8486285992611741450374) (lf 1044945627757707400) (lf 68727060930605)) (node (node (lf 112711552868493) (lf 15436333086) (lf 112711552868493) (lf 112711552868493)) (lf 8781505959783715618958) (lf 62128917192721) (lf 16846119099)) (node (node (lf 10738671752) (lf 12080472116) (lf 10738671752) (lf 10738671752)) (lf 9224227824150620029082) (lf 68725987057749) (lf 3473689)) (node (node (lf 88521357631633) (lf 123159530176596) (lf 88521357631633) (lf 88521357631633)) (lf 106115557105825) (lf 8634112179769926238370) (lf 3391829))) (node (node (node (lf 2617434119) (lf 98966247473176) (lf 2617434119) (lf 2617434119)) (lf 1044931881915941000) (lf 1679437) (lf 8855504637150434525356)) (node (node (lf 927837190414786694) (lf 1597603) (lf 927837190414786694) (lf 927837190414786694)) (lf 91882494649641645491191824) (lf 123709085524113) (lf 7449862207)) (node (node (lf 10478020867438799962124) (lf 16107618416) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 95509714816837451367415836) (lf 139103322218709) (lf 3457321)) (node (node (lf 123705863905425) (lf 125359358771296) (lf 123705863905425) (lf 123705863905425)) (lf 1613893) (lf 131407143297191) (lf 3490145))) (node (node (node (lf 40133852209157) (lf 86871887822876) (lf 40133852209157) (lf 40133852209157)) (lf 7315267629) (lf 8707854109071898083468) (lf 62129856716849)) (node (node (lf 1466515) (lf 16107044899) (lf 1466515) (lf 1466515)) (lf 132504104607889) (lf 186922882998340) (lf 1157561459784024256)) (node (node (lf 86441664369572614550798358) (lf 13422362691) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100905906333) (lf 6510338079) (lf 3506485)) (node (node (lf 55528357437477) (lf 2031846) (lf 55528357437477) (lf 55528357437477)) (lf 8412670170696942895236) (lf 128108608659625) (lf 3342703)))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 99135164195684672269221896) (lf 9150666052578913616040)) (node (node (lf 110512261177481) (lf 10603487262) (lf 110512261177481) (lf 110512261177481)) (lf 4228243495) (lf 1712209) (lf 2056371)) (node (node (lf 954848893111255172) (lf 16644374568) (lf 954848893111255172) (lf 954848893111255172)) (lf 12752183474) (lf 16846135515) (lf 3293453)) (node (node (lf 53330676293663) (lf 16913031292) (lf 53330676293663) (lf 53330676293663)) (lf 1581121) (lf 12986944728738332016672) (lf 3457353))) (node (node (node (lf 1122437) (lf 125353990062096) (lf 1122437) (lf 1122437)) (lf 10920688686960707141640) (lf 745551) (lf 110016824881924623630434348)) (node (node (lf 112711552966797) (lf 16644292638) (lf 112711552966797) (lf 112711552966797)) (lf 35737416622097) (lf 132505178595529) (lf 208915598770268)) (node (node (lf 10404369013426366930962) (lf 138550545711156) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 68723839311931) (lf 68725987057693) (lf 3440925)) (node (node (lf 106113677910169) (lf 15772319828) (lf 106113677910169) (lf 106113677910169)) (lf 1153027620231151792) (lf 1603340847951945796) (lf 3539285))) (node (node (node (lf 13355786375) (lf 13087473688) (lf 13355786375) (lf 13355786375)) (lf 10994736881380318609442) (lf 5436448781) (lf 7584210991)) (node (node (lf 44533509398537) (lf 14228414548) (lf 44533509398537) (lf 44533509398537)) (lf 106114751783057) (lf 8855378520966094717072) (lf 141304224751809)) (node (node (lf 10478164998020239958028) (lf 13087801408) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 103916399665309) (lf 139103322218653) (lf 3195179)) (node (node (lf 8264866511433774596240) (lf 131956428636256) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 55531042086981) (lf 1071984270166769830) (lf 3424613))) (node (node (node (lf 40134926082057) (lf 98966515908636) (lf 40134926082057) (lf 40134926082057)) (lf 7315365933) (lf 7449747535) (lf 13577312605488510795824)) (node (node (lf 12147957907) (lf 16912449571) (lf 12147957907) (lf 12147957907)) (lf 8855301943827497320592) (lf 120960574963908) (lf 3227907)) (node (node (lf 122608365592731) (lf 1753155) (lf 122608365592731) (lf 122608365592731)) (lf 35738356244511) (lf 123710025195679) (lf 3277117)) (node (node (lf 55528894341157) (lf 2031723) (lf 55528894341157) (lf 55528894341157)) (lf 118211393167559) (lf 136904835915977) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (lf 100616656707719) (lf 128106595147973) (lf 1958123)) (node (node (lf 1155085) (lf 12215107614) (lf 1155085) (lf 1155085)) (lf 11879702671) (lf 53331750412305) (lf 137454121795762)) (node (node (lf 17044108140551) (lf 12080144436) (lf 17044108140551) (lf 17044108140551)) (lf 4094124059) (lf 14698569883) (lf 3440913)) (node (node (lf 35736342732817) (lf 125357748158536) (lf 35736342732817) (lf 35736342732817)) (lf 1441187619047702560) (lf 141302345490593) (lf 3195211))) (node (node (node (lf 1351813) (lf 131951059927056) (lf 1351813) (lf 1351813)) (lf 10920940892388331913224) (lf 1794253) (lf 132507057823917)) (node (node (lf 9961593105864873598982) (lf 12080021539) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 35737416605713) (lf 132505178595473) (lf 1711436585126035516)) (node (node (lf 102814874558611) (lf 13423263816) (lf 102814874558611) (lf 102814874558611)) (lf 35738221977629) (lf 105181121517887267174711324) (lf 3522847)) (node (node (lf 123708011454623) (lf 15034138720) (lf 123708011454623) (lf 123708011454623)) (lf 1153027620096835744) (lf 130307766132933) (lf 3293533))) (node (node (node (lf 891803995215036551) (lf 123155503644696) (lf 891803995215036551) (lf 891803995215036551)) (lf 1532079) (lf 14027432133) (lf 132507192058031)) (node (node (lf 7674566190327676371080) (lf 15033720928) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318390276241) (lf 14295916691) (lf 141303956250849)) (node (node (lf 14832378013) (lf 123158187999296) (lf 14832378013) (lf 14832378013)) (lf 106115557138589) (lf 139103053652125) (lf 3326251)) (node (node (lf 303139) (lf 15301697636) (lf 303139) (lf 303139)) (lf 112713432342661) (lf 62129454227497) (lf 3228009))) (node (node (node (lf 110510650499207) (lf 13087506460) (lf 110510650499207) (lf 110510650499207)) (lf 12684992677) (lf 7449731087) (lf 132507057856721)) (node (node (lf 14295670931) (lf 105564391079976) (lf 14295670931) (lf 14295670931)) (lf 12550856883) (lf 14430126278) (lf 3318163)) (node (node (lf 999903581619609754) (lf 15301640259) (lf 999903581619609754) (lf 999903581619609754)) (lf 4362592287) (lf 122610245099679) (lf 3408193)) (node (node (lf 95119098552453) (lf 16644964464) (lf 95119098552453) (lf 95119098552453)) (lf 118210990497927) (lf 132506789388489) (lf 3252619)))) (node (node (node (node (lf 873787397950718084) (lf 9663963152) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875364007) (lf 128106595131529) (lf 68727060930661)) (node (node (lf 86321394720901) (lf 116558836432926) (lf 86321394720901) (lf 86321394720901)) (lf 16040452263) (lf 53331750395921) (lf 2040040)) (node (node (lf 1261056276323049494) (lf 14362771508) (lf 1261056276323049494) (lf 1261056276323049494)) (lf 12685107355) (lf 68725987057755) (lf 3326231)) (node (node (lf 53328528744465) (lf 131954818023496) (lf 53328528744465) (lf 53328528744465)) (lf 106115691421873) (lf 9445746397716005126304) (lf 3342667))) (node (node (node (lf 1543577607) (lf 86871619387416) (lf 1543577607) (lf 1543577607)) (lf 1044931881915957412) (lf 1925327) (lf 139104127590605)) (node (node (lf 96217938927759) (lf 12885426211) (lf 96217938927759) (lf 96217938927759)) (lf 62125695639569) (lf 132506252353741) (lf 1153060609606910140)) (node (node (lf 981871590655615122) (lf 15302312036) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723839311901) (lf 139103053766869) (lf 3227943)) (node (node (lf 106113677893777) (lf 1925334) (lf 106113677893777) (lf 106113677893777)) (lf 1614019) (lf 1044961022799544484) (lf 3375457))) (node (node (node (lf 40133852209159) (lf 15771828248) (lf 40133852209159) (lf 40133852209159)) (lf 1417261) (lf 14832738501) (lf 1080995317913600174)) (node (node (lf 7674638256168252833928) (lf 1884323) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833297) (lf 1744981) (lf 1157563659344281824)) (node (node (lf 18144022454295) (lf 15772155968) (lf 18144022454295) (lf 18144022454295)) (lf 139101174472861) (lf 6510338139) (lf 3375413)) (node (node (lf 1466531) (lf 138553766936676) (lf 1466531) (lf 1466531)) (lf 125907840311429) (lf 1621357445551554600) (lf 3309933))) (node (node (node (lf 84122371432581) (lf 123155772080156) (lf 84122371432581) (lf 84122371432581)) (lf 15906349229) (lf 14027448463) (lf 9445818464107210014928)) (node (node (lf 12147957893) (lf 116559507521576) (lf 12147957893) (lf 12147957893)) (lf 169328817643556) (lf 53332287332377) (lf 3449251)) (node (node (lf 18144022470681) (lf 1925187) (lf 18144022470681) (lf 18144022470681)) (lf 106115691405495) (lf 1843297) (lf 3522881)) (node (lf 125905424130181) (lf 127008023044231) (lf 128108474212521) (lf 3375485))))) (node (node (node (node (node (lf 155653) (lf 3506557) (lf 155653) (lf 155653)) (lf 8412490009117514285188) (lf 44535120453701) (lf 9150666052579048063176)) (node (node (lf 110512261111941) (lf 131951865233436) (lf 110512261111941) (lf 110512261111941)) (lf 4228259887) (lf 14966972559) (lf 9445818463007429755056)) (node (node (lf 14295670941) (lf 11275165736) (lf 14295670941) (lf 14295670941)) (lf 103366241173668) (lf 6241869851) (lf 3178761)) (node (node (lf 53328528793625) (lf 2031683) (lf 53328528793625) (lf 53328528793625)) (lf 105015911309471) (lf 106389051217826615441096736) (lf 3293511))) (node (node (node (lf 4630618117) (lf 109960827043856) (lf 4630618117) (lf 4630618117)) (lf 1384489) (lf 1044949476249747592) (lf 68726792429645)) (node (node (lf 95118293049477) (lf 10604077086) (lf 95118293049477) (lf 95118293049477)) (lf 1450033) (lf 101553901283135817486237712) (lf 1135045110511911098)) (node (node (lf 1269787) (lf 15772057652) (lf 1269787) (lf 1269787)) (lf 1548349) (lf 53332555767837) (lf 3490073)) (node (node (lf 106113677910173) (lf 125358553464916) (lf 106113677910173) (lf 106113677910173)) (lf 141300197728417) (lf 1876069) (lf 3424597))) (node (node (node (lf 4765048839) (lf 12215058456) (lf 4765048839) (lf 4765048839)) (lf 385069) (lf 5436448837) (lf 9298240007368015970476)) (node (node (lf 927837191354310790) (lf 13422362659) (lf 927837191354310790) (lf 927837191354310790)) (lf 106114751783081) (lf 132505178546321) (lf 210014103650366)) (node (node (lf 10478164982626875817996) (lf 2031798) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 106115557187765) (lf 123709890928797) (lf 3506473)) (node (node (lf 123708011454617) (lf 15436873824) (lf 123708011454617) (lf 123708011454617)) (lf 55530505183301) (lf 1071984270166999238) (lf 3514795))) (node (node (node (lf 22541666230281) (lf 10469269532) (lf 22541666230281) (lf 22541666230281)) (lf 4094009381) (lf 1695823) (lf 62129722499121)) (node (node (lf 1728659) (lf 16107462768) (lf 1728659) (lf 1728659)) (lf 7084346957107568115856) (lf 186923151433796) (lf 3162371)) (node (node (lf 86441664369572614550798350) (lf 13423370312) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 7084401006900703232156) (lf 6375989279) (lf 3522869)) (node (node (lf 29139809902597) (lf 16913318012) (lf 29139809902597) (lf 29139809902597)) (lf 8412670172895966150788) (lf 136905372803303) (lf 3375473)))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (lf 1324083581831888902) (lf 99135754527523827993837576) (lf 893035)) (node (node (lf 110512261243017) (lf 10940039198) (lf 110512261243017) (lf 110512261243017)) (lf 7449468967) (lf 53331750412361) (lf 1859795)) (node (node (lf 954862087250788484) (lf 138549740404776) (lf 954862087250788484) (lf 954862087250788484)) (lf 12282380454) (lf 14967070931) (lf 3326221)) (node (node (lf 18143888220177) (lf 116561655005256) (lf 18143888220177) (lf 18143888220177)) (lf 35738356260913) (lf 12986944727638820388896) (lf 3490121))) (node (node (node (lf 11074084997) (lf 15436218384) (lf 11074084997) (lf 11074084997)) (lf 10920940892388331929636) (lf 12175328519692063703106) (lf 110016824868412175078228012)) (node (node (lf 918828892453707908) (lf 138549069316126) (lf 918828892453707908) (lf 918828892453707908)) (lf 62126769446959) (lf 114912858284177) (lf 208915598770236)) (node (node (lf 87421711769747) (lf 12886392896) (lf 87421711769747) (lf 87421711769747)) (lf 33539064504349) (lf 68725718556749) (lf 3490077)) (node (node (lf 123705863954585) (lf 131955623329876) (lf 123705863954585) (lf 123705863954585)) (lf 1153027620231151776) (lf 1603340847951945764) (lf 3359067))) (node (node (node (lf 11208351879) (lf 109961363914776) (lf 11208351879) (lf 11208351879)) (lf 1433773) (lf 6241755205) (lf 7449731119)) (node (node (lf 82209907429036952849072136) (lf 1753123) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 132504104607919) (lf 8855446076609906966672) (lf 141304224686305)) (node (node (lf 12684861595) (lf 109964048269376) (lf 12684861595) (lf 12684861595)) (lf 139100906021045) (lf 139103053717709) (lf 3244331)) (node (node (lf 8265006124671624773784) (lf 16644833376) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 97926681115943859833552900) (lf 1071983720075411622) (lf 3457381))) (node (node (node (lf 79791760605864921497911300) (lf 12215091228) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879686309) (lf 5436465167) (lf 13577312605488242360368)) (node (node (lf 14295441555) (lf 16912769148) (lf 14295441555) (lf 14295441555)) (lf 12282405043) (lf 122609976631495) (lf 3252619)) (node (node (lf 122608365592719) (lf 1753283) (lf 122608365592719) (lf 122608365592719)) (lf 4362592315) (lf 123710025162959) (lf 3211583)) (node (node (lf 55528894275589) (lf 2031851) (lf 55528894275589) (lf 55528894275589)) (lf 127007486189767) (lf 136904835915945) (lf 3482023)))) (node (node (node (node (lf 1597575) (lf 83572547584016) (lf 1597575) (lf 1597575)) (lf 127005875314855) (lf 114912455614601) (lf 1925347)) (node (node (lf 15944059559941) (lf 105563719991326) (lf 15944059559941) (lf 15944059559941)) (lf 16040468655) (lf 53331750395977) (lf 17181909224)) (node (node (lf 1252017190627065862) (lf 13087703092) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 4228341787) (lf 9224371956933029675162) (lf 3457297)) (node (node (lf 53328528777233) (lf 15436677192) (lf 53328528777233) (lf 53328528777233)) (lf 11806208975238779502624) (lf 1153045214564942032) (lf 3244363))) (node (node (node (lf 1613957) (lf 16644177936) (lf 1613957) (lf 1613957)) (lf 128104447402149) (lf 1925325) (lf 139104396091597)) (node (node (lf 87420906365063) (lf 12080930868) (lf 87420906365063) (lf 87420906365063)) (lf 62126769446957) (lf 123709085556937) (lf 1711436585126035516)) (node (node (lf 120407060603027) (lf 14228570196) (lf 120407060603027) (lf 120407060603027)) (lf 68723839311925) (lf 123709890978005) (lf 3227941)) (node (node (lf 88521223381137) (lf 15302574180) (lf 88521223381137) (lf 88521223381137)) (lf 1597507) (lf 128108474179749) (lf 3342685))) (node (node (node (lf 1122313) (lf 125354526933016) (lf 1122313) (lf 1122313)) (lf 1925295) (lf 14832771277) (lf 132507191861423)) (node (node (lf 7674638247921714299016) (lf 15301640227) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030833321) (lf 14698602707) (lf 141303956250817)) (node (node (lf 121508719730829) (lf 125357211287616) (lf 121508719730829) (lf 121508719730829)) (lf 139101174472885) (lf 8265136760400524181660) (lf 3178801)) (node (node (lf 319523) (lf 15772450916) (lf 319523) (lf 319523)) (lf 125908377215173) (lf 57731139051561) (lf 3342697))) (node (node (node (lf 92919001325703) (lf 109961632350236) (lf 92919001325703) (lf 92919001325703)) (lf 11611185293) (lf 14027448519) (lf 141303419347153)) (node (node (lf 10537345157) (lf 11274838056) (lf 10537345157) (lf 10537345157)) (lf 12282388627) (lf 14899929286) (lf 3326211)) (node (node (lf 8191210140627843104910) (lf 15302418532) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 4228341791) (lf 122609976598687) (lf 3440961)) (node (node (lf 125905692598437) (lf 138554572243056) (lf 125905692598437) (lf 125905692598437)) (lf 127007083520135) (lf 132506789388457) (lf 3449251)))) (node (node (node (node (lf 1089541) (lf 92368640737296) (lf 1089541) (lf 1089541)) (lf 127005338427527) (lf 1044949476249747652) (lf 62129722662989)) (node (node (lf 95117487743109) (lf 14362591262) (lf 95117487743109) (lf 95117487743109)) (lf 12819226767) (lf 62128917192777) (lf 17181909224)) (node (node (lf 1261056275853262856) (lf 123157382692916) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 16845873339) (lf 53332555816989) (lf 3375385)) (node (node (lf 53330676293657) (lf 16644636744) (lf 53330676293657) (lf 53330676293657)) (lf 106115691421857) (lf 1153045214564843680) (lf 3178833))) (node (node (node (lf 2617319431) (lf 10200834072) (lf 2617319431) (lf 2617319431)) (lf 8560081976655523119240) (lf 1794243) (lf 139104127590573)) (node (node (lf 113810124972175) (lf 12886237248) (lf 113810124972175) (lf 113810124972175)) (lf 62126769446929) (lf 123709085556881) (lf 1153060609606779068)) (node (node (lf 981886983818403986) (lf 1884342) (lf 981886983818403986) (lf 981886983818403986)) (lf 33538661785629) (lf 121510733455517) (lf 3326247)) (node (node (lf 123705863938193) (lf 16107880560) (lf 123705863938193) (lf 123705863938193)) (lf 1630403) (lf 1062975421309026468) (lf 3408225))) (node (node (node (lf 40134925950983) (lf 131951596797976) (lf 40134925950983) (lf 40134925950983)) (lf 3288703013) (lf 15906480325) (lf 1076488969238724782)) (node (node (lf 1204243) (lf 1925155) (lf 1204243) (lf 1204243)) (lf 106114751733905) (lf 1531274456747122756) (lf 1157563659344281792)) (node (node (lf 34636831121431) (lf 131954281152576) (lf 34636831121431) (lf 34636831121431)) (lf 103915996946589) (lf 53332690034719) (lf 3391797)) (node (node (lf 1859747) (lf 1884267) (lf 1859747) (lf 1859747)) (lf 125908377182341) (lf 132506789404901) (lf 3211631))) (node (node (node (lf 92918464454789) (lf 125354795368476) (lf 92918464454789) (lf 92918464454789)) (lf 15906218125) (lf 14966972615) (lf 9445818464107210014896)) (node (node (lf 14295441541) (lf 14362673192) (lf 14295441541) (lf 14295441541)) (lf 20670021685) (lf 48933972287513) (lf 3457285)) (node (node (lf 35736342749213) (lf 1597547) (lf 35736342749213) (lf 35736342749213)) (lf 106115691405471) (lf 53332690051153) (lf 3547567)) (node (lf 125906229502117) (lf 7896134315035445444742) (lf 136905372803273) (lf 3391869))))) (node (node (node (node (node (lf 548869) (lf 3539325) (lf 548869) (lf 548869)) (lf 8412526037914533249156) (lf 57729796874249) (lf 9150666052579048063144)) (node (node (lf 92919001391241) (lf 16644276252) (lf 92919001391241) (lf 92919001391241)) (lf 3288719375) (lf 16040714383) (lf 2056419)) (node (node (lf 14295670917) (lf 15771959336) (lf 14295670917) (lf 14295670917)) (lf 105015642841255) (lf 1558297154291458074) (lf 3293449)) (node (node (lf 35736342749201) (lf 2031811) (lf 35736342749201) (lf 35736342749201)) (lf 105015642808479) (lf 12986944728738600517664) (lf 3408201))) (node (node (node (lf 9592613182895642705925) (lf 14362476560) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 26940786647049) (lf 1044949476249731208) (lf 68726792429613)) (node (node (lf 112710479093893) (lf 15771877406) (lf 112710479093893) (lf 112710479093893)) (lf 35737416622121) (lf 101553901350691461298487312) (lf 2072701)) (node (node (lf 32437673631771) (lf 131953475846196) (lf 32437673631771) (lf 32437673631771)) (lf 35738222026805) (lf 68725987057741) (lf 3522841)) (node (node (lf 123705863954589) (lf 15436775508) (lf 123705863954589) (lf 123705863954589)) (lf 141300197630113) (lf 59930430971973) (lf 3473749))) (node (node (node (lf 9597689991) (lf 105563317338136) (lf 9597689991) (lf 9597689991)) (lf 483373) (lf 6241787981) (lf 1957999)) (node (node (lf 1187857) (lf 13423108168) (lf 1187857) (lf 1187857)) (lf 97318524493969) (lf 132506252353681) (lf 141304224751857)) (node (node (lf 10478164998020239958042) (lf 16912924796) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 106115557187741) (lf 139103322218701) (lf 3522857)) (node (node (lf 123708011454609) (lf 15033262176) (lf 123708011454609) (lf 123708011454609)) (lf 55531042054213) (lf 1071984270166999206) (lf 3539297))) (node (node (node (lf 40133852274697) (lf 10940022812) (lf 40133852274697) (lf 40133852274697)) (lf 3020201997) (lf 5436465223) (lf 13577312605488510992464)) (node (node (lf 14161240211) (lf 2031651) (lf 14161240211) (lf 14161240211)) (lf 8855301943827497320616) (lf 1531274456747122756) (lf 3187075)) (node (node (lf 122608365609119) (lf 14227767363) (lf 122608365609119) (lf 122608365609119)) (lf 9298010295745849426076) (lf 12913153249393756454942) (lf 3391803)) (node (node (lf 55528894308389) (lf 16107044971) (lf 55528894308389) (lf 55528894308389)) (lf 1630279) (lf 132506789404873) (lf 3408241)))) (node (node (node (node (lf 1335429) (lf 3473791) (lf 1335429) (lf 1335429)) (lf 100617059377319) (lf 99135754527527676485877768) (lf 909419)) (node (node (lf 7379454313395251101828) (lf 92369580261406) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879702695) (lf 62127843434569) (lf 1859763)) (node (node (lf 954862087519223940) (lf 12215287860) (lf 954862087519223940) (lf 954862087519223940)) (lf 12752183462) (lf 16846151899) (lf 3211535)) (node (node (lf 35736342732825) (lf 14362935368) (lf 35736342732825) (lf 35736342732825)) (lf 11806208975238779502624) (lf 141302345490653) (lf 3539273))) (node (node (node (lf 13221568645) (lf 9664552976) (lf 13221568645) (lf 13221568645)) (lf 10920940888539839889416) (lf 1695949) (lf 139104396091621)) (node (node (lf 1171471) (lf 11274616867) (lf 1171471) (lf 1171471)) (lf 35737416605737) (lf 132506252353743) (lf 208915598639164)) (node (node (lf 102815008792731) (lf 1491011) (lf 102815008792731) (lf 102815008792731)) (lf 68723570860085) (lf 68725718556701) (lf 3522845)) (node (node (lf 106113677910161) (lf 16644735060) (lf 106113677910161) (lf 106113677910161)) (lf 9445602264933595480224) (lf 1603338648727093284) (lf 3178845))) (node (node (node (lf 13355835527) (lf 116558433779736) (lf 13355835527) (lf 13355835527)) (lf 1532077) (lf 5167947789) (lf 13503521126143666798638)) (node (node (lf 82209907429036952849055752) (lf 1753251) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 132503030849681) (lf 14430150867) (lf 141304224686273)) (node (node (lf 103914386186381) (lf 116561118134336) (lf 103914386186381) (lf 103914386186381)) (lf 139100906021021) (lf 121510330736797) (lf 3260715)) (node (node (lf 8265006124671624773776) (lf 138553498501216) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 117111747322053) (lf 1908841) (lf 3506533))) (node (node (node (lf 84122371432583) (lf 105563585773596) (lf 84122371432583) (lf 84122371432583)) (lf 12685025453) (lf 6375989319) (lf 13577312604388730732592)) (node (node (lf 12147990675) (lf 98967321215016) (lf 12147990675) (lf 12147990675)) (lf 12550840499) (lf 122060220809414) (lf 3260675)) (node (node (lf 855771900802187406) (lf 15033172035) (lf 855771900802187406) (lf 855771900802187406)) (lf 35738356146207) (lf 123710025162911) (lf 3350935)) (node (node (lf 88255274378863047984037892) (lf 16912449643) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 113812943986823) (lf 128108608430249) (lf 3506545)))) (node (node (node (node (lf 1335443) (lf 85771570872336) (lf 1335443) (lf 1335443)) (lf 127004935774343) (lf 128106595147913) (lf 2056427)) (node (node (lf 9887797121270329483268) (lf 13087522846) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819226791) (lf 62127843418185) (lf 17181909224)) (node (node (lf 1253401) (lf 109963242962996) (lf 1253401) (lf 1253401)) (lf 1414164371881811994) (lf 1810525) (lf 3277079)) (node (node (lf 53330676293661) (lf 13422649416) (lf 53330676293661) (lf 53330676293661)) (lf 1441187619047604256) (lf 1013431976714698912) (lf 3260747))) (node (node (node (lf 13221798021) (lf 138548129792016) (lf 13221798021) (lf 13221798021)) (lf 128104447402121) (lf 1695939) (lf 139104396091565)) (node (node (lf 96216999387271) (lf 1490979) (lf 96216999387271) (lf 96216999387271)) (lf 35737416572945) (lf 132505178579145) (lf 141304224768237)) (node (node (lf 120409073885339) (lf 1753270) (lf 120409073885339) (lf 120409073885339)) (lf 35738221912093) (lf 139103322218715) (lf 3309861)) (node (node (lf 106113677893785) (lf 1884374) (lf 106113677893785) (lf 106113677893785)) (lf 565315) (lf 1062977070778040516) (lf 3211615))) (node (node (node (lf 13745036271623) (lf 15436283928) (lf 13745036271623) (lf 13745036271623)) (lf 1532067) (lf 15906513101) (lf 131407143362735)) (node (node (lf 7674638256168252850316) (lf 15302156388) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751766673) (lf 14430134419) (lf 141303956119745)) (node (node (lf 8117414157133615939724) (lf 15436611648) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557073053) (lf 9298167940976811278492) (lf 3211569)) (node (node (lf 1351843) (lf 131956697071716) (lf 1351843) (lf 1351843)) (lf 125907571875973) (lf 62129453998121) (lf 3178861))) (node (node (node (lf 110511187370119) (lf 116558702215196) (lf 110511187370119) (lf 110511187370119)) (lf 15906218149) (lf 14966989007) (lf 141303419347121)) (node (node (lf 12147990681) (lf 13087604776) (lf 12147990681) (lf 12147990681)) (lf 12550824083) (lf 122060220809414) (lf 3350935)) (node (node (lf 999903581619609742) (lf 1884227) (lf 999903581619609742) (lf 999903581619609742)) (lf 4228243487) (lf 1008928926708973774) (lf 3473729)) (node (node (lf 99517145063557) (lf 16913465468) (lf 99517145063557) (lf 99517145063557)) (lf 127008023109831) (lf 136904835899593) (lf 3187075)))) (node (node (node (node (lf 872488965) (lf 98965710602256) (lf 872488965) (lf 872488965)) (lf 127005875298439) (lf 936859236700815496) (lf 62129722662957)) (node (node (lf 95118293082253) (lf 123155906297886) (lf 95118293082253) (lf 95118293082253)) (lf 16040583343) (lf 53331750363153) (lf 16980599003)) (node (node (lf 10330573015638421454856) (lf 125356405981236) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12819325083) (lf 68725718605909) (lf 3408153)) (node (node (lf 53330676293649) (lf 138551887888456) (lf 53330676293649) (lf 53330676293649)) (lf 141300197744829) (lf 1153045214430625952) (lf 3293521))) (node (node (node (lf 4764803079) (lf 10939990040) (lf 4764803079) (lf 4764803079)) (lf 1044928033423917192) (lf 1925339) (lf 130307497500845)) (node (node (lf 96217938911367) (lf 1597475) (lf 96217938911367) (lf 96217938911367)) (lf 91880723694654925561987088) (lf 132505178579089) (lf 1139548160517701820)) (node (node (lf 981886983952621714) (lf 1491051) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723570810925) (lf 139103053766813) (lf 3408169)) (node (node (lf 123708011454621) (lf 2031830) (lf 123708011454621) (lf 123708011454621)) (lf 1728707) (lf 1062977070777794724) (lf 3440993))) (node (node (node (lf 13745036271621) (lf 16644243480) (lf 13745036271621) (lf 13745036271621)) (lf 4094042157) (lf 13758931085) (lf 1974385)) (node (node (lf 1812127763) (lf 1335403) (lf 1812127763) (lf 1812127763)) (lf 132504104607913) (lf 1531274456747122756) (lf 1157563659344150720)) (node (node (lf 52229017165847) (lf 16644571200) (lf 52229017165847) (lf 52229017165847)) (lf 139100905971885) (lf 6510338127) (lf 3424565)) (node (node (lf 1351717) (lf 1925350) (lf 1351717) (lf 1351717)) (lf 7822338331541218279556) (lf 136904835916005) (lf 3285391))) (node (node (node (lf 110510650499205) (lf 15436316700) (lf 110510650499205) (lf 110510650499205)) (lf 8707709976289488437388) (lf 16040714439) (lf 8892402629997261095088)) (node (node (lf 14295670937) (lf 123156577386536) (lf 14295670937) (lf 14295670937)) (lf 20669964324) (lf 53332287234073) (lf 3482023)) (node (node (lf 53328528793629) (lf 1925315) (lf 53328528793629) (lf 53328528793629)) (lf 106115691372719) (lf 53332690051105) (lf 3227973)) (node (lf 125905692565637) (lf 8486430125394151096454) (lf 136905372803241) (lf 3416479))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359103) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8412526040113556504708) (lf 99135754527527676485877828) (lf 8855486620552901755048)) (node (node (lf 110511187435657) (lf 138548935098396) (lf 110511187435657) (lf 110511187435657)) (lf 7449485359) (lf 8781650092566125265038) (lf 2056403)) (node (node (lf 810733705035399300) (lf 131952670539816) (lf 810733705035399300) (lf 810733705035399300)) (lf 104465887019174) (lf 14967087323) (lf 3178765)) (node (node (lf 53328528793617) (lf 16912449603) (lf 53328528793617) (lf 53328528793617)) (lf 864796144299262110) (lf 12986944728738600452128) (lf 3424585))) (node (node (node (lf 9463472261) (lf 123154966773776) (lf 9463472261) (lf 9463472261)) (lf 57727112224777) (lf 647245) (lf 110016382146554406048989228)) (node (node (lf 112711552835717) (lf 131951999451166) (lf 112711552835717) (lf 112711552835717)) (lf 62125695688745) (lf 123709085573321) (lf 68726792364093)) (node (node (lf 50029859676187) (lf 16644472884) (lf 50029859676187) (lf 50029859676187)) (lf 35738222026781) (lf 53332555702301) (lf 3244315)) (node (node (lf 88521357598865) (lf 14227955796) (lf 88521357598865) (lf 88521357598865)) (lf 869299194305052832) (lf 59930162274341) (lf 3490133))) (node (node (node (lf 11208302727) (lf 10201096216) (lf 11208302727) (lf 11208302727)) (lf 876591) (lf 7315529805) (lf 7584211023)) (node (node (lf 26939175837705) (lf 14227767331) (lf 26939175837705) (lf 26939175837705)) (lf 132503030849705) (lf 8855446076609906966728) (lf 141304224751841)) (node (node (lf 85837127663781805736280076) (lf 12885450816) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 139101174472891) (lf 123709890863261) (lf 3162411)) (node (node (lf 7084274890716363292816) (lf 15772418144) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 55530236715013) (lf 1044962122311188646) (lf 3391845))) (node (node (node (lf 40134926016521) (lf 92369446043676) (lf 40134926016521) (lf 40134926016521)) (lf 4094009357) (lf 6376005711) (lf 13577312605488510992432)) (node (node (lf 10537345171) (lf 2031779) (lf 10537345171) (lf 10537345171)) (lf 8855234388183685070992) (lf 14832804037) (lf 3195139)) (node (node (lf 105014032031887) (lf 14228676692) (lf 105014032031887) (lf 105014032031887)) (lf 1564735) (lf 123710025195735) (lf 3178813)) (node (node (lf 55528088969221) (lf 16108052592) (lf 55528088969221) (lf 55528088969221)) (lf 1468216364241534982) (lf 132506789404841) (lf 3441009)))) (node (node (node (node (lf 1597573) (lf 3506559) (lf 1597573) (lf 1597573)) (lf 127005338443943) (lf 99135754527527676485861384) (lf 1941739)) (node (node (lf 7379454317793297612932) (lf 98966650126366) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12819243183) (lf 62128917192783) (lf 1728691)) (node (node (lf 17044108140563) (lf 105565196386356) (lf 17044108140563) (lf 17044108140563)) (lf 104465887019174) (lf 14967070875) (lf 3293455)) (node (node (lf 53328528777241) (lf 123158724870216) (lf 53328528777241) (lf 53328528777241)) (lf 1441187619047702576) (lf 123710025212065) (lf 3162443))) (node (node (node (lf 11074117765) (lf 15771762704) (lf 11074117765) (lf 11074117765)) (lf 10920940892388331929608) (lf 1679555) (lf 132507057823949)) (node (node (lf 9961593105863934074886) (lf 11275624488) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 62125695672361) (lf 123709085573265) (lf 1711436585126035516)) (node (node (lf 120407194837147) (lf 1597622) (lf 120407194837147) (lf 120407194837147)) (lf 35738221977645) (lf 105181121531399715726917660) (lf 3359007)) (node (node (lf 123705863954577) (lf 138552693194836) (lf 123705863954577) (lf 123705863954577)) (lf 1153027620231053472) (lf 13134568226422339960868) (lf 3277149))) (node (node (node (lf 13356032135) (lf 14362542104) (lf 13356032135) (lf 13356032135)) (lf 1925293) (lf 7315628109) (lf 132507192058063)) (node (node (lf 6493974569610265067656) (lf 15033172003) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751766697) (lf 14698586323) (lf 141304224555201)) (node (node (lf 12684894365) (lf 14362869824) (lf 12684894365) (lf 12684894365)) (lf 106115557138605) (lf 139103053717661) (lf 3309867)) (node (node (lf 1335331) (lf 15436906596) (lf 1335331) (lf 1335331)) (lf 125907840344261) (lf 62129454227529) (lf 3539301))) (node (node (node (lf 92918464454791) (lf 10469531676) (lf 92918464454791) (lf 92918464454791)) (lf 15906250925) (lf 7449731143) (lf 141303419363565)) (node (node (lf 14295474323) (lf 12215189544) (lf 14295474323) (lf 14295474323)) (lf 12148170899) (lf 14899929298) (lf 3293443)) (node (node (lf 999887088878043278) (lf 15033983072) (lf 999887088878043278) (lf 999887088878043278)) (lf 4362592303) (lf 123710025097375) (lf 3375425)) (node (node (lf 99517413531813) (lf 16913358972) (lf 99517413531813) (lf 99517413531813)) (lf 127008023060679) (lf 136905372803301) (lf 3539313)))) (node (node (node (node (lf 1597587) (lf 86871082516496) (lf 1597587) (lf 1597587)) (lf 100617059360903) (lf 128107132035269) (lf 1941613)) (node (node (lf 9887797121271134789636) (lf 109961766567966) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11745419407) (lf 62128917192781) (lf 2097401)) (node (node (lf 1261025489527685128) (lf 116560312827956) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12819341499) (lf 53332555817045) (lf 3293463)) (node (node (lf 35736342700049) (lf 15772221512) (lf 35736342700049) (lf 35736342700049)) (lf 1441187618913386528) (lf 1153045214564941984) (lf 3293515))) (node (node (node (lf 1105927) (lf 85772107743256) (lf 1105927) (lf 1105927)) (lf 792726454291169416) (lf 1794255) (lf 132507057627309)) (node (node (lf 113809185431687) (lf 1491107) (lf 113809185431687) (lf 113809185431687)) (lf 62126769446953) (lf 114912724066449) (lf 1153060609606910172)) (node (node (lf 102815008776339) (lf 15033876576) (lf 102815008776339) (lf 102815008776339)) (lf 68723839311917) (lf 123709890977949) (lf 3211559)) (node (node (lf 123705863938201) (lf 1753195) (lf 123705863938201) (lf 123705863938201)) (lf 581699) (lf 1062977070778040484) (lf 3318163))) (node (node (node (lf 22541666164743) (lf 10201423896) (lf 22541666164743) (lf 22541666164743)) (lf 1053944579064430754) (lf 14027432077) (lf 1080995317913796814)) (node (node (lf 7674638256168252850312) (lf 1884195) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607917) (lf 14698569875) (lf 141303419248833)) (node (node (lf 1302559) (lf 12885778496) (lf 1302559) (lf 1302559)) (lf 139101174472877) (lf 1826911) (lf 3244337)) (node (node (lf 1368227) (lf 16644866148) (lf 1368227) (lf 1368227)) (lf 125908377247941) (lf 1621357445551784008) (lf 3244397))) (node (node (node (lf 110512261111943) (lf 14362574876) (lf 110512261111943) (lf 110512261111943)) (lf 12684992653) (lf 16040730831) (lf 141303419314385)) (node (node (lf 14295474329) (lf 109962437656616) (lf 14295474329) (lf 14295474329)) (lf 1482805) (lf 53332287332425) (lf 3416479)) (node (node (lf 1318945) (lf 1884355) (lf 1318945) (lf 1318945)) (lf 11732417495893935505438) (lf 1008928926708908190) (lf 3506497)) (node (lf 125906229469349) (lf 118211393151111) (lf 136904835899561) (lf 3219847)))) (node (node (node (node (lf 2483101701) (lf 12214992912) (lf 2483101701) (lf 2483101701)) (lf 6715398561535624495238) (lf 8560226109437932765320) (lf 68727060930637)) (node (node (lf 112710479126669) (lf 125354929586206) (lf 112710479126669) (lf 112710479126669)) (lf 16040452239) (lf 62127843385361) (lf 16980598971)) (node (node (lf 1261056276323049480) (lf 15436513332) (lf 1261056276323049480) (lf 1261056276323049480)) (lf 16845889723) (lf 53332555767885) (lf 3424537)) (node (node (lf 88521357631641) (lf 14363033684) (lf 88521357631641) (lf 88521357631641)) (lf 141300197744801) (lf 15504023779) (lf 3375445))) (node (node (node (lf 1543626759) (lf 92369177608216) (lf 1543626759) (lf 1543626759)) (lf 1044931881915957384) (lf 1053962173398220994) (lf 139104127393965)) (node (node (lf 783713206245908614) (lf 1335363) (lf 783713206245908614) (lf 783713206245908614)) (lf 91882494582086001678942224) (lf 132506252353737) (lf 1153060608667254972)) (node (node (lf 1286173) (lf 1925302) (lf 1286173) (lf 1286173)) (lf 68723570810909) (lf 123709890928845) (lf 3424553)) (node (node (lf 106113677861009) (lf 16913186940) (lf 106113677861009) (lf 106113677861009)) (lf 1859779) (lf 128108608413863) (lf 3473761))) (node (node (node (lf 22541666164741) (lf 138548666662936) (lf 22541666164741) (lf 22541666164741)) (lf 3288702989) (lf 15906480269) (lf 62129856946225)) (node (node (lf 1269907) (lf 1925283) (lf 1269907) (lf 1269907)) (lf 132503030800529) (lf 186923151458389) (lf 1157563658807279808)) (node (node (lf 34636696870935) (lf 138551351017536) (lf 34636696870935) (lf 34636696870935)) (lf 139100905971869) (lf 53332689936415) (lf 3473717)) (node (node (lf 29140078370853) (lf 16108011632) (lf 29140078370853) (lf 29140078370853)) (lf 8412634141899923931268) (lf 128108608659657) (lf 3309935))) (node (node (node (lf 92919001325701) (lf 10469859356) (lf 92919001325701) (lf 92919001325701)) (lf 1433647) (lf 13893165199) (lf 9445818464107209818288)) (node (node (lf 12147990661) (lf 125355600674856) (lf 12147990661) (lf 12147990661)) (lf 169328817643556) (lf 1794139) (lf 3514795)) (node (node (lf 18144022437905) (lf 16107044931) (lf 18144022437905) (lf 18144022437905)) (lf 106115691372703) (lf 53332689952801) (lf 3211591)) (node (lf 125906229436549) (lf 8486466157489704943750) (lf 132506789159081) (lf 3441021))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcc435e854f1109 0x1fcc3de49f78646 0x27ee2c289f98e3e 0x1aa24fec2eb0611) (w 0x16bc3e486f90ffe 0x27fe30c83c50b9e 0x1fea3e3c7fd0f8d 0x280e3dd8a018ffa)) (q (w 0x281e2c28a058d52 0x1712504c29f0181 0x2dc0694a0b8d1a 0x201a506c43f0156) (w 0xfa42794a0f9012 0x28043f24a118ad6 0x24a4316891c9427 0x1b1c4a84a15924a))) (q (q (w 0x1b544af4a178d92 0x48250cca17139a 0xe0412b4a1b8356 0x6a40904a1d86f6) (w 0x1d743f98728943f 0x288e3fe87709443 0x1c34512c7f70f21 0x1400080b10856)) (q (w 0x201c40487b8800b 0x1fcc3ae40b18b12 0x289e3fe87a08e1b 0x288417f4a298f76) (w 0x84c2e34a218292 0x28b61f785c69457 0x1ddc517c7c30f81 0x28ce1c98a318b12)))) (q (q (q (w 0x13c251aca230eb5 0x1fcc3d14a3787de 0x1bfc3b082fc9473 0x15b42774a3b8f4e) (w 0x1bdc3dd858a947b 0xf342744a3f8f42 0x290e51883969483 0x1dba522c3f109e5)) (q (w 0x17ec34d4a479012 0x21a407e88749493 0x293616782569497 0x1af2527c3670729) (w 0x1f8a528c5150c2e 0x3f44994a539012 0x180434c4a55921a 0x296631686be94af))) (q (q (w 0x1caa378c6f10e2d 0x1edc3cb47178dfe 0x1cae124842b0e9e 0x6252dc2110615) (w 0x1bd43a84a5d87e2 0x1e8427047518492 0xbcc1844a5f8dee 0x298e1af86ba94c3)) (q (w 0x245a532c69f04ad 0x292e52580f501ee 0xe52533c19f1119 0x16243e086ff0eee) (w 0x108422884228dff 0x1c6637a87188f83 0x1d6a534c26b04ad 0x261400c4a6b8ffa))))) (q (q (q (q (w 0x18cc35f498591ce 0x1d82537c55114db 0x28ec2704a718f86 0x29ce1f884f09477) (w 0x201a53ac20d0619 0x28d41cb4a47948e 0x139651f84e494ef 0x243a3d3c7c30f4d)) (q (w 0x297253cc91b0386 0xb741204a5d8776 0x29f62c886ba94f7 0x29fe0ea81d70479) (w 0x13ca540c6170d7d 0x1a3c1854a838ada 0x2a1e34e8512950b 0x922544c5450b25))) (q (q (w 0x294c403474f8e9e 0x135c0998512900f 0x222c44a80188267 0x76418588b689af) (w 0x1c343ff488b83ae 0x1ab4529c2fb112b 0x1ffa546c33f1517 0x22543564a8f8fe6)) (q (w 0x2a4e0f28a918602 0x79415b8a770601 0x2a562df869894ef 0x161a54bc5290d59) (w 0x17442d54a998326 0x2a763f2866c9537 0x2a7e4ce84f7135d 0x94c128850d0d45)))) (q (q (q (w 0x245427b891684a7 0x24c427b89329543 0x212c27b884c9547 0x1be43ae82f8954b) (w 0x79417c475d8ffe 0x1be43e485aa954f 0x288c3fd4aa98ffe 0x1cf2555c3910ff7)) (q (w 0x1fcc3b94aad8ffa 0x14a45484aaf8e7e 0x20e2559c33f1563 0xdc41ca4ab58312) (w 0x1fcc3c34ab78312 0x103455dc7bd1573 0x204a55fc589157b 0x1fc43744ac180ce))) (q (q (w 0x2b16003874b1587 0x16d42dc82750c85 0x2b261ae8256958f 0x1f9c39fc7f30e7d) (w 0x2b261a58ac89597 0x10ac0038ac30f25 0x2b3650285809587 0x162c567ca030d59)) (q (w 0x2b4e51484da95a3 0x2b56097853d0a25 0x95a56bc6390b69 0x16b256cc34d06c2) (w 0x1bd43794adb83ca 0x1bdc3d084da8de7 0x17440f2822a8deb 0x2b7e178825695bb)))))) (q (q (q (q (q (w 0x137a570c69d0d21 0x1e8c26d4ae38a46 0x16b237cc7ff0df2 0x1be23d1c1e50ba6) (w 0xde41d54ae5878a 0x254c1e2894a95cf 0x24e430c894095d3 0x2aae55586ac95d7)) (q (w 0xbec576ca350721 0x2bc624d858a95df 0x1aaa567cacf0b09 0x1f0c3c54af38ff6) (w 0x1c04392478b8e86 0x287257ac11f0e4b 0x68c1d883af06aa 0x2be6250858895ef))) (q (q (w 0x1bf637e87cb0b55 0x1ffa57dc3c509b5 0x1e9c26f4afd9472 0x1a580c80315ff) (w 0x1e82374c6eb0dd2 0x174c26e822d155a 0xa341d446eb878a 0x1d6c17e4aad852a)) (q (w 0x27ee4fd811e9607 0x1e12582c5d30815 0x102e2058b078dea 0x2662584c12d02e1) (w 0x2c12585c9910c32 0xf1448e4b0580d2 0xccc5454b0d922a 0x24e41e28930961f)))) (q (q (q (w 0x219c03488729623 0x86456f83089627 0xbac1814adf83ae 0x2c5e1758922962b) (w 0x137a3a2c7010e89 0x10323d0c6f70f42 0x1a458cc49b0baa 0x2c0658086a89637)) (q (w 0x95a58ec12d02a9 0x1c043b14b1f825a 0x1d8e56282488e03 0x162a562c1fb1629) (w 0x126c2034b219576 0x1d2e3a582489647 0x10aa592c5d313a9 0xd0c12b47938f26))) (q (q (w 0xd6c1a48256964f 0x2ca64ac886d0693 0x1fa2595c7fb0d65 0x2cb63df87e98fd6) (w 0x101a597c58b0cda 0x173c2c58b319576 0x101a599c49b078a 0x47a59ac3c50b9e)) (q (w 0x148c2724b3780a6 0x1d6c3fe871c9673 0x2cf63e387849677 0x2c0a59fc2b715b9) (w 0x47c38e8b418dee 0x2d163e3873c9687 0x1a4a511ca231605 0x1fac3c44b038d8a))))) (q (q (q (q (w 0x47c5a3c7210f13 0x2d2e55d85889693 0x2d3624d84a11045 0x2d3e03480651035) (w 0x2d460348b491631 0x2d4e08f89f90b15 0x1cf25aac63b0b6d 0xf042704b579682)) (q (w 0x66c0c7886c96b3 0x2d76513871c96b7 0x1b8e37286e3000d 0x1d02372c1e51685) (w 0x2d0e39087418fd6 0x137a5afc70105f9 0x74417e4b6196ba 0x1c7e3f9871e96c7))) (q (q (w 0x2d9e08c8b658ee6 0x2d025b4c2f10641 0x18408f4b6b83ca 0x126c5a58b1896db) (w 0x2d2e26684ee9633 0x4725b7c3db0b71 0x174c1164b7180d2 0x27406a4b7383ca)) (q (w 0x1bdc3ad82fa96eb 0x1c8c53882fa8def 0x29c616c80d48eb7 0x2dde44b80691119) (w 0xbea5bccaf50f89 0x27c2634b7b8ec2 0x2df60d980cf01ae 0x35c0678457098d)))) (q (q (q (w 0x2dfe0d3812088af 0x2b3a576caed05f1 0x1aa25c0c33f02fa 0x2d2c4dc4b838c32) (w 0xcf43554b859352 0x28943da4b878c42 0xad41cb47b58856 0x2e265698584944b)) (q (w 0x1652593c34f164d 0x116c2db4b8b8ada 0x11cc2ca4b8d8b72 0xce40c68396971f) (w 0x2e4e2968a8c9723 0x47a5afcb5f1009 0x17541178b959686 0x1a41174b9780d2))) (q (q (w 0x2c9a5cdc5d51733 0x2e761d783ab0592 0x1ae4344826b0605 0x127c2064b9f84de) (w 0x494093872a9743 0x201e403866a824f 0x1a525d1c6d50d2d 0x2e9e2f18ba58da2)) (q (w 0x2ea6125824d070d 0x2eae2ee859f0b8d 0x13b2547ca8f0f91 0xc458a4bad8ad6) (w 0x134c2b384ec975f 0x2ece26a84f09763 0x208a5dac3c509c1 0x95a5dbc06900c6))))))) (q (q (q (q (q (q (w 0x1a625dcc34506aa 0x80c1814bbb8bea 0x26125dec24d05da 0x2f060768bbf81fe) (w 0x19625e1c04f0615 0x167c2e24bc588fa 0x2f262f48698978f 0x8825e5c7f30fcd)) (q (w 0x2a141848bcd852a 0x11c0904bcf8d1e 0xc245e18bcc97a3 0xbfa5e6c4f10616) (w 0xdf45dc4bd3867e 0x2b9a5eac3af0762 0xb5c16582571772 0x12cc2ce4ae797aa))) (q (q (w 0x1fcc3e44bd78a8a 0xec416b8a1c8f93 0x15b42cd47f38756 0x2f364458bcc97b3) (w 0x12b45edc56b0b35 0x2f7e2a3859c97bb 0x2f862b385370b2d 0x172a5f1c6190d55)) (q (w 0x1d7c5e94be587ca 0x13c42df830a97cf 0x2fae104830a97d3 0x4823e5c7eb0f95) (w 0x177434c4bed8052 0x2fc62f1869a97df 0xeba3c3cbcb0f0d 0xd3c5938a1d051a)))) (q (q (q (w 0xec416a8a1c9797 0x2e41504bf38756 0x2c9c5e58a1d0592 0xc225e5cbf3069e) (w 0xb5c12b4bf586ce 0xeac1d8837906fa 0x2fe610c830697ef 0xc825fdc37904ad)) (q (w 0x18b435c4bfd825a 0x29a61478a6897ff 0x19b2600c0490b8d 0x16e2509c6a91426) (w 0x2bf43544c03805a 0x3016346830295fb 0x1672603c49f081d 0x1bcc0034c0988aa))) (q (q (w 0x302e13785ba8de7 0x2c9a606c067081d 0x8741854c0f8596 0xebc1be8b269823) (w 0x2e40ba4c138762 0x305e05980d6982b 0xc2a60cc317070d 0x306e17589fd052a)) (q (w 0x103260ec69f04ae 0x306c60c4c1f8f0e 0xfcc2114c1993fa 0xadc15a88309843) (w 0x309630c8af29847 0x5d23bcc77b0ef1 0x309e1c2830d052e 0x19b2614c28d0619))))) (q (q (q (q (w 0x131406c4c2b893e 0x30be13582e4985b 0x108a618c0bb090d 0x33a619c4bf0bca) (w 0x1a4261ac0470096 0x240844c3781c6 0xd1c12b4c398022 0x9441b24c3b86ae)) (q (w 0x167c2e14c3d8496 0xdf461483ae987f 0x1cc63bd87309853 0x21aa619c3f31865) (w 0x21f2620c9450672 0x21ca621c9e30672 0x2fda622c99d0672 0x16ea607cc13181e))) (q (q (w 0x312635b8c478d0a 0x2762625ca650d75 0x80a626c99d078a 0x2822627c02f04e6) (w 0x7546274a09890a 0x1a8e30a86a2989f 0x195a32dc6110cb5 0xeec1ff46578c22)) (q (w 0xff61dd83fc87ff 0xfea2d0c3bf0b41 0xee41f143fb8776 0xf761dc83dc87c7) (w 0xf821efc3b907bd 0x75c10f43e18772 0x8860eb8220843f 0x190232cc6110cb1)))) (q (q (q (w 0x183c32146418c1e 0x80e0ea82028c87 0x812100c1d50401 0x754103420583aa) (w 0x29a60ea8a68840f 0x29225e2c6111789 0x182c3154c518da2 0x18a630586288c57)) (q (w 0x82a313c60b0c4d 0xed41e5420b83a6 0xf9e1db83e68797 0x7b2326c60d0c99) (w 0x22ec59441ed83a2 0x2c6e27e8b1a9653 0x2ef25cfc35d173d 0x6b45f94bbd84aa))) (q (q (w 0x2cce27b8b3297e7 0x2f2a5c0c5291701 0x4c5064bcb835a 0x1bbe3778006941b) (w 0x1a373c6e7000d 0x1bec01240078dda 0x1bb63a38248804b 0x92237dc7490491)) (q (w 0x1d9418a42498e9a 0x1d1e3c7842a862b 0x10aa3a4c7910855 0x1e5c215474d8f2a) (w 0x10ae3cc842a8ecb 0x1cba282c7ab0a09 0x2024282472f9012 0xc563fe83148a0b)))))) (q (q (q (q (q (w 0x92389c7eb0e25 0x1f0c39140258fd6 0x1cb63bd872c8e47 0x1d1a376c7f50dd9) (w 0x1fdc37347478fea 0x1bee3fb86fa8dcf 0x1cca3a4c7f70e91 0x1fc439c47338fe2)) (q (w 0x1dee3f8877c8e73 0x1f423bec7f10f01 0x1f7400347818fe2 0x9263ee8248800f) (w 0x1c123a6c7dd0e99 0x1edc38447058f6e 0x1c3e3db870e8e13 0x1e723c1c7b70f05))) (q (q (w 0x1edc3d8478f8f6e 0x1bbe3db86ee8f23 0x1cea3b2c7b70ec9 0x1db4385473b8eda) (w 0x1db64be80188e17 0x6221ac4350031 0xee400c43bd877a 0x1e5645e80188773)) (q (w 0x623cbc97b0031 0xeec00c43b38766 0xefe1df80188777 0x62217c42f0031) (w 0x23d400c443b8876 0x1e764b980188f33 0x623d5c9630031 0x252400c47b192ce)))) (q (q (q (w 0x1f0e4c480188f6f 0x623e8c9810031 0x24bc00c47dd92d6 0x1fc64bb80188fd7) (w 0x623fac8490031 0x244c00c47f792de 0x6643880188ffb 0x10fa00bc017087d)) (q (w 0x3c21f48099182 0x4e009843e801f 0x1db221fc8df1011 0x76c2d0476d91be) (w 0x1e560e787948b43 0xeca3cbc8dd0f2d 0x76c1df43b3917e 0x1e664578798877f))) (q (q (w 0x1eaa3cec8d50f39 0x23243d847ab918a 0x1ede45d87b68f63 0x1f423e1c8eb0f85) (w 0x23343ee47d191c6 0x1fae45b87ea8fbb 0x1fd23f8c8d90fe1 0x23443fb47f5907a)) (q (w 0x1ff645987fc8fef 0xc3200cc8650031 0x24506480995be 0x21260f282fc907b) (w 0x30ca438c1e50b5d 0xccc44348af80ea 0x29ac55348bd8662 0x4c00b89849183))))) (q (q (q (q (w 0x1dc246fc9eb001e 0xcc41cb88f58dee 0x18643ae86aa9227 0x9e435d475d83ca) (w 0xa3c174492f8c82 0xaec30c8c2a85d3 0xccc19c88689293 0x24be49786b692c7)) (q (w 0x19b24b3c4ad0b25 0x18c25082311596 0x1bf43af496b8572 0xb2416a8bfa8dfb) (w 0x25744b7c3b10756 0x1d7441983230666 0x17444f5861912d6 0x15842c3497383ca))) (q (q (w 0x1afc1bf85151152 0xc8c17c49778756 0x1d0c5358a2f12ee 0x25ac11886170e7a) (w 0x18c0cc84a10572 0x25ee1be83ae92ef 0x25f64b78c3b0592 0x25de4f589771066)) (q (w 0x16144c0c4f91359 0xe524c4c5150a9e 0xadc0cd83671446 0x24244f889d703ca) (w 0x2d5c1154a0d92ba 0x1744506830d0412 0x257415b89d703ca 0x1dc2506c90913e2)))) (q (q (q (w 0x2832565c3971182 0x17444b989f512ee 0x275c4f8894303ca 0x25ce42e89271212) (w 0x8aa4bbcc350615 0xd9c1048395155e 0x2c540ee89fd0616 0x66c4eb85d105d6)) (q (w 0x27c44a18909056e 0x2b7e60d8942941b 0x66c578c4fd15e1 0xfbc58d899a97f7) (w 0x2b7c5644c2b87ca 0x28364e589eb141a 0xbb456fc0310605 0xa3c12b8bbd977a))) (q (q (w 0xd4c1d883ab173e 0x27ac506895d173f 0xadc6128396941b 0x148408189ac984b) (w 0x314e3e385aa9867 0x40c4d684f91601 0x309419c88851866 0x275c30c89090336)) (q (w 0x3540488146984b 0xb24454829b024e 0x19144198bcb173a 0x1224250848f092e) (w 0x27a4472866d0cce 0x51e13f898313d6 0x51c1518c131285 0x1f243f48a9b03c2)))))))) (q (q (q (q (q (q (q (w 0x20143ff88010e5a 0x22140c785290d66 0x27ac1918351164e 0x250a0a3c6190ba2) (w 0x19b4250883312de 0xa8c4f588010fd2 0x30cc442429b8762 0xa6c3548a9b8a52)) (q (w 0x1864612895d028e 0x17444e58a0d13ea 0x25cc48489f113ae 0x103a0a3c85d1396) (w 0x2674034829b8936 0xa6a4b9c9af189a 0x21d44398b13078a 0x2d765ae84dc941b))) (q (q (w 0x2f2e2918b9d823e 0x2cba590cb21081d 0x47a30dc61b092e 0x9bc5324c1396c2) (w 0x80a612c6bf0d76 0x1a24181803104ea 0x95a619c6bf0d76 0x55262ac2d50592)) (q (w 0x125c2154c578aa2 0x316e3798c59891e 0x13c262ec6890d79 0x29443364c5f8d0e) (w 0x156c2c24a518b16 0x19ac36085888ab7 0x318e15b839698c3 0x3196305860d0ccd)))) (q (q (q (w 0x319e0e981d10455 0x4ac177869d0641 0x2e44c288df04ae 0x27c04e80b30176) (w 0x239c06c80d70132 0x134c56a42ef93d6 0x237a56ac69d0ae2 0xbbc4cd84ab096e)) (q (w 0x2612634c05300d2 0xbbc4cd807d00e2 0x20ca177c4890936 0x31ae47389eb18aa) (w 0xbba636cbbd18a9 0x1fbc33342ef81da 0x1f143f78c6098df 0x44c003871498c3))) (q (q (w 0x1c5627c8ae2800f 0x18ae3b287d90c55 0x162428f855d0855 0xc22638cc590b16) (w 0x31d61758c7386fe 0x60c63bc9431152 0xbac5f5822a98f3 0x316a63dcb1503ba)) (q (w 0x17c02b810f0a2e 0x47c08c85850b12 0x31ec3a18723145e 0x13e44a18c770ac2) (w 0x23944c189ad18f2 0x17444eb4c5b93d2 0x31fe2ac858498fb 0x14545404c818a2e))))) (q (q (q (q (w 0x156a641c58b0cda 0x43c08c455b8a2e 0x321e3d087ba990b 0x1afc28a8c898b0a) (w 0x316e63e8c5a9917 0x1ba2646c6450cd5 0x2bd402f8057190a 0x1c9427c855b0f26)) (q (w 0x1382647c497091e 0x145426f4c91876a 0x1aea64acc251927 0x14546254c978d3e) (w 0x1b044f085850432 0x187463789eb11ce 0x3204638875104b2 0x260c4f488e50f8a))) (q (q (w 0x312e6408c708c3b 0xd04637ca2715c5 0x1bb462587670f76 0xe5c11581e10ea2) (w 0x82430e87790e8a 0xd9c1b5836f061e 0x239427c86a505ee 0xbac0cd898313d2)) (q (w 0xa3464a461d9286 0x13e40d0830f05de 0x20cc17589eb11ce 0x8745e042ef8942) (w 0x19144f08c2b0b96 0x1aec30b86850cce 0x26260cd89890d7e 0x9bc46f80bb01a9)))) (q (q (q (w 0x68435d86b90aa2 0xfbc4f04bc1813a 0x2f0434384f51897 0xbbc1c1838504ae) (w 0x155c2b088a915aa 0x20cc38a88851312 0x122424d84a11336 0x2ae43f48a2f1906)) (q (w 0x1dcc3ba8777144e 0x1b8430e83950ee2 0x239c27c865d0af2 0x250c4ae819b13d6) (w 0x9243b442ef937a 0x147c30d42498682 0x187638f811e8c37 0x26b462d82ef13ad))) (q (q (w 0x146c63f42ef98fa 0x262613582028ed3 0x22125e0c3ed0839 0x31c60c78c5b8206) (w 0x31ea63fc54b1481 0x30ac2784c7b8e8a 0x30ae26689eb0b42 0x1a7446f83e909e1)) (q (w 0x31ec3c68c2b0d22 0x31f424d899b18fe 0x30ae4a182eb099a 0x32562b9857111bd) (w 0x31ec3e24c9989de 0x326263dc5610b12 0x320a64cc4cd18fe 0x1a457a87c50fde)))))) (q (q (q (q (q (w 0x31dc3708c991336 0x15e46158c7b1152 0x250c32e8c7118fa 0x13c2615c2ef137a) (w 0x31ee4cd8c719896 0x26f42668c2b09fa 0x5c3db42ef85de 0x19b2615c00f0026)) (q (w 0x126c20782310b4e 0x13346384c8380d2 0x266c38a89ad18e3 0x326e4eb8c7d1906) (w 0x1b8464c81cb028d 0x13e427e89ad1336 0x1cfc55c87e91936 0x1dc43b98775144e))) (q (q (w 0x26f44ae8885072e 0xd4c1af8b5b11ce 0x15e408a82ef0646 0x103a0a3c65d0446) (w 0x3620e5c069078a 0x305a177c09900fa 0x2740674c1780e2 0x21aa64ec0b31937)) (q (w 0x327e0c78b5b18ea 0x24e2650cc751261 0xe9a651c95318ea 0x125c2c54ca586fe) (w 0x15c088811c994f 0x7442d588d2823b 0x21cc1f7887c8b57 0x31e663c895c9953)))) (q (q (q (w 0x4f40aa4cab856e 0x221434e81b901da 0x322428a85230d7a 0x313c018820304ea) (w 0x55c2b08303177a 0xd4c4a18c7705d6 0x257415c88330446 0x32b665584f9056e)) (q (w 0x4144c28bc309e1 0x250c26682eb01e2 0x51c4de8cad135a 0x2bac29086a8828f) (w 0x16a2575c933128a 0xed44b889870c32 0x60c64f8860995b 0x14842c54c9f831e))) (q (q (w 0x182c35589ec995f 0x26bc5f189a29963 0x32d636c83b09967 0x261265bc57309e5) (w 0x32d265cc2ef182e 0x32d644283510372 0x1aa43ff8a390e2a 0x20cc151865d0af2)) (q (w 0x148415b895d0572 0x27d44eb861913ea 0x31dc4ae4cbb828e 0x14a462d4cbd856e) (w 0x25741518cb4997f 0x33065c189d6996b 0x3162661c56118ed 0x1b0c1b987510a0a))))) (q (q (q (q (w 0x198465e8127141e 0x330c2c3848f092e 0x27a44728cc10ff2 0xabc65a8cab1306) (w 0x257465f8579054e 0x27d415c8833056e 0x32ec4d6865d028e 0x32ec4d68cbf140a)) (q (w 0x51c4fa89d70c32 0x125e0cd8c78824f 0xe52330cb8313e9 0x31dc4ae87f98d82) (w 0x28bc3338585191e 0x200440187790fd2 0x125c5978661100a 0x260c4f488e509f2))) (q (q (w 0x2cba330c9f50c32 0x125c63d84fd0936 0x31f433089ad099a 0x27d44eb8619137a) (w 0x27d454d8127028e 0xed426d4127828e 0x1d1c3ea8628828f 0x18a63058261088e)) (q (w 0xb0616086ed0ea5 0x128c330c7470f35 0x74c0e8822c8ddb 0x97612e86b28ea7) (w 0x1ab21e4c3c90de9 0x17c08f479b8652 0x4a609481628fab 0x2c52502c0690459)))) (q (q (q (w 0xfbc2e14b2f86a6 0xe44188816298f3 0x474374874b06d2 0x31ee034840c8623) (w 0xee2647c36b0721 0x1a408f4cab806a 0xca41b48390996b 0x4a614281289977)) (q (w 0x1e72142c5610b09 0x32f600780170026 0x8c212ec26104b9 0x28da0f3c1e700be) (w 0x4143e14cbf899a 0x33165a182309983 0x7546554cc7823e 0x33262ab84f29957))) (q (q (w 0x3322615c9591855 0x328444b4ccb87ca 0x33361b683949943 0x352667c60b0b51) (w 0x121a668c0bb0962 0x2ec258864f07ea 0x5c1dd4cd38ae6 0x111e22386a899ab)) (q (w 0x156c08e8c851585 0x1f643134ac38faa 0x1f8432647d98eca 0x474642876299af) (w 0x1de43928cbb0faa 0x1caa66cc2ad054a 0x156c3cd844708ce 0x1f14402858b0b0a))))))) (q (q (q (q (q (q (w 0x148415682a519b2 0xdb419b876299b3 0x32ec3ea811d190a 0x1de43928395072e) (w 0x1d8e29085850f8a 0x1d3a647c329191d 0x1caa66dc2a5055a 0x33761ca833706de)) (q (w 0x337e32882190b89 0x5c00780130fb9 0xdf41d44ce19372 0x162455d840e99c7) (w 0x339632686c29577 0x32e2673c76f141e 0x33ae0768ce98342 0x1fec65d4ced9152))) (q (q (w 0xb3458f4cbb8f36 0x68465c817105b2 0x3b403188330986 0x27ac47388a915ea) (w 0xce4442839506ce 0x33be3e28779072e 0x32e40b882d9163d 0x2c7e4f588e70342)) (q (w 0xf24678cc8f0e55 0x33ce3e287bb0ef2 0x188c22186f90d51 0x26b4679858b0dda) (w 0x260c4f488e51696 0xf0c3bc8cf08c47 0x15742c58b210f8a 0x1fec64743c38ab2)))) (q (q (q (w 0x124c1e146f98f36 0xab4311872b00d2 0x27a447282b5054a 0x15742ab86f91306) (w 0x2abc11743c38ab2 0x304a679c39519e3 0x188a67ac6ed00c6 0xe5c1ca833706de)) (q (w 0x33d424c83c90ee2 0x33bc5a5858b135a 0x27c44c189e91336 0xf0c2ac855d0aae) (w 0x2d4a1e4c9bd0ac2 0x18743b9462380d2 0x33d466e839699eb 0xf2403486230926))) (q (q (w 0x23942ae85590786 0x1be44de898313d2 0x130c63d899a8787 0x193433f846908de) (w 0x1d4436187e10c8a 0xad4152838b1066 0x27c44f488e50546 0x2cc5df438b866e)) (q (w 0x68464a809f01a2 0x266c4198cef0986 0x3b4029806900c6 0xe541b888a915ea) (w 0x221435486170716 0x1de45008a0f1572 0x1eec3dc87bd0672 0xf0c2c28acf0f8a))))) (q (q (q (q (w 0x15e454d86dd0df2 0x1a9409389f1137a 0x107a1c5c95d13ae 0x261425a83d10052) (w 0x171c327821d11be 0x1a2c26a84d30b86 0xf0e1f7855709ea 0xad434184c31065)) (q (w 0x8745df43c98546 0xe541b380ed061e 0xce430b88850792 0x280435686dd0d52) (w 0x16143e287bb0ef2 0x15e44a182eb0786 0x27842e6895d0d4a 0x275c2e9899b1536))) (q (q (w 0x49c4f889bd0716 0x26b4638899a8717 0xe2c1e1c4f909fa 0x297c3c2438b937a) (w 0x1be626684f48793 0x10340e583e5135a 0x174c2bd8af50f1a 0x155c4cd806913ae)) (q (w 0x2af655e858a8fc3 0x22141938cf50721 0x124c395836b0206 0x133427a83e5157a) (w 0x174c4c189e911ca 0xab4152806913ae 0x13cc1f2840a957b 0x102e4cd89ad078a)))) (q (q (q (w 0xdac1b783350e9d 0x2efe67a8395072e 0x124c3b28103110a 0x1f842058abd0c46) (w 0x23942ab855d0ab2 0x174c4ae898313d2 0x26f44cd806913ae 0xc9c67383908817)) (q (w 0x1f6c3d6836b0a62 0x188e3a487470e56 0x188c3f0c51b18b5 0x1622311c4450916) (w 0x13643118abd96f2 0xab44c189e911ca 0x25744cd8069054a 0x2bd43e785a88c47))) (q (q (w 0xf1455d848b0c52 0x260c31189ad0a2e 0x266c03489d70ba6 0x1eb45df85308c47) (w 0x1f8403487470eca 0x260c4f488e509b2 0x78413485ae8c53 0xe541cb836b0682)) (q (w 0x1d1c3b3861d0ee6 0x26b42918517078a 0x1624222848b0c52 0x188c57a87c50f9e) (w 0x174c4c189e905ee 0x25744cd806913ae 0x1f6c1b58ce484d3 0x27ea1a0c7490e56)))))) (q (q (q (q (q (w 0xe2c093840b04d2 0x95a134c99b00d2 0xb641668b1f0706 0x239c26181a11972) (w 0x1404b440b93d6 0x334065836f04ce 0x1dcc3888395072e 0x20cc03182b50c3a)) (q (w 0x221438380ed0816 0x15ec28f85230e8e 0x15742ab898313d2 0x22a464c89ad0ab2) (w 0x102a002c9f50ac2 0x11240a1409781da 0x162c00386ed01ba 0x1c9439687bb0232))) (q (q (w 0x221426f87a9144e 0x15c0318833012e 0x260c4f488e500be 0x22a44a1840113e2) (w 0x326460989ac819b 0x26b400280cd13ea 0x15642b088a91932 0x27c44de85570aba)) (q (w 0x1b0a002c94313ea 0xdc4642831108e2 0x1f1439887250ef2 0xab415287b9141e) (w 0x27a447282a319da 0x1af2066c8851306 0x102e166826794ca 0x96464a8c690c66)))) (q (q (q (w 0x92404b8ad50342 0xdc41b5836f1152 0x3341ca839706ce 0x239c17b87c50ef2) (w 0x17c4f589e911ca 0xd7c03188330986 0xc42238c9f5110a 0x1b0c40887790e62)) (q (w 0xab4152805f190a 0x283c361405f86e2 0xdc402f871b0c47 0x27a447282a319da) (w 0x17e03188331306 0x18a61ca8a470d85 0x31a431982d90815 0x25c56a81a1192a))) (q (q (w 0x239c1b383711152 0xd7c031883313d6 0x11ac02f8628812f 0x130c238858908d2) (w 0x221404b80631066 0x145463889ad0a46 0xab41a0405f93ea 0x1de45078395054a)) (q (w 0x1bb42c487c50f72 0x148c442809700be 0x239428a85170a3e 0x27d44f8898313d2) (w 0x18c63889ad0802 0x154429e88de80bf 0x1402f8c88812f 0x26b4093895d0716))))) (q (q (q (q (w 0x26f4134894318e2 0x33439287d480bf 0x33615a88330f8a 0x1cc43ea8c850621) (w 0x1b0c40887790e4a 0x11ac67588a906e2 0x130c066858908d2 0xad415282ad1066)) (q (w 0x260c4f488e50546 0x78411440cd910a 0xdbc18782490412 0xe541cb836706d6) (w 0x1af2124c7790e8a 0x19d413343118d3e 0x33ac16c82cd184a 0x18a441983711152))) (q (q (w 0x162424484690922 0xd7c06682490f8a 0xbdc28a8523110a 0x27ac4f488e511ce) (w 0x31c44d682eb13ea 0x2c41a040cd93f6 0xad415282ad0dda 0x7845ca82288493)) (q (w 0xdbc18787510412 0xe54215836706d6 0x147c124861d0ee6 0x260c4f488e50a2e) (w 0x17c06689fb05d6 0x250c0028c71135a 0x49c4f8838b13ae 0x9a4200895d137a)))) (q (q (q (w 0x17e64a84f2800b 0x164de83c30009 0x12066c3f50b95 0x2a6c4fd42499986) (w 0x1a427e824904cf 0x2fac11642699336 0x77408f87210e82 0x250c1c5c2eb165e)) (q (w 0x174c034826913ea 0x144eb899b09fa 0x102e22088de84d3 0x2e22235ca8f0b51) (w 0x11c636689f51536 0x1a0c22d803307c5 0xfbc20f83c108e2 0x13e44f089ad0bca))) (q (q (w 0xb840298c71135a 0x27c403188330986 0x26b427c84708ceb 0xe2c4fa447198e2) (w 0x1694238426784ce 0x16143dd8a010d52 0x13e436689f51536 0x136a1c5cc71135a)) (q (w 0x289c50086a90b4a 0x13e454d85850f76 0x122428a858288e3 0x1c7c34186bf0f7a) (w 0x80c08f82d70c6a 0x27d41a98b2f0062 0x99c2e6838b08e2 0x31c44d684f90cea))))))))) (q (q (q (q (q (q (q (q (w 0x27c44eb82231286 0x9a40028127137a 0x148c64440058492 0x17941f78422824f) (w 0x12a425a88de8493 0x1624b800484cf 0x1584134ccd90ec5 0x11c62f186988717)) (q (w 0x25844ca88c30715 0x9d4645438b80d2 0x125e58a8baf0406 0x267436285611832) (w 0x252c1118b770716 0x2744bb438b80d2 0x2416c81090342 0xe0c11082570022))) (q (q (w 0xe2c4fe8c1b0616 0x4542388b4b1316 0x265c4628bb70446 0x2ef21c5c2eb00d2) (w 0x1a4428686a30636 0x1a6436285e30b42 0x1a5a2d2c697099a 0x9a44ce86758d8a)) (q (w 0x2654461894b16ee 0x16944c5855712c2 0x88c4cb82eb0716 0x274589426980d2) (w 0x322416c8523019e 0xe0c0b2816b04ae 0x262c13489fd1836 0xbac1c585570b4a)))) (q (q (q (w 0x23145db80530446 0x1ae2134c069132e 0x9a4498438b8d3e 0x2d2a134c069000a) (w 0x262c49882eb0b4a 0x265c13484f90e23 0x9a6002822300d2 0x87462280ed0f55)) (q (w 0x173434a89930d8a 0x2c545d781dd045a 0x1d043b983910646 0x82408f87210e3e) (w 0xbac4fe830b06ce 0x2e723b1c94b1262 0x158445547678a42 0xd7c1018b148f57))) (q (q (w 0x2ebc10147ad81fe 0x2ea460c87db962a 0x25de11187e193fa 0x2c52523ccf50729) (w 0xe44532c1dd0646 0x1c7c3a08773045a 0x268c2e9811f0e42 0xc2c10489fd06ce)) (q (w 0x2d0c1164a8f85d6 0x2c5454dc1dd023e 0x306c44389ef0692 0x2c4e175830b0412) (w 0x95c56486350d71 0x93c3d68880963f 0x2f0c27a8687163e 0x1b1434a85e30442))))) (q (q (q (q (w 0xf145e587671626 0xbac1858c1b0ba6 0x2d2c54789fd0706 0x135427a4b1f8446) (w 0x87454a879d1687 0xe441918baf139e 0x2c7c08f871f0ee6 0x27f4445830b06ce)) (q (w 0x1ba258fc2eb12ee 0x47608e8c850faa 0x174c5a4cb490395 0x185c0f085ae972b) (w 0x2bd435f872b0f9e 0x2efe5ce85150a2e 0x306636287671289 0x2bd412288110681))) (q (q (w 0x2e542bd848b177e 0x1a7c31a825704fe 0x145c28f8a630d7e 0xd7c2e9865d0a2a) (w 0x30643b38945173a 0x24cc5888bcb10d6 0x24b449e8b4b048b 0x24e445a893f116e)) (q (w 0x141348763163e 0x2c7e2b08ace94c7 0x1d9c4af8ba90f59 0x2a6a3d6cbcb10da) (w 0xc2c54dcb150412 0x27f43d683851652 0xbac4a68ae91796 0x254c49585d31696)))) (q (q (q (w 0x9a43b1822314c6 0x184c3484a63800a 0xbac26685a50c2a 0x1694547894c8b4b) (w 0xd7c44045a58446 0x2c4c36284971592 0x174c1e287671796 0xd0224bcc1b0446)) (q (w 0x320423482a50926 0x1ef436183950b12 0x1c6c38f8a0f0ee6 0x25c412b8259023e) (w 0x125c4e989d111a6 0x222c60d83670706 0x155c32e897713fa 0x14540aa43418b4a))) (q (q (w 0x2ca412b80a9173a 0xe0c0b281691856 0x1eb42b88573070a 0x2ba45e5886d13fa) (w 0x16941a088bb12b2 0x32aa0b4c7630446 0x14a456743418026 0x125e4a2886b1882)) (q (w 0x125a2d2c47b09e1 0x24ea24bc5570206 0x125c36286930bc6 0x24b449e82451256) (w 0x24ac45a893f116e 0x1d8c53181691272 0xe420b4c269000a 0x15643b2424595e6)))))) (q (q (q (q (q (w 0x15643c942698aba 0x188c3dc44978aba 0x13a428a89fa8c47 0xf94278471b899a) (w 0x29ba3d6cb050ec7 0x1c4245bc6c506be 0x5a427c84fd132e 0x2c520b4c0050446)) (q (w 0x8ac50681dd06b6 0x289c39f8ab90e2a 0xe5412b87710ee6 0xc2c1b383830412) (w 0x174411189fd1836 0x2b0a115c2eb056e 0x1dcc3bb871f145e 0xdc431483950c8e))) (q (q (w 0x8ac5bb85610e23 0xadc5a5898b0c36 0x265c4b089310ba2 0x26644618995118a) (w 0x88c03489911296 0x298e5a5898a8e2b 0x33ca547c5d51649 0x27f41b38ac397d6)) (q (w 0x24cc15b8b2585d6 0x2a3c5a58b959356 0x17445924a6394c6 0x26444cc8931056e) (w 0xc2c5648a9a964b 0x2f2c3b38b131836 0x238c4a083c505d6 0x1d9e54789d513ce)))) (q (q (q (w 0x2bd41758c611585 0xadc24d8b491272 0x2c943b3ca8f0ece 0x238e0b4871514c6) (w 0x126c5a58b491299 0x254c4ad894b0ba6 0x1c560b4871511c6 0x238e34c8be90c0d)) (q (w 0x2dda531c2eb099a 0x262c115861b0e22 0x24c415b85d114c6 0x2654462899712c2) (w 0x26444a589991186 0x252a115c22300d2 0xf0455d461b964a 0x231624d87118e36))) (q (q (w 0x23144a082eb11c5 0x2a3c1118b95099a 0x256c462894c91c7 0x8ac30d8a8f11c6) (w 0x2ba424d8aba918b 0x2a3c462876712b6 0x1c542ab822b0c36 0x320a115c169000a)) (q (w 0x1dd439f8ab90fd2 0xf1455d461b8ee6 0x1d9e23984c68e2b 0x262c462ca631261) (w 0x5a411584f909fa 0x16120b4c0050446 0x1b4c34b422b8a42 0x298e2908ace91c7))))) (q (q (q (q (w 0x2a6e08f8a5f0e39 0x2b0e16b82cb04ad 0x2c4e0ec81d50605 0x2c9600288e302d1) (w 0x32825a4c3c51739 0x200c51785850ac2 0x13e458585210d52 0x2af25bbc98b133a)) (q (w 0x31d444c8b958ac2 0x13d434585c6977f 0x1ec41fc84f29797 0x24ca5f5c0ed01fe) (w 0x126c03484fd177e 0xf1454d4bbf9356 0x2e5260cc4fd1537 0x2754651889f0936))) (q (q (w 0x1a427e83891832 0x2d2c5bb8bbf16ee 0x2c940b480050d92 0x13c25cac0050d2e) (w 0x88c4624bbf87f2 0x14a40818882918b 0x1ef455c87ac9833 0x27544f98c190b0a)) (q (w 0x1c4438d849b0782 0x173446284fd00d2 0x1b242ab84cd0d32 0xf142908b888e23) (w 0x1c6e27e89ab13e6 0x1c6c3d6c49b1579 0x275238dc4fd0d92 0x13f4034871b0f5a)))) (q (q (q (w 0x155c364871116ee 0x5a45928b950d2e 0x2c1c2074169800a 0x2c540ee86ea8e23) (w 0x306c1858b290412 0x66c0c7892b05d6 0x257c290806909fa 0x1bd2375c19b0d8a)) (q (w 0xf24207471b8a42 0x2ba4375895b0936 0x13f40348103129a 0x2d6c4a9894b0ba6) (w 0x41400c46eb8336 0x3c41fc88c58206 0x133434c860709e2 0x60c650495f8da6))) (q (q (w 0x226463a8932960f 0x28045754b258306 0x25cc455878518ea 0x13f4592852113e6) (w 0x60c4af8b07151e 0x1b4c3648223031e 0x25ce00281690dd6 0x2502575cbeb1349)) (q (w 0x72c24d88a718ea 0x60c1e286f50f0a 0x328c44f46f589fa 0x25cc57586f58dea) (w 0x257c0cd8b07151e 0x1b4c111818f0306 0x2bae00281690dd6 0x28341e2871b0f09))))))) (q (q (q (q (q (q (w 0x21d4441887b110e 0x18645664a0d89fa 0x26ac4d189af0936 0x25cc57585570dea) (w 0x2c1c27e8a8f141a 0x1bac36986c912be 0x66c0c780050446 0x2c4a0b4c1690306)) (q (w 0x1a5a375c86506a2 0x33520b4c00502d2 0x1f4237ac3e907e2 0x1f464f380170026) (w 0xe5a432c0f10775 0x257e19b86211656 0x13ca4b9c7fb072d 0x15cc2764a0d87de))) (q (q (w 0x1c42114aeb87d2 0x1f041f18420960f 0x13c2594c071164b 0x3c44624b2b899a) (w 0x170c14c821e918b 0x3fc436421f8b8e 0x168630985a096ef 0x2e26211802d0835)) (q (w 0x18a25cac3e30835 0x21925f5c3710ac2 0x133453984f11116 0x2f3a60cc169020a) (w 0xd7c0844bcf9116 0x154435e4c2b962a 0x9c413a80130212 0x15cc6158203049e)))) (q (q (q (w 0x29cc279868709a6 0x88402780110012 0x1b7c4bb8c1b0616 0x88c2bc811505d6) (w 0x1434c85e90bf6 0x24ea4bbcc1902d2 0x1434c89770bd2 0xfc4432497782d2)) (q (w 0x25dc34b4c19820a 0x14243514977800a 0x104460c84e904aa 0x95421a4509899a) (w 0x13b428685770d46 0x29cc34885091766 0x41426682eb18ea 0x14262d085791276))) (q (q (w 0x298a60cc4d50779 0xc8c45089e30ac2 0xe741834a63975e 0xe7617581d71626) (w 0x13bc26a8a630779 0x17a436489a509f2 0x1a5c1ce8c750d32 0x2ef43514a63948a)) (q (w 0x1854129850d164e 0x11c1f1841c84a7 0x2c9c5d78c2b877a 0xc2c21c842d08ea) (w 0x134c27585771836 0x298c129869109aa 0x15e41758c75073a 0x168434b86c90446))))) (q (q (q (q (w 0x142449d86990bd2 0x1a642f486970d92 0x94e0b4800512ee 0x40c5bb8b290f6d) (w 0xeea1cec0ed1042 0x22ec1ce83f116ee 0x17a44aa439d81da 0x66c0c78b5b073a)) (q (w 0xeec278439d8332 0x33a284ca7309d7 0x1c4627820304d6 0x1a3c1de83030166) (w 0xd4407680ff0a12 0x5dc111881f193e 0x31d40c786eb0332 0xe7434c85e91142))) (q (q (w 0x140b482530306 0xb3405c80d482d3 0xe761c28bf884a7 0x26d2375c6990009) (w 0x5a400286eb0bc6 0xe5457a8c608f6f 0x26ec24d82b70c36 0x13f403485d30f6e)) (q (w 0x253c0cd89b3131a 0x17a44da461b82d2 0x1430d86eb1177 0x173434c461b82d2) (w 0x25de36f86968dd7 0x33a531c6990bf6 0x31b46524b298166 0x21dc44d882506a2)))) (q (q (q (w 0x5dc0c781830332 0x21da5bbc8cd1372 0x1484294899f0206 0x2bc445d898c988b) (w 0x1a643548803145e 0x26ec30c822316ee 0x186c62289b30f6e 0x1a5a3dbc00502d2)) (q (w 0x1edc4df88bb8d92 0x160b480050c36 0x27fa30dc4770cb1 0x1449a47b78a42) (w 0xaa4666400582d2 0x27fe27e899a82d3 0xf7a5bbc14712c9 0x101c4b04c4588b6))) (q (q (w 0x35262dc3b7076a 0xe5a013c0d7004e 0x157c2c44c698562 0x31ee106830698db) (w 0x1a8a641c3330d55 0x14a450346a3863e 0x327e369869a9917 0x129c2cd4ca18bf6)) (q (w 0x329636386969947 0x1ada53ec58f14f9 0x18b435b4cab8d96 0x434008808c9973) (w 0x2b0c4bd4cc38242 0x2fde5fb83471876 0x33563ff8a3909c5 0x1e9c2714cd98d66)))))) (q (q (q (q (q (w 0x33962d487cd19bb 0x15ac673c04907f9 0x3002675c4ef09e2 0x18bc2de4c01808e) (w 0x33be317868299db 0x161a67bc70105fd 0x11ac3594cf99406 0x1d9a359c3330c32)) (q (w 0x2ac14780d30cee 0x2ea40e683870862 0xbc418681650aee 0x2f0c1fb804f009a) (w 0x133427884ef14e6 0x1d9e2b08b808157 0x13c25c0c6cd17ed 0x1d41de4bf7950a))) (q (q (w 0x33f623d83fc99f7 0x33fe26a84f109de 0x162a680c06d16fd 0x482681c66b165a) (w 0x18ec35e4d0580da 0x342613786bc9a0f 0x16da685c2d5074d 0x1712686c63103f6)) (q (w 0x16da687c5c3152a 0x17bc34a4d118b3e 0x17742cf85b49a27 0x8ae27c822a9a2b) (w 0x345e08280f10f31 0x344a5d5c21d1755 0x315457b4d198d8a 0x167c6874345868a)))) (q (q (q (w 0x31541d84d1b8bba 0xfbc20d4d1d8372 0x348626684e89a3f 0xe9a1a2c34517e5) (w 0x13a2691c1ad18aa 0x1946034d2587a6 0x2c541bc8a689a4f 0x34ae2a086be9a53)) (q (w 0x25f2696c4bf0d05 0xd6c562497d838a 0x34be27d8afa86b7 0x2f0c279856d0fc1) (w 0x13dc57d4d3185d6 0xcdc12e83969a67 0x34d6199875c84bb 0x13a269bc6d50b2d))) (q (q (w 0x2d7408c4d398066 0x18042f583fc9a77 0x51e29081469a7b 0xeca69fc52309b9) (w 0x12fc2c94d4181f2 0x1b2c26285989a87 0x351e2968aaa9a8b 0x1c1c04a4d498672)) (q (w 0x35361f585c29a97 0x16525c7c56b171d 0xeca6a7c56b094e 0x4ea6a8c017001e) (w 0x4e218cc31906a2 0x80209cc1b50352 0xd6435f435184ea 0x35561ac86ba9aa7))))) (q (q (q (q (w 0x2e526abc54f0d79 0x12fc3198b959712 0x1c0417d4d2d9a5a 0x2b6e1da8ada9ab3) (w 0x258462d849b12fd 0x2b6c4b885f50bde 0x136c3d287890f96 0x1f3a62dc5cd076a)) (q (w 0x357617e8d5b8e02 0x1a4a2d2c5a509dd 0x13e469f4d5f8bd2 0x358640286ac9a7f) (w 0x35726b1c5dd0d25 0x359656d8d5d83ca 0xed41db84f71645 0x2c8e1fb84f2876f))) (q (q (w 0x13cc23a84d30025 0x11c21187c109e2 0x35a631685b69acf 0x165a6b5c3dd0b71) (w 0x2cf43d14d6d834a 0x25fc4798971076e 0x17342f185eb0bba 0x18cc1ef4d6f876a)) (q (w 0x2b40ba4d718c5a 0x133463f40ad86ce 0xfde1fb84f49ae7 0x10926baca1d074d) (w 0x12242c04d778952 0x35ee0c185849af3 0x1afa6bec68709dd 0x15b45224c099812)))) (q (q (q (w 0x3dc19f886e9aff 0x360e25985949b03 0x35426c2c1810721 0x18b41c54d518026) (w 0x35464bc8d508717 0x1ada6c3c5670ad6 0x20420e4d898d0e 0x36361f785c89b17)) (q (w 0x363e2a381a50b29 0x13ba321c2790c85 0x3ac1d94d9189a6 0x36562fe897e9b27) (w 0x19aa6cbc5eb0d31 0xccc17c4d99856e 0x367626a8a369b37 0xfbc10f8d670b8d))) (q (q (w 0x2c4361421f8bd2 0x359e07d8d928163 0x36210fc59f043d 0x367e25e8d93813e) (w 0x12a42f883d30835 0x6541c84da187d2 0x1d423a841c9b47 0xf4c6904da589e6)) (q (w 0x36a60b285769b4f 0x35466a88d871b21 0x1a2c2dc83510b69 0x361e03a812086a3) (w 0x484186839f0155 0x124027858d1b57 0x25d26d6cb2b1696 0x36c64c18daf97de)))))))) (q (q (q (q (q (q (q (w 0x1662527ca4f061d 0x141c2bb4db38912 0x1af456c886e9b6b 0x145429189870c2e) (w 0x1f1c5bb81470b52 0xed44bc88bf144e 0x148c437414792ca 0x23cc62d80f312f3)) (q (w 0x11ec0278d3d0766 0x244434c84ef09e2 0xc244fe868f05e6 0x15da5bbc92d061a) (w 0xfc420e816508ea 0x134c03a8d87148a 0x17a452b8bcd0442 0x34f634c8295060a))) (q (q (w 0x316c33a8521130d 0x25846b788f30c0e 0x3cc4bc84e498b7 0x25fc090849b02ee) (w 0x17f411a8cff0766 0x25846b78c5b0422 0x15e41da86991a7a 0x36c44c18b77125a)) (q (w 0x33fc6a0497992d2 0x316e49682130422 0x13cc6a0c1650241 0x1b4c5e180470fc2) (w 0xa5418286070442 0xedc0a387849b6f 0x178c5f4897f0d0e 0x25844888c5b1b6e)))) (q (q (q (w 0x1a6469e89790b9a 0x15e418282950d2e 0x260c4b28b77125a 0x51e4b48db112e2) (w 0x25e64b08d6f12e9 0x24444bc85e912e9 0x51c18582eb0d32 0x51e4c1892d12ca)) (q (w 0x3ec07b8dad1acd 0x1a5c34c84cd09d2 0x25e64b48983125a 0x21bc3e6852319b9) (w 0x24441d980f315b6 0x29cc5e682eb05e6 0x23cc2e6892d076a 0x2a1469e830896ef))) (q (q (w 0x2f2452b8b770d1e 0x25c449685790d32 0x25844b489831b62 0x25e44b2814709ee) (w 0x244407a886e828f 0x20045f183330672 0x25fc4a38cad0f96 0x1a6436886d50b9a)) (q (w 0x261c6d889710d2e 0x51e0a3896d194a 0x2b6c6568d9511e5 0x359a4bcc5cd12e2) (w 0x1a3c1844adb809e 0x316e2a084e896ef 0x260a69ec2130615 0x1245fb4147828e))))) (q (q (q (q (w 0x10c42bb4d6f808e 0x2ecc20886989b2b 0xc242168da89b5b 0x13342698a851856) (w 0x361c2fa84170d1e 0x1a6453983f1148a 0x22fc0198dad0766 0x24b44c18147082f)) (q (w 0x13c6d548bf92d2 0x1a5c6b380f71ade 0x13c40a380330d32 0x260c27b8965099a) (w 0x22fc4b08969125a 0x1246b348bf92da 0x13bc27885910242 0x22fc4c18697099a))) (q (q (w 0xf845f78cea9857 0x13c42c884110242 0x1a6434b803309de 0xecc10e89748823) (w 0x22fc20884d5150a 0x51c49689830066 0x2442208c9691856 0x20045f180fd1b02)) (q (w 0x1a642e68cad0f96 0x36c44b886a51306 0x25e467b87ce917f 0x1a940f289830d32) (w 0x17f434c47cf8b46 0x25fc3e788f31306 0x3f448847cf917e 0x238c4c147cf8f9e)))) (q (q (q (w 0xccc19c8a4a92f3 0x25e44a34a4b89b2 0x22fc4bf87cf1496 0x251e2f786988f9f) (w 0x25c445f897f1306 0x2b6c27847cf8f9e 0x48245fc969099a 0xecc4b48d6f0156)) (q (w 0x22fc18580f705e6 0x329445d86970066 0x51c49689830d32 0xf82055c7cf130e) (w 0x2ac0a380331b5e 0x51c20b892c8767 0x1f343d384e0882f 0x25fc6a883cf195a))) (q (q (w 0x105c6528c511422 0x25942088147076a 0x1bac4b483b30156 0x51e04581208157) (w 0xc82055c0ab1305 0x116c1f14137826e 0x1ec21d9c41b1712 0x30621dac0e901f2)) (q (w 0x104627984ef07f2 0x105e07380f30f61 0xc0a3d8c2930cb1 0x29323e7c1f705da) (w 0x139c1f148bf8586 0x148450344e78066 0x25a601a820092cb 0x1a142db85b504e2)))))) (q (q (q (q (q (w 0x1b143168a590d6e 0x25e62cf8a2a92e3 0x2ad24bfc4ab1861 0x2b6418849878336) (w 0x5c3fa431184ae 0x28ae42c800f0026 0x4a18ec31d0275 0x95a525c4a70966)) (q (w 0x1aec35b8279062e 0x279c00787d0949b 0x2ad60bc81188fa3 0x2b6e2a6853b0fa1) (w 0x2a5a18ec31d02dd 0x120c27a4a97867e 0x25e2060c0c107ea 0x7446cd49798bc2))) (q (q (w 0xe545578c669833 0xce44314c2b856e 0x32b665288ce9863 0x1e542d0831f186d) (w 0x7bc108821304ae 0x30de17588db039e 0x3a441d80051959 0xc2c61b88ad0f2a)) (q (w 0x306c5648303175e 0x32b617581cf11b6 0x32b467bc21d11ad 0x235a656c2eb0616) (w 0x3b43ca8bc31756 0x236c60d8ac9175e 0x354665682eb039e 0x1dcc39f86eb18cd)))) (q (q (q (w 0x218c0bd82b7072a 0xde444488b91aa2 0x238412b88ad0706 0x32b468c81fb03ee) (w 0xd9c60d8ac90606 0x27f417588db039e 0x31ee1be8c7a995b 0xc8c1b38d4711d1)) (q (w 0x27f41a48863031a 0x236c59388b9195a 0x1e526a3c1cf1836 0x231c078810519ee) (w 0x33de175830b1a8e 0x231c0818c310721 0x1c8c3ba811f09f6 0x1a43a987430e82))) (q (q (w 0x17ec61588e08e87 0x1d0e2e687431186 0x29a43ca82731869 0x20641c180ed04ae) (w 0x6340cb888910c6 0x236c0e781770302 0x8cc3a188ac8ea7 0x1d0e0fb8c368467)) (q (w 0x206603182b5148d 0xd9c3a982330d31 0xc0c1858cad11d2 0x306c1758cf7175e) (w 0x874462423393fa 0x1aa446b88c70a52 0x1f2c51788010456 0x60c2b085ab0f9a))))) (q (q (q (q (w 0x238446786190ba2 0x1d0c45686d30daa 0xdfc4448baf0616 0xde412b81fb11a6) (w 0x73c4fe82331172 0x33dc18188db1836 0x1a5c65688e905d6 0x8ce2f188d6839f)) (q (w 0x18646338b450b55 0x177445688d3056e 0x238446b85cd0bd6 0x2e8c34b88b90da2) (w 0x1d0e65688e90d32 0x200443185290d51 0x18642d587cb01ea 0x178c2ee88e111a6))) (q (q (w 0x233c46b86990b9a 0x23a40e7883b0e86 0x74c50241cf995a 0x73c472474383a2) (w 0x7441e285ac839f 0x22260bd83908ea7 0x3222462c219178d 0x291e2918a0582fa)) (q (w 0x148c502c5611409 0x2f1e031811e968b 0x31e2615cd6f0241 0x116c1ee4c318b3e) (w 0x234c30c85aa986f 0x32b60d48d748b57 0x22d21a1c3430f9d 0xcfc43141cf839e)))) (q (q (q (w 0x22c40e880f705fe 0x11542da48b5839e 0x117c13d864099ef 0x329e28f8ca688bf) (w 0x1d4e461875311a5 0x2d8e0e78b631161 0x2ff26a3c4750b39 0x14846b04d5185e2)) (q (w 0x23a446787010666 0x1a5c36286d116c6 0x235a6b0c1cf1162 0x3bc3ca8b2b07f2) (w 0x218c35685151a72 0x30643808ab3100a 0x1b4447488cf0666 0x231c26681d10d8a))) (q (q (w 0x73c45888cb1ac2 0x233c1198692919f 0x233c64f88b8919f 0x31841ca42338466) (w 0xadc45d88b8919f 0x16aa60cc23311c2 0x230c60c88e91776 0x8cc4708c670e86)) (q (w 0x2d8c3af87cb0e82 0x17ac46b47438dd6 0x1d0c45686991833 0x1d043af82f88e87) (w 0xadc1988c6705f3 0x306445688bb1172 0x22c40e880f710c6 0x20ec11988e1039e))))))) (q (q (q (q (q (q (w 0x235a431c5cd0e86 0x1d7c3e585ab0bba 0x16ae2e6823311c2 0x20ec43188e9116a) (w 0x1e523a1c6990e86 0x2eac5d9842107aa 0x230c46b83ef043e 0x234c2e685d500a6)) (q (w 0xadc59f8c670452 0x74446d81d30446 0x238446581cf1162 0x73e3af87410466) (w 0x1d4a0e8c5211515 0x231c2e685f70c02 0x73c45686990e86 0x23a20e7c75f0f96))) (q (q (w 0x1a6434b86c90b56 0x73e5b181cf1172 0x1a0a0e9c03507b9 0x302210fc6330972) (w 0x13142cd42338a8a 0xd64537459b8382 0x1d0e6b7842e8b57 0x4843a9c39f0619)) (q (w 0x73e0e788e48f2b 0x139a055c0ab108d 0x3f41da44e788b2 0x16ae36685aa876b) (w 0x33fa41dc5cf1291 0x6140b448478022 0x72e2e981ca82d3 0x2faa315c60b0c55)))) (q (q (q (w 0x1b3c4be48638312 0x20660cb8818915b 0x257a458c18f1671 0x63c09348b58566) (w 0x230e5d18d309173 0x72a463c6cb1a59 0x17bc4b841cb89f6 0x22c627c88b09197)) (q (w 0x22e2223c52b088d 0x22441948b989f2 0x1dc4c248d39212 0x7bc59748d79212) (w 0x145c28f842a91b7 0xd0600b834091c3 0x23965db8ac11095 0x2552474c1eb05f9))) (q (q (w 0x252636286950bc6 0x1afa4afc5a10d21 0x17f434a497188b6 0xbf46ad85ac92fb) (w 0x2b064e98cbc8b5b 0x2d8e31a835d0d7d 0x2182432c10510c9 0x20525d5c8170326)) (q (w 0x61e5d5817d030e 0x2eae250849d1331 0x137a5dbcd470b2d 0x151c2cc4beb8d4e) (w 0xcdc3564c098972 0x319e0cb8c689833 0x13ca634c04f09e5 0x201c3614cbd8092))))) (q (q (q (q (w 0x33fe1f78bb0900f 0xe3a696c1af02dd 0x3a698c8050ef2 0x16126a3c4bb095e) (w 0x1b8a6adc589088a 0x73c37346e3839e 0x1bce0e786f28dcf 0x1bba374c1cf0dd1)) (q (w 0x73c3a746ef839e 0x1d460e787508e9f 0x1bea3a5c1cf0e95 0x73c00346fb839e) (w 0x1cae0e7872a800f 0xb0266dc1cf19b5 0x73c08e42c1839e 0x73e245872a823b))) (q (q (w 0x36126b0c5e31605 0xccc3564d6786e2 0x36062fb86989aeb 0x25f26c2c64713bd) (w 0x3cc4c24d9b8d8a 0x1d343d74da981ce 0x58401f81629b57 0x30c62ef8c30807f)) (q (w 0xac637682b10e55 0xc2a057c0af02c5 0x62457741639416 0x17842e24a0b86e2) (w 0x23ea6d6c59f0426 0x20d26d7c9b303ca 0x19f26d8c99d093a 0x1c0a6dbc27504d6)))) (q (q (q (w 0x4a2381c06b0dc6 0x1bbc374874f0e4e 0x1c9e24d866a8253 0x1fda6dcc0730241) (w 0x271c00b800f0026 0x36f60dc83ac9b77 0x25c26dfc4d509dd 0x1a742a9497188b2)) (q (w 0x1ada6e0c6b90d7e 0x13ec47b4dc38d12 0x13ec4d64dc591f2 0x394288813a9b8f) (w 0x10441fe84f281cb 0x14460fe85bc8277 0x3726125825106c5 0xbea326c2870c99))) (q (q (w 0x7943db4dcb8662 0x2f961048be48f6f 0x13d26e6c1e50461 0x18646724dcf87f2) (w 0x18843954ce58a5a 0x13f42f489968c43 0x184436a8dbb1a1e 0x184c21e84390866)) (q (w 0x2c5c183443993d6 0x8bc118820903ca 0x18460e2859c887b 0x2c5e4f78d571101) (w 0x16d2687c03307b9 0x271a6ddc5b712d2 0x37c1dd4dd19746 0x39c1dd4dd38066)))))) (q (q (q (q (q (w 0xf9459a4dd581e6 0x37662668c5a9baf 0x15046edc4cd1a71 0xdc40c083949bbb) (w 0x378654284ee9bbf 0xc8c1988333162d 0x1d42307c60f0c2a 0x108a58bc325065e)) (q (w 0x1a46794087810e 0x66c1ca4de38336 0x379e073876c9bcb 0x24fa6f4c51d0d51) (w 0x13d26f5c367061a 0x1a41184ded950a 0x37c604c80d09bdf 0x37ce110804f1655))) (q (q (w 0xff26fac04f09e1 0x14845874df7809e 0x37ee0ee83009bf3 0x3a407c8d050ed9) (w 0x3f44d4476d837e 0x20bc15c8a130a42 0x3dc440476d8eda 0x1edc3ae89a9067e)) (q (w 0x1a642e6876d1246 0x126c45d89ef0c32 0xf9458d476d932e 0x155c3c284ed1427) (w 0x126c30c8acd18a6 0x37fe1ef84e89bfb 0x13346fe85151a72 0x248c0f287b71352)))) (q (q (q (w 0x216421c89b9000a 0x265c4f386970eda 0x17ac2f485e3120a 0x27bc34c85cd0866) (w 0x37444ee85a31176 0x10e62ee89dc8867 0x1a64219876d93a6 0x16a459e84068867)) (q (w 0x24142f589dc8f6f 0x1f6c49149058d32 0x256412783230666 0x93e48282230866) (w 0x1a644f385e313b9 0x1a642f489dc8fb7 0x1d143ba88ce93cf 0x1449148cf8e82))) (q (q (w 0x233c11885a303ca 0x173424d819b09fa 0x1db415b899700d2 0x10cc4ac89050d32) (w 0x248a3b6c7db13ce 0xc344fe8209167e 0x10cc4ac8367127e 0x13ca59ec7db120a)) (q (w 0x26e455c8b851bae 0x1bfc1ca85570ee6 0x126c46789d3167a 0x241415b89e7132e) (w 0x173421989590fb6 0x1a644ee85dd0d32 0x183c6f58aec8dff 0x13c44918a9503ca))))) (q (q (q (w 0x274c303893f05d6 0x241432e82230d32 0x1a443ed843312b2 0x26e43098615099a) (w 0x265c37f84f71352 0x183e34c843913ce 0x21646808bed1bcd 0x67441781770eda)) (q (w 0x6544408189114a 0x183e21989590c1e 0x10f2309ccf5072d 0x1de43a2838f06ce) (w 0x17341278be3100a 0x25643ed82b70d32 0x93e4e989050866 0x17a44cb8069127e))) (q (w 0x27bc482869913ba 0x10f630789c7194a 0x10f230acae50d51 0x1f8221ec6990872) (w 0x216412780531436 0x274c69a8923087a 0x1f6c111860f138e 0x93e2198959120a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026920227352682521),(3,2435105338364073656324),(7,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(18,15680038727219794739205),(19,7674638256168252850309),(31,86441664369572614550798343),(47,1117010918779699359),(67,8560226109437932413073),(75,1139547059999326365),(85,548888),(86,999887088877297679),(87,389327891109150983242244042177918917541894),(88,33249039131139350811099168),(96,69823399128548118870745222),(102,8781690634858913194150),(114,116010960257179),(142,983009019246889179402557710361),(147,3579091737048841977885),(148,1753254225954763819422961832527388271059811970501207703556),(153,9224371956933029240979),(155,75564874335441879278280851),(156,8043649699386536173714),(157,67103316016415099577221252),(163,110512261300377),(177,1071984270166646950),(180,1441187618040832017),(195,711654512695975969),(229,99135643833552435346219033),(231,17614238560735380151456110419145769004),(232,563003285440004149),(233,954875284611965093),(243,89464348029139843910148101),(246,10773348923201055662084),(256,810742502202318980),(257,1026915284316102788),(258,1026919682362613892),(259,1026919682631049348),(261,161631296610310),(271,77380587593332632860598448),(272,1035923583082487942),(277,106390084249006641368006681),(281,9445872500153832145056),(290,4612172442925433061408),(292,8892371093253386739848),(295,1121525515133837437),(297,72845455265533977341075596),(302,114859759342597481028755488),(307,1117025213370474697),(308,14942340134597927993410),(322,12986944727638819995679),(333,812122821762973238486863740936),(344,1248986025796747394734326425294449235749904430),(352,277330607695589446404865884176),(372,8855301951524280041616),(375,62871559003799854209179781),(380,163281503690788),(392,626468995135826796303411855517),(394,1878035133500973082),(396,8043649714781443809426),(398,549711270947254738864305225870),(416,8634058124478226407589),(417,1031430430090764457),(418,77379886400846562447302801),(420,8633927506343123763357),(424,70126147096801536703266948),(429,1031424932129906845),(453,9445872508951535780027),(462,1040432131183337631),(473,71637415128354257066598598),(474,99516071067732),(475,99136086640987943949901891),(476,887298196832829572),(477,896305396087570564),(478,950348591616016516),(479,124804368744580),(481,1117010911598157849),(484,180875569045572),(485,11953940565911115702276),(494,954875284611965060),(495,1026932878649892996),(496,1026937276696404100),(497,1026937276964839556),(499,179225630400518),(507,999917328870793351),(509,963883583378350214),(510,1035941177416278150),(511,1035945575865442438),(517,136354073264205),(520,1040453574143000708),(523,954849442934079572),(533,15053020595190753755202),(535,923326993851793540),(538,932334193106534532),(540,136904970150117),(541,986377388634980484),(543,119860593524899),(547,1711436583582441549),(555,4868332964281059952614886513688712),(559,131957302001805),(565,1715930838636208196),(568,16712081639),(587,14610298741271156064322),(619,711649014467035166),(626,29319845722927821866172448),(627,15302631621),(629,7933045796687095840900),(642,1860038329325281306),(644,7933045818128646422660),(648,8707908163811694452869),(685,106389051204313617334009887),(717,9445818456959444263057),(720,15436906723),(722,14430126287),(725,1139543210634780829),(726,468429891147571236),(775,16712032353),(776,9445746396615688069265),(777,26598766378493792154230792),(778,37782916814591228778291273),(781,131957436063918),(782,1896063823782289416),(784,20771479616327491572077834781940203566),(785,194071185047614),(787,13429734148748914294828),(788,4058707070319363227680),(789,307042076661112988414421516332),(800,1080994217999302828),(801,1135039063399170237),(806,1648379043718479921),(811,131957436235982),(812,131957436039342),(813,131407076245678),(816,12433582936723997425730),(826,16980582641),(849,138555311210687),(857,309519165813126863475016474677),(881,1751936540138848260),(882,30528623810939681929109512),(883,1769950938648330244),(884,1787965337157812228),(885,2039913),(886,2271892346101135253292025345753104),(887,1823994134176776196),(888,3318039),(889,1842008532686258180),(890,579421832775745762476176982148),(891,27984887861),(892,122060220833990),(893,1769972931565568044),(894,1391671665465532452),(896,3547445),(897,178283314408939000453610389508),(898,3318025),(900,3318029),(901,3350797),(902,3449141),(903,3318031),(904,257519336712220040576608272392),(905,3481873),(906,17282012708762655791596834498631958536),(907,3514653),(908,3350807),(909,15385147560759407583300),(911,3449113),(913,3514649),(914,3547417),(915,111225344864159682557190192),(917,262470492037476332793191841836),(918,3547421),(919,3383583),(920,3547423),(921,3252517),(924,3252519),(925,3350823),(927,3449129),(928,3481897),(929,64987326793604341106286724),(930,3547433),(931,14352044320389790793794),(932,14499618272979467206722),(933,1783483730447679532),(934,14794766178158820032578),(935,1819512527466643500),(936,1842030525603495980),(937,1157531219388580001),(941,18858082357),(942,4612194980714644938793),(945,14430126151),(946,14942340130748496445506),(947,4612122915973311488029),(948,12986944727089064181789),(956,3547457),(957,3252549),(958,3252551),(960,3252585),(961,3318087),(963,3023177),(964,3481929),(965,2695465),(967,3318097),(968,3318109),(969,14610298737421724516418),(970,9482495749231247302792),(971,80273342496875),(972,756685010740740136),(973,1711436584052072507),(974,1026900988382969956),(976,229254349127765),(977,13134536684180303421481),(979,3514709),(981,1134993975838253151),(982,279803768798005839643615109128),(984,131957436039345),(986,12950091770787864870978),(987,267426484283590783378655854660),(992,1044947826982305928),(993,1134987379439861884),(995,3416421),(996,3449189),(997,3481957),(999,1031427681311695017),(1000,1080983771162443888),(1002,10330573020586693566469),(1004,2271899778577775274351287710793772),(1006,117657543164036),(1008,8412580089357472694430),(1012,3481969),(1013,100065357119620),(1016,126453636186244),(1017,633898146528692006745246269599),(1018,684627416702812184),(1019,1008886589873487968),(1020,11806416158963915948064),(1021,3121473),(1022,810728206269186100),(1027,34156213156235533949059120),(1028,1053969319149887660),(1036,3246919725036272295953),(1053,111225787599526599590420497),(1054,38884340957047103400135936313234882695),(1059,126458267238547),(1060,169331569106985),(1073,495449289687171103),(1074,959376134184910982),(1080,107598382910851808959569961),(1092,11806208975238779363357),(1093,163),(1098,3121461),(1110,76473192180267822683013265),(1111,8892371098750474723463),(1112,3579051200253008257049),(1114,4612194975767178092576),(1115,9335174030109158318237),(1116,436900846605934617),(1117,16980582593),(1118,1134992872366907445),(1119,8633945523490613698722),(1120,1878056573977665577),(1121,616563056637840618469367021703),(1122,8781695141208258961583),(1123,5132046386948918436923737523142832),(1125,76473745654667421699965096),(1129,1117003217700716560),(1131,9150490364358582894632),(1133,9334921796642577686697),(1135,136354073264332),(1136,123314344747336099095494722),(1137,16712081601),(1138,900803498021822473),(1140,169331569106949),(1146,21542436917),(1161,292763116058705949),(1175,77380587633869427754893516),(1187,16712081637),(1188,1139547611097202752),(1199,1126026365982359730),(1201,810733703222796349),(1202,37782916796577929780437024),(1203,9445818456959444811983),(1204,887308094182588581),(1205,279807093712985176152765308945),(1207,633896029395852146353091379345),(1208,1153060606586691772),(1209,1715907196182986784),(1211,1135044011402985664),(1212,1040457421293019305),(1213,9445602261084499468448),(1214,140754200436905),(1215,71939277553794800009076881),(1216,1117009262330716185),(1218,136349240836228),(1219,711652310518341665),(1220,1026918033095172228),(1275,626473226892776360596723966005),(1276,2892057),(1277,29319919527920161259724808),(1278,12752183477),(1279,1117002665260949529),(1280,3416445),(1281,3121505),(1282,3579082729849587228701),(1283,37782916796577930048897056),(1284,131401304367238),(1285,436884902009806879),(1286,127008492937417),(1287,3383679),(1288,123709488226505),(1289,99139259521501017833545753),(1290,8744567407048492089396),(1291,1157564209166024768),(1292,1157562001754161216),(1293,123705729687688),(1294,8633945526239057166495),(1295,106113543643272),(1296,27807507699135889772093452),(1297,21542379556),(1298,11806208974137992675345),(1299,3416405),(1300,2892117),(1301,981897982155882520),(1302,8560329705974398525606),(1303,3514721),(1304,11843246596168339816480),(1305,1967626490880917485956264448360480),(1306,2629941),(1307,127008023134409),(1308,3449173),(1309,396363501016621092),(1310,123709488251039),(1311,12581116358017210253344),(1312,990909030104408265),(1313,240188780625111997797261246496),(1314,122060220735623),(1315,3579091737048841969693),(1316,140754200436937),(1317,8634089656273023344775),(1318,633901773896631326170330546338),(1319,96720817879233309171908640),(1320,4103816276144165773997616754870209056508084256),(1321,25568968757),(1322,100065826471988),(1323,16711753897),(1324,9445872508951536042172),(1325,100617260703879),(1326,7933005284632488460420),(1327,229254080667716),(1328,12752183443),(1329,1135044010329055424),(1330,100617461145637),(1331,6198831174628346757150),(1332,1053947328648847525),(1333,3416373),(1334,9445872508950931939516),(1335,9445872508949925167261),(1336,72845455256526777146785932),(1337,118211594494087),(1338,104465886994601),(1339,34155880939183128199897120),(1340,6641553030194527731764),(1341,8892375584755768656008),(1342,9335178524913900683425),(1343,127554691555464),(1344,1153060607593250925),(1345,123709488152735),(1346,14161469606),(1347,9335052421375286984858),(1348,9445872500154973159629),(1349,68725651243061),(1350,68725651185693),(1351,1080989261941514281),(1352,563000534983155748),(1353,4612140932571314167849),(1354,136904701436071),(1355,1711436584387518493),(1356,106389051217826614903808017),(1357,30528623955072462191009800),(1358,15348200035464847687728),(1359,9298113886230101631065),(1360,7822320306140880773172),(1361,954873084379930713),(1362,7822320290747717984280),(1363,1387164214594281513),(1364,1715930838636208164),(1365,4612100385331395133472),(1366,1153027620096827559),(1367,2629929),(1368,4612122900580148740125),(1369,563003283292323869),(1370,10330573015088934101014),(1371,1441205211434975263),(1372,3449161),(1373,2109610787560398836092709978243080),(1374,29319919509901364703731720),(1375,2109610787560398836092710112460808),(1376,1026940575633997924),(1377,8892384591956164354210),(1378,1031427681043259565),(1379,623994323983129723818510745796),(1380,9335106447525834768546),(1381,30527775292244086824968224),(1382,37782916796577930048897104),(1383,37782510954696409776357408),(1384,37782510945687010961489952),(1385,1589821251902939204),(1386,1139531116677685405),(1387,9335097462319832735940),(1388,9335106447525364908189),(1389,8855432568010047725680),(1390,89464680070535919931039782),(1391,103366241173637),(1392,1139534965237235890),(1393,1531277205526192157),(1394,14056873898312483905609),(1395,633898146528692003996467200157),(1396,8412616123095850721344),(1397,968389382498754719),(1398,2398355985748044578848),(1399,292768064666509344),(1400,106389641527147772021833753),(1401,176480005750844),(1402,1950107019310735368),(1403,77379886400854259230040221),(1404,106389641527148872540094481),(1405,12544240884268300673097),(1406,187475122028636),(1407,235851418894421),(1408,563009333223948373),(1409,139104932995304),(1410,812119194395110487953636663321),(1411,8560226109437932347527),(1412,8191210155471317229725),(1413,8855464086055177527368),(1414,8412616116498780954676),(1415,68725651284021),(1416,1026930678417760325),(1417,12617949347),(1418,103366375415972),(1419,15089914069593136472110),(1420,2292152473993263838381386768842760),(1421,99136086609449551411879961),(1422,66497856896837421320347788),(1423,37782510945687009619083295),(1424,2109610786955935926285395390889992),(1425,122060220784775),(1426,70126110207819738898301060),(1427,8633945525140149616802),(1428,53198639737299335484866695),(1429,14430150854),(1430,3023201),(1431,1139516820879220900),(1432,106691540900119108827791428),(1433,279804977834523939713378205728),(1434,812122821652252239999162458182),(1435,1261083218116083737),(1436,29319698135461683722977309),(1437,2531609),(1439,89464680070542517336350758),(1440,27984830500),(1441,122060220711059),(1442,436897548071067677),(1443,2695449),(1444,250091696476507755076171014152),(1445,14899929301),(1446,900799097895395409),(1447,756683907134595081),(1448,279803768576577355116026527769),(1449,29319845722925069865525256),(1450,9335097462319832473764),(1451,19931766820),(1452,186930197889109),(1453,864776896871931929),(1454,1265562078732263492),(1455,25568911396),(1456,154487558438997),(1457,9445872508950931742893),(1458,2629913),(1459,1445703861045239830),(1460,9224227824150620070042),(1461,229254952820777),(1462,10330573038178879610885),(1463,8560320698775009263749),(1464,84628054328766330044620822),(1465,89464237222577360865640456),(1466,62870636653085369849487502),(1467,14161526967),(1468,1589819049121095688),(1469,28723085365),(1470,39881383643390443131807643919503704200),(1471,87421443252360),(1472,76473450475217251263070368),(1473,1711436585461653596),(1475,1711436585461260333),(1476,1044949476249747589),(1477,8302025743298779676831),(1478,1044961022799618212),(1479,8302025743298712887456),(1480,11806479192864883712025),(1481,68725181423645),(1482,70126110207823587592184006),(1483,279801047939968294055292698649),(1484,89464347903039054343880729),(1485,89464679944432381115809817),(1486,27808540860936797768851464),(1487,5192923326925279062997258722361504),(1488,812122821762932697843678453768),(1489,16711950529),(1490,136905372795105),(1491,136905372786913),(1492,105565935476894),(1493,1080973868241920017),(1494,1013428127752904902),(1495,103366375415941),(1496,123709756727494),(1497,14430027923),(1498,1531279404549447753),(1499,1153045214430617760),(1500,8633945525139679756445),(1501,16711983305),(1502,1026924081684324520),(1503,127008023134343),(1504,7674777890300112208007),(1505,109413689344135),(1506,131957435981998),(1507,10330573020586693566481),(1508,16711999689),(1509,8560329703775375245478),(1510,8486470663287281696936),(1511,1035943925054242950),(1512,91819959591047),(1513,1387177408263913501),(1514,633896029395829624506663829661),(1515,9445872500153832251552),(1516,9445746393866908729503),(1517,9445746393866909114528),(1518,9445818456958974943392),(1519,9445746390018416705693),(1520,9445746396066401747101),(1521,1711436585461653564),(1522,1071983720074371111),(1523,1909594965038891037),(1524,8597223188074167984306),(1525,12544348980005206401085),(1526,10738671749),(1527,16711999717),(1528,140754200436967),(1529,77379886400860856299806865),(1530,12282380351),(1531,118210789040294),(1532,1040435979809603759),(1533,106389641527147772022104089),(1534,75564874335441879278280861),(1535,9445872513900143747260),(1536,1044962122310688903),(1537,8560320698771720708229),(1538,124807187701924),(1539,812122821762932697843544236040),(1540,77380144799411770892746909),(1541,8449626707038779580580),(1542,812120101089506725772176728081),(1543,633898146528692003997742284960),(1544,127005875388551),(1545,3394597273061157969928),(1546,8191210148874247463057),(1547,62871559003799854343397511),(1548,1711436584052072493),(1549,12282405039),(1550,76473819410093227761828002),(1551,111527244178577625526616072),(1552,8560329696077853819015),(1553,1080943079768596521),(1554,633901773306272447823716139170),(1555,999899734335553695),(1556,1153027619761283232),(1557,968374535937269895),(1558,72846082459336082153635976),(1559,8855301943827497287845),(1560,1071983720276877513),(1561,77380587534779238151790760),(1562,6494006103054195196039),(1563,1067469673342738564),(1564,116558702772359),(1565,9335106449725394895010),(1566,1135011022027219100),(1567,1071984270167023814),(1568,1135007172125007933),(1569,1135033560404074557),(1570,1067478469435760772),(1571,1130533264211607716),(1572,77380587570812985120686244),(1573,136353871896775),(1574,9298185943824139460677),(1575,125355601207437),(1576,136905372737737),(1577,1878060425221546020),(1578,8633945523490613641361),(1579,76472122102460217629556876),(1580,123314603042287727034376258),(1581,1139534415078768836),(1582,1139540462862303411),(1583,16846086342),(1584,8762280754662050493778749854973984),(1585,11806425149670160670752),(1586,1657386792460812336),(1587,11806208974138261053457),(1588,122060220457095),(1589,1116998822943662096),(1590,106389051190798420002734111),(1591,1878054376833720349),(1592,136353871995081),(1593,106115154460831),(1594,106115154485407),(1595,136352395337758),(1596,8781695141208057897161),(1597,869295345343258793),(1598,1117018059497611305),(1599,1139527817807634633),(1600,12986944727089064615968),(1601,1711436585125814325),(1602,10330573015638824132627),(1603,194069977038933),(1604,3579091739248066994208),(1605,37782916796577929780002845),(1606,13577880060690558484528),(1607,1441220604597854240),(1608,186922882998339),(1609,186931808501845),(1610,1117015317564457119),(1611,1153060607593251003),(1612,9335169512216416821407),(1613,53199119357155448965939336),(1614,435807185773826451725500874887),(1615,136905372795073),(1616,136905372541121),(1617,9445746397715132653728),(1618,16980582625),(1619,106389641527145573804253216),(1620,968383331761192988),(1621,9335178533710866424028),(1622,579414275993122874328551252121),(1623,106390084249003342833516576),(1624,208924121587772),(1625,114857251049340192068108348),(1626,10330573038179483648025),(1627,118211393142943),(1628,9445872513900143747292),(1629,4612100385331193577503),(1630,122060220211335),(1631,127008023158985),(1632,9298118379385845235836),(1633,4300366066397728991315568748527748),(1634,10367538570177045364744),(1635,257518126310462717475057508360),(1636,14430027871),(1637,14429184071),(1638,11806208967541325561887),(1639,1603340298196131908),(1640,72845418376549429549342860),(1641,8892371093253319286929),(1642,209463139803204),(1643,1837530228068040750),(1644,4612172457770383605820),(1645,14905446628855839596585),(1646,235851418869828),(1647,8892375605650314944687),(1648,119861130412236),(1649,9445602263833748308143),(1650,37783101295547712356778013),(1651,1035941177416278153),(1652,614081131044552415654418989201),(1653,8486515702034146590857),(1654,8892375604549394137252),(1655,77380144830940816776732848),(1656,11843278096073809510408),(1657,257511175503540295367743766536),(1658,1445703861045239816),(1659,8560320698774741164228),(1660,14056855885013754445856),(1661,63778253305456582278062212),(1662,1035950523265114246),(1663,1040455223679312073),(1665,2292184663456931934276724996833312),(1666,87971199066247),(1667,9335178527112722612397),(1668,9335178522162772713645),(1669,7121298999746791473297),(1670,8892375604550803300525),(1671,116561924391109),(1672,1062977070912282788),(1673,140754200436965),(1674,1121526065091354820),(1675,959366237707616296),(1676,139104932995301),(1677,136905171460325),(1678,633896029395852148002358796433),(1679,8560329699926614810820),(1680,120960709206212),(1681,579414276066963901515499298961),(1682,1031445275242807497),(1683,812122821762932697843544301585),(1684,70729281750959153810415793),(1685,9445872506202488479932),(1686,8302034719708084838542),(1687,12544240884268099248153),(1688,1715907196317302832),(1689,12544240887017348177993),(1690,4612194980714980483113),(1691,9187491980684071280800),(1692,120960574963845),(1693,27808540860936797768851478),(1694,127005875388585),(1695,12544222866020157857817),(1696,1004407730935636104),(1697,9445818456959444811977),(1698,76473450434700800018350225),(1699,8634089656273022886021),(1700,4612068860134003310621),(1701,14315015698960621871108),(1702,8781695141208057831625),(1703,8302025743298712903840),(1704,75564874335441879613825181),(1705,9445872506202152771741),(1706,9445872513898734166173),(1707,9335178530960543547549),(1708,29058629685),(1709,12986944728738331992096),(1710,196269603987497),(1711,140754200355017),(1712,139104932995303),(1713,140754200355045),(1714,468429891080462377),(1715,1441187618913247257),(1716,9335137996365948010660),(1717,574473397570472581674774593668),(1718,9445746397716004724893),(1719,118209782030471),(1720,9335137999112780685444),(1721,1139528917520589001),(1722,1711436584052072501),(1723,8892375592454497796232),(1724,12987449133546267705432),(1725,106389051217826615440695321),(1726,16846143703),(1727,1013428127148531847),(1728,16711983273),(1729,8302034753246612496544),(1730,131956831281231),(1731,110511657263239),(1732,1153060608667254995),(1733,7674750867053080682629),(1734,8781695141207319584934),(1735,8302034746649542385821),(1736,14899962071),(1737,62871706577752443885592712),(1738,1008928925903593630),(1739,16711999657),(1740,111225344864159681416273961),(1741,139104932995241),(1742,127008023060627),(1743,72845344589573134576918664),(1744,8892362086054467592393),(1745,11806353092076257116189),(1746,64987400661665223802036359),(1747,1031445275377049801),(1748,136349979189382),(1749,12876304794493026664514),(1750,1071983720276615337),(1751,1026938374059368485),(1752,9298059812248247607377),(1753,9445746397716004733009),(1754,1008928926910234782),(1755,8892402627796626940069),(1756,92919471218823),(1757,71335183677961894102401192),(1758,77378373754336014173970577),(1759,14899929235),(1760,633901773380077451713015414940),(1761,1153060608667254963),(1762,7822320299543273734169),(1763,1117009261793714201),(1764,864795044384989340),(1765,169329153187869),(1766,89464348029142593159110664),(1767,1040453574143393927),(1769,896324638614970502),(1770,896305396825923718),(1772,1139534415213011140),(1773,120960709206149),(1774,1139534415213011077),(1775,1441187618107940889),(1776,122060220588198),(1777,2109610781212689651809977171755033),(1778,11806353092076257017881),(1780,1711436585126027349),(1782,999917328065290406),(1783,89464347903039054343864345),(1784,62870046285209169761992837),(1785,8486470664935945076903),(1786,118211594215559),(1787,1035941177416278183),(1788,563003285440045109),(1789,169335864131637),(1791,68916889244808478203641988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2687977,get4 s2687977 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2687977 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ce0d58bed0821 0x32944f7824f127d 0x1a6421c860f138e 0x10e65bc8af0849f) (w 0xff221ec77918c1 0x7742dd460f809a 0xf1428e84da8dff 0x78415682308edb)) (q (w 0x129633084a48fb7 0x124c207844b0b15 0x16437387548cc3 0x19aa417c2bf00c2) (w 0x165242cc4670c8e 0xcb435548818982 0x162a467c72b114b 0xdac3a749058a3e))) (q (q (w 0x1244395492386de 0x25663808dca927f 0x14ba127c24f13d5 0x1aaa3a6c74d0f5e) (w 0xa0410546258c4a 0x4223d7c22d0462 0x8c2084cb2f0062 0x1b3c619499780c6)) (q (w 0x19944f249a986a6 0x271e096816c9373 0x274e0f283310601 0x7a619781e90601) (w 0x1f0a312c3370c49 0x17c434149dd80ea 0x93c60e49e78c5a 0x27be10e85c693d7)))) (q (q (q (w 0xde41be81d704ad 0x2cf612783090616 0x19925bcc7370f5d 0xc02232c46508de) (w 0x142237c1df065e 0xa9c3a54b858166 0x14743c94c1d855e 0xdb43a54c618a56)) (q (w 0x1cec105436986d2 0x22ac2a488608e77 0xc8c6fd8c489a03 0xc1a6e8c62d14b2) (w 0x16d26ebc1d903ae 0x176c2da4de78d0a 0x28544928deb8b3e 0x95a50ac91d123e))) (q (q (w 0x93c41e4257849e 0x28761278a1c907b 0x2bda404c24f1011 0x93c56c4af7849e) (w 0xd26127834895b3 0x2c9a563c24f158d 0x93c5dc4b27849e 0x2f561278bd49773)) (q (w 0x303a3f9c24f0fe5 0x93c5344c0f849e 0x2fce1278bf294d3 0x2b2261dc24f1875) (w 0x93c0074ac9849e 0x2e7e1278b9e801f 0x30924b7c24f12dd 0x93c62a4c25849e))))) (q (q (q (q (w 0x4e127801298ab 0x2b0a00bc24f002d 0x93c5c04ac3849e 0x2b9e1278ae69703) (w 0x348a37ac24f0de9 0x93c1a24d23849e 0x22b612788ac868b 0x3472694c24f1a51)) (q (w 0x93c5264d1d849e 0x22fe12788be949b 0xc42525c24f1495 0x93c6a34311849e) (w 0x32b61278cac9a8f 0x303a127c24f0681 0x3c3fe43418dae 0x37f615b866c981f))) (q (q (w 0x2c4e1a98b13173d 0x303a700c0170f85 0x1e62607c0170026 0x22fa3ccc00f002e) (w 0x380e1d883ab06f2 0xd1c61d88bf12f5 0x4c700497b9c06 0xcbc3a74e01801e)) (q (w 0x69c40a4e05864a 0x6cc40b4e07833e 0x219a430ce0710c2 0x18642d74a6794ce) (w 0x70c0db886c9c0f 0x382e0fb8b149c13 0x38361c2838304ad 0x20dc07680ff0fe9)))) (q (q (q (w 0x10742ff84ca9c1f 0x70440a44cb8842 0x4c3cc4815836e 0x38461bc82568f33) (w 0x23aa709c2eb1a79 0x90270ac1d5165e 0x7dc1a185f9117e 0x22fe1be8e108687)) (q (w 0x36b2708c38514e9 0x16624bcc979178a 0x2b9a6d6c6cb095a 0x2c2412b4ae78dae) (w 0x19243334b099c1a 0x386661d83aa9c2f 0xeb2131c26303d9 0xb0c5dc4e1b9586))) (q (q (w 0x1712701ce0317aa 0x2cb43354e1d978a 0x31ee63d8b269c3f 0x31ea4bec6d112f9) (w 0x17ac34a4c7b85d6 0x388e0f98b549c43 0x237a712c6510b89 0x12ec46f4e278a6e)) (q (w 0x15bc46f4e29895e 0x38b6329867e9c57 0x28fe57d849b147d 0x266a64ec06f1939) (w 0x18ec12b4e2f95e2 0x30145aa82569c63 0x9041468ac90f9e 0x6e41d347cf847a)))))) (q (q (q (q (q (w 0x2b9657286ac980b 0x38ce2dc8c370b6d 0x38d62918195147d 0x2bea71bc7790fdd) (w 0x29fc3e74e399452 0xcc61b47cf83ee 0x327253fc5b90b6e 0x187c3104c3785a2)) (q (w 0x14dc2a380168c3f 0x327671b83948c43 0x38de33684690ccd 0x35b271dc7890819) (w 0x6f47014d6d8a92 0x389e2a38e269c07 0x38f631783cf0b79 0xffa70bc2ab1c2d))) (q (q (w 0x1086210842508e6 0x237a6accd590f51 0x2f0c1dd4e3f8966 0x390e323872a9c83) (w 0x3916295851d0e55 0x391e0cc84a10b15 0x184a724c6e906d1 0x392e0cb80650576)) (q (w 0xe141874e4d9066 0x137c51485809c9f 0x394625c859c9453 0x1ea2729c4b50d05) (w 0xaec1ca4e5595ea 0x12840ce8a31033a 0x14d42a288de9caf 0xbc471282569cb3)))) (q (q (q (w 0x3896706830f0d1a 0x18e41e78de70d6d 0x396e45f83a89bcf 0x270a72ec1dd05f9) (w 0x2cb42c44e5f994a 0xa3c6124e618cca 0x21cc5e4887c9cc7 0x1c461e087109ccb)) (q (w 0x3032733c067180d 0x6645e34c0d893a 0x66457c89f91cd3 0x8c439c8c1c95f3) (w 0x331408d4c1d8f5e 0x375e6eb8e18998b 0x1ea470cc7011091 0x39b62fa86929cd7))) (q (q (w 0x95a737c65504ad 0xd5c4b84e71817a 0x16dc01a896907ba 0x167c31685db0b6a) (w 0x39ce324872a92d3 0x27c273ac5d313ad 0x16e273bc9d70b9e 0x1a0a1eac3d503fe)) (q (w 0x2b0c1e7824f0952 0x1a142db85b50d3a 0x93e3168bff0716 0x275a5ffc7bb0b01) (w 0xa4c46245bd8b7a 0x387670e85c69cf3 0x22fa127c5f1049d 0x12fc4f348db91b6))))) (q (q (q (q (w 0x386e50e8e1a93cf 0x2b0a59dcb3b0601 0xf3c56b438b8716 0x39ee29e86ba95af) (w 0x353273ec63504ad 0x354412b4d4d8c9e 0x1a7429e86bc9aa3 0x185c1f287b69cff)) (q (w 0x38340ba4e818912 0x34462ed8d109d07 0x2022742c4ab01a1 0x39c3f84e879c1a) (w 0x331a744cbed1b0e 0x390a745c063032e 0x1dc41c74e438c92 0x1a7c7184e8d9182))) (q (q (w 0x18ec7068d509c63 0x154435b4d518d7a 0x1a455e4e8f8c72 0x66c5a84e918336) (w 0x3a5622a892e9d27 0x2b6435d8e310d7d 0xd8e18b83629c63 0x37f274ace950d6d)) (q (w 0x18fc35f4e978c2e 0x184a74ccad904ae 0x3812309c069031a 0x1e2c14d4e9b8556) (w 0x12dc04f84608f17 0x3a7631c83cf0aa2 0x29da74fc19d1485 0x143c09e4ea1831a)))) (q (q (q (w 0x3a8e47a838e8a1f 0x38f220bc0f7082d 0x1b2c10f4e3d8be2 0x279e36589e6843f) (w 0x34a26a6c5e51a99 0x1a9450a43998732 0x2b9e0de8ae6942b 0x10ca694c5d51ccd)) (q (w 0x182c30f44338ada 0x231e4f388c68c3f 0x1bda4f3c1a1186d 0x2b646a84c37867e) (w 0xd7c2a48c329aa3 0x399e2ea89de9867 0x1aec35f869f1cf9 0x95a752cad91cfb))) (q (q (w 0x3544342869f1c46 0x65c032811e9aa3 0x3a9e344830e9c47 0x2c22715c5691c55) (w 0x293a60ace0d182a 0x129c0074a4f8412 0x63408c4ea98966 0x16ec20c81209d57)) (q (w 0x18ec35c868516aa 0xeac1bc88bf14d2 0x66c41b44198762 0x14c20f4ead832a) (w 0xd2e1a58bbc9d5f 0x3a123c5c78b0461 0x12bc2cc4bbd8176 0x3ac632486289d0b))))))) (q (q (q (q (q (q (w 0x1eda759c1c31625 0xaac3a847b7878a 0x1a341844eb58566 0x2b2464b82569d6f) (w 0x5c00783be992f 0x1a1435d4eb98026 0x248c758874e9d77 0x3a6c192832f1d63)) (q (w 0xee01d820a9d7b 0xea105cb3f0462 0xcbc14486fb0e6e 0x1a74497403b864a) (w 0x14e42a587989d7f 0x387e70f85888f33 0x462760cb6b0e39 0x153c6a94ec393f2))) (q (q (w 0x1c26384874e9aa7 0x2dba3d6c0690f59 0x2dac4eb4ec58062 0x3b263798c589d8f) (w 0x7660ec81d70615 0x28aa765cc5501a9 0x3a6c1ca4a2b8a96 0x3b364918e9b8722)) (q (w 0x5d2743c1d91d0d 0x11d406b4ecf8176 0xec2768c0bb02ea 0x237a731c3ab1cc6) (w 0x2bba769c5390a96 0xa3c12b4ed586ce 0x3b5e1918d66851f 0x19424f8e3b0e41)))) (q (q (q (w 0x1b247104e3b9c46 0xe5c15989229c43 0xcec3a74ed98722 0x11441ef432b8656) (w 0x3b641218e049db7 0xdc457742439d9a 0x3b6607789849d9b 0xcbc180825b072d)) (q (w 0x3b7632a85ca84b7 0xee26a2c1bb1a89 0xf5c21f8013002e 0x86475243d787b6) (w 0x248c6f243db83ae 0x3b7e0de8e629d4b 0x3b7a5bcc6e716f1 0x264276fc3590d9e))) (q (q (w 0x2a3e54789990ba2 0xe5c1c8836b19b5 0x14e42a58c0e9dc3 0x126c15b8a429dc7) (w 0xba65d482e89487 0x335a772c0b301a1 0x22fc4044cd78ea2 0x1a7c31a8e1a9dcf)) (q (w 0x316a70dc6bb0d7e 0xbe41184ee987be 0x13a217cc12100a6 0x3bb629c8eeb899e) (w 0x386a777c1a91701 0xea270dc54f0346 0x7bc1814ef185ba 0x20cc032899a9de7))))) (q (q (q (q (w 0x18d4136867e9deb 0x5c00781069def 0x2cec08f4ef98c72 0x355277dc3311677) (w 0x2b0c7164d558a9e 0x39f2716c3471876 0x34e47744e7d9876 0x129c2c94ee98a82)) (q (w 0x3bcc3208d2a9dfb 0x1504497868906a6 0x3b1c4d48926925f 0x6340f28efa9d8f) (w 0x308c47282309df7 0x3be46c48c5a91cb 0xef2611c54107ae 0x1a1c7478013087e))) (q (q (w 0x308c62d80ef0202 0x399c4c94c2387ae 0x36260e18b8098b7 0x5d25b1cb63192d) (w 0xb2c61d4c97809a 0x124c245842a9ccf 0x386e1ac8e1a9df3 0x3bfe43e818f10a9)) (q (w 0x3c0624985270b15 0x3c0e1b782a50729 0x1a141ab83531b75 0x36ee3168cb914b2) (w 0x14c2782c2cd04ad 0x18344dc4dab9b56 0x841e549b98c16 0x1f3a1e5c40d080e)))) (q (q (q (w 0x1b3477847cf8bf2 0x2cba46dc35311b6 0x11442da4ef183ee 0x7042ca4f0788aa) (w 0xbe01782009e13 0x3c2e21280490835 0x1fd2444c3311111 0x12d400747f5820a)) (q (w 0x6ec4404f0d8952 0x265e15c89969103 0x1bba5b4c37916d1 0x116c35e4b6d96da) (w 0x9541288b629e1f 0x1b14366895c9e23 0x37f42d382309e27 0x1d0424d82b70536))) (q (q (w 0x2b2a2d3c7e90f12 0x395a78ac1950662 0x299c40d8e5786e2 0x2e6a78bc8670366) (w 0x1c8c3a08777149e 0x1c6a527c2b70e42 0x6ec2cc4f19878a 0x279424d89b89e37)) (q (w 0x2c062908b009373 0x7942e983c50b59 0x3c765dd80048b5b 0x21fa78fcdf70619) (w 0x148429489a701ee 0x39c6b787969e43 0x21fc7048bed0242 0x3c8e3058c83067e)))))) (q (q (q (q (q (w 0x240a792cb7709dd 0x26e415b89950c02 0x31962e689e518ca 0x1b0a2f5c5eb13b5) (w 0xc346f083670aae 0x276c2df84f29e4f 0x3ca630686c30aae 0x15cc54a8bbb1bed)) (q (w 0x2b7427784f113a2 0xc2445189210d1e 0x3ca41b3837113fa 0x240c15b8f270412) (w 0x1f8c3a28a0f0bd6 0x255c4f28c650fde 0x22ec33a89c50d32 0x276a3f1c60d194a))) (q (q (w 0x1a642788add8b7e 0x269a632c3090d1e 0x26542668ccf078a 0x2fbc5e48be913a2) (w 0x202c3e385cd13b6 0xd9c34c860d0d86 0x1a62182cc65060a 0xc142ab84f315ba)) (q (w 0x3c8c79089c4860b 0x202c5008cb10d52 0xc2c17589211e4e 0x182c3f189ed060a) (w 0xc1649e89e90c1a 0x27a23e3c69713d1 0x333a3e3c7c70d8e 0x193c61f47e3878a)))) (q (q (q (w 0x276c1fa84f295bb 0x1bac3f14c3f936e 0xfbc4ed4c658f92 0x1ffc6328ccf932a) (w 0x2792632c60b0d52 0x1f8c48185cf12fa 0x13ec55c87c9160a 0x6f469b47c9878a)) (q (w 0x2ebc19989208fc7 0x1f246674d378646 0x255c69b8cb10ffe 0x1454296887f0fc6) (w 0x1f264f683e518ca 0x1f8e1b881810489 0x37823e4c7c909e5 0x36fc3e4879718d2))) (q (q (w 0x37845f78df68f93 0x1f244e884f31776 0x215c4f48b4b134e 0x30fc49e89b7060a) (w 0x296c3cb47c98f8e 0x248443f82eb01da 0x359c64183391a6e 0x202c48187791402)) (q (w 0x18a436182b71022 0x27944ab818106e2 0x183430586d10daa 0x215c3e389ed0d2e) (w 0x155c2b688a313d2 0x24f44db83050f92 0x2fbc2fb8df28f8f 0xbac34c8c1b0616))))) (q (q (q (q (w 0x228c15b88628f93 0x240c59e8e0d12ae 0x2b2458a8e0b03f6 0x34644fe8c1b13ca) (w 0xbac30688dd13d2 0x34f44ed4c3f938a 0x30fc632c0051206 0x30fe42b89c505d6)) (q (w 0x269a632c2eb18c9 0x182c4f487c91602 0x13f461f89ed18ca 0x1f2642b89b7138a) (w 0x27a478e8a571205 0x271442b87c9132a 0x232c28a84dc8f93 0x1c744f28403144e))) (q (q (w 0x47c3d68abd13da 0x2744034860b12ca 0x248427e89030b5a 0x27b419181d08807) (w 0xd1417886c91a46 0x21fc4ab837f0612 0x63c0cd88a3105a 0x237420181830332)) (q (w 0x232a201c92113d2 0x279461fca271926 0x47c52789ed0e3a 0x31cc4ab819b1bf2) (w 0x158445184f50d1e 0x16b44e884030aae 0x240c0348b2b134e 0x100e27e89e91242)))) (q (q (q (w 0x100c2f5c5eb0d31 0x126c566440393d2 0x27b44f285570a42 0x1a3c36486d309ea) (w 0x21fc4ab8c73068a 0x63c0cd88a3105a 0x237430581830332 0x232c4f64c6589fa)) (q (w 0x279426f85150a42 0x1c8451387891636 0x2744632811f0e3a 0x1a459589a70b5a) (w 0x248420185eb1206 0x2c02201c4fd13d2 0x30fc38e45eb8c16 0x1a42d6811f13a2))) (q (q (w 0x269c4ca8d9b1206 0x25e44ed4b019242 0x2ae458d89031c22 0x2bc459987bd13a2) (w 0x17dc6a8497993ca 0x182c2e787b6987f 0x30fe7088c3e8f6f 0x274461f8b511205)) (q (w 0x1454291887f0f6e 0x2c044f2849b12f2 0x2d2c4d385eb13da 0x23742ab85611146) (w 0x17ae1f2899509fa 0x232c0348b1913c9 0x27923dbc4fd1206 0x276c55c8b1b1ac2)))))))) (q (q (q (q (q (q (q (w 0x1edc28a85850f7a 0xf9427e8d811206 0xee41fc89da8f6f 0x133469c84e901de) (w 0x14a428a89a710fe 0x27b4465ca0712ca 0x13f446e860b0f6e 0x237430588ca8f6f)) (q (w 0x162459689b89197 0x35844f2849b0b9e 0x274446589ed13b6 0x265427e85eb0f6e) (w 0x11fc23980268bd7 0x13c6fb879718aa 0xc3417982f1152a 0x20b44ab837f18e6))) (q (q (w 0x60c0cc819b1146 0x265420185eb02ee 0x462013c9e911ba 0x36d469c440389f2) (w 0x9c5e489da8bd7 0x1f1c4e287c913d2 0x24f44db830510ae 0x1e5e2f485c2860b)) (q (w 0x1ede294833f159d 0x49418a47c7831e 0x273436889f2862b 0x268454b89ae8f93) (w 0x215e0ce8588905b 0x13bc278857307f9 0x18642e886669147 0x13243388b029197)))) (q (q (q (w 0x12fc7368e948ce3 0x1adc21884370ce2 0x19c6262869d0a6a 0x19c43208d631369) (w 0x26f435d86b704f2 0x164c34e84311b22 0x9940a046718a6a 0x1c2404a41418602)) (q (w 0x19c62b386708e13 0xd5c35f48dd8d9e 0x26f24bcc6351207 0x47a46ecca511ba) (w 0x269e0c589958eb6 0xeaa4dbc97b173d 0x2cbc1a981fb117e 0x274655683069373))) (q (q (w 0x22fc1d4838b05ce 0xbac1a986cf03f6 0x1a9470a88ad165e 0x267c6df810893cb) (w 0x30cc4d485410b1e 0x1a9470a89e5136e 0x32fc62241098d9e 0x8844d68dd91a56)) (q (w 0x2cf4185824b06ae 0x4400586cf0d2e 0x32944de458f85e6 0x13b22c7c58f136f) (w 0x1a5c4d649ed87d2 0x37740834aad8d9e 0x329476f89bd1603 0x4242c78aad0a82))))) (q (q (q (q (w 0x25c45db843e8b1f 0x2c042a08359037a 0x5446688c91bb2 0xa0411848c98d9e) (w 0x23360f2806916e6 0x237408488c90b1d 0x31241ab802e8b1f 0xf3c31c84610d7e)) (q (w 0x3bf2017c6cf0966 0x15ac6114b198ad6 0x2cb64de84cd09de 0x2ab436788dd194a) (w 0x2cb2084c1090b1e 0x42446e86cf1de2 0x25c4497458f994a 0x1a9470a835311b6))) (q (q (w 0x25c400b48db8d9e 0x36fc184856b0736 0x380c4bd8b0105e6 0x26dc6ec88db1192) (w 0x42446e86cf0b1e 0x42465289ac8213 0x163e65289e08213 0x163a464cdc71335)) (q (w 0x29d461d458f9a7a 0x29f427748db8736 0x163c344868f11b6 0x23222c7c6cf12f6) (w 0x239c2c748c989b2 0x11f433f458f994a 0x26f471089b491b7 0x1bf4424458f8b1e)))) (q (q (q (w 0x62c6808e628dfb 0x1b3c352817702fe 0x24be1be8c3b06fe 0x37e0aa80df0279) (w 0x1b3c35f863b1d8d 0x25c61be8c3b117e 0x275c5978b6b124d 0x27b253ac63b04ea)) (q (w 0x397449349ed8ad6 0xf144eb89e50b76 0x1a1434389ed1336 0x2e741e08a750d72) (w 0x29ac4b885151cb2 0x24bc34b811f0e3a 0x26dc2c781090d9e 0x18c1be8c3b117e))) (q (q (w 0x22140c58c12925f 0x62e03185150a92 0xea434489d11849 0x18c4d349718d76) (w 0x269c1a98926934f 0x3b7c44289710646 0x62c4978ca50d9e 0x62e65288330212)) (q (w 0x38a40e286cf0b39 0x3294473818b11ba 0x24bc5ed8e58925f 0x1b3c0c581c51c52) (w 0x26dc65288e711ba 0x24be5088e588317 0x163c484818b1192 0x25c608489b7194a)))))) (q (q (q (q (q (w 0x1afc6e1839b061d 0x265c10489f10c66 0x7945b5873d045a 0x18c17b802f13ae) (w 0x237c5eb81c51066 0x1b3c46e89711632 0x24240c581091192 0xbe4db8ca50b1e)) (q (w 0xbc49389e51351 0xbe652858f12e2 0xecc46383a10d7d 0x266c13383ef0b3a) (w 0x31f42e989f113c2 0x62e2e686cf13ae 0x266c6f38b1911bd 0x62c6dd89f10baa))) (q (q (w 0x62e2e689090d9e 0x29146df8b890779 0x15ac25383e913da 0x1b3c4f28968845b) (w 0x266c4f085d513e2 0x13640c58e59045a 0x239c2e688dd0212 0x163c484885d005e)) (q (w 0x266c73a89b7194a 0x17340c58e59045a 0x239c484885d005e 0x163c08484d911ba) (w 0x328a017c9b7194a 0x30a461d41098ad6 0x70c36784190317 0x4321cdc88b005e)))) (q (q (q (w 0x70c0848bed002e 0x23745eb8549136e 0x1b3c1cd8b130a82 0x70c0a3802f0386) (w 0x13c4670439b805e 0x5c00783bb077a 0x2f5c1cd8bb7087e 0x70c46e86cf1b0e)) (q (w 0x62c119439b805e 0x1b3c5db859d0992 0x22b46c4839b0386 0x3aca0c5c88b005e) (w 0x1b3c445897b1372 0x330a119c02f0386 0x25ec456823317da 0x62c2a085491116))) (q (q (w 0x1b3c01781c30736 0x13b434585ca805f 0x8ce34584ec8317 0xe6e239801307f9) (w 0x1a5c1d0c02f1285 0x317c35b43b38d9e 0x13c428585768833 0x191c361443f89e6)) (q (w 0xbac18744c98aba 0x163e37086be8a17 0x4da35bc3571439 0xb9a09bc69f068e) (w 0x13a2128c24d04a2 0xd1e1eb82e78a7e 0x1b3e15482ab0dd9 0x1a5a376c68f09d9))))) (q (q (q (q (w 0x16445e848ad8da2 0x267c18583b518d2 0x20f246ec2eb0d2e 0x10b423a894705ca) (w 0x15dc3f08ba9039a 0x2f44269839f02ca 0x31a46fa8d6f0422 0x27f434b80f5076a)) (q (w 0x267c175830b1836 0xadc51943b591ba 0x19d45d3882c91bb 0x1d044028b3f1356) (w 0x25344e9875f0e02 0x8241da891718e6 0x268c69e88f90616 0xcc4505482d97de))) (q (q (w 0x22ec55989ae92d3 0x1d724b8c969129a 0x2e9c4d789ab067e 0x22644b889a1194a) (w 0x2fbc4d181e5105a 0x87447c841710ea 0xed448b830b1a7a 0xbfc44a8cb2905b)) (q (w 0x29da4b8c6a5067e 0x26bc45d894d0662 0x5dc0f289ab12e2 0x2fb44d188f90bc6) (w 0x245c5f78d970d32 0xed409f810d076a 0x267a086c82d05e6 0x105c416868f177e)))) (q (q (q (w 0x282a086c10d10ea 0x127455f43b58666 0x20b6199838e882f 0xeaa086c10d1349) (w 0x65c51249719772 0x1bfe37f830092f7 0xbac63d8ef3117d 0x76c2e3499f93fa)) (q (w 0x18b468841d783ae 0x15963da8564934f 0x13345a58cfd09e1 0x26a631c85ba8f6b) (w 0x1caa4dbc5471b05 0x10541fe49b98926 0x279623983fc93a3 0x76e0ed81d51719))) (q (q (w 0x248a519cc9d0e4d 0x3c645ff4a7584d2 0x23a2556c49b0a42 0xadc6634b0194d6) (w 0x114c2cb4b138336 0x2cbe2b584f2965b 0xf7422e845101b1 0x165e299859696a3)) (q (w 0x65c1cb4b8d8ace 0x65c5e34b9f8576 0x2f1e1bf830e976f 0x13aa5ebc4c11715) (w 0x2f6e44584eb877a 0x370c35f839d15b1 0x2ab627b8aac97ff 0x171c2e182990cb1))))))) (q (q (q (q (q (q (w 0x308e034811a9827 0x10d421d8bdb19c1 0x2ed221dc88b085e 0x9ac6054c33944e) (w 0x170c10986089817 0x159c2774c3f8b96 0x239c706850a988b 0x2b1e67b8ac69893)) (q (w 0x184636b84c50c21 0x319634284591e1d 0x31ee07480f90fb9 0x3b92641ca6b1b95) (w 0x1fec6314c9380e2 0x327619c818d0d5e 0xfae2f483eb1729 0xe5a512c19d1449))) (q (q (w 0x162a0c2c2b5030a 0x2b72651c4930a4a 0x11e40674cb187ea 0x18bc2da447981b2) (w 0x330e1648bb89967 0x20b2667c5711b21 0xbc412b482d856e 0xa8c1d84ce1967a)) (q (w 0x1d1408f823102ee 0x120427943b18e4a 0x332c2c04cf788fa 0x2eb267ec4071997) (w 0x13346224bad87ea 0x340650e83a6988b 0x128a69bc53f1ca1 0x128e2c5858508ce)))) (q (q (q (w 0x1af43428d0f0b75 0x358e2b38d909aa3 0x360e25686d10b25 0x2dc26c4c4f90239) (w 0x15c41eb4b7189fa 0x36ee4ac87c49b37 0xeea6e5c5fb1605 0x4ea6f3c03101c2)) (q (w 0x286434b4df38ada 0x384645e8ea29c07 0x1d943958cdb1999 0x162c2ad84930916) (w 0x1ddc3e2879b04ba 0x1c7439187251402 0x30643134ccd8a42 0x122c3c9876d0d52))) (q (q (w 0x1f5c29084930936 0xe52313ca01144e 0x1f143bc825d06d2 0x1e6c66d86270b16) (w 0x3be212ec5211402 0x9743dd858b0ab6 0x2dc408886ef0de6 0x33346c48c850faa)) (q (w 0x155212ec5210336 0x32ba1b4c42d086e 0xfa4007462789f2 0x11dc1f546f38dea) (w 0xfae3cb8c13085a 0x1bd62c489f916e1 0x24a23b6cbef123d 0x2c3466c4797994a))))) (q (q (q (q (w 0x3ec079891712c6 0x1e5c28a891d0c32 0xdc4555479b8eda 0x2dc65d3891e8faf) (w 0x2fb23cdc79b124a 0x1e6e2bc879b14f2 0x1e6c53cc5e9123d 0x29e434c479b8d32)) (q (w 0x34e4266891894f3 0x11ac5c1479b8f36 0x29e458686990b9a 0x14b43b6891d0c32) (w 0x21a43cb879b122e 0x178c48f479781e6 0x1a643cb89250bc7 0x1e6e19c87d68f2f))) (q (q (w 0x2fa44e84c198a5a 0x1ff426a8bb305e6 0x164434b49d19ade 0x15ac3cb89d10242) (w 0x274648686991232 0x247a657c6471c89 0x274448c88b30822 0x1a2c1f547978f2e)) (q (w 0x29e653c891493a3 0x247a666c4bd04a5 0xf0450a4cd99b2e 0x39542918d3f1a5e) (w 0x29e403484fd1252 0x19740c78cd911da 0x10e44924a1590d2 0x1a427e8523142a)))) (q (q (q (w 0x63c66c88ed14f2 0x1d8c55f4a1590d2 0x175424d8b4b0aae 0x29e403484fd124a) (w 0x246466c88ed099a 0x34fe00481068ec7 0x63c3b18d61123d 0x24a450a891710d2)) (q (w 0x1ff41fc891e942b 0x16947718d3901d6 0x285442084cd09e2 0x24723fec9191252) (w 0x340c3228d1b1c6a 0x24942ea849b056e 0x2a84291891f1ac2 0x243c0ca87fd122e))) (q (q (w 0x100449488691176 0x1ff666c88ed14f2 0x210250acafb1239 0x245c3b18d8981ee) (w 0x289c68d8a150ec7 0x162c68187bb0c8a 0x336447685d50ffa 0x285653c89250936)) (q (w 0x126c2ea8ad319f9 0x2bea569c401161a 0x2b4c57dc785144e 0x24643228d1b123a) (w 0x2b4e53c8cd911da 0x16042ab80f30821 0x2b4c6cc87ed145e 0x66c42080f7122e)))))) (q (q (q (q (q (w 0x1ff448c88b3142a 0xadc53c849b0baa 0x1fb666c88ed124a 0x2104034819b023d) (w 0x22ce3f7872511da 0x14c50ac1b30241 0x2c34694829b103a 0x22cc07b8bef122e)) (q (w 0x10046cc87e71572 0x29e424d85d50ffa 0xf9a40eccd911da 0x175459a829b00b6) (w 0x30cc3c2405b8936 0x1d243bf805b1167 0x245c28b851f161a 0x24440cd884101ee))) (q (q (w 0x23b43fe84011242 0x2b4e48e8a7919b2 0x1de43df87f90b11 0x16a3c6c78d0f12) (w 0x147c58687490efe 0x100449089110a2e 0x2b4c3c68763123a 0x207432286471a36)) (q (w 0x29e424d87fd0fda 0x33644768925056e 0x13f46c48aa080b7 0x358402d47638802) (w 0x24a453c87fd0ec6 0x16c45d890e80b7 0x246a02dc91f1252 0x16e494805b194a)))) (q (q (q (w 0x2e423b1c52d1939 0x1e36434896315e6 0x24523c3c7871bf9 0x14546d947ed9792) (w 0x289c1e084da8ff3 0x247430b87bb1a2a 0x14845568acd0b02 0x16123fec49b00b6)) (q (w 0x1ff448f481d9c72 0x21a61fc8b2a8ffb 0x3c92494c6d317e1 0x1584447896386fe) (w 0x29e44934aad8aae 0x247c5f783de94f3 0x10c42838d391dd6 0x13345a585a50aee))) (q (q (w 0x2a843fe4ad38af2 0x10045698401122e 0x249c556815714f2 0x16fc48f47fd921a) (w 0xc34347869909e2 0x1ff4447837f18e6 0x1ff648c8927121a 0x1ff44928929123d)) (q (w 0xb2c5dc47fd924e 0x243657b81a30fe6 0x24a65ea8cc312dd 0x249c3fe8ba31235) (w 0xb2c61d838a8ffb 0xe2e24885808597 0x1a421a3c347181d 0x29e607084ef0a1a))))) (q (q (q (q (w 0x37aa550c59f099a 0x2b4e1eb8aad8c5e 0xd1a579cec30b15 0xd1e2668bad1ac6) (w 0x2bde03080590dd1 0x2a625f8c1a302e1 0x19bc35d4a998942 0x1a2c63c86870d7a)) (q (w 0x15841b886c28cdf 0xb2e36682ca993b 0x35cc1e986f30835 0x15840c185889987) (w 0x177c14c85c699fb 0x195c32c83ef0b3e 0x345603a841c9a07 0x25fa67dc08119f5))) (q (q (w 0x10b46ca497f99ee 0x2026685880899ef 0x2961e880a508c1 0x249a685c2e11b79) (w 0x176c6584d1b80b6 0x34a60368ee49963 0x101c207803d07cd 0x103e0d08c14807b)) (q (w 0x30562ae848b0b01 0x2afa6b0c2f30615 0x13c427783e50aae 0x1e5c3528976957f) (w 0x3626493805b0ffa 0x36246cac471123d 0xdc0574d89924e 0x2f6c091870f1076)))) (q (q (q (w 0x554758872f0fd2 0x1dd407786470c92 0xc8c19b83290ede 0x9146ef878d0c52) (w 0x1fb449088ed056e 0x16c1a3891d0c32 0x3624420818106e2 0x11746cb87fd121e)) (q (w 0x303c4478d3909d2 0x159c2b6858d0b22 0x1b7c2668bad0aae 0x249435286970ffa) (w 0x365448f8b4b00b6 0x48e2b08d7a815f 0x144a1a3c0111a7d 0x249a2c6c4e91ba6))) (q (q (w 0x2ee41d340af815e 0x1cbe05980d48e1f 0xb2462a8bb91639 0x1dbe0dd85948593) (w 0x1eea3c6c48b18d9 0xa7432c483b98de 0xc5c136828e911f 0x13c420a8ce684db)) (q (w 0x12dc649428f8b4a 0x31541bd89c6882b 0x44472449c78342 0x4443744b1d821e) (w 0xfcc4f746e9821e 0x16dc13c8b14975b 0x38cc2ef859f03f6 0xc3a607c59f03f6))))))))) (q (q (q (q (q (q (q (q (w 0x231610c88c5053a 0x38c348831f13f9 0x27c2636c2eb0b3e 0x257442e89090ec6) (w 0x303a637c9ad110a 0x2c10c825701e2 0xc2a005cc6d002a 0x2e0058c0f85d6)) (q (w 0x31b60ff83d514fd 0x167c10e8bc30b8d 0x31b400587dd05d6 0x32cc0094c6d8b3e) (w 0xc7c34884cf07ae 0xbac2e083fb061e 0x167c66f8d0d04ae 0xc7e3278c6d1116))) (q (q (w 0xfee2dc8b6f0771 0x8741fd81ff0fb9 0x167c005831f0b8e 0xfea18fcc6d1116) (w 0x170c10e83bb03fe 0x222c005859f0b8a 0x7fc21d45c198da 0x23145e243fb87f6)) (q (w 0x167c1fd821d0b8e 0x31b4445800b05d6 0xf543ee4b6f8b82 0x17045b7831f175a) (w 0xfea18fc00b0b3e 0xf56445859f0016 0xee21fdc3f913dd 0x7fc5ed45c18066)))) (q (q (q (w 0x2c0eb85c10b72 0x75e2cf831f07f6 0x2c1dd81ff14fd 0xfbc2cf83fb07aa) (w 0x35aa005c31f03ae 0x2c00681d503b6 0xfec1ea81d707de 0x2b82005c59f063e)) (q (w 0xf644d4400d89a6 0x37ba0ebc1ff001e 0x22a415b8ddf155e 0x257442e89091336) (w 0xc7e6b08bda83b7 0xbac2cf800d03ae 0xfd41fc800b0b7e 0x358407f8e40801b))) (q (q (w 0x2c2df888b05d6 0x185c63789f483af 0x2c2df850a87ab 0x17842ee83d48a17) (w 0x340eb800b0bb6 0x7fc1ec85ba83af 0x1354351869087ab 0x167c0eb83d517b6)) (q (w 0x3421883f905d6 0x29c13e41d78a16 0x390459381fb0c7a 0xdf445f83991ac2) (w 0x222c28581d705d6 0x16ea053c00b0b7e 0x7fc56f80330c86 0xbac2cf8d611c82))))) (q (q (q (q (w 0x2c2df85db1116 0x383c29686a883af 0x29c0eb439990be 0x3e418f400d801a) (w 0x2c2df83f9001a 0x2c2ee89bc801b 0x34b2006c00d014f 0x47a0ebc12f0ad2)) (q (w 0xfe4432431f949e 0x36445800d014e 0x120444740a79766 0x13d42e5830f07ab) (w 0x29c5ed450b843a 0x167c266850b020a 0x3400585db05d6 0x29e00585dd137a))) (q (q (w 0x2b12285c54b0d79 0x170660d88bf164e 0x10ea31ec88b13fa 0xbac07c86439822) (w 0x172c447830e8d23 0x1a4607486908d47 0x1f7607680ff0875 0x10ec10e8c4903b5)) (q (w 0x17340ee81ff03f6 0x1a442ed89f10bbe 0x18f400585dd0bc2 0x199c5f5838e83b7) (w 0x172c187864506ce 0x1fa43bb8b990412 0x1c843918a270e82 0x27c415b82eb0e3a)))) (q (q (q (w 0x3541ee8c0a83ff 0x196430d809d085a 0x87405985cb1892 0x22141ce80ff0fba) (w 0x6040c688331152 0x7fc08f8e2302ee 0x1a4442e88c900d2 0x24244cd895d13ea)) (q (w 0x1734175859f135a 0x17842ee85db0bbe 0x18f4053800d0016 0x18ec2168d5083ff) (w 0x272c62485490cb2 0xd7c0c0819b1152 0x186e175830f053a 0x172a18fc069063d))) (q (q (w 0x1f740ed821d0c36 0xc7c0c6888501da 0x242400682eb0b3e 0x176c4f8899b0bc2) (w 0x23240ff863d12ba 0x17744d6869110ba 0x2e00585df014e 0x29a2006c3d70b69)) (q (w 0x3c43fa40a785e2 0x7fe31f890283b7 0x73a2eec4c51e35 0x356c2c285890a32) (w 0x34f41fe84f0839f 0x358c6a3461b94b6 0x5ce09681728c7b 0x2d2a3fac2c901b1)))))) (q (q (q (q (q (w 0x7546f348658ada 0x76e07e81da83ab 0x4da481c5491a89 0x176c56e413786f6) (w 0x26a60d78bd686f7 0x93a4f7c5511d31 0x1b3473e424f8d9a 0x296e3668e1a949f)) (q (w 0x308a557c4f71e31 0xdfc5f84ac589f6 0x18363068cd695bb 0xb22570c6cd1c59) (w 0x13f474942c98372 0x2f1615a8e8a96df 0x3a42123c2470d9d 0x13f43d646cf89fa))) (q (q (w 0x1bd627e86f48f5b 0x169a123c2470561 0x4d45b442b18ba6 0x2ab209ac6a11772) (w 0xf0475745a7879e 0x2f5e2568486955b 0x327a5f5c00f0875 0x124c4824bf18bfa)) (q (w 0x308e45f8306920b 0x28b2624c33f05f5 0x1052516c59f0bbe 0x2740aa4415813e) (w 0x31b61c08a1d1772 0x2e92637c6cb1a55 0x2cb45ec4c938bde 0x1246f94b2d8ada)))) (q (q (q (w 0x2a0c0d58bed0242 0x335e57b874a9967 0x1652673c12b1a59 0x3a8a686c4af0ad6) (w 0x15a42cb4d2b86e2 0x34b66cb89e28b2f 0x174c6e64d3d9216 0x1e1e3c381ca9a7f)) (q (w 0x1f0a6a2c1b71179 0x35146a3cd8717da 0xc2c1b382f31d1a 0x28643e482b7061a) (w 0x276469e85790d2e 0x39c6a34d459776 0xe3c1ca88bd02ee 0x2cfc3a08775056e))) (q (q (w 0x276469e8d450412 0x1a5c3e48a191776 0x6ac6a34d458af2 0xdc418488ab05e6) (w 0x15e450c8d4506ce 0x2f443e14d458d2e 0x22ac17981ab17da 0xd9c1b88309061a)) (q (w 0x4846b789be9a8f 0x824678838e9aa3 0xbcc073830b117a 0x2fb40298d510f86) (w 0x26742ea82b70242 0x33c40db8e1099e3 0xadc4a28d451a8e 0x15e434b8a190f92))))) (q (q (q (q (w 0x8744f14cf19a7a 0xc2c07480f90f86 0x2514678805b05d6 0x106c22c8b9499e3) (w 0xf5c1738e00972b 0x37bc619873c85cf 0xd226a2c4fb0ba6 0xc8c30988871836)) (q (w 0x23ac6a281dd162a 0x217c2d6805b09f6 0x34f415b894519e2 0x15e434b8a190f92) (w 0x278a309c9d9133a 0x33025d3c9f3174e 0x34fc02d80f11186 0xadc6ef87730e7e))) (q (q (w 0x26fc43288ab174e 0x276430989af1c06 0x1a44a282230af2 0x33c442f8d3d133a) (w 0x31142d282e68c27 0xb9e30989bf099a 0x1a3c5f78bc3179d 0x22ac2b68a3d09e6)) (q (w 0x217c69e82230302 0x25143098e0319e2 0x1a3c1874c458af2 0xe544558367147a) (w 0x82439187771bbe 0x1a46228b97023e 0x15e44a28e03056e 0xb9c4d784fb1a7a)))) (q (q (q (w 0x26fc678885f133a 0x27cc3e48d1285cf 0xb9e2bc861305ce 0x8b4609868b09e1) (w 0xb9c47585e907de 0x26fc4f18ba70cba 0x4bc29b851285cf 0x133c2998d248a27)) (q (w 0x3e407487c28a6f 0x20604089dc8c27 0x27d2043c3ef010d 0x16123e1c9cd05ce) (w 0x3a472047ab8f56 0x27d23e4c2eb01f2 0x64c64448eb9a5a 0x20d454f85230aae))) (q (q (w 0x1b40408887197a 0x273409080f50c26 0x26fc4fa80e905ce 0x1eaa040c0fd135e) (w 0x27646998a270f76 0x184e4ce82e7139a 0x69c30985ef0dbd 0x27342918177037e)) (q (w 0x2fbc4f1461385ce 0x36c40338b21189a 0x221c2918613106a 0x5dc475890b01ea) (w 0x173417389cd0102 0x3f44d786970d32 0x278a040c9f5133a 0x27d404086139792))))))) (q (q (q (q (q (q (w 0x2043098a9e8103 0x3f44fa82e7139a 0x184e619871c8103 0x37a23d5c785180d) (w 0x1dfc3d387491006 0x123402083e7176a 0x2e6408d8b05092a 0x1cf43c287e50cda)) (q (w 0x30cc30c82b70e3a 0x10603483c50ba6 0x46e28e852b0949 0x12563e5880117c5) (w 0x129627e806913f5 0xca41b58d310d55 0x245c05789188e93 0xfce1f98b06815f))) (q (q (w 0x246c0e587971081 0x1f943f38aaf1572 0x346c30c85d10cda 0xca472284da8fcf) (w 0x16a43e684950f4e 0x2e643ed88cb0516 0x18642e8873d0fca 0x30cc27d8069056e)) (q (w 0x1e5c42084fb0653 0x1f9c24d848d1236 0x24444908915161a 0x125615b8d1b0b46) (w 0x1fb226dc5e91a3d 0x249c05784950802 0x66c31340af923e 0x2bc3fe890e892b)))) (q (q (q (w 0x16a616c8f04815f 0x23b2313c1a517bd 0x1db448e80af19b2 0x1b7a057cb71124a) (w 0x1a9434c86970bc6 0x16e02d87fd015e 0x1892057c3f11ba9 0xcde19b82ad12e6)) (q (w 0x2cba2f1c09d14e1 0xb4288462587ea 0x1e4c57b811e8a23 0x156c482878d190a) (w 0x130c60b476d8306 0x8cc63c478d85c2 0x16e02d89268467 0x16a23fc47f0c1d))) (q (q (w 0xd4c02d460f964e 0x1e5e29189ae86a7 0x2a22119c3ef0465 0x15bc56047cd8d96) (w 0x15c456047db8ad2 0x383449c47e78ae6 0x1ff63f389b28fdb 0x54c5fe4835813e)) (q (w 0x1e74350813305ea 0x2e40598ac104ae 0x27c04e88d50176 0x6840ba88350132) (w 0x235404e87ed106a 0x254c1bf89388267 0x27644e081539bf2 0x3b402d853d0c42))))) (q (q (q (q (w 0x26ca29ec0ef1346 0x254c6fc89c1147a 0x14f45438c6d13b2 0x4ac0d088d51582) (w 0x268c071816b0176 0x14f6076805b01de 0x1a8631084bb0b29 0x315a0a9c15300b5)) (q (w 0x27040a989d915b2 0x3b44d1853d0d42 0x4cc0d088d501de 0x5ac05c80bb0256) (w 0x6843fe816e82d7 0x27040a989d88a7b 0x268c29e85470aa2 0x13e40cd88dc82a7))) (q (q (w 0x130426189c113aa 0x122442988ff011e 0x1a860cd8abc8a7b 0x1a844e084bb0fb5) (w 0x14f4044899109f6 0x33c06a80530912 0x31b4191826d12a6 0x268c429815302aa)) (q (w 0x155c07780e701da 0x68446a816b02de 0xd9c09580110266 0x54e2b689b28113) (w 0x3bc4d18df91382 0xd2456c805b13b2 0x23540b8816d0172 0x5ae044812b0342)))) (q (q (q (w 0x254c5dc80b902d9 0x4ac0d088d502d6 0xe9c4a9416b8112 0x5be4ec89c11bf2) (w 0x126c4eb84db1321 0x289c3dd8581139e 0xb844ea857509be 0x37e427c895302de)) (q (w 0x114c2a889c113b2 0x2b044d188530c42 0x39c27385570176 0x1454283805b01de) (w 0x554076817102da 0x684095808902d6 0x126c51440898266 0x155c0b5c52109ee))) (q (q (w 0x5be0d084151322 0x12ec26dcd290215 0x4cc0d0816f1382 0xbdc26c80890f3a) (w 0x12f43fe416f8ffa 0x1e7409981a11a52 0x35e406a44e78112 0x254c51382e10f76)) (q (w 0x214c6fc84f909be 0x4cc0d0852109ce 0x155c044879d0166 0x270426284da89cf) (w 0x6840b789d509ce 0x1364044879d0266 0x2b6435e416f85ee 0xa360288c5f051a)))))) (q (q (q (q (q (w 0x2df414683f9139d 0x15cc05988d500da 0x1f9c20a865d0aa2 0x1154085856d0342) (w 0x27644d987e709b2 0x2243ce82f702de 0xbdc26c813309b6 0xa36044879d0342)) (q (w 0x118625e863308c1 0x15441f0828d13aa 0x27644d987e7082a 0x1e7409981a102de) (w 0x5ca044c4d90112 0x5be62a82d5143a 0x10ea0b9cbbf0875 0x20ec2c5428d81d6))) (q (q (w 0x21f226dc52107c3 0x2abc26d887b17de 0x148424d858b0f76 0x229a273c1b502ee) (w 0x6a427388830ece 0x238c4cc44e7836a 0x1a5c1cf89fc8a7b 0x32845e489de8aeb)) (q (w 0x148426f453d8a7a 0x1886077843a8b03 0x5fc08b46a18202 0x1f9e2b08c888fb7) (w 0x10ea289c5690a25 0x345421d45698202 0x10ea3f6cd9d07de 0x1ff607c80e91b0e)))) (q (q (q (w 0x1e4a1f6c3ed0835 0x13545e648358ab6 0x2fb421d82f31b3a 0x27c20a3cd87028e) (w 0xfbc5c448418a7a 0x11c18648d58bca 0x2ecc6b186f291bb 0x3a1c16b83a691d7)) (q (w 0x20442f42d786fe 0x1484294887491db 0x1bec3b58376920b 0x1dae57f877686ef) (w 0x321c578490f98c6 0x245619282fa9223 0x245e7818e051dc1 0x19c248cc10d1099))) (q (q (w 0xf64007491b8d8e 0x247617389cc87b3 0x3792311c6230b09 0x186430a491f96ce) (w 0x2c043c2829a8c2b 0x24862e78061078e 0x90a492c5210c29 0x30cc3b8492784d2)) (q (w 0x126c272851f124e 0x1eea4b9c19b078a 0x25cc4eec5891866 0x1f8a4b9c19b0936) (w 0x219408188911882 0x24e430c86a5126a 0x22460f28c528fc7 0x2dcc60e80431635))))) (q (q (q (q (w 0x1a42e8873d0f0a 0x12ec2ce49fb83ca 0x29c65af8b82947b 0xca23c3c5d10f0d) (w 0xf14495893d125a 0x1234477893909f6 0xca465289448653 0xca65f7849b126e)) (q (w 0x3294496c005126d 0x251430c8786927b 0x16b402d8329127a 0x24ac4778bef1272) (w 0x24f65e489308653 0x2e8c49643298652 0x23bc49c85ad00b6 0x2a1e36a8d5e925b))) (q (q (w 0x365c194892d1279 0x21c2194cbef1282 0x24b630c85d11aba 0x24f629680f510d5) (w 0x16c49e8cd51705 0x32944a288ef125a 0xca442189411272 0x2fbc6cb8bc91622)) (q (w 0x14c50a881e925b 0x21ac1e4829b181a 0x251445d892b1c6a 0x24b449b8aa3124a) (w 0x210c5e489311622 0x23bc2e884d90652 0x2fbc49c89411b2e 0x3ec07584ea8537)))) (q (q (q (w 0x222c194c4cd177e 0x24d414d89330793 0x2ae450986f8925b 0x2e0c56687ff0aae) (w 0x1ffe30c84fd0936 0x21ac0778bbf0fd5 0x1ffc28a85291a72 0x133449888ef1272)) (q (w 0x24dc4968843126a 0x2fbc6cb89411792 0x47a3f5c29b1266 0x1ffe0cd82b10e42) (w 0x1fac4a286c91256 0x25045f789390d2e 0x13f46cb88ef00d2 0x2f24498892d1086))) (q (q (w 0x1f8c02d47eb926e 0x1a5c36a892b1a6a 0x25146cb88ef1282 0xa6c49987eb194a) (w 0x210a3f1cbef1272 0x24ac69a87e314aa 0x329434b89450daa 0x2504477829b0fd6)) (q (w 0xa6e6cb8bef1272 0x3f40ed88c3109d 0x1f8e14d8d9717de 0x1d7419f80f710d9) (w 0x1a5c36a88f1108a 0x23be5298be28fd7 0x16c3f5892b8666 0x1aaa3f1cd970fc6)))))))) (q (q (q (q (q (q (q (w 0x190a355c7a71006 0x11ac1cc47eb81d2 0x212c42783c51186 0x2f2430c86a50d22) (w 0x24ac02d86990b9a 0x1f8c48c8d9717de 0x35bc27543998536 0x21b45f6812101ce)) (q (w 0x1f2c5f3446b9c12 0x16a438c1e510e2 0x11ac438892d8fc2 0x17442198bc915d2) (w 0x2fbc4788845129e 0x246430c8d971116 0xe6614d83990fc6 0xe62235c0671a7d))) (q (q (w 0x5ec48943999746 0x4846b7879c8fc7 0x21ec0db80e701e6 0x26cc219889f0fc6) (w 0x26ca3cec2b71116 0xca65f7888b0652 0x20143bc8bf5071d 0x21ec29683390d5a)) (q (w 0x1e7402d82eb01ea 0x254c15b83291232 0xe6442988ff1746 0xca66cb829b17de) (w 0x186427d86ab1769 0xe6626083f2871f 0x34e421d8bbf1365 0x26ca355c54301de)))) (q (q (q (w 0x10ea355c6ab099a 0xfbc1f98b891766 0x227a1f9c5e90982 0x222c20880891a56) (w 0x15b431e85948113 0x60467a8c628983 0x13ec04484c1113e 0x26cc1f9899100d2)) (q (w 0x268c15b83330376 0x274451b40898d56 0x26cc2f484c187de 0x1c7c08f84fb1322) (w 0x65c0318b9f0ee6 0x1454587463d9346 0xccc31e88290112 0x22649588ff0d56))) (q (q (w 0x22431ecba312a5 0x1b540de89288d57 0x253a3cec94b1046 0x1e74543882107e6) (w 0x16b45b5873d132e 0xa6c44585d103ca 0x127c6198a9c87e7 0x23dc6e2881b0b9e)) (q (w 0x2f54543896f0546 0xfcc47886d5037a 0x1864044888b0646 0x2fbc6cb829b0d56) (w 0x1eaa1f9c32909b2 0x206c37b83c5169e 0x24a447b8dc50b9a 0x1b540de8a870d36))))) (q (q (q (q (w 0x222c1f9875d11e2 0x365c14d86ab0112 0xfce19484d917de 0x1a44a585e90731) (w 0x40421d8037183a 0x224439e89971042 0x174430c875d065a 0x3bc4ab86ab03ca)) (q (w 0xca404483f3129a 0xde5d18bef1b2e 0x22401b8ba311e1 0xde1948d9717de) (w 0x16c1758c110fb9 0x34ba01bc29b006e 0x22630c852d15fa 0x254c4a5886d129a))) (q (q (w 0x2fbc01b83291746 0x41432143999792 0xa6c175839901e2 0xfce1758c108733) (w 0x3c41f981050875 0x1aae3b188728d37 0x262a020c4fb0081 0x21d2355cb0b0d56)) (q (w 0x21bc43d887f0082 0xd9c1048cf3031a 0x1aac03489fd0616 0x2a3c1cc82b70d36) (w 0xbac01b832917de 0x1ac21ccc29b1792 0x200c2d786ab94ca 0x34bc3d287a70f96)))) (q (q (q (w 0x23dc47c83c50a5a 0x16bc1f98d168b5f 0x219c47b86190b9e 0x2fbc5e4839911fe) (w 0xdc1948d970536 0x219c19f88ee8733 0x23d45c843f391fe 0x34d443645af856e)) (q (w 0xcfc2d746b190f6 0x16bc3ae89528b5f 0xfcc5d186b1067e 0xdc1948d9717de) (w 0x35b201bc39900b6 0x329417343298ada 0x252a01bc0370733 0xfce4a9894d0b5a))) (q (q (w 0x3cc09080e70e85 0x61444488151106 0xccc1b888c10ee2 0x2e8c4ad41859116) (w 0x1f4448381850b5f 0x189421988a71ac6 0x26620c2c9bb1116 0x241c4ea805b0b5a)) (q (w 0x17a426089ba8d63 0x2f4a260c9ab0d62 0x1ab444188050e02 0x1ac619985150a86) (w 0x26ea36accbf1375 0x2cc0474743899a 0x114422e80d501b2 0x34e445383df035e)))))) (q (q (q (q (q (w 0xccc3588d6709d2 0x37bc15188e50ee2 0x27540f2885b0e7a 0x256c4838a8f1332) (w 0x1b540c287431746 0x16c65282e70982 0x256c19988c113aa 0x16c65282e71746)) (q (w 0x1a6c0c2c90713aa 0x14b40c68b9c88a3 0x1f7446189ba8983 0x329417384c11106) (w 0xf14483806909f6 0x6145e4899913aa 0x190a228c4511356 0xe741a48baf01da))) (q (q (w 0x16ba1cec2eb1116 0x1a4442d445188a2 0xdc0c284510983 0xde14d8d9717de) (w 0x27220c2c37d17f1 0x11462608907000a 0x28ea260c03712ed 0x26641e284f703ca)) (q (w 0x34e40b945af9792 0x220c321c54f01de 0x216c27e80691df6 0x16bc4d584cd0792) (w 0x256c2608bc91332 0x16c48389c913aa 0x365c14d803708a2 0x2fa2260c9bb17de)))) (q (q (q (w 0x220a2d7c17305e6 0x16942ab8adb0f8e 0x16bc69c84cd1696 0xf244f9885b09fa) (w 0x272434c84cd1176 0xa6c01b845100b6 0x21044dd8bef1b2e 0x16b44d5469b8982)) (q (w 0x16c26088410d36 0x275414d803708a2 0x11466cb890717de 0x36bc27e80691625) (w 0x1f12260c05b131a 0xec118469b9c32 0x1cf46318395167e 0xadc2e881e50ee2))) (q (q (w 0x17a41f783ea8077 0xfae2d6884a8463 0xea2f4c4cd0c85 0x28dc47b464396d6) (w 0x1a2c27c88f312e6 0x8c44b988f68d63 0x23fc47c84f90d62 0x16b443d423191e6)) (q (w 0x34d44ce46b190e6 0x13f455f46d59322 0x34d44d7474380d2 0x16b44ec479d9346) (w 0xfcc36a879d1bf2 0x1b5624d874287e7 0x13e45e4892511ed 0x155c5a5479d91fe))))) (q (q (q (q (w 0x14543e3cacd0f57 0x16bc24d84fd1a72 0x2f24266869911ee 0x242c30c879d11f2) (w 0x16943cc479d91fe 0x133434c85af1a72 0xdd413082bc8f33 0x13242328c9d0e4e)) (q (w 0x1d5c3bf83e70c8e 0x321459a8af70dce 0x1c945078ab90fd2 0x1efc032806100b2) (w 0x2aec3e287b90f7a 0x126c2e7856119fa 0x23cc0c183c509fa 0xdfc0d18dd684c3))) (q (q (w 0x16c11888f10d92 0x92c4588867073a 0xf14130888d1d0e 0x23dc24d879911f2) (w 0x8c647f879d1792 0xc343478a9509e1 0x2fb215ec30904c3 0xf9e27785af02ca)) (q (w 0x38d421d8a6717d9 0xf9c34784d51822 0x23c434c888d057a 0x13dc492890b1176) (w 0x4821f3cbc911ee 0x16c6dd80531e2e 0x15843f085891576 0x23c41f381570312)))) (q (q (q (w 0x13dc492890b1176 0x23dc1e285cf0936 0x20fc1e48bc91232 0x365c5f788ff0462) (w 0x8c618284510536 0xf9e5d98a951ac1 0x5cc21d821d1509 0x1af407985528dcf)) (q (w 0x1b7c67b83170c82 0xc241cf83871752 0x13cc34784d30d2e 0x86454a84f118be) (w 0xc5e1f386e717da 0x190435e814f1b91 0x33dc2bb8ba90a0e 0x1a5c1cf83870dbe))) (q (q (w 0x378434482f107ea 0x303c1858bf7061a 0xf9c3738bed062e 0x55c01b829b0792) (w 0x28c455b431797de 0xadc2a9c1890ac2 0x249442f88bb108a 0x190624d885309ee)) (q (w 0x2d2c2d285eb0b5d 0x24622f5c4cd0d32 0xc5c42585eb0c82 0x114401b829b17de) (w 0xc5e5e481570462 0x246455283c51671 0x211441b8ead03b6 0x31d41ce849b1822))))))) (q (q (q (q (q (w 0xbac42988391096 0x139a0edc6911792 0x6a444b88ab09ee 0x19c430439d9176) (w 0x7941e2878b1906 0x224c44f82b70076 0x13ca033c4f702ee 0xaf2273cde1152a)) (q (w 0x225a15ec4e702ca 0x2fb41ce82bd00ce 0x2f2448c86e7151e 0x8c418283c907ce) (w 0x114418b81db00b6 0x28aa033cbef0536 0x24642668d390b4a 0x211469a885f07d6))) (q (q (w 0x214c0ed805b0462 0x333c2288bc917de 0xc5c03388390536 0x31cc1bf826083b7) (w 0x1b9c26a85ae84c3 0x98434c81db057b 0x19c14d83171072 0x33f42ad8ec880cf)) (q (w 0x15c3918a2f190a 0xbf43728d650ec2 0x16c21d81e50036 0xc344fe82f3043a) (w 0x20d20edc1830612 0x28bc264811d194e 0x1d643b08a0f0e46 0x16c0f282fd1aca)))) (q (q (q (w 0x267218bc18305d6 0x208c2908d1d0d92 0x1ac457c8c8906aa 0xe7645c824d0b5a) (w 0x21cc24d80690e29 0x22e41ce805b0fba 0x60c547888b0ac2 0x76c1b383171822)) (q (w 0x289c2c041db951e 0x15840c1822b0f76 0x22ec130889f13b2 0x76c773431789f2) (w 0x22aa0edc4f91116 0xc5c0ed8897124a 0x22ec1308bc909f2 0xe7c051815483b7))) (q (q (w 0xc24373813d06aa 0x134c28a89050d2e 0x2afc566868f09aa 0x1a40c185610c32) (w 0x22644d7849b09fa 0x17ac0ed89a31316 0x3b9c12682611176 0x114401b829b1116)) (q (w 0x2f245478067060a 0x294209ec23117de 0x1efc10c87ef15b2 0x1a1c542874510ea) (w 0x34fc77d82b107e6 0x13f4034805b0e86 0x262c00282b70936 0x55c0c185eb129a))))) (q (q (q (q (w 0x76e5e48a8f1116 0x2532130c5eb1131 0x2afa158c0690ffe 0xac426685e916b6) (w 0x3a158c49b00d2 0x133469c85a50a96 0xaf4158800f9316 0xac65e48a8f0d32)) (q (w 0xaf218bc00500b5 0xac434c84fd001e 0x76c1308ccf12ee 0x133436a400f9792) (w 0x254c4d189910336 0x3e5e48a8f001e 0x126c3a1868f063d 0x13e44a989910336))) (q (q (w 0x126c45981ca83b7 0x190c02d41cb89f2 0x72c4a580050336 0xdc14d800f03b6) (w 0x2a3c033830508a2 0x4f41188bef1792 0x2ebc0c28b26801f 0x22444fd406785d6)) (q (w 0x2fbc00789b2827b 0x1864182813c8397 0x4f6228875d065a 0x1a24151817714a1) (w 0xdfc63983a90756 0x1f143f78cfd1136 0x3b9c36483570762 0xa6c445894f137e)))) (w 0x1a427e849b03ca 0x3c26081cb027a 0x2a3c6cb845105ee 0x4f6007898d17de))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1026920227352682521),(3,2435105338364073656324),(5,127008962437301),(6,71335183677961896652873934),(7,1121528264114495585),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(18,15680038727219794739205),(19,64987142326173496997847065),(23,139103321989303),(27,136905305678049),(29,1030000268751005144916731174944),(30,812187197062827180696059584580),(31,86441664369572614550798343),(32,20771479608898339994601070613219319833),(45,1474612),(47,1117010918779699359),(51,8523265057399357325445),(64,138550613057660),(67,70126220901798828529885329),(68,37783101282028116576018457),(75,1139547059999326365),(82,71334740861516989435453573),(83,860288146155643045),(85,548888),(86,999887088877297679),(87,7933005284632488550553),(88,33249039131139350811099168),(96,69823399128548118870745222),(102,8781690634858913194150),(111,544759510679549847462653173900),(114,116010960257179),(132,9445746393866841956512),(134,1121512867729973332),(141,20771459326487225480858085001590751248),(142,983009019246889179402557710361),(145,12986944727638819987481),(147,3579091737048841977885),(148,1753254225954763819422961832527388271059811970501207703556),(153,8412431456273702166628),(154,66195809909387146512580765),(155,9334921798841399500947),(156,8043649699386536173714),(157,67103316016415099577221252),(158,616566683636592789959404232729),(160,762656900146834892375820836890),(163,968384433085481113),(169,1026944425065177188),(177,1071984270166646950),(180,1441187618040832017),(181,4612194978517903646793),(183,4503172830366779974592985813885070),(185,1040449725516628100),(194,1040437629077045423),(195,711654512695975969),(197,8781690632659889864870),(231,3925101313739088712783034078501311690052042784),(232,563003285440004149),(233,954875284611965093),(234,109413420802182),(235,8302021208909404053646),(236,1499299),(243,89464348029139843910148101),(244,1387164214929825837),(246,10773348923201055662084),(255,9445872497405053116589),(256,810742502202318980),(257,1026915284316102788),(258,1026919682362613892),(259,1026919682631049348),(261,402943173855406043667550127828037798273060),(271,9335137996365679403184),(272,1035923583082487942),(277,106390084249006641368006681),(278,8560302678328783478946),(281,8781695141207789461705),(289,122113314206249757130006560),(290,4612172442925433061408),(291,152464114477142015958780081212701322723377),(292,8892371093253386739848),(295,76473450452703651844030626),(296,1080966726785761424),(297,72845455265533977341075596),(299,102266259734690),(301,11807303351597028188192),(302,170158797699025016560496725929642284015641),(305,10773348932546904498180),(307,1117025213370474697),(308,14942340134597927993410),(310,105016045478050),(322,12986944727638819995679),(326,117108257112196),(327,1049465171444646025),(333,136905305678006),(352,277330607695589446404865884176),(356,544751954487240799467821211788),(357,9335137994714264248482),(363,72846303896841556046643359),(371,138555177050236),(372,8855301951524279926928),(375,62871559003799854209179781),(380,396187057821114959983160926244),(386,107),(392,76473265944715673285705885),(394,15384863813639971528733),(395,1026874044844417049),(396,8043649714781443809426),(398,549711270947254738864305225870),(399,3712121698277642642828967817773081),(404,9445872500154502996125),(405,14905446626656480772125),(411,4612140917726900461600),(416,72846082535909922618753184),(417,69218419633349396719222920),(418,9445602249538486378641),(419,98966516727943),(420,851279847053607069),(421,1139536062601142440),(424,70126147096801536703266948),(425,139101174472756),(429,1031424932129906845),(433,7084410015749225414812),(436,1135030266232430748),(443,32038895686787773401235486),(445,1085494519158923462),(453,106389051217826615441088529),(455,37783101282028116576272409),(460,16711950460),(461,8486484173537817460935),(464,139104865755329),(473,16980385985),(474,563003284097769503),(475,99136086640987943949901891),(476,887298196832829572),(477,896305396087570564),(478,950348591616016516),(479,124804368744580),(481,1117010911598157849),(484,127008023158937),(485,54504919585414888494128214616442478662),(490,131957436178623),(491,1031444175731146949),(492,1031444175261311109),(493,633901773564576422044139577501),(494,954875284611965060),(495,1026932878649892996),(496,29319845722927821865877533),(497,1026937276964839556),(502,8560226112736668975239),(507,999917328870793351),(509,8560329705974398378119),(510,1035941177416278150),(511,1035945575865442438),(513,10330613577172595712022),(517,136354073264205),(519,67102135271651103913255057),(520,1040453574143000708),(522,61964864567030738534408327),(523,2109610787560398804565860903165960),(524,9445872506202152952006),(528,70126184003803232857030790),(533,15053020595190753755202),(535,923326993851793540),(537,8523409190178344132761),(538,932334193106534532),(540,279803768724218863348776902664),(541,9798992004),(542,6510933288656715076720604962226208),(543,1008924527857025182),(547,1711436583582441549),(552,136905305677936),(555,4868332964281059952614886513688712),(559,131957302001805),(560,76473450412173454421926028),(562,13577312604388730724423),(565,89464237222577361335427089),(567,1387144422915153961),(568,16712081639),(572,7637744768020833730696),(575,126457260597391),(586,106390084249001693230407705),(587,14610298741271156064322),(593,58492846981491014014678061379697770512),(594,29319919527911915526553625),(613,4543769844176793034921651578470536),(619,711649014467035166),(621,37782510927670963184336925),(626,29319845722927821866172448),(629,968362990125498500),(642,1860038329325281306),(644,7933045818128646422660),(645,9335178530960543686844),(647,1004404982089474194),(648,8707908163810150654085),(649,9224385467181551575197),(667,1031448024424554697),(670,136902150586440),(681,3579064711051689197599),(690,262472306053458110236139733022),(692,117108525645958),(698,1121502422369738913),(710,5071152112789361026919940131930246),(711,626472622134718654160500687036),(715,9445746396066267529375),(717,9445818456959444263057),(720,15436906723),(722,14430126287),(723,1085494519158907081),(724,1085469776657268881),(725,1139543210634780829),(726,454910296507981865),(727,8597223188074167984260),(734,9150648037628500541540),(736,8449478085502700003490),(750,77380144799411771899355281),(753,72845455256526777952116878),(756,1139537713747894429),(774,4132570614954423861292),(775,869298643609600052),(776,1085491220019945617),(777,1265567026534588489),(778,37783101282031965873807433),(781,64987511364648762835615913),(782,1896063823782289416),(783,309519165997544756919495245870),(784,117108525547652),(785,33249039131141550371225632),(786,127008694264015),(787,9445746390018416697501),(788,4058707070319363227680),(789,307042076661112988414421516332),(798,1121521666641133632),(801,34156065568756200659820576),(806,1648379043718479921),(811,131957436235982),(812,131957436039342),(813,131407076245678),(816,7140220300586809573379527779024904),(823,5132046386949029094871831582154940),(824,1153060607929049303),(826,16980582641),(840,127005875413145),(845,194070580731945),(848,14295474310),(849,594281042661921448490308092070),(853,114854705186941008572284965),(857,309519165813126863475016474677),(859,9334921801041160978591),(871,29319919473868721608794137),(881,1751936540138848260),(882,30528623810939681929109512),(883,1040449723704688772),(884,14647012049144898576388),(885,2039913),(886,122060220711091),(887,1823994134176776196),(888,3318039),(889,8043748802220925706402),(890,240188780329932554224498057238),(891,27984887861),(892,122060220833990),(893,1769972931565568044),(894,3984965149811403989028),(895,93095996004977809996349493),(896,3547445),(897,178283314408939000453610389508),(898,3318025),(900,262466260059102798556430442500),(901,3350797),(902,3449141),(903,58337681351883070110957725),(904,487779810944347081733176893448),(905,3481873),(907,3514653),(908,3350807),(909,15385147560759407583300),(911,3449113),(913,3514649),(914,3547417),(917,262470492037476332793191841836),(918,3547421),(919,62870636594538024132509831),(920,3547423),(921,3252517),(924,3252519),(925,224853215207430),(927,3449129),(928,3481897),(930,3547433),(931,14352044320389790793794),(932,563009331411771440),(933,1783483730447679532),(934,2515281263158786803703400460992540),(935,1819512527466643500),(936,1842030525603495980),(937,1157531219388580001),(941,18858082357),(942,4612194980714644938793),(945,309519165960628743625435750425),(946,14942340130748496445506),(947,4612122915973311488029),(948,12986944727089064181789),(949,176477790994517),(950,58491711151697928902122291996607635481),(951,8302034753246813462673),(956,3547457),(957,3252549),(958,3252551),(960,3252585),(961,3318087),(963,2292179710789637652135441617723417),(964,3481929),(966,72845197092181738700021895),(967,3318097),(968,3318109),(969,14610298737421724516418),(970,9482495749231247302792),(971,9298113844446847803421),(973,4612100385329381629981),(976,229254349127765),(977,13134536684180303421481),(979,3514709),(981,14430150751),(982,34155733495842073737429017),(983,89471357805394803795492870),(984,131957436039345),(986,1035946126091026566),(987,37782510954694208404062237),(992,1044947826982305928),(993,16912449632),(995,532378596804780457729809121360),(996,896316943308701849),(997,3481957),(998,9335137992517187403981),(999,9335083936124767641736),(1002,10330573020586693566469),(1003,4612100385331260686367),(1004,2271899778577775274351287710793772),(1005,10330316306611169271816),(1006,12147990662),(1011,3579082729849587236895),(1012,3481969),(1013,8523220020303370592388),(1014,69823399119555766512722052),(1016,126453636186244),(1017,77380144655277888233537695),(1018,36557989103176568615828316027817656456),(1019,1008886589873487968),(1020,9445746397711977652305),(1021,3121473),(1022,110513066606745),(1027,34156213156235533949059120),(1028,69822587381744582301843601),(1036,3246919725036272295953),(1038,250093207855174735694439981088),(1046,96718677764131257546350633),(1047,152458630924802334858062705820768063848457),(1053,1589824000682008605),(1054,4422080338314117699579800034803847),(1056,131954348261448),(1059,126458267238547),(1060,169331569106985),(1067,106389051217824415880847377),(1068,13577312602189103489072),(1073,495449289687171103),(1074,123709488275615),(1076,127008023158919),(1088,8302034753246343700625),(1092,11806208975238309601309),(1093,163),(1095,131957436039359),(1098,3121461),(1105,8486470663288422391942),(1106,1711436585125765173),(1110,16712081633),(1111,8892371098750474723463),(1112,3579051200253008257049),(1114,4612194975767178092576),(1115,9335174030109158318237),(1116,436900846605934617),(1117,16980582593),(1118,1134992872366907445),(1119,869299743725289634),(1120,1878056573977665577),(1122,8560329707621518295215),(1123,626470506219336877185846263984),(1124,1117002664724045849),(1125,111225787599531549271654441),(1126,732891939054826197901163962393),(1127,517249969098023311461261407400700556984364),(1129,1117003217700716560),(1130,8892371093253386739845),(1131,9150490364358582894632),(1133,77380144848943670346965168),(1134,104465886683271),(1135,136354073264332),(1136,123314344747336099095494722),(1137,16712081601),(1140,169331569106949),(1141,8302003219252859125907),(1142,138550612819992),(1146,21542436917),(1153,9335137992517186986129),(1154,954848891298914397),(1158,9445818439363231735965),(1159,279802257419356877277582663712),(1160,279803768724218869948598190105),(1161,292763116058705949),(1162,169329153237045),(1163,122113314174702018944639008),(1164,1121512867729408024),(1165,1139547610023682263),(1166,138555176222816),(1167,240186966387751274321839071254),(1168,279804977834505918716456411141),(1169,1819512527936544812),(1170,37783101282034714652876873),(1171,53171412006154455839760145351451254816),(1172,77378373722796522057474193),(1174,8412580089356600197172),(1175,9335169517714511945929),(1183,17614238560735380151424580822902341649),(1187,16712081637),(1188,1139547611097202752),(1196,238048629923869),(1199,1126026365982359730),(1201,999917327729746079),(1202,37782916796577929780437024),(1203,9445818456959444811983),(1204,436884901539864605),(1205,279807093712985176152765308945),(1208,77378373754328316653076637),(1211,1135044011402985664),(1212,9445872508950931841197),(1213,11806208974137992618001),(1214,136905372737705),(1215,67103316020919251376529553),(1216,1117009262330716185),(1218,136349240836228),(1219,711652310518341665),(1220,1026918033095172228),(1226,3246897202089729138696),(1227,89464680084040120937947153),(1231,869295345544536226),(1235,1139543212379906212),(1236,8302025743298309906577),(1243,8302034745000006516893),(1244,17614238560735380225243086713983975468),(1251,58337201673478512206553230),(1257,11363649248705133223965),(1262,250093207855156719646327513120),(1266,1035942826683719814),(1267,6383334645262242160775),(1269,9335183005420965167266),(1270,1013428127752904905),(1271,77380587431177754084917405),(1275,626473226892776360596723966005),(1276,2892057),(1278,12752183477),(1279,1117002665260949529),(1280,3416445),(1281,3121505),(1282,3579082729849587228701),(1283,37782916796577930048897056),(1284,131401304367238),(1285,436884902009806879),(1286,127008492937417),(1287,3383679),(1288,123709488226505),(1291,1157564209166024768),(1292,1157562001754161216),(1293,123705729687688),(1294,869299742987010207),(1295,106113543643272),(1296,27807507699135889772093452),(1297,21542379556),(1298,11806353092076122742801),(1299,3416405),(1300,3579091739248066994256),(1302,1040457422434017446),(1303,3514721),(1305,2292184663456931848695686485114912),(1306,2629941),(1307,127008023134409),(1308,3449173),(1309,396363501016621092),(1310,9445746396615486472337),(1311,279804977834523941363450978336),(1312,990909030104408265),(1313,2292152473993263838378639264915488),(1314,122060220735623),(1315,3579091737048841969693),(1316,140754200436937),(1317,1013429776953188487),(1318,77380587633858430155210914),(1319,9335137989766461898914),(1323,16711753897),(1324,9445872508951536042172),(1325,76473450380641657678979229),(1326,7933005284632488460420),(1327,229254080667716),(1328,12752183443),(1329,1135044010329055424),(1332,105015844151461),(1333,3416373),(1334,9445872508950931939516),(1335,9445872508949925167261),(1336,4612194980716792422436),(1337,118211594494087),(1338,262472608284849956900842233900),(1339,34155880939183128199897120),(1340,1017933926739099795),(1341,8892375584755768656008),(1342,9335178524913900683425),(1343,8560320698774942449828),(1344,1153060607593250925),(1345,123709488152735),(1346,14161469606),(1349,68725651243061),(1350,68725651185693),(1351,1080989268317118505),(1352,563000534983155748),(1353,4612140932571314167849),(1355,1711436584387518493),(1356,106389641527148872808505361),(1357,30528623955072462191009800),(1360,8523427206779434082451),(1361,954873084379930713),(1362,7822320290747717984280),(1363,1387164214594281513),(1364,1715930838636208164),(1365,4612100385331395133472),(1366,8560226109437931724809),(1368,4612122900580148740125),(1369,563003283292323869),(1370,10330573015088934101014),(1371,1441205211434975263),(1372,3449161),(1373,2109610787560398836092709978243080),(1374,29319919509901364703731720),(1377,1085473625552068770),(1378,10330559527380601479190),(1379,76171182117838041390915780),(1380,1139514621721690274),(1381,30527775292244086824968224),(1382,37782916796577930048897104),(1383,37782510954696409776357408),(1384,37782510945687010961489952),(1385,72846304058987637320040653),(1386,1139531116677685405),(1387,9335097462319832735945),(1388,1139514621251829917),(1390,8191223664071108960410),(1391,103366241173637),(1392,626470506366834265832541364386),(1393,1531277205526192157),(1394,37782658519639600973553724),(1395,8892344059559316570269),(1397,968389382498754719),(1398,2398355985748044578848),(1399,292768064666509344),(1400,106389641527147772021833753),(1401,29319845722925069865525270),(1402,1950107019310735368),(1404,34155733495850320074579985),(1405,12138412514646690537545),(1409,139104932995304),(1412,549700692219197857197966221469),(1415,68725651284021),(1418,103366375415972),(1419,15089914069593136472110),(1420,9445746396616157946057),(1421,99136086609449551411879961),(1422,2150098845719631791801134525636612),(1423,37782510945687009619083295),(1425,122060220784775),(1426,70126110207819738898301060),(1428,53198639737299335484866695),(1429,14430150854),(1430,9445746393866707402911),(1431,123709488226502),(1432,106691540900119108827791428),(1433,279804977834523939713378205728),(1435,1261083218116083737),(1437,26598581879521260597354504),(1438,106115154460844),(1440,27984830500),(1441,122060220711059),(1442,436897548071067677),(1443,2695449),(1444,250091696476507755076171014152),(1445,14899929301),(1446,900799097895395409),(1448,524947030216791854562606645380),(1449,29319845722925069865525256),(1450,9335097462319832473764),(1451,19931766820),(1452,186930197889109),(1454,1265562078732263492),(1456,154487558438997),(1457,77380587593326032837787810),(1458,2629913),(1460,9224241334949502181530),(1461,229254952820777),(1462,8215069162499987888064352988839942),(1463,34155733401264833905893401),(1466,62870636653085369849487502),(1467,14161526967),(1468,6003850754157854623380473691291652),(1469,28723085365),(1471,87421443252360),(1472,9335137974922383736992),(1473,1711436585461653596),(1474,7305658338148032249991),(1475,1711436585461260333),(1476,1044949476249747589),(1477,8302025743298779676831),(1478,9445746396066402181280),(1479,8302025743298712887456),(1481,68725181423645),(1482,70126110248358183530209478),(1483,279801047939968294055292698649),(1485,89464679944432381115809817),(1486,27808540860936797768851464),(1487,11806425149670160539665),(1488,812122821762932697843678453768),(1489,16711950529),(1490,136905372795105),(1492,105565935476894),(1493,1080973868241920017),(1494,8560329705973458854023),(1495,103366375415941),(1496,123709756727494),(1497,14430027923),(1498,1531279404549447753),(1499,10330573033781437079569),(1500,869298643609600157),(1501,16711983305),(1502,62569327476838052316414088),(1503,127008023134343),(1504,7674777890300112208007),(1505,109413689344135),(1506,31435318229693849607020561),(1507,869295345343185055),(1508,16711999689),(1509,8560329703775375245478),(1511,1035943925054242950),(1512,91819959591047),(1513,1387177408263913501),(1515,72846562295392469364818062),(1516,9445746393866908729503),(1517,118207298977924),(1518,9445818456958974943392),(1520,9445746396066401747101),(1521,1711436585461653564),(1522,1071983720074371111),(1523,1909594965038891037),(1525,981897982155833478),(1526,10738671749),(1527,16711999717),(1528,136905372475561),(1529,9445602263832338882705),(1530,12282380351),(1531,118210789040294),(1533,106389641527147772022104089),(1535,5192923327529852774867304614977693),(1536,1044962122310688903),(1537,8560320698771720708229),(1538,7121298999746992775313),(1540,77380144799411770892746909),(1541,1031448572636569773),(1542,812120101421584147895967621137),(1543,12282405030),(1544,127005875388551),(1546,12986944727638820380745),(1548,4612068860131990036509),(1549,12282405039),(1551,111527244178577625526616072),(1552,8560329696077853819015),(1553,7121267469051774681250),(1554,77380587498732848208527522),(1555,999899734335553695),(1556,1153027619761283232),(1557,968374535937269895),(1558,72846082459336082153635976),(1559,8855301943827497287845),(1560,1071983720276877513),(1561,1878056575856975945),(1562,6494006103054195196039),(1563,229256563433501),(1564,116558702772359),(1565,1139516821281816738),(1566,1135011022027219100),(1567,5030631864864080937448332884230327),(1569,1135033560404074557),(1571,1130533264211607716),(1572,169333179719709),(1573,136353871896775),(1574,9298185943824139460677),(1575,125355601207437),(1576,136905372737737),(1578,869296994543485073),(1580,123314603042287727034376258),(1581,1080990367828746281),(1582,1139540462862303411),(1583,16846086342),(1584,119688268305299409180672066),(1585,11806425149670160670752),(1586,1139535514053419196),(1587,11806208974138261053457),(1588,122060220457095),(1589,1116998822943662096),(1590,4462608015390717002396293422858385),(1591,9335137998564702724284),(1592,136353871995081),(1593,106115154460831),(1594,106115154485407),(1595,136352395337758),(1596,8781695141208057897161),(1597,117659892129926),(1598,1117018059497611305),(1599,1139527817807634633),(1600,12986944727089064615968),(1601,229252536901661),(1602,10330573015638824132627),(1603,194069977038933),(1604,3579091739248066994208),(1605,37782916796577929780002845),(1606,13577880060690558484528),(1607,1441220604597854240),(1608,186922882998339),(1609,136905372770529),(1610,1117015317564457119),(1611,8191250689517231005831),(1612,9335169512216416821407),(1613,53199119357155448965939336),(1614,1720435537305149471),(1615,136905372795073),(1617,106390084249003342296588320),(1618,16980582625),(1619,106389641527145573804253216),(1620,968383331761192988),(1621,9335178533710866424028),(1622,58337607564905675761115289),(1623,20771479621279251839931340023090495532),(1624,1085494519158989007),(1625,68010010381126071458455705),(1626,10330573038179483648025),(1627,118211393142943),(1628,9445872513900143747292),(1629,4612100385331193577503),(1630,122060220211335),(1631,127008023158985),(1633,5132024103121147955450897218740386),(1634,257518126310462717474587721736),(1635,257518126310462717475057508360),(1636,14430027871),(1637,106393404662938809777389639),(1638,72845344585069535083765900),(1639,14698602655),(1640,72845418376549429549342860),(1641,8892371093253319286929),(1643,2150116177182228783602249391816713),(1645,14905446628855839596585),(1646,235851418869828),(1647,8892375605650314944687),(1648,869295345074798754),(1649,9445602263833748308143),(1650,37783101295547712356778013),(1651,68010268423850280399020174),(1652,614081131044552415654418989201),(1653,8486515702034146590857),(1654,8892375604549394137252),(1655,77380144830940816776732848),(1657,257511175503540295367743766536),(1659,123160269267102),(1660,14056855885013754445856),(1661,7785431311701242953865),(1662,12986944725439259861017),(1663,1040455223679312073),(1664,58337607564905675761123487),(1665,8855513641600037798089),(1666,87971199066247),(1667,9335178527112722612397),(1668,9335178522162772713645),(1669,77380144655278989489971345),(1670,8302025743298712567953),(1671,116561924391109),(1672,1085497268072390820),(1673,140754200436965),(1676,139104932995301),(1680,120960709206212),(1681,58337681405932862709162129),(1682,1031445275242807497),(1683,812122821762932697843544301585),(1684,62870046294220767264604295),(1687,12544240884268099248153),(1689,12544240887017348177993),(1690,4612194980714980483113),(1691,9445818456958840709280),(1692,120960574963845),(1693,27808540860936797768851478),(1696,1004407730935636104),(1697,9445818456959444811977),(1700,4612068860134003310621),(1701,14315015698960621871108),(1702,1085494518957596873),(1703,8302025743298712903840),(1705,9445872506201683009693),(1706,9445872513898264404125),(1707,9335178530960543547549),(1708,22884614197),(1709,12986944728738331992096),(1712,12282282131),(1713,15101288663),(1715,1441187618913247257),(1716,9335137996365948010660),(1719,118209782030471),(1720,9335137999112780685444),(1721,1139528917520589001),(1722,1711436584052072501),(1723,8892375592454497796232),(1726,16846143703),(1727,1013428127148531847),(1728,16711983273),(1729,9187564039927511089359),(1730,131956831281231),(1731,110511657263239),(1733,7674750867053080682629),(1734,8781695141207319584934),(1735,8302034746649542385821),(1736,14899962071),(1737,62871706577752443885592712),(1739,16711999657),(1740,111225344864159681416273961),(1741,69219231389185426411004063),(1742,127008023060627),(1743,72845344589573134576918664),(1744,8892362086054467592393),(1745,11806353092076257116189),(1746,64987400661665223802036359),(1747,1031445275377049801),(1748,136349979189382),(1749,2515281262251981731506388558430236),(1750,76473450434700800018735264),(1754,1008928926910234782),(1755,8892402627796626940069),(1756,92919471218823),(1759,14899929235),(1760,633901773380077451713015414940),(1761,1153060608667254963),(1763,1117009261793714201),(1764,864795044384989340),(1765,139104932995273),(1767,1040453574143393927),(1768,762648444787387580321118060597),(1769,896324638614970502),(1772,1139534415213011140),(1773,120960709206149),(1774,1139534415213011077),(1775,1441187618107940889),(1776,122060220588198),(1777,2109610781212689651809977171755033),(1778,11806353092076257017881),(1780,1711436585126027349),(1781,1085497268072390852),(1782,999917328065290406),(1784,62870046285209169761992837),(1786,118211594215559),(1787,1035941177416278183),(1788,563003285440045109),(1789,169335864131637),(1791,68916889244808478203641988),(1794,14905446628856040955950),(1795,107599010140684363212816420),(1797,1031427681043259561),(1798,860288145685758111),(1799,815235104430587928),(1801,127005875413161),(1803,13577312604388730609711),(1806,8855482117502895767718),(1807,2292184663456931943283924251574304),(1809,10330573038181094203409),(1810,596757225156310956348273868959),(1811,1117016417478754461),(1812,1117016417277452433),(1813,1117016417612955807),(1815,871584748436930410112016973849),(1816,77380587539282836839481501),(1818,279804977834505925314868682781),(1819,13577312604388730724400),(1821,279805884196761680718692818961),(1822,1085493418036633764),(1823,9150598490336890831049),(1824,7342628397935618048132),(1825,279808000481105357465559973932),(1826,2535563671855448907461402672087084),(1827,106389641527147773028409361),(1829,34155401359868758019219473),(1830,614061784984415260562359287833),(1831,824256600089084063),(1833,77380144848956864352297136),(1835,34155733495850321685241873),(1836,1139547060267884750),(1837,77378373745326066140283042),(1838,20670881845),(1839,139104932905056),(1840,2292184664666116030829683314130976),(1841,77380587498735597725696160),(1842,136899667230748),(1843,9335137974922786513058),(1844,10330613578822467133457),(1845,187473510965289),(1846,140754200338633),(1847,8818584112559025389730),(1848,6862963503626974257287),(1849,2292187139941215097370564656316460),(1851,1117024664284897353),(1852,8560329707621518287023),(1853,9445872513898667016349),(1855,1139540462795194525),(1856,586846752337617685905454735428),(1857,67102135271651103980380302),(1858,77379554490089513927573649),(1859,127005875339423),(1860,1035938425952510105),(1862,30527775301255134706008105),(1863,9445872513899338244253),(1867,111229919670200760267186217),(1869,1000352269977598010409617891360),(1870,9335083938325132976273),(1871,240188780625111997797261246481),(1872,279804976653788186213557182489),(1874,1000352269719303060980098236441),(1875,138001461469350),(1876,1013429776953188485),(1877,10330573033780631773206),(1882,15089945617330784911409),(1883,15235268791),(1884,124809201172684),(1885,1153060608063275196),(1886,1000289707808124493122297569312),(1887,77380587588826833874542796),(1888,154488162132009),(1890,1044961022799683717),(1893,515041393876433066745964642444),(1894,292766964684947487),(1895,8191286718314249969809),(1896,62568921720526575439585416),(1897,1139547059999383758),(1898,860223266982633504),(1899,1441255788969713689),(1900,1117009816113430660),(1901,1026935627428962436),(1902,8523413689382341042342),(1906,62870046294216368882516103),(1907,1040437629076996258),(1908,76472970819349935096955080),(1909,120960977641668),(1910,139102919499972),(1911,76473450290564167573430425),(1914,1117002668414541833),(1915,77380587593335930254500013),(1917,250090486701993780275893706760),(1919,1035913686403522593),(1920,106389051190796770332639261),(1921,1441187618040913952),(1923,1044961022799651021),(1924,8302034753246813429905),(1925,1044949476249731207),(1926,1085487370991116421),(1928,9445872508950931792053),(1929,141304224686144),(1930,30528955906382802373124125),(1935,8486430125394151063735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2687977 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcc444d819f10ed 0x5dc15b8c63156e 0xc941b58e8c8397 0x209439f846a83b7) (w 0xbe40e581a70ee6 0xadc0f28a0b1136 0x8c607b88768397 0x213c4a781cb0662)) (q (w 0x3c4c68a8f1232 0xa6c09e845117de 0x72e5f7800f1366 0x26340e585ad1365) (w 0x8c20e5cbef001e 0x22ec4df875d067e 0x26342d68919109e 0x9861bf830c8463))) (q (q (w 0x3c09e82310395 0x1eda09ec29b08a2 0x4f44d941cb8326 0x23ec5e4800f17de) (w 0x213a09ec00f1b2e 0x16c47d80050d22 0x365c5f7800f027a 0xbac3f540058536)) (q (w 0x1a6408285ae801f 0x306c564413d899a 0xc7a118c88b175e 0x33dc27a42b1831a) (w 0x31d434a8dc10b7e 0x21e41588951142e 0x13ec58a827509aa 0x2b2412b843b0fba)))) (q (q (q (w 0xc2c60d8c1110a2 0x222c1a58231001e 0x2f244c782eb11fa 0x8c64d8813d1342) (w 0x1f2c40186ab1c0d 0x14b469787a50f4e 0x304442887dd10f2 0xbac47e85d1001e)) (q (w 0x3e4e08619078a 0x2544020869110a1 0x8c448e800f00ce 0x2f244c7813d1342) (w 0x25b44e0888b1362 0x263a007c8fd138a 0x23f44e08bc90b5a 0x26c2020c00f00b6))) (q (q (w 0x114402089a10792 0xdc5f78d970536 0x4042d74067800a 0x21e434c89b1099a) (w 0x1044d0875d067e 0xa6c007805b11fa 0x144e084511b2e 0x3a8209ec03717de)) (q (w 0x17a450c88790662 0x4f44e689b10d2e 0x1044d0806710a2 0x114414d800f00b6) (w 0x1447e8bef1382 0x162388d97006e 0x3e4bd8a350601 0x7945f387cb0f45))))) (q (q (q (q (w 0xdc40c08aee806f 0x19e1998ae48083 0x172209ec5610949 0x1caa118c64f07ea) (w 0xccc1c7429b888e 0xaf615d8e9e8563 0x390a17ccb87119d 0x143c0aa431f865e)) (q (w 0xe3e682843a8697 0x30321cec4f71249 0x1140b643b195f6 0x287c07483190876) (w 0xa3218cc1a917da 0x13340d48bbf17da 0x69e0d38d288793 0x2e221f3cc011841))) (q (q (w 0x4c5f543eb9d52 0x6ec51e4017802e 0x114625d876e87e7 0x1e142468465080d) (w 0x191c05844078fca 0x11ae24b879308cb 0x11c627c84fd1315 0x187a260cbab1061)) (q (w 0x1de46f244c98c8e 0xa041458a3289cf 0x156e32580b08503 0x1a437245818916) (w 0x17461928aee8b5f 0x152e29c854b002d 0x391a2f4c4b3002d 0x264a2f5ce6913f2)))) (q (q (q (w 0x144ef461f800a 0x54e0a9889e8c83 0x24ea348c00510a9 0x144aa4695800a) (w 0x1ac600289ce8d57 0x25fa364c0051385 0xfca36ac6f30ae6 0x14e42c643f38a8e)) (q (w 0x1448045398d3a 0x1c561eb84e88b1b 0xc0a218c4311d7d 0x28a2393c1fb069e) (w 0xf5c69047438aae 0x364a3acc54b0eaf 0x16a3b0c1b905c2 0x30d4350476f95be))) (q (q (w 0xfa465b477f813e 0x1e662f28d8c8f17 0xeae1d78e670755 0x36922c6c58d1211) (w 0x33fc1f543e987d2 0x33c02489e48f3b 0x1e8e23f809d16ea 0x360a081c10300b5)) (q (w 0x12e43e647b98ad6 0x13cc0278bce8f97 0x16a027c4ef1bc2 0x27f402d40f581ea) (w 0x1f4624d8b308f9b 0x96a3f0c6cd12f1 0x94c56c47e3831a 0x59c63647e5813e)))))) (q (q (q (q (q (w 0x59e50e82d516ea 0x16a0f7c1ef00b5 0x3fc02d43038606 0xd3e1a7805a81ff) (w 0x41a07ec0fd00b5 0xbdc085410785ee 0x3b6076805a8217 0x16a074c0e900b5)) (q (w 0x3e402d40f181e2 0x416082805a81f3 0x16a0fac1f500b5 0xbdc1b242eb85d6) (w 0xbb6176805a86cb 0x16a0fbc1f700b5 0xbdc10041fb83f6 0x81617b82048403))) (q (q (w 0x16a103c2f7040d 0xd7402d435f86be 0x1fae58a805a86bb 0x16a1a4c34900b5) (w 0x306c02d47ff9592 0x206e17b8c3c902b 0x16a411cc7700b5 0x31d402d4825916e)) (q (w 0xd6e1ad805a9053 0x37221a8c2f706a1 0x27ac02d483585ee 0xd0e1a1805a906f) (w 0x16a41fce0f00b5 0x382c02d484f9c26 0xd061a0805a90bf 0x16a1b1c2f706c5)))) (q (q (q (w 0x3c4402d47cf8f9e 0x219e5b1805a90c3 0x9a437c99f00b5 0x170402d402785ee) (w 0x1f763ee805a8b83 0x16a17bc2f7068d 0x303c02d400b8016 0x206040805a868f)) (q (w 0x16a3e4c7c900b5 0x15d402d47fd8ffa 0x21c6476805a8aeb 0x16a43acc7b00b5) (w 0x1c9c02d43198632 0x8601084e080b7 0x1c9e4d680051349 0xe9a43bcc2912e1))) (q (q (w 0x167c77383551816 0x8bc5f2840c86ab 0x21e60ef8300845f 0x249a43fc0051369) (w 0x8d4110488d8ef2 0x8d6090830b17a2 0x17a2448c8f518c5 0x6f444244a7894e)) (q (w 0x2f8471f859c8bd3 0x32d2084c1091c4e 0x1fb244cc99b1192 0xe523f6c3ef1b16) (w 0x2572056c0cb015a 0x33e454b40cb86a6 0x40476c43538a52 0x22ae19c86ac9137))))) (q (q (q (q (w 0x23ac459c4cd1481 0x10442e4015802a 0x376c3f848b79152 0x5600a84cd14e6) (w 0x22cc00a8cff002d 0x256a00ac4cd13da 0x27b400b47f19082 0x5429f8533099a)) (q (w 0x14d42a286f2802b 0x21060d28c088a67 0x31bc6ee8d711bb1 0x340c61848b3802a) (w 0x1a8e34586a29187 0x2782467c0f51109 0x21ba472c9430016 0x213c4f0486f91ce))) (q (q (w 0x23ae45f83a6909f 0x23b60bc852d1739 0x213e4a1884f1211 0x23be07f80ed1309) (w 0x23be4778c1113c1 0x22e2478c94305d6 0xbc4e588b98ac2 0x23c444288ed13ea)) (q (w 0xf144a1884f00d2 0x272a017c8e513ae 0x213e4fa83b3168a 0xd02476c52d1409) (w 0x27c447689cb0386 0x13743d388031706 0x275c473884f0a5a 0x275c42e83c5119e)))) (q (q (q (w 0xa160be8284909f 0x250c01788e5109d 0x213e0748984805f 0x3a46158bed1309) (w 0x371c4e5885d0386 0x250c26c802f09ee 0x284765402f937a 0x934050c08d0976)) (q (w 0x2cf4061861b11be 0xbcc2d28ceb0432 0x358c4c284d51ac2 0x70c0908c2b17da) (w 0x13dc6e389cb10ba 0x23b6473840109b2 0x30c30d80a111bd 0x70c6b181210b4a))) (q (q (w 0x93412584d511ce 0x2864c282f3167a 0x15846d48a471109 0x23b40ab80a11396) (w 0x160a050c40102ae 0x148c24e85611076 0x20cc0bb815711da 0x272c0da8885037e)) (q (w 0x31ac64d40c38386 0x30aa125c24d1066 0x2782050c0a10186 0x1d9c4fa40c39dce) (w 0x2fb4050424d86ae 0x16ec1cf8eb68c37 0x7f431d8c470d72 0x137469983c113ae))))))) (q (q (q (q (q (q (w 0x160c4fa87bb144e 0x148c0bb85610ece 0x20cc24e81b5110a 0x9340e189cb037e) (w 0x70c4e581b5110a 0x239c050861b0186 0x250c4de815711da 0x2f7472c859c8143)) (q (w 0x18bc2f885b48187 0x39c217424d879e 0x9a40e743cf81e6 0x160e43f89bc839f) (w 0x16ee2f88f0d0849 0x1b341d586b70fe5 0x186e22985548757 0x5a35bc4cd0b05))) (q (q (w 0x14dc29f8a4b1782 0x10ec03a8d2507a6 0x14de35b80fb01d6 0x10742a585070c35) (w 0x1d41f883e909e6 0x3ac21d85370b06 0x349407d80f707a6 0x18b400645378d6e)) (q (w 0x160a006c5551d72 0x12a4006850709e6 0xf4c20d8453097e 0x3bb400644538be2) (w 0x36842f883d31ae6 0x38f40ee8ab28a7f 0x5429f85070aaa 0x186e2f886988aab)))) (q (q (q (w 0x27d444285551395 0x5429f8b4b0c36 0x19e22aac9bd0a7f 0x31441b4862d0d8a) (w 0x10841ff841308fa 0x114c29f8555000a 0x14dc17b85f107a6 0x1344762810686d3)) (q (w 0xf4c1b484e90d16 0x4a1b4c5f10a6e 0xef412680771aee 0x3bc34584cf06a2) (w 0xf4c44584e90202 0xfb2126c3690be2 0x26121a8c0130952 0x106c2da86731492))) (q (q (w 0x222c07783bb077e 0x9342a6853b06a2 0xefe1e985f106d2 0x14ec1df80290b75) (w 0x9361e98369049a 0x12fc00643698206 0x10d41de841b09d2 0x17c444583bb085e)) (q (w 0xda41e9824d01e2 0xd4425a8f0a801b 0x93408283d3001a 0x13bc2c1400d8be2) (w 0x133c1e984e90a0e 0xa9c195400d801a 0xd46315866c849b 0x38c21b4cc711379))))) (q (q (q (q (w 0xa2c30643bb8dc2 0xfb624e8856877f 0x66c1ffc49b0161 0x95c0fd87ea8827) (w 0x22aa0fdc8150ffe 0x2d642da44218a5a 0x10d63658d42885f 0x3c22229ccdd16f5)) (q (w 0x1514536447d8976 0x12d62b78e848953 0x2172267c56711bd 0x29144cd44d19192) (w 0x14ee22f81548a0f 0x1a7c2a78d57025a 0x85e10b8e4e8a7f 0x36da2aac85f0b19))) (q (q (w 0x221a2b7c5e50986 0x10e22ddc9050f2e 0x22343f7443980d2 0x17c615b8d991c3e) (w 0x2caa1c5c55d0715 0x9042c6461b8092 0x19ce36489ca8483 0x213a33ccba31285)) (q (w 0x3a43fb46b79746 0x1f3235bc0f90d6e 0x16cc1f145c18b82 0x2423a83e90846) (w 0xfa2211c07509e6 0xfa426545b387c6 0xfc400487cf07c6 0x115420e43e380ea)))) (q (q (q (w 0x7dc2c643e988b6 0x70c615867883ef 0x132e2c186b70ce6 0x2c92260cb4d0981) (w 0x29ec1a181f514ba 0x3a404585ff1116 0x19e607a85ba83eb 0x29741f18cf709e5)) (q (w 0x287c0df80f90876 0x222c07e87fd0116 0x280c54c43e381d2 0x221441985611706) (w 0x22a44eb80810cf2 0xf8c3f880f5037e 0x1ff40458a1f0686 0x3f41c4840114ae))) (q (q (w 0x266a1a1c88b0af2 0xe744d243e38c3e 0x1ade00280fd139e 0x26b44eb84f70c29) (w 0xd0c07e83e30d6e 0x10ea1a1c5830996 0x3a435bcbed00e6 0xa1445381a9143e)) (q (w 0x3d438d88830f76 0x26ac4ea84f7078a 0x3f41a189f10a7a 0x21bc4a143438996) (w 0xd0e1a18d810d73 0xd0c04088bb0d71 0xd0e29188ce8103 0x19e407e88bb135a)))))) (q (q (q (q (q (w 0x20626580fd0102 0x26b4017c02f1045 0x7d45f8899b01fa 0x20607e85830102) (w 0x250a0facd87109d 0x19e647389d70b82 0x1ae630788151285 0x142647385091335)) (q (w 0x13dc1e2849d09c9 0x142434783028f2f 0x3a429181930f2e 0x26b426580f5110a) (w 0x10fa181c58301fa 0x297450f8cf70846 0x64c3cb899b0a0e 0x3a444289850a46))) (q (q (w 0x239c265857901ea 0x20cc2c180fd135a 0x20cc181867901f2 0xec2181c67901f2) (w 0xec62e984f7078a 0xec44cd8075109d 0x26b41a1858d0606 0x20433c80f901fa)) (q (w 0x239c35c88330996 0x7d4017899a80eb 0x3f44d68075037e 0x3e41c7402f81f2) (w 0x322203ac1bf01d2 0x16ec0c389331546 0x32b412880e4830f 0x61c50e831902da)))) (q (q (q (w 0x1a3c269855700b6 0x484022828f197a 0x3a4303843b0b82 0x3f407a88d90ffa) (w 0x946176832081cb 0x134150805b04ad 0x195c09c868f04a2 0x13bc6348d7d09e6)) (q (w 0x61c2ab8b231b22 0x22ec00288d91776 0x6a407e807501ea 0x10ec1cf83a50aea) (w 0x1a5c1d186d301d2 0x10fc67b85b280b7 0x16c3038a5d09e6 0x3940d480e90876))) (q (q (w 0x1a6445d857901fa 0x1a5c369800511b2 0x20401780f900ea 0x3412017c4cb0b06) (w 0x36042c6405b837e 0x20648c89ac80eb 0x1632072c1a91b0d 0x51c49d407380e6)) (q (w 0x10ea09cc583000a 0x30ac423818797da 0x1409c893104a3 0x15841a941398b06) (w 0x21cc44b84c10543 0x14f432e802f131e 0xd4c250882a85db 0x13c2ab887d1386))))) (q (q (q (q (w 0x14f4002802f14ae 0x6d40d481bf05da 0x160c09c81770386 0x942027c0051276) (w 0x16c21d4139800a 0x6fc002884717da 0x88c3038698837f 0x13c200800504a3)) (q (w 0x1ada176c5a311c6 0x140d48a1f108e 0xc6600288468607 0x10ec0798ce510f9) (w 0xc6400281c31b72 0x16341e285830802 0x270c02785cf05da 0x277c0278005073a))) (q (q (w 0x1902176c8e3000a 0x13c0b5832191c6 0x2fb465e808c82d7 0x1445081a9143e) (w 0xc0c44f408d8802 0x6fc04643039b02 0x160c0b585570606 0x23602782ed0802)) (q (w 0x21f449d81b50271 0xbc27b808d0ece 0x13c2008583000a 0x145d189c2809f) (w 0x22ec4f1404f809e 0x13e002804f011b 0x1c9a046c0050119 0x4e42c1404f809e)))) (q (q (q (w 0x234017835302ee 0x2e8c4e189930936 0x3dc43e4139800a 0x4e602780050272) (w 0x5ae2ab8b4b0b05 0x2a5a0dfc0f7009d 0x7940df887d1552 0x18044e7858d0c32)) (q (w 0x270c0b581390a6e 0x1434c8ba30b9a 0x24ec046804f005e 0x27d2027c321000a) (w 0xc341a9837d149a 0x20cc4e5849d0f2a 0x143444285091286 0x16942ab85771b6a))) (q (q (w 0x13c01784ef1bea 0x5dc0e180f700b6 0x3ac46c84eb0242 0x3ac5ed8bbf143e) (w 0x23611e858c80b7 0x13346b985390de5 0xab43a8413987e2 0x2c5c1c8839706d6)) (q (w 0xffc4f8416b9e06 0x8f61fa8016837f 0x261c44e818110a1 0x1fdc0ca801885db) (w 0x640bd84d68607 0xc2a00cc0f901d2 0x5dc175801917a2 0xbac023830a8033)))))))) (q (q (q (q (q (q (q (w 0x21d200cc0191436 0x6407c80e917b6 0x30444e1401981ea 0xbac07a80e90606) (w 0x21f2190c0f90032 0x3d407483031822 0x65407c801905d6 0x11c77240198642)) (q (w 0x204c0cd88268607 0x65c0ce88508643 0x1fac5348c348687 0x3b41a4809d0fee) (w 0x2054706838301fe 0xbac46887cd0616 0x30d44c487ea86a7 0xd241ad809d13ce))) (q (q (w 0x205470680ff107e 0x66c44587cd0616 0x4fc0bb82eb06a6 0x641a1832105da) (w 0x22a400288a085db 0x22a40c0885c8643 0xd4e348885c8687 0x14415437d8032)) (q (w 0x641a981971066 0x27470688a0871f 0x12c1088c2f019e 0x5dc1c4843b008e) (w 0x1fac07680ff000a 0x313c18140ed8692 0x25f46898221125a 0x1fac07684c50da2)))) (q (q (q (w 0x76418588150692 0xe2417580050f9a 0x6041c782ed02ee 0x27c77240ed86fa) (w 0x383420788dd1c56 0x131447380b30bc6 0xbac07688ee81ff 0x22140c6885c81db)) (q (w 0xdf40c6887c8303 0x640768181000a 0x163c16c827c8033 0xbb636584a881db) (w 0x26141dc800511b1 0xd267608e688607 0x2a921bec5ff0b19 0xbd409b438f88e2))) (q (q (w 0xbd60028e5e826f 0x4d2127c88b049d 0x6b43c6413584aa 0xe8e0d0841484ab) (w 0x11421d2c42d15a5 0x12f43b043b18a8e 0xffe0d784b48773 0x24a220ac5d31199)) (q (w 0xbac61144238372 0xb5e0d482d688a3 0x10420ecc1d919c1 0x14a414244119116) (w 0x11c600a88c6850b 0x3a22254c4f71c69 0x1461f44b5800a 0x38e0718a788997))))) (q (q (q (q (w 0x1f6226bc88b1985 0x68c0b744eb8c16 0x141e27d8e2282df 0x1fd2264c6490991) (w 0x148408d4509835a 0xaf625082bc8237 0xa02286c4fd1241 0x6843bf42818512)) (q (w 0x97627e825c8a6f 0x114a29cc19b123d 0x13e43b64453867e 0x151e2fe858c8a7b) (w 0x1632167c2cf0b19 0xb4c2c642d185a2 0x7c60f8858c85a7 0x16320f7c1ef0b19))) (q (q (w 0xb6c2c642c38586 0xb7616e858c85b7 0x16322bac5f70b19 0x17cc2c645b38c02) (w 0x17862f0858c8be7 0x16322fbc5f90b19 0x17b42c645e78bce 0xb7e16f858c8bdb)) (q (w 0x1632163c2c70b19 0x2142c642c5858a 0x22e045858c810b 0x163203fc07f0b19) (w 0x1bc2c6407b80f6 0x1de03b858c80df 0x1632106c20d0b19 0x8542c6420f841e)))) (q (q (q (w 0x84e109858c842b 0x16320f9c1f30b19 0x20c2c641f983f2 0x846108858c8107) (w 0x163211cc2390b19 0x8fc2c64237846e 0x8ee11d858c847f 0x80a110c2230441)) (q (w 0x88c10042038446 0x81611182048403 0xb92171c22305c5 0x88c30442e58446) (w 0x17e611186068b1b 0x23a2fec2230c09 0x13ec52f408f8446 0x106e253841a8447))) (q (q (w 0x16e42da82750401 0x17fe16e823e8b73 0x1c3a300c2130b8d 0x8345dc4605917e) (w 0xdfc445830d074e 0x18260dd8c2c8c0f 0xac305cd610875 0x182e03f860a8caf)) (q (w 0x23418381f1117d 0x2de05b80508cf3 0x26c168807b01b1 0xc8c17d835e8137) (w 0x1134272435f8e02 0xc8c28f81490892 0x74003444989f2 0x1cb40a280dd0292)))))) (q (q (q (q (q (w 0xe444285230646 0x1c941af8119023e 0xe344ae46b789f2 0x25413f80c71876) (w 0x239c4f483230e9e 0xc0406540c7803a 0x31c12f8265071a 0x1adc0af81250892)) (q (w 0x37437186ef0e0e 0x148c0a48145003a 0x221408f81190072 0x1c94380872d06be) (w 0x31e27c83230ef2 0x1c7408f8039000d 0x2882065c0dd0f42 0x2b8a00ec01f003a))) (q (q (w 0x32c0a287291472 0x1e8438e811f003a 0x1a741ac8e7a803b 0x16242ae88e0803f) (w 0xc0c2dc40cb8b16 0x12045d682ef1686 0x30c42ef8d0308ee 0x1bf2092c3ef0b3e)) (q (w 0x39ac26f425f83ca 0x2154027895484cb 0xb1c12b4301800a 0x126c74b430385a6) (w 0xe244e589f10b1e 0x11267898a5886bf 0x36a41f8821117ed 0x27d419988b687e3)))) (q (q (q (w 0x133e2b584ce8b1f 0x13342dcca731135 0x44408781288d6f 0x26044748c810806) (w 0x28bc55b86b7135a 0x1de439287310e02 0x260c4f48811101e 0x282c197832506e2)) (q (w 0x26b2094c969110a 0x3bd45d046b98202 0x1cba371c99b1066 0x11406a46fd8592) (w 0x1bf421d404581b2 0xa404740d581de 0x83404e86048e0f 0x181616d823701b2))) (q (q (w 0x10ea387c09d117d 0x86410e82570262 0x30ac073843a8263 0x6d43a7cbed0e5f) (w 0x1d9e039805a8ec3 0x3c7a3b6c2110619 0x1dfe2668b2b0b4a 0x10ea3c6c0850241)) (q (w 0x340c23b83e71712 0xfbc61885df0b3e 0x11de539862087cf 0x8823cac2130615) (w 0xf1401b4797948a 0x1f3e16f8240806f 0x9422d9c5b30d31 0x16a128c00511c6))))) (q (q (q (q (w 0x16e26680091ade 0x1d9e00484cd0ecd 0x81c12b82f10cf1 0x8fc04682cf0586) (w 0x2a12103c5ed0426 0xc0a33cca370426 0x1f66185823f05e2 0x2caa3f9cd9d07cd)) (q (w 0x186c45147f59c82 0x182a3fbc005099a 0xa54110460b8426 0xa561798d610612) (w 0xc3418580a7047d 0x4b4738843a814f 0x5c60b881750256 0x204e10985e7047d))) (q (q (w 0x58a413c32d05f5 0x151c58141638426 0x211e0378b28907f 0x8e2053c0a70119) (w 0x1f3a427c30704da 0x11cc46d47cf80f6 0x183c106845088e7 0x8442ff434f869e)) (q (w 0x13d203bc07706fa 0xdf4729445188ea 0x151429a801690a3 0x35a410f81d28a6b) (w 0xc6c34283030b6a 0x18b44458a591972 0x15ac4b3431b8be6 0x19ec74086808a8b)))) (q (q (q (w 0x83c32882c70b92 0xa5c05f46818bce 0x166c5918a830316 0x2fe2b583f517ae) (w 0x196c77b82e30cfd 0xb8e16782568317 0x19fa2cdc1bd1811 0x5a33fc4b90c6e)) (q (w 0x2f7400b48579a6e 0x6c60d88b2d0b2e 0x165e5ee8b8d10ad 0x7cc04e82d104f9) (w 0x18ec0f985b690af 0x1cc03f843a8b6f 0x9bc13a824080e7 0x7be0f787ea80ff))) (q (q (w 0xd1a137c6ef1d35 0xd740f7485f8422 0xd7675a842a83df 0x34604c807b01a1) (w 0xace15980611639 0x1d2a437c0bb002d 0x444374870302d2 0x24546488021190a)) (q (w 0x129c5c5416984b6 0x215e31d88568e07 0x37a471b829b0cd9 0x21ce16d8c048537) (w 0x11e413e8455098d 0x29a23cc09d01b2 0x167c1fd82130c16 0x1cc09044c78bc2))))))) (q (q (q (q (q (q (w 0x88e1e282228c17 0x214a43ac7c1002d 0xe76425885b073a 0x3623cac2eb0f29) (w 0x212e0d0809d05a2 0x179c163820f047d 0x8540378b84847f 0x17f4212421587f2)) (q (w 0x1c46df843a858f 0xa5c110407180fa 0x10961e087ec852f 0x21a025c04b052d) (w 0x19441740878986 0x1bc03d843a852f 0x10ec04f88468bfb 0x684417c101002e))) (q (q (w 0x223623f81749107 0x133427a83f90c41 0x227623180169137 0xc323d1c7a309e9) (w 0x5ca453c77f0426 0x298421d48ab9ac2 0x23362f98cee918f 0x21cc06c8273117d)) (q (w 0xbf2302c2db0c0a 0x125c5da873304c6 0xdfc3b640218042 0x1f646b0807284c7) (w 0x35a399c5e70426 0x1f660d08d9f10de 0x1b3636683591a15 0x5a437c2df0fb1)))) (q (q (q (w 0xb7c6cf87d90962 0xbcc079843a919f 0xf2468c76d0612 0xb6c30348d98f06) (w 0x239e1068c3a91b7 0xbea474c30d074e 0xdfc47448ed865e 0x15cc20748e99116)) (q (w 0x18e431d8ad5002e 0x23c66fa88a291df 0x2022477c88b11dd 0x2ffa479c37f06b2) (w 0x1a2468448f79116 0xdfc7738c73074e 0x333400b48f99116 0x103c0b68573029a))) (q (q (w 0x2b641b083850172 0x5364458ad50342 0x2ec2f185731d05 0x23ee44581a10962) (w 0x15742be816b11c1 0x15fc0b5842a8afb 0xf3a0b5c5590926 0x222c2cf85db07f6)) (q (w 0x10ac0e98dea8857 0xf3a0e9c9a70c5a 0x2b540998017034e 0x222c0e9889f11f6) (w 0xf3e517853c8267 0x10ae3b987770e3e 0x104e2ae86470825 0x192453588ed0e55))))) (q (q (q (q (w 0xd741218a330ee2 0x1744209853d8eca 0x39822bfc9750336 0x1cac134889f8c8e) (w 0x1af412c86171246 0xbc41068ad904ae 0xd9c184830d0d12 0x23b6445836f06d6)) (q (w 0x13dc00289750afe 0x39ca47ec19b0936 0xd747438a3304b2 0x66c2e884130afe) (w 0x23f44c188a911da 0x126c27b83050336 0x11962ae84648aff 0x145c23285d10a79))) (q (q (w 0x14f624d84f70a3e 0x1442a878d1055 0x14f447ec177033a 0x23b229ec0ab060a) (w 0x145c28a853d11fa 0x126c27b83050a3e 0x2c8c6d440ab8156 0xe0c4f78c9511be)) (q (w 0x1b8456a88d1070a 0x15fc055885d1152 0x145c2bc83890a2a 0xeda055c88b0a3e) (w 0xc943de835d1572 0x154c0c4858908ca 0x2ac2b083711416 0xc1428f85170936)))) (q (q (q (w 0x18fc44e40ab89ee 0x2b6412c86bd0e56 0x1a24178820d04ae 0xdac1b78309061a) (w 0x27c21c2c88b06ce 0x2ae05583b78c82 0x1c0451381690805 0x1f143dd87790e4a)) (q (w 0x66c27c8589157a 0x18a4247835c82d3 0x1744577831f0162 0x185c47b89e0863f) (w 0xd743ba87e90cda 0xc7c2ae857b124e 0x16cc4c186e11152 0xe2428a85d107c6))) (q (q (w 0xc1428f85170af2 0x11960cd84f90156 0x258444b8ad50709 0x185c44f4385860a) (w 0x31c12186bf0eca 0x13e42c487c50ef2 0x275a29ec9830336 0x29ac64a81e91d3a)) (q (w 0x90c12c8771081e 0x12843b2872b1066 0x222c4c18305091e 0x249c1ae843c83d3) (w 0x22a40f4853d0aba 0xe142d989830dc2 0x1454232836b06de 0x147c28b85790712)))))) (q (q (q (q (q (w 0x66c27c80ab060a 0xf8c2d98982870b 0xe142b08371063e 0x147c28b84f90336) (w 0x21721c2c0ab060a 0xf8c1f8c5b307e2 0x27c21c2c0ab070a 0x2ac1c289990b66)) (q (w 0xe1634a89428157 0x1c0412d40ab8156 0x68446743e38ef2 0x15742c0443d80a6) (w 0x21456a88ce88cb 0x6740c488331152 0x20fc4a1457f82ee 0x10f441945818156))) (q (q (w 0x32a21ece23023e 0x96c39587510916 0x1c9453587770f8a 0x2b5421e871d0e46) (w 0x27a41b583711152 0x139a065c4f71306 0x162403287c5057e 0x9a42458755157a)) (q (w 0xcbc702872b0df6 0x197406585d115de 0x32e27b898313d2 0x289c3c480210819) (w 0x1c7439083e514d6 0x15ec454843d09e6 0x27a428f85570ac2 0x9f2010c4f71306)))) (q (q (q (w 0x2a60548a6b1cba 0x10f4712871d05a6 0x179c109823111be 0x1c941e7440d9116) (w 0x19343618811101e 0x22a41e7c42b072a 0x8c446f8633081a 0x844f085e70426)) (q (w 0x2bbc13f8ad90cba 0x13dc2c080cb06de 0x27a44c187650fbe 0x145c28f80ab107e) (w 0x15841e740219116 0x1f7c0108ad51152 0x260c4f4865d0eca 0x2ac41f80cb06de))) (q (q (w 0xdbc23285170a3e 0x20fc4cd84f70196 0x8628b851f0156 0x27841e7c88b0e65) (w 0x2ac41f8581081b 0x18b442b831088cb 0x2172273c88b13ae 0x2ac41f802108ca)) (q (w 0x66c2bf885c8043 0x234c3ec883288cb 0xe5c63382a30aff 0x1cac58b86f70ee2) (w 0x27a428f851711c2 0x389231fc2671306 0x84c46988331096 0x1f142c489e10922))))) (q (q (q (q (w 0x1936445855d06fa 0x1cce10880db0875 0xe418786f10226 0x47c2018c5d1246) (w 0x193439280c707c6 0x118c46f8633014a 0x22a456a82670c7e 0xd9c1b5837106de)) (q (w 0xfc427c898313d2 0x145441f84650042 0x2bba3a8c5810156 0x2c23ecc8e1162e) (w 0xafc33e84910c8a 0x18cc3bc83950546 0x2b5413388df0c9a 0x118c1be84650cba))) (q (q (w 0xafc431464d8aba 0x22a40b484690922 0xcbc37d87550c9a 0x19743ec855d15de) (w 0x13e4200898313d2 0x841f887510ba2 0x1604055883f08ca 0xa8c154857e857f)) (q (w 0x18cc05242a984ce 0xf0420f86f314ba 0xe408980db09c2 0x289c38f811f00a6) (w 0x379429c87710ee6 0x55c56a82670552 0x222c27c837d08ca 0x84c3228798883f)))) (q (q (q (w 0x5a412389e110c6 0x1c6420f88a90ac2 0x147c28b851511c2 0x10044c189e90cba) (w 0x5a61f884650ba2 0x4a44548ad50551 0x124441984e70253 0x192c05886c30c52)) (q (w 0x9fc56c81690aba 0xfc427c8751057e 0x20fc2c084650042 0x8644580ab0a2a) (w 0x32c055c40d10b9 0x250c232851f0a2e 0x2ae05589428197 0x1af418886850b6d))) (q (q (w 0x222c56c89d70c5a 0x18d4054871c8553 0x389421e88df05a6 0x222c109823115aa) (w 0x20442028af48153 0x377c1438c9d0162 0x2a445485610856 0x11944c189e90156)) (q (w 0x2b644a1836f09ee 0x1734065827f13c2 0x20ca054c88b0042 0x2ae13388d310de) (w 0x31740038733061d 0x17439280c70806 0x162455e87c500aa 0x18cc05280ab0922))))))))) (q (q (q (q (q (q (q (q (w 0x18fc231855d11be 0xdc44548ad504ce 0x11944c1836706d6 0x250c1f884f90a2a) (w 0x1f4a02ac0a91336 0x1542ec8aef162e 0x84232865d13d2 0x4a431440558152)) (q (w 0xaa42ae864b0d86 0x15413f836f02d2 0x2a44cd894307e2 0x842e6851508ca) (w 0x237c7538e8e80ab 0x1764548ad51286 0x1b8427b81bf0ac2 0x172054c5790712))) (q (q (w 0x191444780a906e2 0x83c2e385c507ea 0xe2428a86e11c62 0x39dc2cf85cd0af2) (w 0x154010899b13c2 0x222c1dd405d9116 0x217404284568153 0xfd4149829f1066)) (q (w 0x17140bb819d0336 0x2a4107805d0b8e 0x266c73b89e10b3e 0x17342bc83890a2a) (w 0x19a202ec0550042 0x19243f48ad91502 0x1f641ae877504fe 0x17442ae857b124e)))) (q (q (q (w 0x147c28b8515063e 0x1a3418740859116 0x27841f782130c02 0xfc427c808506ce) (w 0x15e41c486e11286 0x260c4f480210b9a 0x15602e805513e2 0x2bc56a878b10e9)) (q (w 0x624469885d1152 0x17402a819d0336 0x15644580210b9a 0x1a143298f07002d) (w 0x15202ec6830cf6 0x90a010c0210dd6 0x23843b28b1711ea 0x13d202ac51f0a2e))) (q (q (w 0x2be64a88df07ea 0x96471240c795aa 0x282c1c888a91246 0x156a065c88b13d2) (w 0x32c1978b171246 0x1de44f085e70426 0x1ecc3c885890f8a 0x36ac298855d0916)) (q (w 0x220a065c98313d2 0x4a607782df11f6 0x3bd40b4c49d1579 0x9fe4ff899b1066) (w 0x1a7c32883871d4d 0x18cc25e89f70cfa 0x179c109823111be 0x4a44548a0b13c2))))) (q (q (q (q (w 0x13fc2ac827f05be 0x3dc42e83890336 0xa1c3064231935a 0x2c419783250527) (w 0x15841b88a0b0aa6 0x124c4f080c71152 0x8c406584270882 0x1a944cd89ff1286)) (q (w 0x21740cd84cd027e 0x844d6865d01ee 0x31e01089ad0d6e 0xfc0b0810f0ddd) (w 0x236470240cb9d36 0x1ef43248a0b1572 0x32546ad81bf1152 0x27c424d89e90aae))) (q (q (w 0x2ae401e41618882 0x33f475e87bd0f06 0x126c0cd85611416 0x2b5411e84f4837f) (w 0x112c0b081bf1152 0x4fc2098dab0882 0x66c266898313d2 0x27c44f089ff1336)) (q (w 0x1a944d680f710ba 0x157410a827e82c3 0x110435c8dab0876 0x260c4f4813f0d4a) (w 0x2bc4d680f710ba 0xdc44548ad501de 0x66c26689e102c2 0x844d680f710ba)))) (q (q (q (w 0x120c2bb40af818e 0x854037889b00a2 0x84c350810107f2 0x156413f89e11286) (w 0x66c2bc80af09fe 0x844d680f710ba 0x171c1fc86a080a3 0x27842cf80a9041e)) (q (w 0x266c02885cd1cee 0x14544d680c70d6e 0x14601085790712 0x142054c5470d25) (w 0x8439340af907e 0x13f43e885888043 0xf9459540c78936 0x144c980c7818e))) (q (q (w 0x3dc34883c10aae 0x58607b86910336 0x2d2c69086410b66 0x145402880af0042) (w 0xc3a010c0510dd6 0x229a028c2131daa 0x1cc27789431a82 0x25a445484cd01d6)) (q (w 0x325409c805e815f 0x2efc4f041399ae6 0x133407581bf8876 0x8f6379805e8463) (w 0x10ec6b98c951489 0x25a445480eb015e 0x250c02888a2815f 0x22a426681950662)))))) (q (q (q (q (q (w 0xbdc070813912d2 0x22a469c80af020e 0x222c266888512d2 0x1334075817280a3) (w 0x148c02889ac815f 0x1460108515110a 0x1c9c002852310f9 0x21f2070c0510042)) (q (w 0x16840714139800a 0x35cc6d380e3802e 0xbdc08387b50b4a 0x1dfc49d429f899a) (w 0x33dc09082a982ca 0x3ac2d9807307be 0x348469c829f00ea 0x1407084cd1696))) (q (q (w 0x15e428a802100a2 0x14607b885c8043 0x122425e8ef51579 0x155c64a86370d06) (w 0x373c2b440e193fe 0x389416980e1057f 0x66c4a1821301de 0x13344f085e700a2)) (q (w 0x38644583b51152 0x384169c10108ed 0x22142bc83890dba 0x14844d684cd0a52) (w 0x10ea070c02113ea 0xaf40808833042a 0x3bc26682bf0aae 0x27fc1da88a913c2)))) (q (q (q (w 0x27c44d6833300a2 0x26b444280e118e2 0x844fa85210a52 0xe242bc897681c3) (w 0x1a62010c02101c2 0x8407082bd8a8e 0x95c17883088043 0x237a070c88b1c1a)) (q (w 0x187215fccb1074a 0xab40e7435d80d2 0x323c1cb89171e06 0x27fc1ae87730f7a) (w 0x260c4f483330336 0x221463880511336 0x13f44ca41cf935a 0xccc4c9819b00d2))) (q (q (w 0x14a429281cf000a 0x5a1c3c0210a42 0xed44508aeb0ae2 0x13345a58d21079a) (w 0x73c1c38727000a 0x8429085290a4a 0x3dc42a43878a2a 0x15cc6cd43a590fa)) (q (w 0x1c9c00283a4876b 0x14a429281cf070e 0x154a0e7c0210a42 0x14c4245879119b6) (w 0x175414943879b56 0x124c55d80b10aa6 0xfc61b884270896 0x1b842c68ebb0b85))))) (q (q (q (q (w 0x218c1df8de2880b 0xfc3d743bf86e2 0x1cdc40887450e62 0xa9414986fb193a) (w 0x794202865d077e 0x27a42bc89d70ba6 0x1a41c489e10336 0xcbc19183711336)) (q (w 0x250a01fca0b064a 0x1b842e58e310432 0xe2401f82bf0b3e 0xfd444589e10af2) (w 0x13fc28185770902 0xc941f883870852 0x15e40ab8a0b065e 0x13640cd898313d2))) (q (q (w 0x27d42ab89e1110a 0x1a44ff8515039e 0x2cea01fc0211336 0x27c415f89d703ca) (w 0x1a44ff819b1486 0x27c2149cad51336 0x174c2ea89d7057e 0x2efc6e98b2a870f)) (q (w 0x68404f815509d2 0x3254149832304fe 0x13340cd803f1152 0x27d42ab89e1110a) (w 0x222c28a8021039e 0x154a01fc8850d6e 0x1a82149c2b70936 0x278401f84cd1b9e)))) (q (q (q (w 0x814076403f910a 0x27c2076cad90622 0x1c8c4d3877718c6 0x3bec08f81dd13ae) (w 0x266c4ff80691676 0x278465f83310336 0x73c4fa8021007e 0x176c316842e807f)) (q (w 0xc8c1af42058b3e 0x8144f885d518c6 0x275c51387e90eee 0x16b438e87210e46) (w 0x66c2bc899b1132 0x250c0f488a8840b 0x14f41b5837106de 0xe2428a86e1063e))) (q (q (w 0x27d44c189e90af2 0x145c4c0819b039e 0x26b429188850a3e 0x260410289f1007e) (w 0x73c4fa803f135a 0x7a601089e10a2a 0x1b8404286c10be1 0x260c4f485790712)) (q (w 0x27c429188850a3e 0x26040cd81e90af6 0x73c4fa803f135a 0xa641dd40858042) (w 0x21463e8c31145a 0x22142bc838913e2 0x26044f082050a46 0x73c4fa803f135a))))))) (q (q (q (q (q (q (w 0x21644585150042 0x79451d8aad0dc9 0x39fc46f41e98336 0x7a44eb837b0c5a) (w 0xc8c40c88330986 0x55c505837119ee 0xa662f283ef0af2 0x282c191866f09e9)) (q (w 0xefe10285e507de 0x27c052825301d9 0x68466988df0c66 0x168c0f28bc51066) (w 0x222c56a82670712 0x169c1bd801681db 0xfbc56a80ed13ae 0x22a414c83be81db))) (q (q (w 0x3b6102857901da 0x2940aa812b0875 0x237c319809f0746 0x2962618ad50342) (w 0x18b42d38e7f002d 0x130c0f489d706f6 0xdc419188191066 0x7a62f283ef1416)) (q (w 0xcbc55e836f127d 0x3c031881903b6 0x94e0f2819b056a 0x2940d087e5002d) (w 0x222c56a826719a6 0x12443c087928533 0x18c1298abd0bae 0x7a445482991066)))) (q (q (q (w 0x10040cd898313d2 0x278407682050cba 0xa645db883281db 0x15843b988a90e3e) (w 0x27a404280ed0afa 0x221428f85171306 0x26044f082050a46 0x73c4fa803f135a)) (q (w 0x8c201fc5150042 0x14544d684cd1a72 0x3b601f885d010b 0xc8c3df87e906bd) (w 0x17542bc8a430b12 0xd420f4c9f10936 0x1dd453587e908de 0x2c5a102c2b70ee2))) (q (q (w 0x814631839506da 0x6240f4855f11c2 0x145c4c189e90a2a 0x126c2ea82b70a3e) (w 0x27d427b85ad13e2 0x15f42ae820484a7 0x147c28b898313d2 0x86c1dd420593e2)) (q (w 0x36a41fc806d170a 0x8140f4819d1066 0x16b44eb82531152 0x266c27b85d50936) (w 0x842bc83890a2a 0xfc42e81cf13ea 0x27c40768523110a 0xf9c4eb419d9116))))) (q (q (q (q (w 0x2dac0c4803a83d3 0x27846ce81e913d2 0x33ec1f4420593e2 0x1b8451b8419002e) (w 0x8144548ad50f16 0x14540ce8d9d07de 0x27d401085790712 0x221401f885d039e)) (q (w 0x222c4f080ed0a46 0xc8c3378a36833b 0x250a102c5e51416 0x19144198c9d0266) (w 0x3c1c6db857d07da 0x8043b887bb1016 0x77401a8b4107ba 0x269c2ed862d1bd6))) (q (q (w 0x13dc2d689d70b3e 0x260c4f480211336 0xfc42e81cf13ea 0x3b4291888509b2) (w 0x28dc67d8248806b 0x8144548ad504ce 0x14540ce80351b3a 0xfc42e81cf13ea)) (q (w 0x27840768523110a 0xed445040359116 0x65456589cf12d2 0x155c36783a50662) (w 0xadc0028b4b1a42 0x1cec470403f8936 0x1b3c23682810086 0xadc0cd8b6f172e)))) (q (q (q (w 0x24ea021c4f70936 0xa4c450819f0e9e 0x13dc43e804310aa 0x316c01f87270a46) (w 0x276c01085151326 0xd400289df12ea 0x10e26682d2807f 0x273c0218f1510f9)) (q (w 0x144ef82b71b4e 0xc946c28e7281db 0x276c5058863065e 0x190a099c9df12ea) (w 0x3a7444e419d8336 0x2be41b7882b00aa 0x148c43e851f063e 0x6744e784f90336))) (q (q (w 0x1564ed89750a2e 0x13bc379868b15ad 0x17d402a855709e6 0x2b544ed819d139e) (w 0x222c002852310fa 0x21540cf84b480ab 0x21f409988a100aa 0x1c9c28b85230a3e)) (q (w 0x277c15b803f01da 0x73c4f180210a2a 0x278c33a8035000a 0x8601a8005039e) (w 0x2b5474e86d5002d 0x67c3a740359116 0x15601082f4807f 0xccc0a9804110a5)))))) (q (q (q (q (q (w 0x215402088a081db 0x1b242b683330267 0x1c9c48e80051696 0x54c07b872682a7) (w 0x215a0a9c02100aa 0xc423c41cf86c2 0x211c09585fd0876 0xb441b081a102aa)) (q (w 0x2d944bd4031813a 0x2eda10dc507040b 0x4414a4205840a 0x1e8c2074253800a) (w 0x222c0d084d30ae2 0xa5601086c88503 0x3e41c800f102d 0x794007837115d9))) (q (q (w 0x16740bb833301da 0x12e41f985930c4e 0x1ee43688d63002e 0x3782007c5151926) (w 0x13cc2538b8f1bee 0x15b42ca80051ac6 0x12bc25d801681db 0x24c410d881e8533)) (q (w 0x2eec6b182991086 0x15b42ca833301da 0xb4e69a89de8533 0xb4c0028299139d) (w 0x4ca14cc005034a 0x3c14c8333000a 0x8402a891d0a2a 0x1a52007c29502a6)))) (q (q (q (w 0xa5400781b70e9e 0x694076893a801f 0xccc0028133000a 0x4ce045812081db) (w 0x6dc09983190c15 0x247414a800f01da 0x3e010851500aa 0x16946d383cd01c5)) (q (w 0x34e417b81070f6a 0x15600284cd1a42 0x16a433f40e38e4e 0x62c34f82570cb6) (w 0x12e41768cab106a 0x143dc80170c66 0x3b6445891b0d8e 0x41e3648ca51239))) (q (q (w 0x4ce083852d0271 0x38c083852d10f9 0x3c00280210a2a 0x159c1eb89ce81c7) (w 0x2d2c6908d350ad6 0x247445689a513be 0x41e3648005194a 0x1a5c07585910c15)) (q (w 0x41c39380eb9696 0x3c07181330d92 0x165a007c0210a2a 0x38e45986cb029e) (w 0x13346ee80ef02e5 0x8400789cb135a 0x22da083c00f13c2 0x272c4d6833310ca))))) (q (q (q (q (w 0x41c4fa8021001e 0x23d41c64107801e 0xfcc1918833056a 0xd0c46f837114de) (w 0xca433885451152 0x36b400b41338d96 0x1b2c2b681a51082 0x88c38e85068273)) (q (w 0x233442889d71336 0xfcc1a688330606 0x237c53786330972 0x222c36586710a8a) (w 0x367c1a18b36829f 0x6ec16f856d099e 0x217428388331206 0x2174099814e82a7))) (q (q (w 0x82418789428267 0xf945cb83670dda 0x175471d81971032 0x38a44cd84d11066) (w 0x69456a8595094e 0x62e15b885d0ada 0xfbc5d9884903d1 0x29ac38f889913c2)) (q (w 0xd0c6ef87710ee6 0x21740c5c18b1152 0x41c09989f1056e 0x3c28a80211396) (w 0x7f41358b5083d3 0x20645aa85b51066 0x13c438383670b7e 0x1a1c60883090616)))) (q (q (q (w 0xd8431d8d0718ba 0x167c0d2885d1d0e 0xe545b2889883fb 0x27840fe89428447) (w 0x266c2d689d709b2 0xd0c1b8822283fb 0x2b20fec1fd1152 0x1c8439187130eee)) (q (w 0x65c15d8507015b 0x38a44cd88331dea 0x2b542ca8489094e 0x3872135c56d034a) (w 0x17842cf8c5d118a 0x32a14ac2130c72 0x1ea40f587790e62 0x275c1e28bb51476))) (q (q (w 0x1e442978503052a 0x2bbc22083231d7a 0x272c28a8557099e 0x1a944c189e90042) (w 0x250c4cd837113e2 0x300c11d40cb801e 0x387421d8e7903f2 0x84c2f0859f07f6)) (q (w 0x7e66b1801683d7 0x2d1c693423b8762 0x343411d42958a0e 0xf1414a88330376) (w 0x36fc0f589d71cee 0x13444a189e10196 0xd0c0f4813f1336 0x4cc4f8826b1152)))))))) (q (q (q (q (q (q (w 0x844e5885d020e 0x364a065c00f0a2a 0xaec46988330376 0x133c31484a70546) (w 0x19a211dc5570ace 0x1fa43a68445089e 0x18a43ba85010ac6 0x220441982bb1bbe)) (q (w 0x27a44e585150476 0xa561b8813f1306 0x133c1078ad918c9 0x8cc2e4841b18f2) (w 0x27841f78cff0bda 0xd0c06582950c8a 0x1a9442e826b1152 0x272c083813313e2))) (q (q (w 0x7a400785150042 0x339c21d40cb9116 0x3c4f040d181a2 0x6942b680d083d3) (w 0x17f4425825681a3 0x27c0aa812b025a 0x2e405d8ad9002e 0x69410a8e2901a2)) (q (w 0x2b2068c88b15aa 0x65c15d8507093e 0x69406888331dea 0x2b64cd89f10ada) (w 0x23ec11083fd1bd9 0x15b461389a901fe 0x12fc5c540d1834a 0x176c288808e81ff)))) (q (q (q (w 0x34431880b30c12 0x103c2f182d9013a 0x275c4198943098a 0x3fc4cd85ad0436) (w 0x272c28a856d034a 0xccc083885d0042 0x222c00780cb13ea 0x32c4fa8333116e)) (q (w 0x16fc563408f801e 0x2cc1fe830b1a1e 0x75c27a86850d12 0xffc25d84d30a26) (w 0x266c10d88331c52 0x15b40d285990212 0x34d44eb833309b2 0x230a068c9f513e2))) (q (q (w 0xd0c1b882231632 0x250c06888a913c2 0x1b6c15b8d3513ae 0xe2428a808f13e2) (w 0x217408380211396 0x23e00780cb13ea 0xccc419875b0a0d 0x119c08d40d19336)) (q (w 0x1e1440584090d86 0x16f208dc3330dee 0x191408d83c1078a 0x5541b382790cfa) (w 0xf94179812b061e 0x2f2c32b80530876 0x84c425809b013a 0x15b44c189e9081e))))) (q (q (q (q (w 0xb7c26280c51336 0x3440f482150bce 0x272c0d280ff09a2 0x27d432e85150042) (w 0x3c42e81070196 0x3c4a1888b011e 0x32c4fa8333116e 0x178453f40c5801e)) (q (w 0xb440f986850502 0x38a420784d30a26 0x392c4eb88331286 0x16644cd84d10562) (w 0x14542b681a50212 0x41c26c80211396 0x23c4fa833310ba 0x32c06286db13e2))) (q (q (w 0x22dc4458389001e 0x3c06589f50666 0x464159811e811f 0x1dc438e8391072e) (w 0x3cc3978942818b 0x23c068c1b70197 0x23e00780211396 0x22a2083cba906c5)) (q (w 0xcc42b6811b8082 0x26b20cbc88510ba 0x844e5852d10ca 0x75e007808f110a) (w 0x1f2c3388545002d 0x75c2c741e98d96 0x23c0cb81e913ea 0x145400780211396)))) (q (q (q (w 0x266c4648e4c83af 0x83e2ca87031c52 0x1c7c2838c4b1335 0x6bc4198b9f0ee6) (w 0x26b42798d63041e 0x221442e833110ca 0xcc408d81af832e 0x272c047888510ba)) (q (w 0x75c4f885150042 0x3b34454411b801e 0x370c184894283af 0x133c17681070c66) (w 0xe240f486cb0ada 0x7060e0878c841f 0xdc40bd833115dd 0x26b210ac56d1152))) (q (q (w 0x221410a821b9696 0x1c0c5c78cb28447 0xcc40eb888b0356 0x38a20ebc4f31ac6) (w 0x6442ca88331ac6 0x145410a81d702ee 0x272c08d808f110a 0x8c2007c021001e)) (q (w 0x238c4aa402181f6 0x2a2047c00f000a 0x18b402e40a98da6 0x14844f1405d9972) (w 0x46e39389c3000a 0x3c0ebc8bb0d55 0x15840c187ac8463 0x1afc22f80de8503)))))) (q (q (q (q (q (w 0x1960328aba81bf 0xa56002800f12a9 0x277c45082811325 0x37d40028a7304c2) (w 0x1449d84cd0d42 0x1442a851500aa 0x144e1808f052a 0x13f40cc806484c3)) (q (w 0x31a032c7f11062 0x1944c9882b0332 0x1442a84c1000a 0x11740d18ee51386) (w 0x3b6c1ef85cd19ee 0x9842d9869900ea 0x155c1e086a10c36 0x2d2c6908d3900aa))) (q (q (w 0x140078515099a 0x21da02ac08f052a 0x196445837f0346 0x23e4f185211349) (w 0x46a063c33d10f1 0x156002823100aa 0x27841fa82191db9 0x7c718863911be)) (q (w 0x25741ac8ebb1aa6 0x33208dc88b0a2a 0x237c32989e107b6 0x3aec00f8a4f0b56) (w 0x37a118c88b06b2 0x1a840dc8c35178e 0x117c4b5883318d6 0x7942e9823113e2)))) (q (q (q (w 0x1a7c4cd811b13ae 0x355435b86170d12 0x14541ac801f1aa6 0x7e007895d1396) (w 0xf5c239845115c1 0xb2c65c8dd10d3a 0x3c28a84490c5a 0x13d206fc88b099a)) (q (w 0x2c6c3d683e50aae 0x29ac3c480df13e2 0x1a408f871d0e42 0x25741b4899b13fe) (w 0x16ba06fc4cd001e 0xa7a08dc99b13fe 0x46c118cd39197e 0x22140c780df13ae))) (q (q (w 0x21744e58515003e 0x1544a18055099a 0x36ac3c48660803f 0x15642ae87210f7a) (w 0x27a43d6811f06ba 0x175403484d91306 0x11c125831081bf 0x317418780b3042e)) (q (w 0x66441988ef0d42 0x22a41bf81a301be 0x27c435285150502 0x3c4ae8359027e) (w 0x222c35b89ff1336 0x3a9c22a850a8237 0x325404f85370dfa 0x31ac35080b302ea))))) (q (q (q (w 0x14fc06f81991066 0xa04454837f0346 0x4fc4f886a50a2a 0x266c007895d06b2) (w 0x222c08d86b713fe 0x3c4c42e89cb1286 0x37e02a800f003e 0x1dec3c483e50795)) (q (w 0x155c24b872109ea 0x175424d87ad023e 0xda44cd89ff00d2 0x13644c189e90b46) (w 0x9a4126411b899a 0x1a43d68cc71676 0x13341184217831e 0x266c4ff82168463))) (q (w 0x275c63e81e50462 0x63c4c189e90236 0x2214293885d110a 0x7c78989f101be) (w 0x1544e5800f0a2a 0x3f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2040039),(3,2435105338364073656324),(5,127008962437172),(6,132506520821961),(7,118203741642805),(9,119860593524871),(10,123709488275657),(11,14631420108),(12,100609676443681),(14,1081711380662994249595642880470312823399063575),(15,626465367657360140317602783273),(16,136353871995033),(18,15680038727219794739205),(19,64987142326133364151984153),(23,12953264180),(24,42041703699666476780890653022158463016),(26,76473007667795485749649553),(27,37782658488106155097006109),(29,1030000268751005144916731174944),(30,812187197062827180696059584580),(31,968374535870193817),(32,292766964684939289),(33,118211795820701),(34,7674638256168252833927),(37,126455045546025),(39,16711688345),(40,136353737318424),(42,9187487473231588991029),(45,7933059324530891366535),(46,5192923329041046983426479872147631),(47,1117010918779699359),(50,1153027619761152157),(51,309515538592887611175352148021),(55,79723788034088),(56,999917328266305673),(57,84122438541352),(58,16711983144),(59,8892235973168259457064),(61,79723788017704),(63,1067480666646577192),(64,116560514154520),(65,110510113595432),(66,1117010915356287060),(67,72846340961481333920702609),(68,37783101282028116576018457),(69,110511187370024),(70,1044926384022028328),(71,1135033564162433117),(75,1139547059999326365),(77,7674624745369370665000),(80,74960521948416937849954335),(82,344406966280464530501697028403637637062801),(83,1044935730005082152),(84,136905372475432),(85,614091105309866124841918464016),(86,189339732045078351527374443668401233854844825153896473),(87,1040449725718012036),(88,33249039131139350811099168),(91,7637843850511170732167),(95,633898146676437116465285030041),(96,69823399128548118870745222),(97,633901773822875877823273894048),(98,566248636052035382639082875859655020765209),(99,1387177408263987241),(101,1117010915826573465),(102,8781690634858913194150),(104,1117016417075699865),(106,299483877805032712614996692024806098436228),(112,100616992293023),(113,9335137992516717682845),(114,905329638645112967),(116,10268860468),(117,9187491976835310493736),(118,42041886283444382876960848455064264745),(120,14295392308),(122,10537345076),(124,10268745780),(126,14295441460),(127,72846082657524706085961887),(129,14295474228),(130,14295277620),(131,7084410015747748888629),(132,77380403053824954267336861),(133,954846693685231669),(134,1121512867729973332),(141,41210713073510224654554151605818884121),(142,983009019246889179402557710361),(145,12986944727638819987481),(146,2676403882784222319239738964812512095822585897),(147,3579091737048841977885),(148,4888600521324802939479015508025384),(152,571983612852525207852974039172),(153,344406966280476911413578999939820088205365),(154,8080543201829485658269),(155,1139516821147476115),(156,626470505961059945455249776797),(157,67103316016415099577221252),(158,29319845655349634978275353),(160,762656900146834892375820836890),(163,968384433085481113),(166,626470505591985433147398660241),(167,344406966280476911413578999902985106292761),(169,25579100035158570735410387681700465964156663111720),(176,338958294044882701834882720793383689527361),(177,1071984270166646824),(179,4462645154197428393775879282729105),(180,240188780625080454455578730504),(181,435579043897374348013737594402126755700777),(183,549703714644382320567417708686),(184,549702807765550169408331292804),(185,1040449725516628100),(192,1116978479695929377),(194,1040437629077045423),(195,87971199074438),(197,1551071084913214946670176568247370298024385945758507278361),(203,614086269791118155807495561269),(206,279806489139394917591201161241),(211,7674561691126296838279),(215,41210631956251816601002274825959907381),(216,77380144799407923139190943),(223,1117010919181926532),(224,123705326968872),(229,37782510954694208404037649),(231,9335083920729994043432),(232,563003285440004149),(233,42041723999409961619228518872127873177),(234,109413420802182),(235,16980582464),(236,106115154428076),(237,3726535069304258691113),(243,89464348029139843910148101),(244,9335137992517187502295),(245,72544072604082328745164840),(246,10773348923201055662084),(247,1139511322648936488),(248,95118829854760),(249,125905692565544),(250,9150490372056238030900),(251,125905154768936),(252,123709488218316),(253,9335083927878564593716),(254,1551071083543001403001319114962688385741629615621573779481),(255,9445872497405053116589),(256,774709854475821097),(257,1026915284114505769),(258,3246919723936760668177),(259,4685801179857093704432538341515304),(261,402943173855406043667550127828037798273060),(262,100617059360808),(263,5132063720829440823399707606261813),(264,100616522227752),(265,127005875298344),(266,74961702855361096896127005),(269,136354341773396),(271,9335137996365679403184),(272,1035923583015108649),(273,74961702819299865559310389),(277,106390084249006641368006681),(278,8560302678328783478946),(279,3657725146430675257152622262294872050343682056),(280,626464158731540552630691627061),(281,8781695141207789461705),(282,70428415319082655842304153),(283,792724804889280552),(284,1044931881714614312),(285,2765598695804617712436211469892192942686535712),(286,74961444564909229757186207),(287,1085494515534463016),(288,1044931881580167208),(289,122113314206249757130006560),(290,4612172442925433061408),(291,152464114477142015958780081212701322723377),(292,8892371093253386739848),(295,9335137994714801250492),(296,1121521664964173865),(297,136901479784489),(298,8892235973166648926343),(299,102266259734690),(301,11807303351597028188192),(302,20771337609743357579739415999789916185),(303,486445941139087401),(305,869295344067862568),(306,3726656682439263821865),(307,1117025213370474697),(308,14942340134597927993410),(309,344406965955945976841536109477932661481497),(310,105016045478050),(311,435580207154340540889419202633322809311236),(319,74960780162308171616223257),(322,12987070831177165430813),(326,117108257112196),(327,1049465171444646025),(329,34155733468820477583892511),(331,18610672720312785016853357644136726537),(333,34714767393885434938667962935482419152891448508460),(336,37782510891624570758094877),(340,69521462844089083301732511),(350,16712081448),(351,74962293187207959471120597),(352,277330607695589446404865884176),(353,106114751782952),(354,97318524297256),(355,5030631862446118527668895565807657),(356,544751954487240799467821211788),(359,106114751766568),(363,72846303896841556046635161),(365,106114751537192),(366,132504104607784),(367,132503030603816),(369,7121280979301035163688),(370,8855301943827497320489),(371,138555177050236),(372,8855301951524279926928),(373,12282388532),(375,62871559003799854209179781),(378,16980582496),(379,85772108619829),(380,517249969199440316075822910370519823327278),(384,16710631448),(385,1085469776657268776),(386,107),(394,15384863813639971528733),(395,1026874044844417049),(396,136903627702419),(397,5192923329040936284947638702899240),(398,549711270947254738864305225870),(400,1294366),(405,14905446626656480772125),(411,4612140917726900461600),(416,72846082535909921343668276),(417,1116979579207557153),(418,9445602249538486378641),(419,12282282036),(420,30528956009965593332752401),(421,4523522092057984503206996150993036),(423,7121294493397645951016),(425,1245208),(426,4685803654226015032211545680773277),(429,1031424931592904756),(434,9298010295745312423989),(436,16644743369),(443,32038895686787773401235486),(446,132506789158952),(450,182),(451,614088082995380168347089444905),(453,12986944727638820380689),(455,954873082366664793),(460,16711950460),(461,8486484173537817460935),(462,594280135008082811167705833496),(464,139104865755329),(469,9335137974920974434463),(473,16980385985),(475,1966192),(476,8892253987565024190600),(478,950348591616016516),(481,1117010911598157849),(484,8523364153084639174809),(487,1085494516071473192),(490,131957436178623),(492,1031444175261311109),(496,29319845722927821865877533),(497,1950094376336465952),(499,8855477612803018793106),(500,1067465825119158408),(501,8560302679977648242821),(507,999917328870793351),(509,8560329705974398378119),(513,10330613577172595712022),(515,1030000268824805644656580304964),(517,136354073264205),(519,67102135271651103913255057),(520,127008492937348),(522,89464237222577361268318233),(523,2109610787560398804565860903165960),(524,9445872506202152952006),(528,1711436583582310429),(529,9445602261083559796881),(530,8523364150336396927045),(535,102767402575407293557047381),(536,9445872508401713119451),(537,8523409190178344132761),(538,9335137992517187502281),(540,279803768724218863349380939801),(541,9798992004),(543,1008924527857025182),(547,1711436583582441549),(548,9335137994716076277824),(553,4612100396326914007069),(560,76473450412173454421926028),(565,539026046698382593621466501774271746392096),(568,626470506219336878835113705648),(574,8302034753246612103313),(575,126457260597391),(586,106390084249001693230407705),(593,58492846981491014014678061379697770512),(594,29319919527911915526553625),(595,123709689569481),(596,34155881083312061513474077),(611,8523427204578262851624),(612,37783101327077308130410554),(613,594283158466672309414565298359),(615,1117016417613045964),(616,1117002668951937109),(619,626467786025530756280627101897),(621,37782510927670963184336925),(626,29319845722927821866172448),(629,277331515718263861816842534956),(642,1860038329325281306),(643,10330559527382212091921),(644,4462645154196358469107155039518856),(646,34155881083305463101202437),(647,1004404982089474194),(665,76472860120872193237770402),(666,139103322218702),(667,64382863852274578778988689),(669,594282856124500891624589729946),(674,9445818456959310553295),(675,136905372803112),(677,139103053717710),(682,1031427681042202664),(690,262472306053458110236139733022),(695,72846562322402519974977681),(698,136904835899432),(705,214),(715,9445818456958974992544),(717,77380144799411770893017245),(722,14430126287),(726,454910296507981865),(729,16711753768),(732,9150553451591905124509),(733,1135023664799686749),(736,1031430429822173236),(750,77380144799411771899355281),(752,128108608659496),(755,132506789404712),(756,1117016415599337500),(757,34155733486843120819838993),(758,128108608430120),(761,132506789388328),(763,128108474212392),(764,8855486620552901754921),(766,80274080735272),(767,8892375584755567099944),(770,34563842860982086572906900177269358632),(771,58337423097458341394489384),(773,87971199074344),(775,869298643609600052),(776,1085491220019945617),(777,1265567026534588489),(778,37783101282031965873807433),(781,118211795296391),(783,16711745608),(784,117108525547652),(785,33249039131141550371225632),(786,127008694264015),(788,4058707070319363227680),(789,307042076661112988414421516332),(798,1121521666641133632),(800,16712073328),(811,824250002347991174),(812,131957436039342),(824,1153060607929049303),(825,1835104),(826,16980582641),(828,1040449724912951336),(832,42540184497812980477325503523682025512),(840,16711352344),(842,2039990),(845,194070580731945),(848,14295474310),(849,594281042108519126279021543590),(853,16711680064),(856,16711975012),(857,309519165813126863475016474677),(859,1117010919383703709),(868,16711942240),(870,9335137974922853458065),(881,6653244428708837599659673877266457),(882,30528623810939681929109512),(883,1040449723704688772),(884,14647012049144898576388),(887,1823994134176776196),(888,3318039),(889,8043748802220925706402),(890,240188780329932554224498057238),(891,27984887861),(892,122060220833990),(894,36557989103176568615828316027817656455),(895,93095996004977809996349493),(896,3547445),(898,3318025),(899,900803497552822313),(900,262466260059102798556430442500),(901,3350797),(902,3449141),(903,58337718276889817516220557),(904,487779810944347081733176893448),(906,8449599697538059485390),(907,3514653),(909,15385147560759407583300),(911,3449113),(913,3514649),(914,3547417),(917,262470492037476332793191841836),(918,3547421),(924,3252519),(927,3449129),(928,3481897),(929,8227684756621756112976),(930,3547433),(931,14352044320389790793794),(932,563009331411771440),(933,1783483730447679532),(935,968374535937302681),(937,1157531219388580001),(939,8449599697538193727694),(940,9335083945472898539726),(942,4612194980714644938793),(944,968380035038945433),(945,309519165960628743625435750425),(947,7933059324528877953064),(948,12986944727089064181789),(949,176477790994517),(950,104465886666792),(951,103366039478324),(956,3547457),(958,3252551),(959,8486470664937690087607),(963,2292179710789637652135441617723417),(964,3481929),(965,118211393167519),(967,3318097),(969,14610298737421724516418),(970,127005874356264),(971,69521425950594337068081193),(973,4612100385329381629981),(974,70126220946838673094656133),(976,229254349127765),(979,3514709),(981,14430150751),(982,34155733495842073737429017),(983,89471357805394803795492870),(984,131957436039345),(986,1035946126091026566),(987,37782510954694208404062237),(988,9187564039927376830671),(992,1044947826982305928),(993,16912449632),(995,532378596804780457729809121360),(996,896316942033559604),(998,12752183348),(999,8892375568811239186472),(1002,10330573020586693566469),(1003,4612100385331260686367),(1005,10330316306611169271816),(1006,10537189428),(1008,1139543211641413805),(1009,96725429056282854917644313),(1011,3579082729849587236895),(1012,3481969),(1013,103366375276596),(1014,8523364150336397279385),(1016,131948912115776),(1017,1080990919531618505),(1018,64987621941518317625950340),(1019,9187446939738652795017),(1020,9445746397711977652305),(1021,3121473),(1022,110511657263156),(1023,1139514621251829812),(1027,34156213156235533949059120),(1028,69822587381744582301843601),(1033,8892371075659052679208),(1034,12282355764),(1037,1135011021691519029),(1038,250093207855174735694439981088),(1041,136352394280990),(1042,9335174030109158121524),(1043,169333179768885),(1044,106115154305076),(1046,96718677764131257546350633),(1047,36225783548469030167743022348559851560),(1051,9335183005420361105460),(1053,1589824000682008605),(1054,4422080338314117699579800034803847),(1055,139104932995112),(1063,574461306725703301763538632744),(1068,13577312602189103489072),(1071,100614374064168),(1072,9445872508950931791924),(1073,495449289687171103),(1074,123709488275615),(1075,77380587593326032367927348),(1076,127008023158919),(1080,138546787024920),(1081,7121298999745717608488),(1087,2040022),(1092,11806208975238309601309),(1093,163),(1094,69521425883039244219580575),(1096,4169256927623043686432),(1098,3121461),(1100,84633957858851259637039129),(1101,8523395679382884556932),(1106,1711436585125765173),(1109,8523364151434700701828),(1110,16712081633),(1111,8892371098750474723463),(1112,3579051200253008257049),(1113,9335137992516717682876),(1114,4612194975767178092576),(1116,436895895179730969),(1117,16980582593),(1118,1134992872366907445),(1119,869299743725289634),(1120,1878056573977665577),(1123,104465886658692),(1125,111225787599531549271654441),(1127,596752991296396552040602468392),(1129,1117003217700716560),(1130,8892371093253386739845),(1131,9150490364358582894632),(1133,58337423025400197466431528),(1134,104465886683271),(1135,136354073264332),(1138,16644874292),(1139,76471679385118693282562088),(1140,76471679358093246757855272),(1141,58337607596433072847077536),(1143,626469297182791746172403032209),(1144,8486470663288422457503),(1145,626467482465752623089093681297),(1148,626467483461921854460456599711),(1149,72845713664078841734471825),(1158,9445818439363231735965),(1159,279802257419356877277582663712),(1160,279803768724218869948598190105),(1161,292763116058705949),(1162,169329153237045),(1166,138555176222816),(1175,9335169517714511945929),(1187,16712081637),(1188,1139547611097202752),(1196,238048629923869),(1199,1126026365982359730),(1201,999917327729746079),(1202,37782916796577929780437024),(1204,436884901539864605),(1205,279807093712985176152765308945),(1211,1135044011402985664),(1216,1117009262330716185),(1218,136349240836228),(1227,89464680084040120937947153),(1243,8302034745000006516893),(1244,17614238560735380225243086713983975468),(1251,58337201673478512206553230),(1257,11363649248705133223965),(1262,250093207855156719646327513120),(1279,1117002665260949529),(1280,3416445),(1282,3579082729849587228701),(1283,37782916796577930048897056),(1284,131401304367238),(1285,436884902009806879),(1286,127008492937417),(1287,3383679),(1288,123709488226505),(1294,869299742987010207),(1297,21542379556),(1298,11806353092076122742801),(1299,3416405),(1302,1040457422434017446),(1303,3514721),(1307,127008023134409),(1311,279804977834523941363450978336),(1314,122060220735623),(1319,9335137989766461898914),(1325,76473450380641657678979229),(1326,7933005284632488460420),(1329,1135044010329055424),(1333,3416373),(1336,4612194980716792422436),(1337,118211594494087),(1338,262472608284849956900842233900),(1339,34155880939183128199897120),(1342,9335178524913900683425),(1345,123709488152735),(1346,14161469606),(1349,68725651243061),(1350,68725651185693),(1352,563000534983155748),(1353,4612140932571314167849),(1355,1711436584387518493),(1357,30528623955072462191009800),(1360,8523427206779434082451),(1363,1387164214594281513),(1365,4612100385331395133472),(1368,4612122900580148740125),(1370,10330573015088934101014),(1371,1441205211434975263),(1372,3449161),(1374,29319919509901364703731720),(1377,1085473625552068770),(1378,10330559527380601479190),(1382,37782916796577930048897104),(1383,37782510954696409776357408),(1384,37782510945687010961489952),(1386,1139531116677685405),(1387,9335097462319832735945),(1388,1139514621251829917),(1390,8191223664071108960410),(1394,37782658519639600973553724),(1395,8892344059559316570269),(1400,106389641527147772021833753),(1401,29319845722925069865525270),(1404,34155733495850320074579985),(1409,139104932995304),(1412,549700692219197857197966221469),(1415,68725651284021),(1421,99136086609449551411879961),(1423,37782510945687009619083295),(1429,14430150854),(1430,9445746393866707402911),(1431,123709488226502),(1433,279804977834523939713378205728),(1438,106115154460844),(1444,250091696476507755076171014152),(1445,14899929301),(1449,29319845722925069865525256),(1451,19931766820),(1454,1265562078732263492),(1456,154487558438997),(1460,9224241334949502181530),(1461,229254952820777),(1462,8215069162499987888064352988839942),(1466,62870636653085369849487502),(1467,14161526967),(1468,6003850754157854623380473691291652),(1469,28723085365),(1471,87421443252360),(1472,9335137974922383736992),(1473,1711436585461653596),(1475,1711436585461260333),(1481,68725181423645),(1482,70126110248358183530209478),(1483,279801047939968294055292698649),(1485,89464679944432381115809817),(1486,27808540860936797768851464),(1487,11806425149670160539665),(1489,16711950529),(1490,136905372795105),(1492,105565935476894),(1496,123709756727494),(1497,14430027923),(1501,16711983305),(1502,62569327476838052316414088),(1503,127008023134343),(1505,109413689344135),(1507,869295345343185055),(1512,91819959591047),(1513,1387177408263913501),(1516,9445746393866908729503),(1521,1711436585461653564),(1526,10738671749),(1529,9445602263832338882705),(1530,12282380351),(1531,118210789040294),(1533,106389641527147772022104089),(1541,1031448572636569773),(1542,812120101421584147895967621137),(1544,127005875388551),(1546,12986944727638820380745),(1548,4612068860131990036509),(1551,111527244178577625526616072),(1554,77380587498732848208527522),(1555,999899734335553695),(1560,1071983720276877513),(1561,1878056575856975945),(1562,6494006103054195196039),(1563,229256563433501),(1564,116558702772359),(1565,1139516821281816738),(1569,1135033560404074557),(1572,169333179719709),(1573,136353871896775),(1574,9298185943824139460677),(1576,136905372737737),(1578,869296994543485073),(1580,123314603042287727034376258),(1582,1139540462862303411),(1583,16846086342),(1584,119688268305299409180672066),(1585,11806425149670160670752),(1588,122060220457095),(1589,1116998822943662096),(1592,136353871995081),(1593,106115154460831),(1598,1117018059497611305),(1599,1139527817807634633),(1600,12986944727089064615968),(1601,229252536901661),(1602,10330573015638824132627),(1603,194069977038933),(1604,3579091739248066994208),(1605,37782916796577929780002845),(1606,13577880060690558484528),(1609,136905372770529),(1610,1117015317564457119),(1611,8191250689517231005831),(1612,9335169512216416821407),(1615,136905372795073),(1617,106390084249003342296588320),(1618,16980582625),(1619,106389641527145573804253216),(1620,968383331761192988),(1623,20771479621279251839931340023090495532),(1624,1085494519158989007),(1628,9445872513900143747292),(1629,4612100385331193577503),(1631,127008023158985),(1634,257518126310462717474587721736),(1636,14430027871),(1637,106393404662938809777389639),(1639,14698602655),(1640,72845418376549429549342860),(1643,2150116177182228783602249391816713),(1645,14905446628855839596585),(1647,8892375605650314944687),(1649,9445602263833748308143),(1652,614081131044552415654418989201),(1654,8892375604549394137252),(1657,257511175503540295367743766536),(1659,123160269267102),(1661,7785431311701242953865),(1662,12986944725439259861017),(1663,1040455223679312073),(1664,58337607564905675761123487),(1665,8855513641600037798089),(1667,9335178527112722612397),(1672,1085497268072390820),(1676,139104932995301),(1680,120960709206212),(1681,58337681405932862709162129),(1683,812122821762932697843544301585),(1687,12544240884268099248153),(1690,4612194980714980483113),(1692,120960574963845),(1693,27808540860936797768851478),(1697,9445818456959444811977),(1700,4612068860134003310621),(1701,14315015698960621871108),(1702,1085494518957596873),(1703,8302025743298712903840),(1706,9445872513898264404125),(1708,22884614197),(1712,12282282131),(1713,15101288663),(1715,1441187618913247257),(1721,1139528917520589001),(1722,1711436584052072501),(1727,1013428127148531847),(1731,110511657263239),(1735,8302034746649542385821),(1742,127008023060627),(1745,11806353092076257116189),(1747,1031445275377049801),(1749,2515281262251981731506388558430236),(1754,1008928926910234782),(1759,14899929235),(1763,1117009261793714201),(1765,139104932995273),(1767,1040453574143393927),(1772,1139534415213011140),(1774,1139534415213011077),(1775,1441187618107940889),(1784,62870046285209169761992837),(1786,118211594215559),(1788,563003285440045109),(1789,169335864131637),(1791,68916889244808478203641988),(1798,860288145685758111),(1803,13577312604388730609711),(1807,2292184663456931943283924251574304),(1811,1117016417478754461),(1812,1117016417277452433),(1815,871584748436930410112016973849),(1819,13577312604388730724400),(1822,1085493418036633764),(1824,7342628397935618048132),(1826,2535563671855448907461402672087084),(1827,106389641527147773028409361),(1829,34155401359868758019219473),(1835,34155733495850321685241873),(1836,1139547060267884750),(1837,77378373745326066140283042),(1840,2292184664666116030829683314130976),(1841,77380587498735597725696160),(1842,136899667230748),(1844,10330613578822467133457),(1846,140754200338633),(1847,8818584112559025389730),(1851,1117024664284897353),(1870,9335083938325132976273),(1874,1000352269719303060980098236441),(1877,10330573033780631773206),(1883,15235268791),(1885,1153060608063275196),(1888,154488162132009),(1895,8191286718314249969809),(1896,62568921720526575439585416),(1897,1139547059999383758),(1899,1441255788969713689),(1907,1040437629076996258),(1908,76472970819349935096955080),(1909,120960977641668),(1910,139102919499972),(1911,76473450290564167573430425),(1914,1117002668414541833),(1919,1035913686403522593),(1920,106389051190796770332639261),(1929,141304224686144)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2687977 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeb206fc2c319c5 0x9fa10bc1a30702 0x108c45481770ac2 0xd6435b8c731cc6) (w 0x250c4458d550d12 0x92e007895d0a2a 0x7ae0f582131ac1 0x102c6d5424d93c2)) (q (w 0x155c2ac855d07ee 0x133426c898313d2 0x2874768882e84c3 0x287464a81708503) (w 0x936126894282e3 0xb6c2fe80310501 0x222c0d180ef15aa 0x9840cc827e8503))) (q (q (w 0x272c28a82811066 0x1a8456a813f0d4a 0x4fc6b9823c827f 0x143a09fc88b15aa) (w 0x84c44d81551ac2 0x22fc1bc89e1013a 0x4040dc894310e6 0x60c2b0835904fe)) (q (w 0x4fc35b888b1152 0x92c789895d0a2a 0x226a09fc00f1396 0x31744f0827b0696) (w 0xc2c45f8379073e 0x4400482110eda 0x172008c88b06b2 0xb7465c85f30d3a)))) (q (q (q (w 0x1764458f13149e 0x83412b8c3b1a0d 0x31cc186868905e2 0x1d2a11ec88b06fe) (w 0xdcc0af832b0282 0x1ba45b6846b06ea 0x2ad40308059021e 0x1c942b0818f157a)) (q (w 0x33f43e2872d0e02 0x17412641418936 0x176007895d0a2a 0x38462e802900fd) (w 0x84c10686031876 0x31cc131830d118e 0x32644a1807f86fe 0x27fc0a0415f9116))) (q (q (w 0x57c45482311336 0x27a4007895d0a2a 0x221428d85271306 0x217400f805d027e) (w 0x17602a89cb13e2 0x33203fc88b00fd 0x278432288df0426 0x185c12b866503fe)) (q (w 0x1afc75d80df0d3e 0x1fa44f884310d76 0x3364458cfd0f7e 0xc3206fc21313c1) (w 0x7c4a188bf041a 0x145402e8a4f0fc2 0x222c007805512ba 0x17602a824c803f))))) (q (q (q (q (w 0x1a7c096853b0d79 0x50604e8170827f 0x181c09f8c2705c5 0x155c2b088a90346) (w 0x27720afc88b06b2 0x81c4f041718936 0x222c4c08abd00a6 0x234c0dc860483ff)) (q (w 0x7fc24484a11066 0x26044d681711336 0x5c644589d713e2 0x66445488db1065) (w 0x57c0b881770306 0x22141ac85151286 0x25744e589ad0a46 0x20c46b415f801e))) (q (q (w 0x222c10982071ac2 0x266c0ffc9e102e3 0x217402e815e840f 0x42a02ec055003e) (w 0xe9c09b82c90132 0x222c0d183591a46 0x68c47c89e0826f 0xd6428a85611152)) (q (w 0x25744d68523110a 0x3c4e5801f1286 0x191c315415f80aa 0x8941138e1f0cda) (w 0x1c043f482fd03be 0x162455e87c50f7e 0x325476788de844b 0x89e0dc8ad506fe)))) (q (q (q (w 0x2da409880711be1 0x309424084850d6a 0x19542178c5505aa 0x28b42ef81251a06) (w 0x289c4f08c310b3e 0x89c454811d0e3a 0x894244848f0f26 0x27a43d6899b1d3a)) (q (w 0x6e41ac86a51306 0x168c4f88af91066 0x23cc47840719116 0x1af474e8bc70d0e) (w 0x22a4477822718ba 0x6e41ac80710306 0x27c44d68af91066 0x1c64e5885d1302))) (q (q (w 0x33a2092c69b0b11 0x27c63581550256 0x6e41ac8227027e 0x3b0408e41319066) (w 0x123c3c981311152 0x257428a81250912 0x145c4c189e9001e 0x2be429188850a3e)) (q (w 0x275c2d6899b13e2 0x89c25b8130824b 0x266c09281831152 0x20cc03889d70b5a) (w 0x1744a1815f15f2 0x3c4ae851513e2 0x217428f85171302 0x7c4d68523110a)))))) (q (q (q (q (q (w 0x250a02ec0551396 0x1f841ac82dd1cb6 0xd2441940719116 0x250c45f86cd024b) (w 0x1f8422489d700e2 0x260428a805d1e26 0x148c442835910ba 0x25744e5801f135a)) (q (w 0x7e445800f00aa 0x158445480651285 0x14a4442800f12ba 0x167c1fd86a080bb) (w 0x5c413f40718bc2 0x22a40c189e100e2 0x1744a180650846 0x14844d6800f12ba))) (q (q (w 0x27d44458529110a 0x14843d589ac80bb 0x1544e5801f13ea 0x2f40a5816c80cb) (w 0x172c32c87b1042e 0x167c10e83f90ae6 0x133435089e11b9e 0x26b429488850346)) (q (w 0x3c4ae837f0a42 0x1a8405989c680e3 0x25ac1918833075a 0x31f430c81e50eba) (w 0x68c1bf807113ae 0x14844d6800f12ba 0x222c4f88529110a 0x1ba4323879280e3)))) (q (q (q (w 0x126c28686f51cc2 0x18644f08cbf1336 0x60c08d89d718fa 0x1944a180711152) (w 0x1464292898313d2 0x27c44fa8521135a 0x217400f86d900ba 0x27fa02ec0551396)) (q (w 0x26b442e805d18e2 0x272c00f89f50a42 0x181c4a1405d80aa 0x25742b088a90346) (w 0x1962948885001e 0x17fa038c1a30c0d 0x22fa05ec2110092 0x8443b6823903e6))) (q (q (w 0x17cc08086211116 0x3bd420b411b85ba 0x8e2098c99b1066 0x179c10988130056) (w 0x33a015c2dd13c2 0x173413981310372 0x12405e8237117e 0x8443b683e5009a)) (q (w 0x1334015843b09ea 0x250c03888a90306 0x13b2024c88b05ba 0x1334024810114ba) (w 0xac6ff40499116 0x10ea015c943099a 0x33dc015810100ee 0x272c4a180710092))))) (q (q (q (q (w 0x37c6b0402b85ba 0x26b44a1811b0056 0x12602189fe8057 0x145416e80650056) (w 0x14a4442800f12ba 0x272c4fa8521135a 0xdfc6e7888c8057 0x40421d894309ea)) (q (w 0x3bc0d184cd06d2 0x25742ab85611152 0x221429089ad001e 0x325c27a404d8a52) (w 0x12f404f86fc80cb 0x278205ec88b0346 0x1334080843b1b9e 0x14844d68529110a))) (q (q (w 0x18c0cc8168819f 0x37c539899a81bf 0x40421d80bd1066 0x13426680cf192a) (w 0x14a4442805d0056 0x7c4fa8521135a 0x272c007895d10ba 0x221407780550a2a)) (q (w 0x27d429089ad0a52 0x13602a89cb003e 0x27842ed859f07f5 0x33e08086211286) (w 0x22a403481830dc9 0x266a06fc9cb10ba 0x33c4eb80df0b72 0x13342948885009a)))) (q (q (q (w 0x1740158521135a 0x272c42e801f13ea 0x221442e804900aa 0x27d429089ad0a52) (w 0x7e02a89cb003e 0x27d4442852d0435 0x7c007895d0742 0x159c2b587568057)) (q (w 0x20143808c488093 0x1244eb8be3009b 0x14b44d6833f0a2a 0x3c4ae83a113ea) (w 0x27c400f88850056 0x278410988aa8057 0x15626681011286 0xb6c3b6870f0089))) (q (q (w 0x122401e405d9116 0x1ee04c807b01b2 0x12246b0805d0875 0x1ec4f0803d0426) (w 0x3184419877d05b6 0x30cc3c284071a4e 0x18646e38e77078a 0x27c44d6894313ae)) (q (w 0x3c4ae89e91306 0x6f41268943040e 0x27d442e802b00aa 0x7c007895d0742) (w 0x11b460f8858807b 0x209c395405d8aca 0x331438e81df14d6 0x8ba03dc069158a))))))) (q (q (q (q (q (q (w 0x32ba067c7410f12 0xa245cd40df8c92 0x201c3f783770e8a 0x2e1c41380df0cd6) (w 0x17406788010ebe 0x20cc50482b9093e 0x14ac28e898313d2 0x142202ec5d500d2)) (q (w 0x17404c8e290052 0x27d42bc85150012 0x6f41bf81750742 0x3c4ae8add025e) (w 0x42c44588a91286 0x27c44548add0256 0x3c4ae802b007a 0x21746e38943003e))) (q (q (w 0x229406f405d935a 0x1c74157865f1402 0x31843748ac500f6 0x14ac28e86490c8e) (w 0xb41aa407b8baa 0x2d5c3d7402d9116 0x40f187390133 0x1a4323807b18c2)) (q (w 0x1a9c17d40018baa 0x42e3f4866500f7 0x175438e872114d6 0x2034380810a8237) (w 0x5740ad86c31022 0x100408d8ac51132 0x2254413410b8baa 0xabc331872b05f2)))) (q (q (q (w 0x1ec333411b854e 0x1c743908a6b0fd2 0x78c04c407b8baa 0x1ec56281110dd2) (w 0x123463087390236 0x174000c0010216 0x27a403485d51b8e 0x21744f8803d1306)) (q (w 0x27d44d6852b0a3a 0x7c007895d0742 0x177c681823280bb 0x2d2c02e899b1a9e) (w 0x6f428a89e10b3e 0x7c007895d0056 0x17546e380008057 0x14744c189e900d2))) (q (q (w 0x30c44f04001935a 0x44cd805d9a06 0x133c02488a90882 0x1454015856b0ada) (w 0x27d44f8803d10ba 0x7c007895d0742 0x31f430c825e8003 0xe844fa800113ae)) (q (w 0x27c400f800f12ba 0xbdc09d4001807a 0xae44584cd1a72 0x221429689ad0a8a) (w 0x1b5c1d089f50a2a 0x4007895d003e 0x1ee4458ae6807b 0x7c01e80999286))))) (q (q (q (q (w 0x1004000800f12ba 0x1a0c22d8d20807b 0x14b44d689e10bce 0xe844fa8515110a) (w 0x3c4ae82dd0dae 0x401e84cf0972 0x25740008099003e 0x17a201ec01f001e)) (q (w 0x12fc4d6859d0a5a 0xe844fa8515002a 0xf1c01240998dae 0x43c0888b790126) (w 0x1c7439e875f022e 0x275c0f288c117a6 0xac2b38049070e 0x22a40bb883313c2))) (q (q (w 0x6c42cb86110a8a 0x2214296833f135a 0xe844fa89830a2a 0x266c01e80690dae) (w 0x3c4ae80010132 0x2432012c85d003e 0x18c4217402b9116 0x1c7409a8a2704ae)) (q (w 0x5fc4a1889919be 0x237c419802b1152 0x176c6e3859b0bba 0x16b44eb8cb10b3e) (w 0x1b5c0de8597135a 0xae445899b10ba 0x226438e8a27085d 0x1a0c170883302fe)))) (q (q (q (w 0x133c45484b90c5e 0x176c2cf802b0ada 0x371c2d689d713c2 0x940de8597135a) (w 0x1b5c04c899b007a 0x14544ae885d0002 0x2e8c000c01f001e 0x140078955003e)) (q (w 0x1d9c14640018002 0x7e4d684cd1a72 0x250a012c0a11151 0x214000402b8ec2) (w 0x2160158884807b 0x3c4ae80010a46 0x26b201ec03d1396 0xecc4fa852d0042))) (q (q (w 0xf4007895d0002 0x4007895d010a 0x3c00081150602 0xc8c3a980cc8003) (w 0x17f411b81dd05fe 0x27fc6b081c905b6 0x1f143808e770936 0x2bc4109807f1152)) (q (w 0x40f581711336 0x27c442e8885031e 0x132a007c9cb1286 0xc2c186868d07aa) (w 0x27c437183e509ea 0xc2a01ec99b1cee 0xc8c475827518ba 0x17f411b81dd05fe)))))) (q (q (q (q (q (w 0x1334007803d05b6 0x289c55c8d2f135a 0x1f143dd87bd0e02 0x5c44cd89ff15e2) (w 0x27c400081eb13ae 0x217444289cb031e 0x222c4a182131ac2 0x5c45178e2e801f)) (q (w 0x454b81eb1006 0x27d4042c9f1031e 0x22144e58943001e 0x8f403f400f90ba) (w 0x20e041824080ff 0x172a007c00f13c1 0xc1c34682f11cde 0x10ea049c88b117e))) (q (q (w 0x8dc04981f1016e 0x2ae401e82db0bfa 0x266c4ff8af10f7a 0x84c0f58d6102e2) (w 0x13342a583f51286 0xf60c789f10002 0x275c0b88a3f1335 0x26b44c0894303d6)) (q (w 0x27c400089e1007a 0x217444289cb031e 0x2144a1400f801e 0x221400789f513c2) (w 0x1a82007c9cb10ba 0x7ac73b80cd0022 0x1fc24d88a913c2 0x250c35b899b13fe)))) (q (q (q (w 0xd644f889cb0a9e 0xb3c16180e08023 0x43f3403d80e2 0x250c01e88a90306) (w 0x217400889ad1302 0x281a008c00f1396 0x7ac2b089d70c32 0x1c60c1800113e2)) (q (w 0x1c44ff83e702e1 0x22a44f082131ac2 0x444fa8943007a 0x3e4e5885d001e) (w 0xdfc18688e70751 0x352c0a440119116 0x1cb4249849d0e8e 0x201456885590aba))) (q (q (w 0x266c19f8a970f6e 0x1c64c189e90002 0x964038837d0105 0x10ec12b801b03e2) (w 0xc3417982f1041a 0xb74131837f18e6 0x444a1401b9116 0x3c1c48f1305ba)) (q (w 0x72403786568023 0x84c4098b810472 0x250c44585e705ba 0x4600789e10022) (w 0x250c1098dfb0471 0xcfc54b88050e02 0x27842f3801113ea 0x3c16e89cb110a))))) (q (q (q (q (w 0x22fc0a887e08023 0x3c4c4a18b810752 0x3c16e838906b2 0x2d4a037c88b0022) (w 0x266c4198ef5093a 0x28c0f8827c80e3 0x83417981d90876 0x1fe3b6830d0612)) (q (w 0x19144f085e702c5 0x1fc1b380b10107 0x2c7c56683230c2e 0x22a40c182dd0ac2) (w 0x266c419849d007a 0xd9c041862280ff 0xf4454856110e6 0x3464489ac8107))) (q (q (w 0x1584041807f03fe 0x22a40c18b1f0646 0x1a82006c001007a 0x344ff898100ee) (w 0x4403789f51286 0x364e5885d001e 0xa0c18980dd19ad 0x5141cb8af3023e)) (q (w 0x66c1988da30fc6 0xb1456c8c24801f 0xc42078573105e 0x222c0d0854f15aa) (w 0x446ba89f48023 0x1bbc06d810f1152 0x260c4f482430dc2 0x28043e287790336)))) (q (q (q (w 0x27c44cd8bfb0f76 0x184000895d1396 0x1c4579811f0072 0x1cb400788850336) (w 0x1f143bc87250e02 0x266c4f8849b17f6 0x27a44c189cb12ba 0x26b2008c9430002)) (q (w 0x1eec513801109be 0x27c4000899b17f6 0x1612008c9cb12ba 0x1f141218ca704d2) (w 0xc639187250eee 0x1ac51387bb1c8d 0x1bc4089800309be 0x90a001c0390e0a))) (q (q (w 0x47c20180030ed6 0x66c3f3819b0062 0x442008369135a 0x260c4f4800113e2) (w 0x272c42e800d12ba 0x16147808a748007 0x1ddc3e287e31b46 0x1c74391872514d6)) (q (w 0xbea008c3310336 0x3740a287290e1a 0x47c01c8061000e 0x66c4b480111d56) (w 0x260c4f480010662 0x2174006895d110a 0x4a201cc99b1396 0x43c14b406b95aa)))))))) (q (q (q (q (q (q (q (w 0xe5408c811f050e 0x188c3e287790e4a 0xdc42b08123065e 0x26e2037c19b1416) (w 0xdac1f185590aba 0x20145678ad106de 0x27d419986ad1556 0x1c403788a900d6)) (q (w 0x66c4c189e90002 0x272c4ae899b0cba 0xf04230406b9286 0x237c029809f173a) (w 0x68447d88cf012e 0x27d403788a9199e 0x1ac4d68df900e2 0x25740cd89830002))) (q (q (w 0x250c4cd865d1396 0x217400680030072 0x27d42ab87b68073 0x25a44548c991696) (w 0x137a035c95d0336 0x1ac4d6806f9ab2 0x1ae4ae83310002 0x10e03580431109)) (q (w 0x110c13482471d49 0x16142c58c810716 0x1f1412d891509ba 0x1c945358a270eee) (w 0x1de0cd871d0e46 0x1de41f182691d49 0x162c3d484990192 0x47c64384df0b0a)))) (q (q (q (w 0x456a80ab00ee 0x19740cd898313d2 0x1de6fc89f50802 0x1dc03fc7e71151) (w 0x66c0008043135a 0xe4035888512ba 0x344e5885d0006 0xe42e89cb0786)) (q (w 0x364cd89ff0871 0x4442818f06d2 0x27c400189cb10ba 0x35422a8c5c8073) (w 0x89c29b809f178e 0x1a8405989c71286 0x66445488330202 0x153c00681770306))) (q (q (w 0x272c42e800106b2 0x20ca021c88b0006 0x60c0cc88a9068a 0x402186d9001a) (w 0x272c01c89f10006 0xe61b4888b10ba 0x1e8400e871d0805 0x26043d0401d831e)) (q (w 0x1cb40a14043935a 0x1c2c06e87a9012a 0x15c62c800709be 0x47c65387690b16) (w 0x1c743dd87d50806 0x17ac00e833b0086 0x260c4d68981031e 0x4502800113d2))))) (q (q (q (q (w 0x272c4f88981135a 0x5bc5ba8d00800f 0x237c64a80bb0956 0x222c56a83590372) (w 0x12dc0b381368087 0x20cc0dc80430aa2 0x3403f80439116 0x44c089ad0bd6)) (q (w 0x1c44289cb13e2 0x2174001895d0072 0x1eec6658b1a80af 0x266c3d0849b0f0a) (w 0x15c0c188a90086 0x44c089ad0bd6 0x1c44289cb13e2 0x2174001895d0072))) (q (q (w 0x15e13289d68087 0x1f9a03bc88b0689 0x1dc041c8a90306 0x17ac41980430db2) (w 0x27c40008981135a 0xe400388851396 0x1e42e800312ba 0xda4006c19b0019)) (q (w 0x272c00189f1000e 0x243a01cc00110ba 0xa7417240438662 0x2ef40ba80d7013a) (w 0x1bcc05d84ab090e 0x222c0d088df192a 0x21674e805680ef 0x21403f8ad500ed)))) (q (q (q (w 0x27a4018811f00a6 0x27d400683891306 0x22142f588331bf2 0x27c44e5819b0086) (w 0x26b400189810002 0x272c003885d0072 0x25740d683aa800f 0x27d409180111152)) (q (w 0x1c743928c370f8a 0x27fc0388069023e 0x260c4f480011336 0x272c0c780070006) (w 0x22141b4888b10ba 0x22a40c1813c801b 0x13aa008c88b14b6 0x1aa4651872b082a))) (q (q (w 0x1d043e280c7104e 0x1c843928a6b1402 0x47c2ac855d0e3a 0x2fca018c069094a) (w 0x153405e40399116 0x40421d8065192a 0x68c26680ef06fe 0xc40cc88331286)) (q (w 0x27fc32e898313d2 0x344cd801113ea 0x21744e58003000e 0x60c01840718002) (w 0x444fa80711152 0x27a4000899b13fe 0xc4e5885d1306 0x1adc00680070cba)))))) (q (q (q (q (q (w 0x5aa008c00d12ba 0x1ddc3e2858b0916 0x47c018c7230e4a 0x266c4ff8069094a) (w 0x66c4c189e90002 0x272c42e80110d6e 0x5aa006c00d0006 0x2b3c402848b0ef2)) (q (w 0x4619986ad15a2 0x63c038cb611131 0xe409289d680ef 0x55c00e8323049e) (w 0x257400080771306 0x26045c989f51e26 0x26b4001885d1396 0x22a200ec007001a))) (q (q (w 0x21744e5801d1172 0x1aa00ec00d135a 0x403b801d0712 0x26b44e589810006) (w 0xe200ec85d001a 0xe64ae8f1306b2 0x12f404f80450e0d 0x5a022c2e10772)) (q (w 0x287404e8cd1199e 0x7441918045074e 0x20cc170803913ea 0x5dc0c181991152) (w 0x1c001800100e2 0x344d689cb1302 0x257400e888510ba 0x68c1d540399116)))) (q (q (q (w 0x157427540459116 0x8ac2c58c810886 0x28043e284dd0d52 0x1ae38e8725144e) (w 0xee406c82ef0281 0x20cc02984c305c2 0x222c0d18e69023e 0x1c745b5806a80e3)) (q (w 0x19744c1800100e2 0x1b0a035c1d1067a 0x8a432282c10506 0x14c0ee82010ade) (w 0xee471e82090442 0x155c64a8bc70172 0xdfc56e82f302da 0x1e8439e880b1286))) (q (q (w 0x19744f4800113ae 0x4ac0d182ef04aa 0x130c4ae82e119d2 0xa1c36140719066) (w 0x14c11482c10506 0x32545e383b90412 0x250c56e82f30aae 0x7945b5873d1016)) (q (w 0xb84674812b00e2 0x1ac0cc88330986 0x27d40e8832d067a 0x197400189e9008a) (w 0x26b44e58981000e 0x74442885d001a 0x4041803912ba 0x344d689cb1302))))) (q (q (q (q (w 0xc4252403990ba 0x260c4f4899b1132 0x25c05240318336 0x20cc0a688fb008b) (w 0x1e82029c2051286 0x23ec4a1406b8002 0x1c747348833008a 0x401880530646)) (q (w 0x1fc0358df913ea 0x7444280390336 0x1c00689ad1302 0xc4e5885d0002) (w 0xcfc02686ae8007 0xe844fa89f10c32 0x9344eb80010006 0x1245a54007910a))) (q (q (w 0x1e02a8006801b 0x430a824d13ad 0x27c400183a113ea 0x1c4d6899b1b8e) (w 0x2a32003c85d12ba 0x794538401d8002 0x3401cc9d70063 0x400e88850a86)) (q (w 0x27c400183a113ea 0x1360008b60808b 0x13d4347804b061d 0x194060404b88fe) (w 0x1c44605405382ea 0xa446358b09093e 0x2b74096837f02ea 0x33a02ac88b0b3e)))) (q (q (q (w 0x137c3d287e9191a 0x1962ea82b9093e 0x38a421d802d01b1 0x20cc207809d0166) (w 0x12c2cf805500ca 0x2b740ba812b025e 0x266c2ea856d06fe 0x1322016c88b037a)) (q (w 0x200c36186a90a0a 0x137c3cf87a7141e 0x22a40ae815b02b2 0x13444c8ac5005a) (w 0x15c03489831286 0xcb45c9888513e2 0x21744cd8dc71516 0x27d402289ad0002))) (q (q (w 0x257400380030742 0x28446b188de800f 0x27840f58170805b 0x1164ae80071286) (w 0x7e2026c56d12c5 0x222c30740559422 0x19644587fe80af 0x2b0a035c88b0779)) (q (w 0x222c37940719116 0x1fe4458d2280ef 0x10ca041c88b106d 0x222c70640859116) (w 0x25644583408127 0x3bba04cc88b081d 0x222c773409d9116 0x28e4458866813f))))))) (q (q (q (q (q (q (w 0x33ea052c88b0459 0x222c13640ab9116 0x2ce4458e408163 0x14ca05bc88b0f91) (w 0x222c0fd40b99116 0x2f64458a5c8177 0x1fd2060c88b0b81 0x222c18140c79116)) (q (w 0x336445834e8193 0x26b2067c88b109d 0x18c3ed40d59726 0x36fc1f389e081af) (w 0xe844fa89f10072 0x17206cc0030002 0x401c80d90ad6 0xc4f883a113ea))) (q (q (w 0x1e4ae8007008a 0x25741d0801d13e9 0x250c03d88850006 0x1e001895d000e) (w 0x26b4266819709dd 0x1ba01cc0070006 0xcc4000803909a2 0x26b2022c007110a)) (q (w 0x360018549001a 0x22a40e7856d0131 0x1e8472580c51066 0xc4c189e90002) (w 0x278202ec85d000e 0x1142a4885d015a 0x288a037c0070006 0x1bbc39a824303da)))) (q (q (q (w 0x47c642805900c2 0x1bc4548b61065e 0x27a4000894300ba 0x168c4f880071306) (w 0x11400684d110ba 0x3403783431336 0x6fa02cc045000e 0xc2668ddd01de)) (q (w 0x43c030826e80bb 0x34ec5ce87790222 0x22a41a187a906e2 0x371c1e2806f09ba) (w 0x27a4000805d135a 0x266c42e80071306 0x1644eb804513e2 0x18658789f480b3))) (q (q (w 0x166003800100b2 0x1262a0804903d1 0x141c34182df1065 0x1bdc72c871d095a) (w 0x18b402489ad0636 0x217400380030d96 0x18402c85f31336 0x1c44283310002)) (q (w 0x34bc4ac87a88093 0x275c01c885d1336 0x1c00088850092 0x38c365831a8073) (w 0xc00080610a92 0x12601c8059000e 0x371c1e28b5d02a5 0x217400080e3135a))))) (q (q (q (q (w 0x275c03080070006 0x402c80390092 0x7f201cc99b000e 0x152442e800d09a2) (w 0x27c415b8003008a 0x26b2006c039000e 0x344eb85ad00ba 0x3602280391336)) (q (w 0x3407181331359 0x11400380030a92 0x36003800100c2 0x65c56b868b09dd) (w 0xc006800700aa 0x6ba01cc00d0bee 0x217402088a9125e 0x22141988003001a))) (q (q (w 0x11c2020c9f1000e 0x1b2c338821f00ee 0x12605c8b94808b 0xb7c0e3856d086a) (w 0xdf40618039008a 0xe2402086cb097e 0xc0068015000e 0x8c22687088073)) (q (w 0xe440a281490626 0xaec15587710e2e 0x244c2298c3716f6 0xcc44f489f1116a) (w 0x2e4c4fa402393ea 0x544d688850072 0x278201cc00d0006 0x1e72020c00d0bda)))) (q (q (q (w 0x10ec4f0805987de 0x172202eca451b7e 0x19144f083ef0426 0x250c020805d0476) (w 0x9ac454834306e2 0x26b442e80070a92 0xe4001800d002a 0x1b6c084404193e2)) (q (w 0x2e7c41981bb00bb 0x27d419986f70ee2 0x1c1c489f10082 0xe442e8003001a) (w 0x21742a4814e8083 0x3400a89ad000e 0x18602080390006 0x389c45481a501fd))) (q (q (w 0x20143bc80a51ace 0x1844fa83330d5a 0x401c804106fa 0x2174001800d000e) (w 0x318c64187708073 0x6044f883310072 0x2782020c007110a 0x65c21a40618bca)) (q (w 0x3403080a51cb2 0x10602080070006 0x1044fa801d1109 0x22440bb805c803b) (w 0x1c1c489f50666 0x7401c8003001a 0x15240c5404193e2 0x1c4f882b70082)))))) (q (q (q (q (q (w 0xc0068015135a 0xe600e803910ba 0x26b400385490265 0x3400e8039002a) (w 0x363c01640418006 0x1de46b388a90ada 0x27d419986ad100a 0x7401c84bf0082)) (q (w 0x21740018007001a 0x13342d240038002 0x25744d6801f0a96 0xb0c0ec40078006) (w 0x22a40d488e9059e 0x250c006c0030142 0x1e4cd895d000e 0x1694667854b0e29))) (q (q (w 0x2a8421d401d899a 0x34e4057401f81f6 0x13342d2854b005b 0x26b44a1805b0f6a) (w 0x116464a40398006 0x20241d380531816 0x27c10c83571a0e 0x31cc344837f1d6e)) (q (w 0x12e02581748083 0x2ddc186804113c1 0x28445481a906fe 0x1064cd80031286) (w 0xe402085ad13ad 0x1e4ae80071336 0xe600183c913c1 0x22a2020c17d0541)))) (q (q (q (w 0x126c4fa80410072 0x35444289cb1336 0x27c400389f5110a 0x3940c3400792ba) (w 0x11d43f640398352 0x1b9c506843f0066 0xe44a18d9d07de 0x1c4f08d9d12ba)) (q (w 0x13dc1f040078006 0x10ec07d89ac8073 0x1061f283f91666 0x10427a83d50b95) (w 0xc341858a850d1a 0x131c10989d71ac2 0x27c400180011286 0x272c0038885032a))) (q (q (w 0x161a020c9e11336 0x1ddc4d68a2f0f56 0x10415b83970072 0x27c4000899b0936) (w 0x1c4428331032a 0x17c45440419396 0x22c2f687c112d2 0x1092029c3ef0006)) (q (w 0x155c2c384e30912 0x28bc65f8a0d135a 0x318c3b88777144e 0xcc402089e100a6) (w 0x44e58007032a 0x1e4f888850006 0x22a405780a11359 0x27844a1804d17da))))) (q (q (q (q (w 0x266c001895d0386 0xfe40ea82368083 0xc2c5fb807305d2 0x2140e08d61061a) (w 0xc4f089430426 0x14e00380410712 0x358c0d5831d0095 0x176279847f1b7e)) (q (w 0x1bfa010c0210005 0x275c535863907b2 0x6441cb8a770ee2 0x104423e868b1066) (w 0xcc410a8e5909de 0x189400b89f1056e 0x22a202fc0031ac6 0x8c0bb817b165a))) (q (q (w 0x844d6805f0db6 0x189400b83890002 0x14c4f080239ac6 0x10600388850082) (w 0x25740e181471285 0x8c33c40538006 0x104029894313c2 0xb2003c885000e)) (q (w 0xafa011c4cd1da6 0x7e2668bbf003e 0x1f3a016c05b0f69 0x20cc0f8809b0cee) (w 0xebc0c9843b06ca 0x27d4131801b074e 0x221400382dd001a 0xbcc1bf81a909ee)))) (q (q (q (w 0x2844548c7305e2 0x9dc61a400d8006 0x206c1b288330442 0x27d42ab83a70396) (w 0x3404e804b00e2 0xdfc639830d05e2 0x13dc05088a90352 0x1c442802d135a)) (q (w 0x1f82006c0031336 0x2ac44e5401b9da6 0x79400d89f5067e 0x133400f85a513ae) (w 0x27c00383cf110a 0x6e00189cb001a 0x9c46888a9313ad 0xb5c4fa832304f2))) (q (q (w 0x26b405088a9013a 0x341e7809f0036 0xc00089cb1286 0x364ae899b000e) (w 0x250c001804d0049 0x70c36b8597135a 0x1c001895d001a 0x1364111400d9336)) (q (w 0x30543b8816a8037 0x20ec3d080390b0a 0x250a012c4f7032a 0x1c001802d879e) (w 0x11ec011404193c2 0x944d68b4b1656 0x266c4f489830002 0x27844e58885001a))))))))) (q (q (q (q (q (q (q (q (w 0x275a011c0030082 0x26b4380801f154e 0x43568025100a 0x266c00389e91306) (w 0x1044f088850662 0x27d44e5800d0006 0x3400d801f8046 0x396432780be8037)) (q (w 0x3400386cb041e 0x8e4f08003003e 0xf040ee85db19d9 0xdc2298a9113ae) (w 0x18946b189ad11be 0x266c00380010036 0x10400f88850662 0x8c4fa89e1001a))) (q (q (w 0x99c0558248801b 0x6e6ce8ccf146e 0x28dc21f868b1a99 0x278400dc01b07de) (w 0x7e0018007001a 0x367445788d51309 0x3400f84bf13c2 0x1ca003c003000e)) (q (w 0x1c0da812101ce 0x1062006c95d0006 0x237c07380bd07d2 0x1e2c56a80f3012e) (w 0x20cc2b08e56803f 0x32c0cf81b31152 0xc01089ad09ee 0x344f8899b000e)))) (q (q (q (w 0x2784001802d1396 0x8608a8050801b 0x1c001802b12b9 0x2fb43a184108047) (w 0x67c01089ad09ee 0x1c4f089f10936 0x864e580010006 0xa4c27b80f71359)) (q (w 0x27c401180211152 0x272c4cd80070006 0xac0034021801a 0x74c4a140238006) (w 0x3dc01089e113ae 0x32010c003000e 0x26b4010899b0b5a 0x36003800301ee))) (q (q (w 0x27d40008b0f12b9 0xc0688023001a 0x1fec416400d800e 0x8619983710d5a) (w 0x278400686791285 0x7c0558a36804b 0x1ce4105401f9b3a 0x19243b9874b0e7e)) (q (w 0x282c4318ab7065e 0x76c4fa801f1152 0x275c63e81e51a6a 0x1c4f487f30dc2) (w 0xadc4f0800d0006 0x8c4ae802513e2 0x361c4c2401f9396 0x1c0db8d9d01e6))))) (q (q (q (q (w 0x3400189e1003e 0x344f0801b000f 0xfac4c2401b8006 0x179400d8cff115e) (w 0x346ce83ef000e 0x162a001c00313c2 0x1e0cd849b190e 0x3bfc43e84db13c5)) (q (w 0x264c00180050936 0x24ea006c003000a 0x24440c188a1007a 0x1fa00dc00512aa) (w 0xc8c1bf8c7305e2 0x22844158a8b1276 0x7e002895513c6 0x273c24d86190f8d))) (q (q (w 0x144ef89a513c6 0x1d445d802389fa 0x277c00d800c804b 0x13f445d8389000a) (w 0x21540008003004a 0x29a006c003000a 0x37d40b0893b0b9a 0x1a845a584e90c36)) (q (w 0x3c43e84cd0a9e 0x126c39289750ef2 0x2fec3e287010e5a 0x144ed84fd13be) (w 0x8c2ba8692801f 0x1c4d2800f0dbe 0x15e4002895513be 0x34001800109fa)))) (q (q (q (w 0x1e001800510aa 0x75a006c5cf139d 0x1a427e8b530336 0x3e00289df0936) (w 0x2d4c0c1819b003d 0x3c03484fd0bd6 0x215400289df0936 0xc0028001000e)) (q (w 0x1c30f8002800f 0x3e00182f5000f 0x273c4d284fb0c29 0x1458789548037) (w 0x255401088a0803f 0x8e0c680428043 0x3c48e8ba3003d 0xc00380010d92))) (q (q (w 0x4841548b4a800f 0xc0443e89691142 0xc640398115000a 0x3e001800701ee) (w 0x5dc27283c5139d 0x1a54086812109ee 0xc640398075000a 0xc00380010936)) (q (w 0xc002800f13be 0x3e00180051386 0x1aca00fc10d1265 0x344d289cf078a) (w 0x13c00289df12aa 0x32942bc891d00ea 0xc000800f01d6 0x36001861f000e)))))) (q (q (q (q (q (w 0x1af2007c04f0d55 0x1a240838eeb0b62 0x3dc00e87590a96 0x16942fc86df1786) (w 0x1a6434b877f1656 0x1426686950f6a 0x65401c401d809e 0x21f401f88a0804b)) (q (w 0x94002893b0526 0x3c00e801f09ee 0x7600289c30936 0x2a0c5ec8b2d0735) (w 0x1d3c02e40258356 0xb9c010856d0356 0x13c00282f51276 0x1c006801d0af2))) (q (q (w 0xc32080010006 0x1be2003c0030c3e 0x152c26b807708ea 0x31fc1e98da71dda) (w 0x16cc001400d899a 0xc44e7401d800e 0x255445d89e31776 0x8620087f1000a)) (q (w 0x144e18ba312a9 0xc00080208057 0x2282010c01d000e 0x20ac43e80350fce) (w 0x66c27c85eb0046 0x340028855134a 0x15e473685f50dbe 0x6744e7400d8712)))) (q (q (q (w 0x34182800510aa 0x74002800113be 0x360108003000e 0x273a011c00305ea) (w 0x2eec011891d1a6a 0xc003801d000a 0xc3208021001a 0xc5dd8006801b)) (q (w 0x67c4e98e64803b 0x12842c340218802 0x1ddc0d98a2f1056 0x25a42b08ab710fa) (w 0xec53580211142 0x24ec17a814702ee 0x273c15b8d3513c6 0x3c00289db13be))) (q (q (w 0xc003800d0b66 0x2552003c01d0002 0x1c2a38005193e 0x16b44d2400d8006) (w 0x944001401d939e 0x1c00185ef001a 0xc00386d30d26 0x36001800512aa)) (q (w 0x464ba801113c5 0x860018675000d 0x13f434a80270021 0xc0cd80050002) (w 0xaf400280211326 0x460068003000e 0x19cc071854101d9 0x861c480070006))))) (q (q (q (q (w 0x8e4e188651141 0x1ab440287791ace 0x4010891d0666 0x1c15e8003000a) (w 0x36008800d0006 0xaf44a380050039 0x1c00680051326 0xc00288550006)) (q (w 0x462fd8698801b 0x360018007001a 0x7609081650efd 0x2467b8db51bfd) (w 0x13343da8b4b0b4a 0x2440d34009800a 0x207c0ca8149097a 0x1dc438b8a2510d6))) (q (q (w 0x7445e86f716f6 0x169400980f70cea 0x13345a587b50fee 0x333c15e800f000a) (w 0x273c27b80668027 0x1400ec99313c6 0x1a544a38675021a 0x22009c00f0026)) (q (w 0x260098579128e 0x13dc2b081891039 0x264c4d288a1139e 0x3c0028b030bde) (w 0x432009c0090026 0x1449d8947003a 0x260098009001e 0x333c00286d10049)))) (q (q (q (w 0x4e00480051386 0x22240bb874f10f9 0x24ec45083710fae 0x1ab44028779000a) (w 0x3c33a891d0666 0x3400880090026 0x60008003000e 0x1e40354003937a)) (q (w 0xe844ae400780da 0x443f400993ea 0x13c4a640018006 0x7c4264003909a) (w 0x1dc45fa8390801b 0x4625e8016801f 0x3042009cad50271 0x8e432b83fb0d1a))) (q (q (w 0x84c2f382dd0bfe 0x7e2a081e8803b 0xc3a010c3fb0875 0x8c4d240258126) (w 0x26dc02a4023936a 0xb600080fc804f 0x2392018c253018d 0x406040358002)) (q (w 0xe600080f0806f 0x8e404680b111b9 0x1a5401a403b8422 0xe401d843a807b) (w 0x408281f70aaa 0xc201dc0350aea 0xec43f800105d6 0x401a803d020a))))))) (q (q (q (q (q (q (w 0x484003828e8063 0xbc43681931042 0xc6407a800102ee 0xee00080050d32) (w 0x3e201ec0010205 0x4082403f8002 0x10e00082ea8083 0x1f32025c0010fd5)) (q (w 0x402b404d8002 0x1460008064809f 0x208a029c0011029 0x441240578002) (w 0x176000831680b7 0xd6a02fc0010edd 0x407440618002 0x19e000808280cb))) (q (q (w 0x252035c00101e9 0x4430406d8002 0x1c600080a280df 0xd1a005c0010015) (w 0x405b40738002 0x1e6000887080ef 0x20a203fc0010ff9 0x43ee40838002)) (q (w 0x22e00080ba810b 0x7d2017c001005d 0x400c408d8002 0x24600081ee8033) (w 0x33204ac00110bd 0x43ca40978002 0x25345d189ac8003 0x21745d188448133)))) (q (q (q (w 0x25545d189e08137 0x27e15b8dde813b 0xe1400580311349 0x1d603a80348143) (w 0x13ca051c4f90ce5 0xe14021803f0166 0x29e6a48884814b 0x4606984b10021)) (q (w 0x1f1424a84470945 0x47438e87251402 0x148466d874b0f1e 0x97415a82ad054a) (w 0x20f2055c5211976 0x10b421b82e508ea 0x2ea42798047039a 0x10ec11a8073087e))) (q (q (w 0x1ac026805300ee 0x216c01f8699015b 0x94c00580431a32 0x2662057c075070a) (w 0x19cc34c84f70bde 0x25dc4a380348163 0x2bc1c1808a8167 0x24a045c385009a)) (q (w 0xc441c8c3900c2 0x22c05940af870a 0x278a045c0350712 0xd41c2800b1a32) (w 0x2ce1c2800b13be 0xc1400c80ab1385 0x2cc4ba80750116 0x28401a8bbb0162))))) (q (q (q (q (w 0x270a055c3850016 0x48c4e140b78a42 0x28bc05b83850016 0x2c0558ddf0eee) (w 0xd41c28bbb0162 0x2ae059808b0142 0x24c11080611871 0xc4026807300a6)) (q (w 0x1861c280750016 0x22c08a80ab0642 0x2942c882348117 0xe14005804300a6) (w 0x324c00589de8127 0x22e01a808b070a 0x1a641c7803f0159 0x2c02180310ce6))) (q (q (w 0xe1403a82531776 0x2154035887c8063 0x158409383850016 0x270c1c280a10032) (w 0x22c32e83890062 0x55c1c280350016 0x2c14989928063 0x22c1c280351776)) (q (w 0xe1400589c300ea 0xc605080310146 0x48463481651141 0x14c11080af008e) (w 0x2c03a804d00e6 0x2282023c031070a 0xc4023811500c2 0x47a018c3850016)))) (q (q (q (w 0x1c7c4c9806909f6 0x2eec0508ddf0ee6 0x1a5c34c809310aa 0xadc01a803104a6) (w 0x2c00c808b00ea 0x24c03088a1070a 0x94c01886970d32 0xe1403a800b006a)) (q (w 0xe1400589550b06 0x21a005c385006e 0x17c21d40318bca 0x10421d40358072) (w 0x11e04a80378072 0x26b4016885d00ba 0x1864e5800b1286 0x1ca03ac03f0875))) (q (q (w 0x21e0298a0d0f2e 0x212045c07709e5 0x44f04093812a 0x286035885c8003) (w 0x23410181651751 0x1e4028805f0096 0x21c029804d0086 0x2782046c00b10ba)) (q (w 0xad44f888330062 0x20143bc8393056e 0x6404683390d5a 0x2174026836712ba) (w 0x22c2ab8c888063 0x148c018899b09ee 0x217400080a1110a 0x2fd2018c95d0032)))))) (q (q (q (q (q (w 0x174000408d8086 0x1844a189cb0062 0xd2000c9bd0016 0xc60218095012e) (w 0x18602180911679 0x21744c080311285 0x1744e58001005e 0x4017885d1396)) (q (w 0x744f040978016 0x26b44b2861913e2 0x15c01881830ac2 0x275c017885d1286) (w 0x17400589cb13ea 0x21744de89cb012e 0x760058001005e 0x400e80611285))) (q (q (w 0xbc4e5885d00ba 0x1a52000c00b0002 0x1ac200ec0010126 0xaf400040318016) (w 0x2030c00112ee 0x269204bc0470d2a 0x264c4ef887d0952 0xc441f85b3000a)) (q (w 0x740008061012e 0x270c000800512aa 0x190200ec001000a 0x18544f140318152) (w 0xe3c499808f139e 0x14049861f007a 0x7401885b3005e 0x322a030c00b0002)))) (q (q (q (w 0x21f477f84fd0c32 0x264c18089cf13c6 0xe240028b4b0aae 0x7401885b3005e) (w 0x25e00580610002 0xe2403c839d0005 0x221a001c00b005e 0x2c4d78c4d1162)) (q (w 0x264c24d80030036 0x1403080970b76 0x7401880a90b66 0x144e1800b0002) (w 0x7400088bb0002 0x2152001c00110fe 0x298c000401b80ba 0xc602080c6803b))) (q (q (w 0xb400d40418086 0x2c0008003000a 0x746e589de80c3 0x80a00ec001000a) (w 0xfc0b2804b1752 0x1400e89928097 0x1400d401d8002 0x2c03580030002)) (q (w 0x273c6218ae4812f 0x1e42dd800d09ee 0x1a642fc86970d8a 0x2c08a8401000a) (w 0x2dfc00384ee801b 0x161441088930aae 0x1e143dd8c0d050a 0x21b41e284f70e36))))) (q (q (q (q (w 0x344a9803b129a 0x17e436280790b76 0x1a6434b83190b9a 0x2c2008005022a) (w 0x1c005801a800f 0xc002801d012e 0x1a42003c0610002 0x4003800d805e)) (q (w 0x270c005800300ba 0x8d2003c001000a 0x1b7c04580510096 0x1a5c021804d00a6) (w 0x1442a893b0d32 0x1c32e80010006 0x2c001805d0016 0x15840518a068037))) (q (q (w 0x22844d2808f0306 0x186404182530082 0x22ec4f189cf1276 0x4002801b001a) (w 0x270c00580070006 0x62c18001000a 0x12fc1be80491a85 0xe005801f0d96)) (q (w 0x3242b5853500dd 0x14d2001c0450006 0x14c0388077165e 0x275a003c0010d96) (w 0x182a006c00b0d62 0x4a00dc1ab00ca 0x1c4a140138a92 0x403c8ca513e2)))) (q (q (q (w 0x6460c8080800f 0x22a44a18885008e 0x6e000801b01a2 0x250418c809500e9) (w 0x400d88ad0b66 0x1ac053401b800e 0x64016808d135a 0x1644043401d9286)) (q (w 0x1a644a085f900fe 0x7400288ad0d2e 0x2c00080070036 0x16c3dc8016800f) (w 0xd4a00bcd630a92 0x2572003c583000e 0x26c017895b115a 0x257a003c001000e))) (q (q (w 0x13546b080670426 0x254048805f0876 0x14200dc00b0086 0xc8400d8025041a) (w 0xa012c0430122 0x1a2c01040038d96 0x1641f78a371766 0xdf400140218bca)) (q (w 0x2d416680108007 0x117401b81c70c36 0x37642cb8ee900a2 0x1b2c33884cd1166) (w 0x1a454d40118016 0x4544cd8181005b 0x1164a4895c8077 0x371c1e2868113c1)))))))) (q (q (q (q (w 0x6c0238051135a 0x3294001899b1286 0x15e43e186cb001a 0x14c03840038002) (w 0x1f0c3658a110a6a 0x12662889430af2 0x266c1a184d10059 0x4540718017135a)) (q (w 0x26b46e3803a802f 0xb634b800d1336 0x1b2c00680170022 0x12400185790f86) (w 0x4600081150712 0x15b4009801f0059 0x1b2c00180490022 0xe00085790f86))) (q (q (w 0x1c00183b30089 0xe00085790f86 0x8fc1098657019d 0x6c04a89e100a2) (w 0x250c4cd80430ba6 0xc2e68ba50092 0x42bc87c30b06 0x844f04003801a)) (q (w 0x184c44c40118002 0x4e08a84d11336 0x18a200bc00d000e 0x1d2c66d8cf30516) (w 0xdc408886e90dde 0x24c0088016803f 0x26b403d895d0686 0x1c08a8001007a)))) (q (q (w 0x21a44f040179286 0x1e6c29689ad006e 0x371c2968b488043 0xc2016c885135a) (w 0x71477a802d0072 0x266c010895d00da 0x5c44281790022 0x44a188a90086)) (q (w 0x22b40018007001a 0x15b401340118002 0x640094017834a 0x5c0498865135a) (w 0x55c02b895d0002 0x139286 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,224),(1,16174252144),(2,2040039),(3,917528),(4,136354542354496),(5,229),(6,100),(7,15348515325919053185056),(8,132505580847216),(9,9150553421901533585433),(10,123709488275657),(11,1013428127148531869),(12,12281454625),(13,1139528915842687016),(14,136349710524481),(15,649855939953379604256186999273007098404954185217414856708),(16,74961333479044393635930141),(17,126450280333342),(18,1139528915505971230),(21,16710893632),(22,5030562515434990372268137435570184),(23,1581209),(26,117110606282886),(28,1745043),(30,1745053),(31,1253509),(32,118211795673234),(33,1499315),(35,14295687208),(39,12953559214),(40,16980091054),(41,1499311),(42,123709488201929),(43,16644579358),(47,12617924741),(50,1253523),(57,1499302),(59,13356163225),(60,16912449560),(66,1286278),(68,37783101282028116576018457),(70,1499199),(73,12282208296),(76,123709285892160),(78,15436881984),(79,11806425149668885520409),(107,10330361345906179227665),(111,2535581008456939921866618655162412),(185,1040449725516628100),(194,1040437629077045423),(243,89464348029139843910148101),(282,70428415319082655842304153),(290,4612172442925433061408),(297,136901479784489),(333,34714767393885434938667962935482419152891448508460),(355,5030631862446118527668895565807657),(386,107),(394,15384863813639971528733),(411,4612140917726900461600),(450,182),(460,16711950460),(475,1966192),(528,1711436583582310429),(541,9798992004),(595,123709689569481),(616,1117002668951937109),(705,214),(764,8855486620552901754921),(778,37783101282031965873807433),(798,1121521666641133632),(842,2039990),(849,594281042108519126279021543590),(856,16711975012),(883,1040449723704688772),(911,3449113),(927,3449129),(932,563009331411771440),(945,309519165960628743625435750425),(963,2292179710789637652135441617723417),(993,16912449632),(1012,3481969),(1020,9445746397711977652305),(1074,123709488275615),(1100,84633957858851259637039129),(1110,16712081633),(1125,111225787599531549271654441),(1227,89464680084040120937947153),(1280,3416445),(1288,123709488226505),(1337,118211594494087),(1342,9335178524913900683425),(1345,123709488152735),(1365,4612100385331395133472),(1473,1711436585461653596),(1483,279801047939968294055292698649),(1489,16711950529),(1496,123709756727494),(1497,14430027923),(1512,91819959591047),(1544,127005875388551),(1569,1135033560404074557),(1573,136353871896775),(1583,16846086342),(1598,1117018059497611305),(1618,16980582625),(1620,968383331761192988),(1636,14430027871),(1727,1013428127148531847),(1759,14899929235),(1763,1117009261793714201),(1774,1139534415213011077),(1803,13577312604388730609711),(1819,13577312604388730724400),(1826,2535563671855448907461402672087084),(1899,1441255788969713689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2687977 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0xce4296808d1555 0x26b400c8013110a 0x250c02b886512ba 0x44456800102ae) (w 0x3400180070002 0x2f42001c3b70b06 0x10ec2798c5f14fa 0x1cc028803f00ee)) (q (w 0x160c000805300ca 0x2172003c85d1286 0x1e0038079003a 0x8d403b859109e5) (w 0x1a5c021800500a6 0xe1442a80010d32 0x1e00380050b06 0x3600d8ed70049))) (q (q (w 0x10ec1f783d1058d 0x35fc6df84f30966 0x15b4001865d00aa 0x10ea008c00b0002) (w 0x35fc0088dbf0052 0x2e5a008c0010ada 0x824008899b09a2 0xd9c432830f135a)) (q (w 0xadc04f83951152 0x1c08a8003001a 0x1f0c4a180190086 0x142006c0010af2) (w 0x1a8a008c01b00a6 0x1974539821d1422 0x4e00080430006 0x35c0878cc9003d)))) (q (q (q (w 0xcc20e401b80c6 0x6c419801d80fa 0x2144428335064e 0x31f415b81e71306) (w 0x2c21d89d70006 0x2ec4253801c803f 0x45d980130876 0x78418a801a803b)) (q (w 0x221400e8833132e 0x2784009801f010a 0x260c182801906e2 0x1cfc15b81e70ee2) (w 0x312c5d884a71766 0x1c7c0088c7d13ae 0x15e43e1800d0ee6 0x44a18003000e))) (q (q (w 0x2a0c45440138016 0x4e0008c4b0026 0x133401c8ddd02e5 0x22644d6401b8002) (w 0x4400989e10036 0x1f0c00687730e3e 0x6400380010af2 0x24c442400d9286)) (q (w 0x6404682450672 0x2c00189d70c32 0x385c71b8e448023 0x1dd450087e91706) (w 0x5c454809f0ee2 0x544d68763110a 0xcdc63e89830002 0x4415b87490032))))) (q (q (q (q (w 0x2c00189d70c32 0x26b470b829a8027 0x1dd401e8a010fd2 0x8404f88850ee2) (w 0x6419b8c7d1306 0x186400882b70e92 0x56005800313ae 0x1e1c30a81a50ff1)) (q (w 0x15b44d68dc7005a 0x1a400a88a910ca 0x186400880131336 0x3435286db13ae) (w 0x44a18019060a 0x1c00183890cba 0xe64000400d8016 0x4e34a800c8023))) (q (q (w 0xce42108a01001d 0x6402189a310f6 0x310c122400f8016 0x23400186190d4a) (w 0x140238093001e 0x32007c0190022 0x232a00ac00b0d62 0x28043f48b8301be)) (q (w 0x1dc43ba8975134a 0xadc30c8749013e 0x32a4279401b8006 0x8c2b680170ec6) (w 0x186419b801b1142 0x17e40208401002a 0x1a64182800f04a6 0x1400880130032)))) (q (q (q (w 0x19740008579001a 0x160c00580070006 0x2ecc02f86e6800b 0x22003c04307de) (w 0x42bc87c3194a 0x18f44eb4009800a 0xac4ae400b8016 0x3600080050af2)) (q (w 0x266c04480851109 0x13c01a80070132 0x217404e81851822 0x2c006802f1746) (w 0x1400083850086 0x2c180030012 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  intro h28 h59 h63 h64 h74 h75 h92 h108 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u60 := (R u63 (R u59 (R u57 Z3000 57) 59) 63)
  have u51 := (R u63 (R u59 (R u57 Z3010 57) 59) 63)
  have u43 := (R u63 (R u59 (R u57 Z3011 57) 59) 63)
  have u27 := (R u63 (R u59 (R u57 Z3012 57) 59) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2687977 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3877,(R u1 Z3 1),(R u1 Z3 1)⟩,Z930,Z1818,Z2693⟩,⟨⟨Z182,Z3956,Z182,Z182⟩,(R u21 Z1130 21),(R u101 Z1998 101),Z2910⟩,⟨⟨(R u74 Z503 74),(R Z4027 u51 51),(R u74 Z503 74),(R u74 Z503 74)⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),(R u37 Z2278 37),Z3339⟩,⟨⟨Z783,Z4096,Z783,Z783⟩,Z1587,(R Z2456 u64 64),Z3645⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3903,(R u1 Z39 1),(R u1 Z39 1)⟩,Z985,(R Z1868 u108 108),Z2768⟩,⟨⟨Z289,(R Z3974 u51 51),Z289,Z289⟩,Z1180,Z2031,(R u121 Z3150 121)⟩,⟨⟨(R (R (R Z616 u75 75) u92 92) u108 108),Z4044,(R (R (R Z616 u75 75) u92 92) u108 108),(R (R (R Z616 u75 75) u92 92) u108 108)⟩,Z1496,Z2341,Z3436⟩,⟨⟨Z805,Z4115,Z805,Z805⟩,Z1646,Z2537,Z3708⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3923,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1041 u92 92),Z1905,Z2802⟩,⟨⟨(R Z349 u69 69),Z3992,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1206,Z2055,(R u63 Z3231 63)⟩,⟨⟨(R Z692 u10 10),(R Z4061 u27 27),(R Z692 u10 10),(R Z692 u10 10)⟩,Z1525,Z2367,Z3512⟩,⟨⟨Z821,Z4133,Z821,Z821⟩,Z1712,Z2639,Z3762⟩⟩,⟨⟨⟨Z156,Z3940,Z156,Z156⟩,(R u21 Z1080 21),Z1957,Z2869⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4009,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,Z1228,(R (R (R Z2141 u10 10) u41 41) u58 58),(R Z3315 u127 127)⟩,⟨⟨Z747,Z4079,Z747,Z747⟩,Z1546,(R u63 Z2392 63),Z3569⟩,⟨⟨Z896,(R (R Z4151 u51 51) u60 60),Z896,Z896⟩,Z1762,Z2677,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R u65 Z19 65),(R u65 Z19 65)⟩,Z936,Z1840,Z2699⟩,⟨⟨Z186,Z3961,Z186,Z186⟩,(R u21 Z1140 21),Z2011,(R u121 Z2941 121)⟩,⟨⟨(R u74 Z507 74),(R Z4031 u60 60),(R u74 Z507 74),(R u74 Z507 74)⟩,(R (R (R Z1390 u75 75) u92 92) u123 123),(R u101 Z2310 101),Z3378⟩,⟨⟨Z787,Z4100,Z787,Z787⟩,Z1606,(R Z2460 u64 64),Z3656⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3910,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R Z1010 u28 28),(R u37 Z1879 37),Z2777⟩,⟨⟨Z293,(R Z3978 u60 60),Z293,Z293⟩,Z1190,Z2043,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z643 u5 5),Z4048,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1504,Z2345,Z3454⟩,⟨⟨Z809,Z4119,Z809,Z809⟩,(R Z1654 u92 92),(R (R Z2562 u49 49) u58 58),Z3715⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3927,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1909 37),(R u63 Z2815 63)⟩,⟨⟨Z372,Z3996,Z372,Z372⟩,Z1216,Z2060,Z3303⟩,⟨⟨(R Z697 u10 10),Z4066,(R Z697 u10 10),(R Z697 u10 10)⟩,Z1532,Z2371,Z3519⟩,⟨⟨Z825,Z4137,Z825,Z825⟩,Z1729,(R Z2645 u123 123),Z3778⟩⟩,⟨⟨⟨Z161,Z3944,Z161,Z161⟩,(R u21 Z1085 21),(R u37 Z1961 37),(R Z2883 u64 64)⟩,⟨⟨(R u74 Z488 74),Z4013,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1232,(R (R Z2164 u108 108) u122 122),Z3321⟩,⟨⟨Z766,(R Z4083 u43 43),Z766,Z766⟩,Z1556,Z2412,Z3602⟩,⟨⟨Z901,(R Z4156 u60 60),Z901,Z901⟩,Z1796,Z2681,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,Z1847,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z247,(R Z3965 u27 27),Z247,Z247⟩,(R u85 Z1158 85),Z2020,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z517,Z4036,Z517,Z517⟩,(R u21 Z1455 21),(R u101 Z2320 101),Z3394⟩,⟨⟨Z791,Z4106,Z791,Z791⟩,(R (R Z1629 u28 28) u64 64),Z2471,Z3663⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3914,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R Z1015 u28 28),(R u101 Z1891 101),Z2792⟩,⟨⟨(R Z326 u5 5),Z3983,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1196,Z2047,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z650,(R Z4053 u27 27),Z650,Z650⟩,Z1512,Z2354,Z3467⟩,⟨⟨Z813,(R Z4124 u43 43),Z813,Z813⟩,(R Z1658 u92 92),Z2579,Z3747⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3931,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1066 85),(R u101 Z1932 101),Z2839⟩,⟨⟨Z401,Z4000,Z401,Z401⟩,Z1220,(R u121 Z2100 121),Z3307⟩,⟨⟨(R u74 Z710 74),Z4070,(R u74 Z710 74),(R u74 Z710 74)⟩,Z1538,Z2375,Z3525⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4142,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1751,Z2660,Z3795⟩⟩,⟨⟨⟨Z174,Z3948,Z174,Z174⟩,(R u85 Z1107 85),(R u37 Z1974 37),Z2897⟩,⟨⟨(R u74 Z495 74),Z4019,(R u74 Z495 74),(R u74 Z495 74)⟩,(R u121 Z1274 121),(R (R (R Z2220 u75 75) u108 108) u123 123),Z3326⟩,⟨⟨(R Z773 u75 75),Z4087,(R Z773 u75 75),(R Z773 u75 75)⟩,(R u63 Z1563 63),Z2421,Z3615⟩,⟨⟨Z921,(R Z4162 u60 60),Z921,Z921⟩,Z1800,Z2685,Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3898,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z980,Z1860,Z2764⟩,⟨⟨Z284,Z3970,Z284,Z284⟩,(R u85 Z1168 85),Z2026,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨(R (R Z588 u10 10) u28 28),(R Z4040 u43 43),(R (R Z588 u10 10) u28 28),(R (R Z588 u10 10) u28 28)⟩,(R u85 Z1481 85),Z2332,Z3430⟩,⟨⟨Z795,Z4110,Z795,Z795⟩,Z1634,Z2485,Z3670⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3919,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1037 u92 92),(R u101 Z1896 101),Z2796⟩,⟨⟨Z334,Z3987,Z334,Z334⟩,Z1201,Z2051,(R Z3206 u122 122)⟩,⟨⟨(R Z666 u69 69),(R Z4057 u27 27),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1516,Z2361,Z3501⟩,⟨⟨Z817,(R Z4128 u43 43),Z817,Z817⟩,(R u101 (R u65 Z1692 65) 101),(R Z2591 u122 122),Z3758⟩⟩,⟨⟨⟨Z150,Z3935,Z150,Z150⟩,Z1076,(R u101 Z1936 101),(R Z2856 u127 127)⟩,⟨⟨Z405,(R Z4004 u51 51),Z405,Z405⟩,Z1224,Z2117,(R Z3311 u127 127)⟩,⟨⟨Z725,Z4074,Z725,Z725⟩,Z1542,(R u63 Z2385 63),Z3563⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4146,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1757,(R (R Z2672 u51 51) u60 60),Z3816⟩⟩,⟨⟨⟨Z178,Z3952,Z178,Z178⟩,(R u85 Z1111 85),(R u101 Z1988 101),Z2906⟩,⟨⟨(R u74 Z499 74),Z4023,(R u74 Z499 74),(R u74 Z499 74)⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2236,Z3333⟩,⟨⟨Z778,Z4092,Z778,Z778⟩,Z1580,Z2435,Z3619⟩,⟨Z925,Z1811,Z2689,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,(R u1 Z5 1),(R u1 Z5 1)⟩,Z932,Z1819,Z2694⟩,⟨⟨Z183,Z3957,Z183,Z183⟩,(R u21 Z1131 21),(R u101 Z1999 101),Z2911⟩,⟨⟨(R u74 Z504 74),Z4028,(R u74 Z504 74),(R u74 Z504 74)⟩,(R (R Z1336 u92 92) u122 122),(R u37 Z2285 37),Z3351⟩,⟨⟨Z784,(R Z4097 u60 60),Z784,Z784⟩,Z1591,Z2457,Z3649⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3906,(R u1 Z42 1),(R u1 Z42 1)⟩,Z989,(R Z1869 u108 108),Z2770⟩,⟨⟨Z290,Z3975,Z290,Z290⟩,Z1182,Z2034,(R Z3155 u127 127)⟩,⟨⟨Z618,Z4045,Z618,Z618⟩,Z1500,Z2342,Z3437⟩,⟨⟨Z806,Z4116,Z806,Z806⟩,Z1648,Z2541,Z3710⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3924 u27 27),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1044 21),(R u37 Z1906 37),Z2803⟩,⟨⟨(R Z352 u69 69),Z3993,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1213,Z2056,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R Z693 u10 10),(R (R Z4062 u27 27) u60 60),(R Z693 u10 10),(R Z693 u10 10)⟩,Z1527,Z2368,Z3514⟩,⟨⟨Z822,(R Z4134 u51 51),Z822,Z822⟩,Z1724,(R Z2641 u123 123),Z3763⟩⟩,⟨⟨⟨Z158,Z3941,Z158,Z158⟩,(R u21 Z1081 21),Z1958,Z2875⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4010,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,Z1229,(R (R (R Z2142 u10 10) u41 41) u58 58),Z3317⟩,⟨⟨Z748,Z4080,Z748,Z748⟩,Z1547,(R u63 Z2402 63),Z3570⟩,⟨⟨Z897,(R Z4152 u51 51),Z897,Z897⟩,Z1763,Z2678,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z962 u27 27) u51 51),Z1842,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z187,Z3962,Z187,Z187⟩,(R u21 Z1142 21),Z2016,(R u121 Z2942 121)⟩,⟨⟨(R u74 Z509 74),Z4032,(R u74 Z509 74),(R u74 Z509 74)⟩,(R (R (R Z1391 u75 75) u92 92) u123 123),(R u101 Z2313 101),Z3380⟩,⟨⟨Z788,Z4103,Z788,Z788⟩,Z1608,(R Z2461 u64 64),Z3658⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3911 u51 51),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1011 u28 28),(R u37 (R Z1888 u5 5) 37),Z2778⟩,⟨⟨(R Z298 u69 69),Z3979,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1191,Z2044,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z645,(R Z4050 u27 27),Z645,Z645⟩,Z1506,Z2346,Z3456⟩,⟨⟨Z810,Z4120,Z810,Z810⟩,(R Z1655 u92 92),(R (R Z2563 u49 49) u58 58),Z3733⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3928,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1060 85),(R u37 Z1910 37),(R u63 Z2826 63)⟩,⟨⟨Z378,(R Z3997 u43 43),Z378,Z378⟩,Z1217,Z2061,Z3304⟩,⟨⟨(R u74 Z703 74),Z4067,(R u74 Z703 74),(R u74 Z703 74)⟩,Z1533,Z2372,Z3521⟩,⟨⟨Z826,(R Z4138 u60 60),Z826,Z826⟩,Z1737,(R Z2646 u123 123),Z3780⟩⟩,⟨⟨⟨Z164,(R Z3945 u27 27),Z164,Z164⟩,(R u85 Z1103 85),(R u37 Z1962 37),(R Z2884 u64 64)⟩,⟨⟨(R u74 Z489 74),Z4014,(R u74 Z489 74),(R u74 Z489 74)⟩,(R u121 Z1265 121),Z2207,Z3322⟩,⟨⟨Z770,(R Z4084 u43 43),Z770,Z770⟩,(R u63 Z1557 63),Z2413,Z3608⟩,⟨⟨Z903,(R Z4157 u60 60),Z903,Z903⟩,Z1797,Z2682,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3895,(R u65 Z27 65),(R u65 Z27 65)⟩,Z971,Z1851,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z258,Z3966,Z258,Z258⟩,(R u85 Z1159 85),Z2022,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R (R Z538 u27 27) u43 43),Z4037,(R (R Z538 u27 27) u43 43),(R (R Z538 u27 27) u43 43)⟩,(R u21 Z1461 21),Z2325,Z3395⟩,⟨⟨Z792,(R Z4107 u51 51),Z792,Z792⟩,(R Z1630 u64 64),(R Z2482 u108 108),Z3665⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z3915 u60 60),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1019,(R u101 Z1892 101),Z2793⟩,⟨⟨Z331,Z3984,Z331,Z331⟩,Z1197,Z2048,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z651,(R Z4054 u27 27),Z651,Z651⟩,Z1513,Z2356,Z3491⟩,⟨⟨Z814,(R Z4125 u43 43),Z814,Z814⟩,Z1659,Z2583,Z3749⟩⟩,⟨⟨⟨Z141,Z3932,Z141,Z141⟩,(R u85 Z1068 85),(R u101 Z1933 101),Z2842⟩,⟨⟨Z402,Z4001,Z402,Z402⟩,Z1221,(R u121 Z2102 121),Z3308⟩,⟨⟨Z717,Z4071,Z717,Z717⟩,Z1539,Z2377,Z3545⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4143,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1752,Z2663,Z3800⟩⟩,⟨⟨⟨Z175,Z3949,Z175,Z175⟩,(R u85 Z1108 85),(R u101 Z1985 101),Z2899⟩,⟨⟨(R u74 Z496 74),Z4020,(R u74 Z496 74),(R u74 Z496 74)⟩,(R u121 Z1277 121),(R (R (R Z2221 u75 75) u108 108) u123 123),Z3327⟩,⟨⟨Z774,Z4088,Z774,Z774⟩,(R u63 Z1569 63),Z2426,Z3616⟩,⟨⟨Z922,Z4163,Z922,Z922⟩,Z1801,Z2686,Z3861⟩⟩⟩,⟨⟨⟨⟨Z35,Z3900,Z35,Z35⟩,Z981,(R Z1865 u108 108),Z2765⟩,⟨⟨Z285,(R Z3971 u43 43),Z285,Z285⟩,(R u85 Z1169 85),Z2028,(R (R (R Z3103 u92 92) u108 108) u123 123)⟩,⟨⟨(R (R Z589 u10 10) u28 28),Z4041,(R (R Z589 u10 10) u28 28),(R (R Z589 u10 10) u28 28)⟩,(R u85 Z1482 85),Z2333,Z3432⟩,⟨⟨Z796,(R Z4111 u60 60),Z796,Z796⟩,Z1635,(R Z2486 u108 108),Z3689⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3920,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1038,(R u101 Z1898 101),Z2797⟩,⟨⟨Z335,Z3988,Z335,Z335⟩,Z1202,Z2052,(R Z3207 u122 122)⟩,⟨⟨(R Z669 u69 69),(R (R Z4058 u27 27) u51 51),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1517,Z2362,Z3506⟩,⟨⟨Z818,(R Z4129 u43 43),Z818,Z818⟩,(R u101 (R u65 Z1698 65) 101),(R Z2592 u122 122),Z3759⟩⟩,⟨⟨⟨Z151,Z3936,Z151,Z151⟩,(R u21 Z1077 21),(R u101 Z1937 101),(R Z2858 u127 127)⟩,⟨⟨Z406,Z4006,Z406,Z406⟩,Z1225,(R (R Z2138 u41 41) u58 58),(R Z3312 u127 127)⟩,⟨⟨Z730,Z4075,Z730,Z730⟩,Z1543,Z2386,Z3564⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4148 u51 51),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1758,Z2674,Z3820⟩⟩,⟨⟨⟨Z179,Z3953,Z179,Z179⟩,(R u85 Z1112 85),(R u101 Z1995 101),Z2907⟩,⟨⟨(R u74 Z500 74),(R Z4024 u43 43),(R u74 Z500 74),(R u74 Z500 74)⟩,(R (R (R (R Z1311 u10 10) u25 25) u28 28) u58 58),Z2238,Z3334⟩,⟨⟨Z780,Z4093,Z780,Z780⟩,Z1582,Z2437,Z3620⟩,⟨Z927,Z1813,Z2690,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3879,(R u1 Z7 1),(R u1 Z7 1)⟩,Z933,Z1837,Z2695⟩,⟨⟨Z184,(R Z3958 u60 60),Z184,Z184⟩,(R u21 Z1132 21),(R u101 Z2000 101),(R u121 Z2939 121)⟩,⟨⟨(R u74 Z505 74),Z4029,(R u74 Z505 74),(R u74 Z505 74)⟩,Z1378,(R (R Z2299 u41 41) u61 61),Z3357⟩,⟨⟨Z785,(R Z4098 u60 60),Z785,Z785⟩,Z1596,(R Z2458 u64 64),Z3653⟩⟩,⟨⟨⟨(R Z61 u10 10),(R Z3908 u43 43),(R Z61 u10 10),(R Z61 u10 10)⟩,Z1001,(R Z1870 u108 108),Z2771⟩,⟨⟨Z291,Z3976,Z291,Z291⟩,Z1187,Z2035,Z3158⟩,⟨⟨Z621,Z4046,Z621,Z621⟩,Z1501,Z2343,Z3439⟩,⟨⟨Z807,(R Z4117 u51 51),Z807,Z807⟩,Z1652,Z2553,Z3712⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3925,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1046 21),(R u37 Z1907 37),Z2806⟩,⟨⟨Z353,Z3994,Z353,Z353⟩,Z1214,Z2057,Z3301⟩,⟨⟨(R Z694 u10 10),(R Z4063 u27 27),(R Z694 u10 10),(R Z694 u10 10)⟩,Z1529,Z2369,Z3515⟩,⟨⟨Z823,Z4135,Z823,Z823⟩,Z1726,(R Z2642 u123 123),Z3764⟩⟩,⟨⟨⟨Z159,Z3942,Z159,Z159⟩,(R u21 Z1082 21),(R u37 Z1959 37),(R Z2880 u64 64)⟩,⟨⟨(R u65 Z450 65),(R Z4011 u60 60),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1230,(R (R Z2143 u10 10) u58 58),Z3318⟩,⟨⟨Z760,Z4081,Z760,Z760⟩,Z1551,(R Z2404 u43 43),Z3591⟩,⟨⟨Z898,Z4154,Z898,Z898⟩,Z1765,Z2679,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3884,(R u65 Z22 65),(R u65 Z22 65)⟩,Z967,Z1843,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z190,Z3963,Z190,Z190⟩,(R u85 Z1156 85),Z2017,(R u121 Z2943 121)⟩,⟨⟨(R u74 Z510 74),(R Z4034 u27 27),(R u74 Z510 74),(R u74 Z510 74)⟩,(R (R (R Z1392 u75 75) u92 92) u123 123),(R u101 Z2316 101),Z3384⟩,⟨⟨Z789,(R Z4104 u43 43),Z789,Z789⟩,(R Z1627 u28 28),Z2464,Z3660⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3912,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1013 u28 28),(R u101 Z1889 101),Z2790⟩,⟨⟨Z300,Z3981,Z300,Z300⟩,Z1193,Z2045,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z647,(R Z4051 u27 27),Z647,Z647⟩,Z1507,Z2348,Z3458⟩,⟨⟨Z811,(R Z4121 u60 60),Z811,Z811⟩,Z1656,(R (R Z2565 u49 49) u58 58),Z3742⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3929,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1062 85),(R u37 Z1912 37),(R Z2829 u51 51)⟩,⟨⟨Z379,(R Z3998 u43 43),Z379,Z379⟩,Z1218,(R u121 Z2093 121),Z3305⟩,⟨⟨Z705,Z4068,Z705,Z705⟩,Z1536,Z2373,Z3522⟩,⟨⟨Z827,Z4139,Z827,Z827⟩,Z1749,Z2647,Z3782⟩⟩,⟨⟨⟨Z172,Z3946,Z172,Z172⟩,(R u85 Z1104 85),(R u37 Z1969 37),(R Z2885 u64 64)⟩,⟨⟨(R u74 Z491 74),Z4017,(R u74 Z491 74),(R u74 Z491 74)⟩,(R u121 Z1268 121),(R (R Z2217 u108 108) u123 123),Z3323⟩,⟨⟨(R Z771 u75 75),Z4085,(R Z771 u75 75),(R Z771 u75 75)⟩,Z1561,Z2415,Z3613⟩,⟨⟨Z906,Z4158,Z906,Z906⟩,Z1798,Z2683,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3896,(R u65 Z31 65),(R u65 Z31 65)⟩,Z972,Z1854,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z270 u5 5),Z3968,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1166 85),Z2023,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z565,Z4038,Z565,Z565⟩,(R (R Z1470 u25 25) u61 61),Z2329,Z3427⟩,⟨⟨Z793,Z4108,Z793,Z793⟩,(R (R Z1631 u28 28) u64 64),(R Z2483 u108 108),Z3666⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3916,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1025,(R u101 Z1894 101),Z2794⟩,⟨⟨Z332,(R Z3985 u27 27),Z332,Z332⟩,Z1199,Z2049,Z3186⟩,⟨⟨Z654,(R (R Z4055 u27 27) u43 43),Z654,Z654⟩,Z1514,Z2358,Z3495⟩,⟨⟨Z815,(R (R Z4126 u43 43) u51 51),Z815,Z815⟩,(R u37 (R u1 Z1666 1) 37),(R Z2588 u122 122),Z3752⟩⟩,⟨⟨⟨Z146,(R Z3933 u51 51),Z146,Z146⟩,(R u85 Z1069 85),(R u101 Z1934 101),Z2851⟩,⟨⟨Z403,Z4002,Z403,Z403⟩,Z1222,(R u121 Z2106 121),Z3309⟩,⟨⟨Z721,(R Z4072 u51 51),Z721,Z721⟩,Z1540,Z2379,Z3546⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4144,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1754,Z2666,Z3810⟩⟩,⟨⟨⟨Z176,Z3950,Z176,Z176⟩,(R u85 Z1109 85),(R u101 Z1986 101),Z2900⟩,⟨⟨(R u74 Z497 74),Z4021,(R u74 Z497 74),(R u74 Z497 74)⟩,(R u121 Z1280 121),(R (R Z2222 u75 75) u123 123),Z3328⟩,⟨⟨(R Z775 u75 75),(R Z4089 u51 51),(R Z775 u75 75),(R Z775 u75 75)⟩,(R u63 Z1573 63),(R Z2429 u127 127),Z3617⟩,⟨⟨Z923,(R Z4165 u60 60),Z923,Z923⟩,Z1808,Z2687,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3901,(R u1 Z36 1),(R u1 Z36 1)⟩,Z982,(R Z1866 u108 108),Z2766⟩,⟨⟨Z287,Z3972,Z287,Z287⟩,(R u85 Z1170 85),Z2029,(R u121 Z3137 121)⟩,⟨⟨(R Z590 u28 28),Z4042,(R Z590 u28 28),(R Z590 u28 28)⟩,(R u85 Z1487 85),Z2335,Z3433⟩,⟨⟨Z797,Z4112,Z797,Z797⟩,Z1636,(R Z2487 u108 108),Z3694⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3921,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1039 u92 92),(R u101 Z1901 101),Z2798⟩,⟨⟨Z343,Z3990,Z343,Z343⟩,Z1203,Z2053,(R Z3209 u122 122)⟩,⟨⟨(R Z670 u69 69),(R Z4059 u27 27),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1518,Z2365,Z3509⟩,⟨⟨Z819,(R (R Z4130 u43 43) u60 60),Z819,Z819⟩,(R u101 (R u65 Z1703 65) 101),(R Z2593 u122 122),Z3760⟩⟩,⟨⟨⟨Z152,(R Z3937 u60 60),Z152,Z152⟩,(R u21 Z1078 21),(R u101 Z1938 101),Z2859⟩,⟨⟨(R u1 Z417 1),Z4007,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1226,(R (R Z2139 u10 10) u41 41),(R Z3313 u127 127)⟩,⟨⟨Z731,(R Z4076 u60 60),Z731,Z731⟩,Z1544,(R u63 Z2390 63),Z3566⟩,⟨⟨Z883,(R Z4149 u51 51),Z883,Z883⟩,Z1760,Z2675,Z3823⟩⟩,⟨⟨⟨Z180,(R Z3954 u51 51),Z180,Z180⟩,Z1128,(R u101 Z1996 101),Z2908⟩,⟨⟨(R u74 Z501 74),Z4025,(R u74 Z501 74),(R u74 Z501 74)⟩,(R (R (R (R Z1312 u10 10) u25 25) u28 28) u58 58),Z2241,Z3335⟩,⟨⟨Z781,Z4094,Z781,Z781⟩,Z1584,Z2439,Z3635⟩,⟨Z928,Z1814,Z2691,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3880,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z934,Z1839,Z2696⟩,⟨⟨Z185,Z3959,Z185,Z185⟩,(R u21 Z1133 21),Z2009,(R u121 Z2940 121)⟩,⟨⟨(R u74 Z506 74),Z4030,(R u74 Z506 74),(R u74 Z506 74)⟩,(R (R Z1389 u92 92) u123 123),(R u101 Z2304 101),Z3372⟩,⟨⟨Z786,Z4099,Z786,Z786⟩,(R Z1603 u127 127),(R Z2459 u64 64),Z3654⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3909,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1005,(R u37 Z1873 37),Z2776⟩,⟨⟨Z292,Z3977,Z292,Z292⟩,Z1189,Z2042,Z3178⟩,⟨⟨Z622,(R Z4047 u60 60),Z622,Z622⟩,Z1503,Z2344,Z3445⟩,⟨⟨Z808,Z4118,Z808,Z808⟩,(R Z1653 u92 92),Z2560,Z3713⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3926,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1052 21),(R u37 Z1908 37),(R u63 Z2814 63)⟩,⟨⟨Z365,Z3995,Z365,Z365⟩,Z1215,Z2058,Z3302⟩,⟨⟨Z695,Z4065,Z695,Z695⟩,Z1530,Z2370,Z3517⟩,⟨⟨Z824,Z4136,Z824,Z824⟩,Z1728,(R Z2644 u123 123),Z3776⟩⟩,⟨⟨⟨Z160,Z3943,Z160,Z160⟩,(R u21 Z1084 21),(R u37 Z1960 37),(R Z2881 u64 64)⟩,⟨⟨(R u74 Z486 74),(R Z4012 u60 60),(R u74 Z486 74),(R u74 Z486 74)⟩,Z1231,(R u74 Z2161 74),Z3319⟩,⟨⟨Z764,Z4082,Z764,Z764⟩,Z1553,Z2409,Z3598⟩,⟨⟨Z899,Z4155,Z899,Z899⟩,(R (R Z1791 u43 43) u51 51),Z2680,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3885,(R u65 Z23 65),(R u65 Z23 65)⟩,Z969,Z1844,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z191,Z3964,Z191,Z191⟩,(R u85 Z1157 85),Z2019,(R u121 Z2944 121)⟩,⟨⟨Z513,Z4035,Z513,Z513⟩,(R (R Z1393 u75 75) u123 123),(R u101 Z2317 101),Z3388⟩,⟨⟨Z790,Z4105,Z790,Z790⟩,(R (R Z1628 u28 28) u64 64),Z2465,Z3661⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3913,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1014 u28 28),(R u101 Z1890 101),Z2791⟩,⟨⟨(R Z323 u5 5),Z3982,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1195,Z2046,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z648,(R Z4052 u27 27),Z648,Z648⟩,Z1511,Z2353,Z3460⟩,⟨⟨Z812,Z4122,Z812,Z812⟩,(R Z1657 u92 92),(R Z2567 u58 58),Z3746⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3930 u43 43),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1064 85),(R u37 Z1913 37),Z2838⟩,⟨⟨Z400,Z3999,Z400,Z400⟩,Z1219,(R u121 Z2096 121),Z3306⟩,⟨⟨(R u74 Z709 74),(R Z4069 u43 43),(R u74 Z709 74),(R u74 Z709 74)⟩,Z1537,Z2374,Z3524⟩,⟨⟨Z830,(R Z4141 u51 51),Z830,Z830⟩,Z1750,Z2659,Z3783⟩⟩,⟨⟨⟨Z173,Z3947,Z173,Z173⟩,(R u85 Z1106 85),(R u37 Z1970 37),Z2887⟩,⟨⟨(R u74 Z492 74),(R Z4018 u27 27),(R u74 Z492 74),(R u74 Z492 74)⟩,(R u121 Z1271 121),(R (R (R Z2219 u75 75) u108 108) u123 123),Z3325⟩,⟨⟨(R Z772 u75 75),Z4086,(R Z772 u75 75),(R Z772 u75 75)⟩,(R u63 Z1562 63),Z2417,Z3614⟩,⟨⟨Z920,Z4159,Z920,Z920⟩,Z1799,Z2684,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3897,(R u65 Z32 65),(R u65 Z32 65)⟩,Z979,Z1856,Z2753⟩,⟨⟨(R Z272 u5 5),Z3969,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1167 85),Z2025,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨(R (R Z586 u10 10) u28 28),Z4039,(R (R Z586 u10 10) u28 28),(R (R Z586 u10 10) u28 28)⟩,(R u85 Z1475 85),Z2330,Z3428⟩,⟨⟨Z794,Z4109,Z794,Z794⟩,(R (R Z1632 u28 28) u64 64),(R Z2484 u108 108),Z3668⟩⟩,⟨⟨⟨Z88,Z3918,Z88,Z88⟩,(R Z1036 u92 92),(R u101 Z1895 101),Z2795⟩,⟨⟨Z333,(R Z3986 u27 27),Z333,Z333⟩,Z1200,Z2050,(R Z3205 u122 122)⟩,⟨⟨Z656,(R Z4056 u27 27),Z656,Z656⟩,Z1515,Z2359,Z3500⟩,⟨⟨Z816,(R Z4127 u43 43),Z816,Z816⟩,(R u37 (R u1 Z1672 1) 37),(R Z2589 u122 122),Z3756⟩⟩,⟨⟨⟨Z149,Z3934,Z149,Z149⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1935 101),(R Z2853 u127 127)⟩,⟨⟨Z404,(R Z4003 u51 51),Z404,Z404⟩,Z1223,(R u121 Z2109 121),Z3310⟩,⟨⟨Z724,Z4073,Z724,Z724⟩,Z1541,Z2382,Z3547⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4145 u60 60),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1755,(R (R Z2668 u51 51) u60 60),Z3813⟩⟩,⟨⟨⟨Z177,(R Z3951 u43 43),Z177,Z177⟩,(R u85 Z1110 85),(R u101 Z1987 101),Z2902⟩,⟨⟨(R u74 Z498 74),Z4022,(R u74 Z498 74),(R u74 Z498 74)⟩,Z1288,Z2234,Z3331⟩,⟨⟨Z777,(R Z4090 u51 51),Z777,Z777⟩,(R Z1574 u27 27),(R Z2432 u127 127),Z3618⟩,⟨Z924,Z1809,Z2688,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3902 u27 27),(R u1 Z38 1),(R u1 Z38 1)⟩,Z983,Z1867,Z2767⟩,⟨⟨Z288,Z3973,Z288,Z288⟩,(R u85 Z1171 85),Z2030,(R u121 Z3138 121)⟩,⟨⟨(R (R Z591 u10 10) u28 28),(R Z4043 u51 51),(R (R Z591 u10 10) u28 28),(R (R Z591 u10 10) u28 28)⟩,(R u85 Z1488 85),Z2340,Z3434⟩,⟨⟨Z804,(R Z4114 u43 43),Z804,Z804⟩,Z1642,(R u121 Z2516 121),Z3707⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3922,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1040 u92 92),(R u101 (R Z1904 u69 69) 101),Z2799⟩,⟨⟨(R Z347 u69 69),Z3991,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1205,Z2054,(R Z3210 u122 122)⟩,⟨⟨Z671,(R Z4060 u27 27),Z671,Z671⟩,Z1519,Z2366,Z3510⟩,⟨⟨Z820,(R Z4131 u43 43),Z820,Z820⟩,(R u101 (R u65 Z1704 65) 101),Z2630,Z3761⟩⟩,⟨⟨⟨Z155,Z3938,Z155,Z155⟩,(R u21 Z1079 21),(R u101 Z1941 101),Z2863⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4008,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,Z1227,(R (R (R Z2140 u10 10) u41 41) u58 58),(R Z3314 u127 127)⟩,⟨⟨Z736,Z4077,Z736,Z736⟩,Z1545,Z2391,Z3568⟩,⟨⟨Z894,(R Z4150 u51 51),Z894,Z894⟩,Z1761,Z2676,Z3824⟩⟩,⟨⟨⟨Z181,Z3955,Z181,Z181⟩,Z1129,(R u101 Z1997 101),Z2909⟩,⟨⟨(R u74 Z502 74),Z4026,(R u74 Z502 74),(R u74 Z502 74)⟩,(R (R (R Z1313 u10 10) u25 25) u58 58),Z2276,Z3337⟩,⟨⟨Z782,Z4095,Z782,Z782⟩,Z1585,Z2444,Z3644⟩,⟨Z929,Z1817,Z2692,Z3876⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
