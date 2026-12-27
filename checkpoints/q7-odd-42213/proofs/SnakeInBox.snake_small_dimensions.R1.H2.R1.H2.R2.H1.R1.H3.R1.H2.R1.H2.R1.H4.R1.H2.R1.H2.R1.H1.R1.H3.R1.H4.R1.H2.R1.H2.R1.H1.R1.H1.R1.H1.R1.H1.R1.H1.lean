import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2678450 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109961766567966) (lf 57349) (lf 57349)) (lf 10847144907794660253702) (lf 7315529805) (lf 16577650871)) (node (node (lf 110511187370117) (lf 125359358771296) (lf 110511187370117) (lf 110511187370117)) (lf 12819226791) (lf 120960574963908) (lf 3522833)) (node (lf 117108525703317) (lf 35737953558569) (lf 139103322218653) (lf 3326269)) (node (lf 120407194837147) (lf 1581121) (lf 66527500754985) (lf 3391859))) (node (node (node (lf 78582687194285503361908741) (lf 1376296) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 89464347826474012186542088) (lf 6376005711) (lf 16980598971)) (node (lf 25840603766799) (lf 797232803100295312) (lf 1108007568553951382) (lf 3522845)) (node (lf 47830836387863) (lf 8254890043) (lf 123710025097375) (lf 3490121)) (node (lf 1302559) (lf 55531042021381) (lf 1117020816129196200) (lf 3383707))) (node (node (node (lf 2617434119) (lf 117659958689846) (lf 2617434119) (lf 2617434119)) (lf 12483674284) (lf 53331750395977) (lf 8255299679)) (node (lf 936845489248256136) (lf 33538661720085) (lf 66526426865689) (lf 3309863)) (node (lf 100615582834823) (lf 68723570745373) (lf 57731139018789) (lf 3473751)) (node (lf 53328528777241) (lf 56630687883271) (lf 1007715) (lf 138548129792016))) (node (node (node (lf 40133315338245) (lf 125357748158536) (lf 40133315338245) (lf 40133315338245)) (lf 12684992653) (lf 6107586579) (lf 3260675)) (node (lf 46731190509587) (lf 34638307581975) (lf 68725987057693) (lf 3375413)) (node (lf 84628054252196339615170568) (lf 139100905906333) (lf 56631493189671) (lf 3424613)) (node (lf 99517145063557) (lf 99135754527527676485861384) (lf 1126035161941164210) (lf 92369446043676)))) (node (node (node (node (lf 1106053) (lf 126454441230366) (lf 1106053) (lf 1106053)) (lf 127005875314855) (lf 7315628109) (lf 16712122600)) (node (node (lf 7379454313395251101828) (lf 138553498501216) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040583343) (lf 120960574849172) (lf 3211543)) (node (lf 99516339626117) (lf 66524279136281) (lf 53332690034775) (lf 3178821)) (node (lf 51131384569883) (lf 106115624304816) (lf 57731139051561) (lf 3252619))) (node (node (node (lf 13221568645) (lf 109963242962996) (lf 13221568645) (lf 13221568645)) (lf 792726454291169416) (lf 7449862223) (lf 8389369917)) (node (lf 87420906365063) (lf 3557187603) (lf 53332287348821) (lf 3178785)) (node (lf 47830836371475) (lf 94905178124558541550665754) (lf 6510321697) (lf 3260747)) (node (lf 855771350710796430) (lf 125908377215173) (lf 1639378441399271468) (lf 83572547584016))) (node (node (node (lf 11208302727) (lf 1490998) (lf 11208302727) (lf 11208302727)) (lf 7315267629) (lf 123709085573321) (lf 1024121)) (node (lf 3422724115) (lf 93091568007182266614972436) (lf 6376087635) (lf 3457321)) (node (lf 118209782145171) (lf 106115557187741) (lf 107598678058756990325784612) (lf 3391835)) (node (lf 1351717) (lf 127008023109831) (lf 679987) (lf 98966247473176))) (node (node (node (lf 40133852274697) (lf 138551887888456) (lf 40133852274697) (lf 40133852274697)) (lf 3288719399) (lf 14698602707) (lf 3375365)) (node (lf 29138736029701) (lf 11437260579666835849238) (lf 105181121531399715726917660) (lf 3522869)) (node (lf 84122707067016) (lf 4228309039) (lf 13208337187768711561254) (lf 3359079)) (node (lf 810742502202318980) (lf 936859236700815496) (lf 8121131061) (lf 109961632350236)))) (node (node (node (node (lf 1089541) (lf 98967321215016) (lf 1089541) (lf 1089541)) (lf 1035923583082487942) (lf 15906513101) (lf 2056315)) (node (node (lf 24740957888517) (lf 138553766936676) (lf 24740957888517) (lf 24740957888517)) (lf 26941055115281) (lf 12617996333166656897094) (lf 3473689)) (node (lf 7822230220957885309074) (lf 66524279119913) (lf 52232909938719) (lf 3342661)) (node (lf 85835946946058649289785356) (lf 12953551024) (lf 136904835915977) (lf 3473785))) (node (node (node (lf 11074183301) (lf 125356405981236) (lf 11074183301) (lf 11074183301)) (lf 1044931881915941000) (lf 14966972615) (lf 139105000063164)) (node (lf 113810124972175) (lf 12282405043) (lf 53332287348809) (lf 3178789)) (node (lf 47832446984199) (lf 35738222026805) (lf 15101313232) (lf 3375445)) (node (lf 18144022470673) (lf 954875284611965060) (lf 138554371571884) (lf 100065222246416))) (node (node (node (lf 11208417415) (lf 123158187999296) (lf 11208417415) (lf 11208417415)) (lf 7315365933) (lf 123709085524113) (lf 991297)) (node (lf 10134659219) (lf 103366241173652) (lf 1810525) (lf 3244331)) (node (lf 7895918115861830975622) (lf 106115557138605) (lf 128108474179749) (lf 3318163)) (node (lf 55528894308389) (lf 1646665) (lf 2023635) (lf 116558433779736))) (node (node (node (lf 79791760533807327459983364) (lf 126458065109076) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3154436111) (lf 51132995510293) (lf 3547567)) (node (lf 46731190509573) (lf 1107989974220161174) (lf 123709890977949) (lf 3473719)) (node (lf 10268868744) (lf 106115691405495) (lf 9076870068535266394278) (lf 3506535)) (node (lf 30239724216359) (lf 745551) (lf 7852564565) (lf 126454307012636)))) (node (node (node (node (lf 4630618117) (lf 116559507521576) (lf 4630618117) (lf 4630618117)) (lf 26940786663433) (lf 15906611405) (lf 1007707)) (node (node (lf 918828891648401540) (lf 2031736) (lf 918828891648401540) (lf 918828891648401540)) (lf 106114751783057) (lf 12617996332616565440534) (lf 3375389)) (node (lf 30238247673875) (lf 66524279021593) (lf 123710025195735) (lf 3342663)) (node (lf 85837127663781805736230924) (lf 55531042054213) (lf 128108474212521) (lf 3219847))) (node (node (node (lf 1105927) (lf 138550545711156) (lf 1105927) (lf 1105927)) (lf 163831125229612) (lf 16040714383) (lf 1007679)) (node (lf 82209907429036952849072140) (lf 12282388627) (lf 48934106505241) (lf 3326245)) (node (lf 100615582834835) (lf 35738221977629) (lf 15504023779) (lf 3490133)) (node (lf 35736342749209) (lf 47834058006599) (lf 131407143362735) (lf 125353990062096))) (node (node (node (lf 22541666164743) (lf 136352327729216) (lf 22541666164743) (lf 22541666164743)) (lf 15906250925) (lf 6107603027) (lf 3187075)) (node (lf 1220629) (lf 1499191) (lf 68725718605853) (lf 3457325)) (node (lf 13745439023113) (lf 139101174472877) (lf 1062975421309026468) (lf 3309923)) (node (lf 10773348923201055662084) (lf 57729259970569) (lf 2056371) (lf 1245208))) (node (node (node (lf 92919001325703) (lf 125358687682646) (lf 92919001325703) (lf 92919001325703)) (lf 11879702695) (lf 102762974708232082422267924) (lf 3178765)) (node (lf 99516071190675) (lf 35737953558581) (lf 139103322218709) (lf 3440955)) (node (lf 10404368998033204142098) (lf 106115691307167) (lf 66527500755045) (lf 3285391)) (node (lf 56627600613383) (lf 14631420108) (lf 16712130775) (lf 92369580261406))))) (node (node (node (node (node (lf 155653) (lf 117658348077086) (lf 155653) (lf 155653)) (lf 10847144912193109417990) (lf 6241755205) (lf 2039929)) (node (node (lf 92919001391241) (lf 126458870415456) (lf 92919001391241) (lf 92919001391241)) (lf 11745419407) (lf 120960574963860) (lf 3490067)) (node (lf 99516071190661) (lf 35737953558553) (lf 139103053717709) (lf 3162431)) (node (lf 981886983818403986) (lf 35738356260897) (lf 57731273269289) (lf 3473779))) (node (node (node (lf 9463472261) (lf 136350717116456) (lf 9463472261) (lf 9463472261)) (lf 89464347826477860678582280) (lf 6375989319) (lf 2072701)) (node (lf 43432789811215) (lf 1466419) (lf 1108003719927611542) (lf 3440927)) (node (lf 30238247673863) (lf 4228341811) (lf 1004422578034032798) (lf 3162443)) (node (lf 52229017165847) (lf 11953868503918762827780) (lf 1941613) (lf 3408255))) (node (node (node (lf 4764917767) (lf 123157516910646) (lf 4764917767) (lf 4764917767)) (lf 1417261) (lf 44535388905489) (lf 8255168575)) (node (lf 936845489248239752) (lf 93089501971846011145191444) (lf 66526426767385) (lf 3326247)) (node (lf 118207768879239) (lf 95509714830349899919687708) (lf 59930162274341) (lf 3490135)) (node (lf 87046201075363972919820312) (lf 12027736546106405347334) (lf 1007667) (lf 85772107743256))) (node (node (node (lf 22541666164741) (lf 126457259802696) (lf 22541666164741) (lf 22541666164741)) (lf 15906349229) (lf 14430150867) (lf 3293443)) (node (lf 46732801122323) (lf 11437260579666835947558) (lf 68725718556749) (lf 3391797)) (node (lf 84628054252200188107210760) (lf 1564735) (lf 61029808136231) (lf 3457381)) (node (lf 125906229469349) (lf 128107132035271) (lf 8389599349) (lf 98966515908636)))) (node (node (node (node (lf 1204357) (lf 1294366) (lf 1204357) (lf 1204357)) (lf 127005875364007) (lf 6241755149) (lf 2040054)) (node (node (lf 7379454317793767399558) (lf 126459138850916) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 8781505959783715618958) (lf 1761367) (lf 3277079)) (node (lf 117110136283269) (lf 35737953542185) (lf 53332690001999) (lf 3227973)) (node (lf 33537319477269) (lf 12953567420) (lf 66527500509225) (lf 3375481))) (node (node (node (lf 10000375941) (lf 116560312827956) (lf 10000375941) (lf 10000375941)) (lf 1044931881915957412) (lf 14027448519) (lf 114852565098911132447113276)) (node (lf 96216999387271) (lf 3959873587) (lf 48934106603593) (lf 3211553)) (node (lf 47832446984211) (lf 16845889723) (lf 123709958095056) (lf 3293515)) (node (lf 999903581552459926) (lf 117111478853765) (lf 139104127590605) (lf 85771570872336))) (node (node (node (lf 13355786375) (lf 136351656640566) (lf 13355786375) (lf 13355786375)) (lf 4094009381) (lf 123709085573265) (lf 1024097)) (node (lf 3422740499) (lf 93091568025196665124454420) (lf 8255135771) (lf 3506473)) (node (lf 118208171532423) (lf 139101174472891) (lf 107598678076773038304034852) (lf 3178845)) (node (lf 29140078370853) (lf 118211393151111) (lf 13651140117477859147826) (lf 100065759117336))) (node (node (node (lf 40134926016521) (lf 117661971955796) (lf 40134926016521) (lf 40134926016521)) (lf 4228259887) (lf 14430134419) (lf 3416479)) (node (lf 46730922074117) (lf 11437260579116744491030) (lf 105181121517887267174711324) (lf 3359031)) (node (lf 84122707067016) (lf 4228309023) (lf 13208364209916567142438) (lf 3408231)) (node (lf 1026915284316102788) (lf 8560226109437932765320) (lf 8389566565) (lf 116558702215196)))) (node (node (node (node (lf 1409359877) (lf 100066832859176) (lf 1409359877) (lf 1409359877)) (lf 1384489) (lf 14832738501) (lf 1024123)) (node (node (lf 9887797121270329483268) (lf 1884262) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 35737416572945) (lf 12617996333166656897046) (lf 3490073)) (node (lf 7822230220957683957892) (lf 66524279119897) (lf 6376054863) (lf 3211591)) (node (lf 85837127663781805736280084) (lf 1613893) (lf 136904835915945) (lf 3506553))) (node (node (node (lf 13221666949) (lf 126455917625396) (lf 13221666949) (lf 13221666949)) (lf 385069) (lf 16040714439) (lf 139104999932092)) (node (lf 82208726765350394861289480) (lf 12550840499) (lf 66526963769431) (lf 3195173)) (node (lf 84022336846697872777953286) (lf 33539064504349) (lf 15101296848) (lf 3391829)) (node (lf 35736342749213) (lf 1026932878649892996) (lf 7449927759) (lf 105562780467216))) (node (node (node (lf 13355901063) (lf 125357211287616) (lf 13355901063) (lf 13355901063)) (lf 7315234829) (lf 941365585509941392) (lf 794689)) (node (lf 10403111059) (lf 99517749035156) (lf 53332555817045) (lf 3260715)) (node (lf 7896026205551422750854) (lf 106115557138589) (lf 1062977070778040516) (lf 3514795)) (node (lf 55528088969221) (lf 44535120453701) (lf 2023603) (lf 123155503644696))) (node (node (node (lf 79791760605869319544422404) (lf 1736788) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 7449468967) (lf 102762974726248130400632900) (lf 3383707)) (node (lf 46732801187861) (lf 1107986125593821334) (lf 139103053766869) (lf 3506487)) (node (lf 17044376608787) (lf 106115691405471) (lf 9076843046387410583718) (lf 3539303)) (node (lf 56628003282983) (lf 181425459019852) (lf 7852564533) (lf 1277980)))) (node (node (node (node (lf 2483200005) (lf 123156577386536) (lf 2483200005) (lf 2483200005)) (lf 57727112241161) (lf 15906480269) (lf 1007675)) (node (node (lf 918828892453732493) (lf 2064508) (lf 918828892453732493) (lf 918828892453732493)) (lf 106114751766697) (lf 122609976533143) (lf 3391773)) (node (lf 47830433718291) (lf 1531963) (lf 123710025195679) (lf 3375433)) (node (lf 990895282651873428) (lf 46734143692805) (lf 136904835670185) (lf 3416479))) (node (node (node (lf 1543577607) (lf 105565330604086) (lf 1543577607) (lf 1543577607)) (lf 1433773) (lf 8781650092566125265038) (lf 909407)) (node (lf 792713258540826760) (lf 837769598330101906) (lf 66526426882073) (lf 3162407)) (node (lf 118207768879251) (lf 33538661785629) (lf 1876069) (lf 3539285)) (node (lf 53328528793625) (lf 56630687899719) (lf 16040706222) (lf 126453501706256))) (node (node (node (lf 40133852209159) (lf 138551351017536) (lf 40133852209159) (lf 40133852209159)) (lf 12684992677) (lf 5704933395) (lf 3195139)) (node (lf 15944596496403) (lf 31339772796967) (lf 53332555767885) (lf 3522861)) (node (lf 84626873552489231146975240) (lf 139101174472861) (lf 1892455) (lf 3342691)) (node (lf 10773348927599370608644) (lf 99135754527527676485877828) (lf 1859795) (lf 136349643374616))) (node (node (node (lf 110511187370119) (lf 1753174) (lf 110511187370119) (lf 110511187370119)) (lf 12819243183) (lf 102762974726246480931749908) (lf 3211535)) (node (lf 117108257235091) (lf 31339772813353) (lf 123709890928797) (lf 3178813)) (node (lf 10404369013426501148690) (lf 105015911309471) (lf 57731273498697) (lf 3342703)) (node (lf 56628540203047) (lf 1679437) (lf 16712130743) (lf 98966650126366))))) (node (node (node (node (node (lf 155655) (lf 123155906297886) (lf 155655) (lf 155655)) (lf 100617059377319) (lf 7315497029) (lf 13872496542763149099064)) (node (node (lf 110511187435657) (lf 1835104) (lf 110511187435657) (lf 110511187435657)) (lf 16040452263) (lf 117112082825364) (lf 3522835)) (node (lf 117108257235077) (lf 31339772715033) (lf 139103053717661) (lf 3350935)) (node (lf 981886983952621714) (lf 4362477601) (lf 66527500738633) (lf 3506547))) (node (node (node (lf 10000343173) (lf 100067638165556) (lf 10000343173) (lf 10000343173)) (lf 89464347826477860678565896) (lf 7449731143) (lf 68727732019293)) (node (lf 9961593105863934074886) (lf 3691421747) (lf 1108007568553853078) (lf 3473695)) (node (lf 47830433718279) (lf 3959840795) (lf 1843297) (lf 3195211)) (node (lf 86441664369572614550798358) (lf 11953940561512800755716) (lf 68726792429645) (lf 3441023))) (node (node (node (lf 4765048839) (lf 125356540198966) (lf 4765048839) (lf 4765048839)) (lf 3288703013) (lf 53331750363153) (lf 7449862207)) (node (lf 1204243) (lf 93091568025198314593337380) (lf 6376104027) (lf 3375401)) (node (lf 118209782161559) (lf 95509714830349899919622172) (lf 107598678076773038304280644) (lf 3539287)) (node (lf 87046201075363972919820304) (lf 127007486189767) (lf 811091) (lf 86871619387416))) (node (node (node (lf 40133852209157) (lf 1638472) (lf 40133852209157) (lf 40133852209157)) (lf 15906218125) (lf 14698586323) (lf 3326211)) (node (lf 29139004497941) (lf 11437260579666835947542) (lf 51132995575837) (lf 3473717)) (node (lf 84628054252200188107194376) (lf 4362592311) (lf 13208364209916567371846) (lf 3506533)) (node (lf 125906229502117) (lf 128107132035269) (lf 8121131109) (lf 100066027552796)))) (node (node (node (node (lf 1204359) (lf 136350046027806) (lf 1204359) (lf 1204359)) (lf 127005338427527) (lf 14027432133) (lf 16712122600)) (node (node (lf 7379454317793767399556) (lf 1867876) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 1450033) (lf 48934106488855) (lf 3375385)) (node (lf 6641530511650192507012) (lf 35737953542169) (lf 6510338135) (lf 3260741)) (node (lf 51131384602653) (lf 106115624304816) (lf 136904835916005) (lf 3408249))) (node (node (node (lf 11074117765) (lf 117659824472116) (lf 11074117765) (lf 11074117765)) (lf 1044928033423917192) (lf 14966989007) (lf 139104127525053)) (node (lf 113809185431687) (lf 3691405331) (lf 66526426882133) (lf 3244321)) (node (lf 47830836371463) (lf 12550824091) (lf 15101313244) (lf 3342667)) (node (lf 999903581552427150) (lf 125908377247941) (lf 139104127590573) (lf 86871082516496))) (node (node (node (lf 10134610055) (lf 138550679928886) (lf 10134610055) (lf 10134610055)) (lf 3020201997) (lf 123709085556937) (lf 1024065)) (node (lf 5570224147) (lf 93091568025198314593222676) (lf 104576584825608357357961242) (lf 3522857)) (node (lf 118209782210711) (lf 139100906021045) (lf 130307766132933) (lf 3277149)) (node (lf 55528357437477) (lf 1035941177416278150) (lf 2056439) (lf 105563317338136))) (node (node (node (lf 40134926082057) (lf 123159530176596) (lf 40134926082057) (lf 40134926082057)) (lf 7449485359) (lf 1744981) (lf 3482023)) (node (lf 46732801155093) (lf 855784546461073558) (lf 123709890978005) (lf 3408183)) (node (lf 10268885140) (lf 4228243487) (lf 128108608413863) (lf 3424615)) (node (lf 1026919682631049348) (lf 1044949476249731208) (lf 8389566549) (lf 123155772080156)))) (node (node (node (node (lf 2483101701) (lf 105564391079976) (lf 2483101701) (lf 2483101701)) (lf 22542605918217) (lf 15906480325) (lf 8389615707)) (node (node (lf 9887797121271134789636) (lf 136354877866086) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11215908654132681342992) (lf 12617969311018801217558) (lf 3522841)) (node (lf 7822230220957885309060) (lf 35737953443865) (lf 52232641437727) (lf 3227975)) (node (lf 85837127663781805736280076) (lf 46734412161093) (lf 136904835899593) (lf 3539321))) (node (node (node (lf 13221798021) (lf 1474612) (lf 13221798021) (lf 13221798021)) (lf 483373) (lf 16040845519) (lf 139104060407996)) (node (lf 82209907356971112272592904) (lf 12148170899) (lf 53332287348761) (lf 3227941)) (node (lf 84023517546408279781031942) (lf 68723570860085) (lf 6913040483) (lf 3424597)) (node (lf 53328528793629) (lf 1026937276964839556) (lf 7449927727) (lf 109960827043856))) (node (node (node (lf 7305658333200028598407) (lf 126456722931776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 90673421238059478307602444) (lf 1728595) (lf 8389599329)) (node (lf 14161207443) (lf 846776247694688404) (lf 68725718605909) (lf 3309867)) (node (lf 1253401) (lf 139101174472885) (lf 1062977070778040484) (lf 3162467)) (node (lf 55528894341157) (lf 40136939708425) (lf 2056419) (lf 125354526933016))) (node (node (node (lf 84122371432583) (lf 136353669906516) (lf 84122371432583) (lf 84122371432583)) (lf 4228243471) (lf 102762089264516544363790356) (lf 3178761)) (node (lf 46732801122309) (lf 1107989974220062870) (lf 139103053766813) (lf 3522871)) (node (lf 32437673631771) (lf 106115691372719) (lf 9076870067985174806694) (lf 3178861)) (node (lf 30239321546759) (lf 1695949) (lf 7852433461) (lf 136349911810076)))) (node (node (node (node (lf 4630683653) (lf 125355600674856) (lf 4630683653) (lf 4630683653)) (lf 57727112224777) (lf 1695823) (lf 8255135803)) (node (node (lf 918828892453707908) (lf 138555109113976) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751766673) (lf 1108007568553951430) (lf 3440925)) (node (lf 17044108140551) (lf 4228358203) (lf 123710025162959) (lf 3408201)) (node (lf 990895282651873420) (lf 55530236715013) (lf 1117020816129425576) (lf 3441021))) (node (node (node (lf 2617319431) (lf 109963377180726) (lf 2617319431) (lf 2617319431)) (lf 1532077) (lf 1712209) (lf 909375)) (node (lf 936828446616682632) (lf 1482805) (lf 66526426865737) (lf 3211559)) (node (lf 87421443301511) (lf 68723570810925) (lf 57731139264549) (lf 3359063)) (node (lf 18143888220177) (lf 47833655336967) (lf 958547) (lf 1179664))) (node (node (node (lf 40134925950983) (lf 116561655005256) (lf 40134925950983) (lf 40134925950983)) (lf 11611185293) (lf 6107619411) (lf 3227907)) (node (lf 46730922074131) (lf 31339772698647) (lf 68725987057749) (lf 3178801)) (node (lf 84628054144109948558278664) (lf 139100905971885) (lf 61029808365639) (lf 3375461)) (node (lf 99517413531813) (lf 99135754527523827993837576) (lf 1859763) (lf 138548666662936))) (node (node (node (lf 84122371432581) (lf 136353804124246) (lf 84122371432581) (lf 84122371432581)) (lf 11879702671) (lf 102762974726248130400518164) (lf 3244303)) (node (lf 117110136283283) (lf 31339772813337) (lf 139103322218701) (lf 3244349)) (node (lf 87421711769747) (lf 105015642808479) (lf 57731273498665) (lf 3482023)) (node (lf 56628540137479) (lf 5436448837) (lf 16577781975) (lf 100066161770526))))) (node (node (node (node (node (lf 141838207991812) (lf 125354929586206) (lf 141838207991812) (lf 141838207991812)) (lf 127005338443943) (lf 5167947789) (lf 16712122600)) (node (node (lf 110512261243017) (lf 136354475212896) (lf 110512261243017) (lf 110512261243017)) (lf 12819226767) (lf 990909030104334484) (lf 3178773)) (node (lf 117110136316053) (lf 66524279136297) (lf 1826911) (lf 3547567)) (node (lf 1286173) (lf 106115624304816) (lf 66527500738601) (lf 3539315))) (node (node (node (lf 11074084997) (lf 105565196386356) (lf 11074084997) (lf 11074084997)) (lf 128104447385737) (lf 5302181903) (lf 8389501021)) (node (lf 9961593105864873598982) (lf 3959857203) (lf 9076798001593970114710) (lf 3522847)) (node (lf 47832447000599) (lf 8254873627) (lf 53332690051105) (lf 3244363)) (node (lf 86441664369572614550765582) (lf 125907840344261) (lf 68726792429613) (lf 3506559))) (node (node (node (lf 10134560903) (lf 126456051843126) (lf 10134560903) (lf 10134560903)) (lf 4094042157) (lf 12396644407632502292552) (lf 1720442135247568958)) (node (lf 1543675923) (lf 93091568025198314593337364) (lf 8255152219) (lf 3408169)) (node (lf 118208171532435) (lf 106115557187765) (lf 107598678076773038304280612) (lf 3359067)) (node (lf 87046201075363972919787536) (lf 127008023060679) (lf 811059) (lf 92369177608216))) (node (node (node (lf 22541666230281) (lf 136352864600136) (lf 22541666230281) (lf 22541666230281)) (lf 1433647) (lf 14295916691) (lf 3350935)) (node (lf 46731190542357) (lf 11437233557518980268054) (lf 68725718556701) (lf 3506485)) (node (lf 84122774184073) (lf 4228341815) (lf 13208364209916567371814) (lf 3539301)) (node (lf 125906229436549) (lf 1044949476249747652) (lf 8121131093) (lf 105563585773596)))) (node (node (node (node (lf 9798992004) (lf 138549069316126) (lf 9798992004) (lf 9798992004)) (lf 819750800968704134) (lf 14832771277) (lf 2040040)) (node (node (lf 24740957921293) (lf 136354743648356) (lf 24740957921293) (lf 24740957921293)) (lf 26941189333009) (lf 52232641372183) (lf 3408153)) (node (lf 7822122132367603810436) (lf 31339638497305) (lf 6376087639) (lf 3293509)) (node (lf 51131384569869) (lf 12953567408) (lf 128108608659625) (lf 3449251))) (node (node (node (lf 13221601413) (lf 123157382692916) (lf 13221601413) (lf 13221601413)) (lf 1044931881915957384) (lf 16040730831) (lf 139105000063196)) (node (lf 96217938927759) (lf 11289668611578937106450) (lf 48934106603545) (lf 3326241)) (node (lf 47832447049751) (lf 1548349) (lf 123709958095056) (lf 3178833)) (node (lf 18144022470681) (lf 125908377182341) (lf 130307430383788) (lf 98965710602256))) (node (node (node (lf 11208351879) (lf 109964048269376) (lf 11208351879) (lf 11208351879)) (lf 4094009357) (lf 123709085556881) (lf 991329)) (node (lf 82814444134824463330082835) (lf 103366241173668) (lf 9224371956933029675162) (lf 3162411)) (node (lf 118209782145159) (lf 139100906021021) (lf 130307766132901) (lf 3342685)) (node (lf 29139809902597) (lf 1035945575865442438) (lf 2023651) (lf 109961363914776))) (node (node (node (lf 79790579942186610048679940) (lf 125358553464916) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4228243495) (lf 64327403610133) (lf 3514795)) (node (lf 29139004465157) (lf 1107989974220161190) (lf 139103322218715) (lf 3424567)) (node (lf 10268885128) (lf 96111964126363120197550110) (lf 9076870068535266394310) (lf 3457383)) (node (lf 1368103) (lf 647245) (lf 8389566517) (lf 125354795368476)))) (node (node (node (node (lf 4630585349) (lf 109962437656616) (lf 4630585349) (lf 4630585349)) (lf 57727112241189) (lf 13758931085) (lf 8389615675)) (node (node (lf 86321394720901) (lf 138553901154406) (lf 86321394720901) (lf 86321394720901)) (lf 106114751783081) (lf 12617996333166656798742) (lf 3277083)) (node (lf 1237015) (lf 66524816023593) (lf 6376054815) (lf 3293511)) (node (lf 85837127663780156267462668) (lf 55530505183301) (lf 136904835899561) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 136351522422836) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 483375) (lf 14966972559) (lf 1007711)) (node (lf 82209907429028706310520840) (lf 12550856883) (lf 66526426882121) (lf 3309861)) (node (lf 87421443301523) (lf 35738221977645) (lf 194620404039779) (lf 3473749)) (node (lf 18144022437905) (lf 1630279) (lf 1648378493358686254) (lf 116557896908816))) (node (node (node (lf 1122313) (lf 1572928) (lf 1122313) (lf 1122313)) (lf 11879686309) (lf 5839167571) (lf 3162371)) (node (lf 12013756563) (lf 103366241058964) (lf 51133398294557) (lf 3326251)) (node (lf 18143619768341) (lf 106115557073053) (lf 1044961022799544484) (lf 3228003)) (node (lf 55528894275589) (lf 57729259986953) (lf 2056403) (lf 126454038577176))) (node (node (node (lf 110510650499207) (lf 138552693194836) (lf 110510650499207) (lf 110510650499207)) (lf 7449600047) (lf 102762974726248130400632852) (lf 3227913)) (node (lf 83417800140907063963435012) (lf 9076653868811560468630) (lf 123709890928845) (lf 3359035)) (node (lf 50029859676187) (lf 106115691372703) (lf 1908841) (lf 3342701)) (node (lf 56628540153895) (lf 1794255) (lf 16712130791) (lf 138548935098396)))) (node (node (node (node (lf 4630814725) (lf 126455112319016) (lf 4630814725) (lf 4630814725)) (lf 89464347826477860678582308) (lf 5436465223) (lf 16980599003)) (node (lf 17043571204103) (lf 106114751733905) (lf 999917328870719638) (lf 3490077)) (node (lf 30238650343447) (lf 4094124083) (lf 123710025162911) (lf 3457353)) (node (lf 990895282651824268) (lf 55531042086981) (lf 1049465172316979368) (lf 3359103))) (node (node (node (lf 4764803079) (lf 116560447045686) (lf 4764803079) (lf 4764803079)) (lf 1532079) (lf 53331750412361) (lf 778303)) (node (lf 936845489248256140) (lf 29140480991253) (lf 48933972287513) (lf 3227943)) (node (lf 100615985504407) (lf 68723570810909) (lf 55531981545509) (lf 3408215)) (node (lf 35736342732825) (lf 56630687948871) (lf 958515) (lf 136349106503696))) (node (node (node (lf 22541129293829) (lf 123158724870216) (lf 22541129293829) (lf 22541129293829)) (lf 15906218149) (lf 5839151123) (lf 3252619)) (node (lf 29139004465171) (lf 30239992635415) (lf 53332555767837) (lf 3309875)) (node (lf 84628054252200188107210772) (lf 139100905971869) (lf 61029808365607) (lf 3391845)) (node (lf 125905692598437) (lf 99135754527527676485877768) (lf 1728691) (lf 86871887822876))) (node (node (node (lf 92919001325701) (lf 138552827412566) (lf 92919001325701) (lf 92919001325701)) (lf 16040468655) (lf 121510330671253) (lf 3326223)) (node (lf 99516339658901) (lf 66524279136309) (lf 123709890863261) (lf 3277117)) (node (lf 102815008792731) (lf 860289795624386718) (lf 66527500755017) (lf 3359091)) (node (lf 10846928735012546469894) (lf 6241787981) (lf 16577781943) (lf 105563719991326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x227e1dd84b10921 0x228603a807d001d 0xbb617685d305e9 0x124a17ac2b105e1) (w 0x14c21d48a388ae 0x9fc0c28521035a 0x3a11fc23f04f6 0x1d7a21dc07b0102)) (q (w 0x1cf424b48a58f36 0xb1a453c68d0ce6 0x22a615285f501da 0x1c6c455c7a10e79) (w 0x15a42e382e6915b 0x19b4337876f0de6 0x7dc24b87410e86 0x1baa336c3bb0b06))) (q (q (w 0x22c634688af8f42 0x3b4152815f05ca 0xda40f882e29167 0x1ac436881d90472) (w 0x195c32e86590cbe 0x12bc0af48b5800e 0x22ac34648b7824e 0x22ee2e484929173)) (q (w 0x22f609782a505c9 0x22fe22b84ab08ed 0x230607c8103001d 0x3a3cfc7a10f3d) (w 0x1252461c137027a 0x231622b84ab025e 0x127e24f85d10949 0xeae08583ab0909)))) (q (q (q (w 0x60a252c0e5058d 0x191a463c2b9056e 0x173431745c18b82 0xdcc1bc82409193) (w 0xde6308864686e7 0x120a34dc79b0d35 0x166c30748cb820e 0x20dc4148811119b)) (q (w 0x1cf43d08730919f 0x17062e0856491a3 0x1244469c8d108f1 0x235622b85e7095a) (w 0x1dfe339877f0b95 0x235e3b7877d0e81 0x20f246cc8af0dc1 0x17142a448db919a))) (q (q (w 0x200446687f891bb 0x1e6c39948df901a 0x21642cb885291c3 0x16543ed4859902a) (w 0xb22471c7cf0faa 0xc9c0bd48e585fe 0xf1c251417b8996 0xf1e3c78734864f)) (q (w 0xb42099c6890265 0xa6c12044cb8ba6 0x9d413882e28d13 0x1cd637582e284eb) (w 0xb0a472c2a511c9 0x1832161c2cd0b7e 0x41c43a42cd8bf6 0x19bc34f48e7906e))))) (q (q (q (q (w 0x20d408388728cdf 0x1b543a8872a8d3f 0x182a474c23907e6 0x17ec30548eb8bf2) (w 0x23be07e800e91db 0x18ca478c59b0c19 0x16f423e48f386aa 0xcbc319447588ea)) (q (w 0x1b5a47ac4d108fb 0x1e3236bc2390cce 0x152247bc6e30f36 0xd7c31948f98b8e) (w 0x23f6310824091f7 0x90247fc5050905 0x1e6c371490184ae 0x1ce43a986e69207))) (q (q (w 0x11e4483c2c9120b 0x17d415282f91213 0x1d8c3be87369217 0x243e2a48479121b) (w 0x1ce2488c35f05a1 0x17d448447398ea6 0x24562d186349227 0x1da248bc8e10f19)) (q (w 0x187c26747698f42 0x24662e48478899f 0x23ea36ac6d50471 0x1734319491b8a02) (w 0xb9433586ec923b 0x239417f82a50dc6 0x4ec007491f8bd2 0x50409c800e9243)))) (q (q (q (w 0x24961ad83909247 0x23ba493c78f0f39 0x17dc30348ef8216 0x24ae1b282e29253) (w 0x24b61408279070d 0x1bd424c86710e89 0x24c61d48556925f 0xb1a499c50d0921)) (q (w 0x1e3c37749358b92 0x1ea603587a8926f 0x1b4449cc7890cb9 0x97c2d8493b800e) (w 0x9022d8c5530aae 0x1c9a1a6c34d06ba 0x24e61f980071272 0xb122b6c56d1251))) (q (q (w 0x1e24393493d854a 0x1ccc3cd871c927f 0x250e2d585549283 0xbe44a2c2a505c5) (w 0xd3c1b08240928f 0xd863338664869f 0x11cc332c5c50a89 0x199e33587330ebe)) (q (w 0xb441bd825b0481 0x19ae15882f505a6 0x1bcc399c7530e85 0x252615b82408ebf) (w 0x17824a3c365128d 0x3cc23b45e18c3e 0x213a4a5c5f509be 0x12424a6c8530732)))))) (q (q (q (q (q (w 0x1d7c173494f88ae 0x1c863a9872092a3 0x59434ac6710d29 0x25561ab837292a7) (w 0x11ca4abc391071e 0x39c3f149598732 0xf1e1e3879c92b7 0x197632f865d000d)) (q (w 0x24ca32fc6730e69 0x1cd622b847711a2 0x1e7616485c908ed 0x257641483991061) (w 0x2526105894905e1 0x1b324afc2b1059d 0x19c437a46cd8ce2 0x258610382408deb))) (q (q (w 0x3b417e82a50591 0x19c633886e892c7 0x8e2374c93b0471 0x162444646d18da2) (w 0x1c9e39383f29277 0x1a3a4b2c3470481 0x1fa2371c6e30f36 0x2294363496781ce)) (q (w 0x25ae01882d092d3 0xb224b6c25b05a1 0x22ca4b7c5f501da 0x1fca459c11f06d6) (w 0x1df438f497186be 0x256a348c6910e3f 0x35c15d495b81da 0xaee4a0847881af)))) (q (q (q (w 0x15524a0c2a305a9 0x238434749738b5a 0x196432b800692eb 0x196645586e08caf) (w 0x1252364c77d0d91 0x254424a49779172 0x25ee1bb838a92f3 0x25f623b897502bd)) (q (w 0xb9a4bfc1210ff9 0xebc2ab4981854a 0x19cc37582e69307 0x1a4634881628ce7) (w 0x1cd21d7c3af0911 0x261607985f509be 0x1bae37587a10d89 0x12524c3c08702e1))) (q (q (w 0x25923afc2eb0ebe 0x12bc416496586a2 0xb1a416c7c91056 0x1e843ae48d991b2) (w 0xb242e385469313 0xdac097875e9317 0x42412b81ea931b 0xd4c16882cf0722)) (q (w 0x263e12b83908213 0x2646168803103d6 0x12e41dd8517092d 0xe2c14c89649327) (w 0x39c3f24995871e 0x266627388be932f 0x174c318854f059d 0x266e307860b0b9a))))) (q (q (q (q (w 0x18c42ec8257059d 0x266c4c8499d84b2 0xdca4cfc355059e 0xb3c1c5899103ca) (w 0x268e47688489343 0x25ac4af49a5860a 0x139c23b496b8562 0x5d40bb88e8934f)) (q (w 0x269418c88989353 0x26ae4ba815c934b 0x11e24d6c5f70c15 0x26ae0d780e71356) (w 0x12723b0c9270ec1 0x3a493c4690a32 0x263c4af49af8292 0xdc44c7c9650482))) (q (q (w 0x26ce13c838e9363 0x11da4dac467001d 0x1ed24dbc8a311a2 0x9024dcc06d00ce) (w 0x11e21a4c34906ae 0x214c4a683578be2 0x26f62ca860c9377 0x26fe13c8281071d)) (q (w 0x8f415981eb059d 0x26464c882ce9383 0x16ea4e1c3051091 0x16d447444338866) (w 0x23b444c45b58b66 0x271e2e28568938b 0x18324e4c5390ae1 0x1240b749cb8b22)))) (q (q (q (w 0x22fc4688494939b 0x273e22b83bb0956 0x40c0b8802705a5 0x1262461c8c313a3) (w 0x1bc43a082eb0b92 0x191c2e182ea93a7 0x1e3c3be87a50de2 0x15a23b6c76d0ede)) (q (w 0x1d0c2e387530ee2 0xe441ba83488e87 0x1d0c3af47a5871e 0xd444d04743892a) (w 0x145c4e9475f86e6 0x60a4e9c36b025e 0x9f40d681a90a36 0x14ca0c1c38f01f2))) (q (q (w 0x159a0d4c4fd089a 0x5dc266476d8eda 0x11ec1e3862a93ab 0xf1e2f5839f0b4a) (w 0x73431587610a8d 0x24a2d3c5eb0b4e 0x64c23d80190362 0x19e434c8731032e)) (q (w 0x1b3c3a387970f42 0x16d411c817713aa 0x1bbc3c786f88127 0xaac0ba82eb0652) (w 0x145c3b685a70126 0x45c461880b06d6 0x115c273816f078e 0x36407c869f0876))))))) (q (q (q (q (q (q (w 0x25940f5826705a6 0x184c3f9832f06a2 0x14d42f581091322 0x21942ca888d1136) (w 0x27440fb85770426 0x174c109899f0ba6 0x17e443d83bb106a 0x26943ec860f05f6)) (q (w 0x4262d186308127 0x24e2fd80931091 0x64c3a387a10d31 0x65e22e817713aa) (w 0x14c221dc5fb1091 0xd544cd462b8a0e 0x1bbe3be876e8d33 0x171c2e2892f05d5))) (q (q (w 0xdac3be876f0ad2 0x21ec097851713a6 0xbae0fb85f90aee 0xd4c1a3818312c9) (w 0x230c4d0875f02da 0x174c10982eb1016 0x24c21d82fb106a 0x215c4d287d90c1e)) (q (w 0x60e28f85308127 0xb2a175c3410b4d 0xaa406f84990cb2 0x28437440df88be) (w 0x69c0ba8173013e 0x182a04fc1b1034a 0x203a049c8930126 0x1d8a21dc87f0a2e)))) (q (q (q (w 0x940b645a78efa 0x1634306465982de 0x26b404946f98bee 0x5b407c88a08127) (w 0xdcc4d9475f82de 0xdca3b0c35112ca 0x1d8e1c58391053a 0xdcc14c80af0515)) (q (w 0x1d8c1a889650ec2 0x1d862ec82d08517 0x11e426880d90c66 0x4242a5476d88e6) (w 0xb5c16881c90bb2 0x1dbe12c83908213 0x1f723c7c9c70929 0x22ac3c5487f8c92))) (q (q (w 0x13e4280810e9143 0xdc412048c38c66 0x26464d287d8925f 0x83a48bc91708ed) (w 0xeec432499f80a2 0xdd44d849a190f6 0x15244c4873c934b 0x14d41dd8399092a)) (q (w 0x240613d89008e7b 0xb5c15989898722 0x41c24249b185a2 0xa8422580bc9367) (w 0x23041fc809d009a 0x13bc13d825902ce 0xe441c589b109fa 0xd5448d86330c62))))) (q (q (q (q (w 0x1343af82a0809b 0x9ec4ce82410656 0xe2c4d883910206 0x2f6426804d86aa) (w 0x2f4183804d1139 0x1361c080930426 0x226205ec5dd059d 0xe3a0b3c3810126)) (q (w 0x1044299427f84fe 0xd861b080068657 0x64c0cc808f1351 0x26a41a0808f8362) (w 0x69c0d280a30142 0x2860d8869d0d46 0xe2a035c06b07c1 0x19240b340a386c6))) (q (q (w 0x2744491404d809a 0xbb20b3c2b102da 0x248c0b78049134a 0x1340b381031182) (w 0x1362c3888c8093 0x59e1aa89a50715 0x22620ccc3750481 0xeec3a1434191d6)) (q (w 0x15462a881ea8bbb 0x1a76424812f1015 0xac417a828105e5 0x173431082410d47) (w 0x2276324885a8ebf 0x215a460c5350acd 0x12644c83170092 0x54a491c96d05a5)))) (q (q (q (w 0x21224b6c00b0012 0x182c2fd80930602 0xaec1ee40498092 0xa4e14987bc8577) (w 0x15a24d2c27905d9 0x275e1dd89d58a6a 0x26424ecc25f0c69 0xa341c440498092)) (q (w 0x276e1b9838e9323 0x5460a8805105dd 0x178c2568457134d 0x277627c84828bc7) (w 0x277e02483111069 0x14b24f0c6491071 0xd2c12049e38a0e 0x14e42ac49e586b2))) (q (q (w 0x277e4ef889893cf 0x27a62fa80f3134d 0xe3a4f5c5390add 0x26da4d2c375134a) (w 0x22b41ef49b788ae 0x27b60148484915b 0x27be2e8810502e2 0xbb24f8c3bb0921)) (q (w 0x23b44ef49f386ee 0x1a9e38386a693bf 0x20924fac13f02d9 0x212a4fbc837060e) (w 0x27de4fb831105f6 0x27dc41283010125 0x278a4fcc04913be 0xc2c04949fb89a2)))))) (q (q (q (q (q (w 0x27e44ef804913ee 0x1f2418c88368093 0xc4418787da8127 0x24fc38540938126) (w 0x219249fc3a507e6 0x17542ac49df8b16 0x26c41c549f78c5e 0x4bc42349b186aa)) (q (w 0xe6444849f99012 0xad40a9489190d2 0x9740f549fd8562 0x17ec17a49ff805a) (w 0x35e19680d69403 0x2392196c2fd1151 0x17d44b148a98bd2 0x258e2fb89ca91cb))) (q (q (w 0x264a4e5c57b13ad 0x17b44d349938242 0xd761ae899c934f 0x22ca39ac4a90e69) (w 0x17fc4a448b385fa 0xf1e27183c69293 0x8fa0cbc511032d 0x1a8c335423f84fa)) (q (w 0x198e331800684fb 0x1a32dc65b000d 0x19a401040078cc2 0x198634180ce8043) (w 0x8e2067c685019d 0x1b4c11c46698d9e 0x19ae36c82548473 0xaba12ac6db04a9)))) (q (q (q (w 0x1bdc19442af8dbe 0x1a0e39183f28653 0xfca342c72507e5 0x1cac1f946cf8e52) (w 0xfce39683f28da7 0x133236cc7470999 0x1d5c29b44cd8e92 0x1b7e3ad85368db7)) (q (w 0x14da37bc7590a6d 0x1e042e545378eaa 0x1c963c385ca8e47 0x172a394c7850b95) (w 0x1e8419445cb8f06 0x1b663d086d88653 0x1c8a266c79b0999 0x1df433547238f36))) (q (q (w 0x1a4e3a986928cd7 0x1a82330c7530cc1 0x1c1c34046a18e0e 0x33e38380ce8d03) (w 0x1c0a12ac70704a9 0x1e5c35d47038f2e 0x19a63cb86688d77 0x14da341c7970d05)) (q (w 0x1e6435945378f2e 0x196e3cc865a8d67 0x19da342c7990d09 0x1e2435a46778f12) (w 0x1afe3c486be8d6b 0x1c52383c7890e15 0x1e2436d470b8f12 0x1c363bc870c8db7))))) (q (q (q (q (w 0x8e2003c779000d 0x1de436742398ef2 0x1c3e3a8870e8d9f 0x198a38ac7510e2d) (w 0x1d4436946638ea2 0x19fe382867e8da7 0x1b0a35cc7050d71 0x1c1438046c38e0a)) (q (w 0x1abe38286ae8e03 0x2612382c94905d9 0x3411f47178952 0x1cae2bd873c847f) (w 0x152a396c1d11315 0x23e4162473d83a2 0x161c430474783a2 0xa9c37447498b16))) (q (q (w 0xb1c0e787518552 0x9c0f547538586 0x1d1a3aac2d31246 0x1d1e2f98903114a) (w 0x1d5e10485ff0ae5 0x18ca3acc6f505c9 0x22f2131c5af04c6 0xb1a3adc36b05fe)) (q (w 0x1014474477991ee 0x1df62a385490492 0x125c22f83bd0cb9 0x12b445147818926) (w 0x98e131862e8f07 0xe2c14c829d125d 0xdd41c747858722 0x1e144f2829906eb)))) (q (q (q (w 0x9ec14380ba8f0b 0xacc01882ce8f0f 0x9ec12087899382 0x26c41c8838b06ba) (w 0x1e6638483a28f2f 0xb5c3cdc9ff033d 0x116c22c89388f43 0x24be073847491f3)) (q (w 0x25260b2897508e9 0xb3c20c825f0b5d 0x17342e986310c66 0x238448c82c68833) (w 0x96447e49199206 0x1ba212cc6350c66 0x1e5a47ec1f303f2 0x97c0f5479786aa))) (q (q (w 0x176416782d10062 0xb424c2c6350c66 0x9023c4c2b30f12 0x197214ec29d0532) (w 0x7dc460498b8232 0x270614e87b0933b 0x4d609a80070d15 0x2452345c2ad05c9)) (q (w 0x172417249d789a2 0x1a3447088af08ee 0x27fe08f815f0d1e 0x15a220bc4170139) (w 0xe641f04a0383ee 0x7d41734a0580da 0xe1e1bb8386940f 0x26ba4c5c1231315)))))))) (q (q (q (q (q (q (q (w 0x1dd42d4414f829e 0xdcc1c649af8d06 0xa5433486dc9413 0x1b761b382e2852b) (w 0x1b72505c2490b51 0xac416846dd8556 0x25060e48940941b 0xba2507c5c70ad1)) (q (w 0x15a2508c26b04d2 0x9a44604a138086 0xd5416a4a1584da 0x18c0758164942f) (w 0x151c2d387909433 0x286e2f285350c0a 0x11dc23a839f11f1 0x10a62148564943b))) (q (q (w 0x287e1aa83530fed 0xd545064a218712 0x284e0208a129447 0x58c512c6950f29) (w 0x14d42a24a278c0a 0x28ae1aa895e9453 0x152e20184090a95 0x1d3406e80db09d5)) (q (w 0x36e39386cf0cba 0xb54275c5d90c65 0xb5a517c355145b 0x10242a24a31943e) (w 0x28d62d1862e9467 0x88251bc06d07bd 0x33423b4a398036 0x118c19340cd81ba)))) (q (q (q (w 0xc44ec81ea9477 0x199a4ecca231456 0x1282200c3fd0802 0x11ca0a7c601029e) (w 0x25a4110466788b2 0x25a629a81f70a92 0x15a251ec61f07f1 0x14d42be899d084a)) (q (w 0x193c44c4a3f83ee 0x121420983b29483 0x1bd43b94a438906 0x197e32f86c4948b) (w 0x56a523c77f0e61 0x25920adc6f30d26 0x1d8c14589950512 0x2926325889a8517))) (q (q (w 0x1ef2525c8eb1481 0xa14107428b8516 0x1212107c5730ade 0x47c401428581fa) (w 0x1bae37582209007 0x269a525ca4b10f5 0x16942a24a4d81ce 0xeca2d2c5eb072e)) (q (w 0x25c0074a4f882a 0x25e06080c30152 0x612054c5e7136d 0x8c04e40d381a6) (w 0x14c2011c0bf0182 0x294629081858892 0x206040810302e1 0x222529c517136d))))) (q (q (q (q (w 0x5bc52ac113001a 0xe2a52bc65902da 0x29661bb89a513ca 0x15341314a5b827e) (w 0xeec1cc83dc8a9b 0x147402583cc94bb 0x15a21e6c4a10946 0x124424b85c505ba)) (q (w 0x5c216ec8ab0ed2 0x1ec007407d80fa 0x297e09e816e8947 0x4bc3c14a6180ea) (w 0x154601a855094c7 0x11e0b6804702e1 0x299632b87090749 0x299e169892303d5))) (q (q (w 0x15c24e3c9c7113d 0x25622b6c56f0ada 0xe6449749598be2 0x163429c856c925f) (w 0x4941b0456d8bee 0xfcc3c08a698236 0x235c2b247818e4e 0x235c2b44a6b892e)) (q (w 0x1546491855094db 0x1202491c399121d 0x13e431a4a6f8752 0x24be25f892e94e3) (w 0x132626284c908ed 0x1e2a539c1270929 0xd941724a75915e 0x1204019848294ef)))) (q (q (q (w 0x29ee072815e94f3 0xb1a53ec43d0a5d 0x11f41964a7f920a 0x78c16b447d8ce2) (w 0x61628e81849503 0x7a2541c0f3058d 0xd6c31a425f84be 0xc9e2fe8326950b)) (q (w 0x1212543c35b0c65 0xd8c1724a898752 0x1d663ac87449517 0x14c2546c5cd0c15) (w 0x19c43b34a8f8896 0x1dfc37082c69523 0x47c17e82e49527 0x104c2424a95854a))) (q (q (w 0xdac54a4a978906 0x2a6639083dc952b 0x2a6e24e80530941 0x52e0a583cb093d) (w 0x15bc10684350b75 0x1a40b1420d8ae6 0x10d62bb860e82c7 0x297a2ddc6f51255)) (q (w 0x1e4117492b80f6 0x23fe08088fe953b 0x18d254fc58b0c09 0xa941634aa18656) (w 0x14ae226852a9547 0x2a9618385870c09 0x2a9e2f384ad0c09 0x133a554c5390aad)))))) (q (q (q (q (q (w 0x29fc23c44cf8a32 0x2ab620685329557 0x1204557c5d70c5d 0x25ca558c40d0822) (w 0x3fc0cd425784ae 0x2ad60f782229567 0x176c2ab825f0aa5 0x2ade03d816e84bf)) (q (w 0x1e3430241418282 0x15142688a349573 0x2aee15f8722946b 0xb4a55ec4f90901) (w 0x21c0b74abf820e 0x2b0e45d82e69583 0x2b160f182b3059d 0xed2344c2970d11))) (q (q (w 0xf721dac03308fe 0x11fe4e583bb042a 0x7a251dc5fd1475 0xd7c3f34035806a) (w 0x15a413981fe958f 0x14e43ab41ff8aca 0x2b262df82e48eaf 0x2b2e07180f506c1)) (q (w 0x133e2778469099d 0x1124566c44d07f1 0x2b462bf8892959f 0x2b4e18985e90c09) (w 0x49c56ac8bb05c9 0x21ca56bc8ab115e 0x39407687f30a0a 0x29ee0d78a7a95b3)))) (q (q (q (w 0x9601880250451 0x1d5a3a8c751058d 0x11424a47578b1e 0x1e2c37a88ab05ce) (w 0xf0a56dc1310f2a 0x2894302441f883e 0x115c3954add82be 0x272c46b84968e57)) (q (w 0x13444db4adf8776 0x2896512816495c3 0x5ba4e4c20b1391 0x2b9608b8ae380ae) (w 0x2b9e27e85af0c61 0x25ca574c5970c1d 0xd541c84aeb83ca 0x83a577c28d15db))) (q (q (w 0x10541d8420d841a 0x1c8c39f8a72841f 0x2bce1a38ac495e3 0x154a57ac1bd02c9) (w 0xbfc3024af78822 0x2bee197891495f3 0x99620d82650b5d 0x5aa57ec5010c65)) (q (w 0x45c02b816b81b2 0x14b4216853295ff 0x2c0630c8722885b 0x2c0e055837d0359) (w 0x5c24e4c5ff1391 0xcbc4eb4b0580fe 0x2a8627e8aa093af 0xe42583c32f0589))))) (q (q (q (q (w 0xed2584c28d065e 0x15e44ea43b58826 0x2a962f28aa493ab 0x2aca558c40f1561) (w 0x17cc39e4ab386a6 0x286e2bc8a1a8e7b 0x1caa11fc3f7047d 0x17d448c43f78956)) (q (w 0x24662c48a048e57 0x1cb2200c5f10801 0x15f44b4472d8be6 0x22c004808c92d3) (w 0x44400581148013 0x23618b88208117 0xfda088c57d1339 0x12fc48c41158be2))) (q (q (w 0xfde1ff8400862f 0x28aa054c4ad0151 0x136c1f941dd83ba 0x17cc2a4440189a6) (w 0x1f3a48cc53503a2 0x11e23d4c9b90f52 0x275c39e499d9576 0x2384452874712b2)) (q (w 0x161418886050f1a 0x2c2e132819e940b 0x1cac3c64b0d8c6a 0x1de2587cad30626) (w 0x1de62f48ad30626 0xc740638a130dd1 0x87c16482c504d6 0x1b34338894505ce)))) (q (q (q (w 0x1ba60fb82a50dea 0x1ba410f82470589 0x7dc15286cd0ce2 0x9dc32f821e8dd3) (w 0x4440fb857d142a 0x284c063866284ef 0xb242a482e7003a 0x1b1448188a5115e)) (q (w 0x14d415285f30d8e 0x197e0fb857d03a2 0x19c437480130591 0x116c39246e9854a) (w 0x282c33183a30c2a 0x1df400b83d5080a 0x1ba43b385490a8e 0x197c110821f007e))) (q (q (w 0x1b54334870f0eea 0x15f42b48a3f0be6 0xa9413b853503ee 0x1184392427783a2) (w 0x23e439244618c3a 0x26bc38386170746 0x1e621d1c4050e4e 0x1184392865708b2)) (q (w 0x92413b83a30c3a 0x15242a383d5080a 0x28fc2f986e90ece 0x15a4110803f043e) (w 0xe8e29a81f70afa 0xb0a230c6df0efd 0x13441978477120a 0x244230bc62f0c62))))))) (q (q (q (q (q (q (w 0x14043f3461d8bb2 0x187c27a88fa8cbf 0x169c23f854889eb 0x1cc439b87690e3e) (w 0x14d4255845712b2 0x105431a46e98be2 0x26cc2a88abe8e0f 0x41c30585d10ba6)) (q (w 0x22bc4558ac28aa3 0x1dd622885328e4b 0x256423c8acb0801 0x2a442a447998bea) (w 0x228a47dc5f30592 0x273a482c15f1172 0xc7c1714911824e 0xeec2b249af863a))) (q (q (w 0x5824d9c5350acb 0x28fe1848a15824e 0xb92548c6491135 0xefc49c4a7594ea) (w 0x228c248811b1587 0x2c4e1dd84949623 0x2c5609582ad05cd 0x3de32b868701ed)) (q (w 0xee44a7842107bd 0x2c5e12281da8d0f 0x5b203ec10300f9 0x1e2a58cc13b01f2) (w 0x12ec0938aa50e4a 0x22845534725860e 0x161443248a18f06 0x19244444b1b911a)))) (q (q (q (w 0x89e1138170963b 0x3da222c44510c9 0x2c7e093812b0262 0x1e3433888a50e59) (w 0x13040768ad30f2a 0x4bc1744b218622 0x1c641e14b2386d6 0x143c28988e8964b)) (q (w 0x113c22583f8964f 0x98c2d6862e9653 0x164c2cb888a9657 0xc2e1858820965b) (w 0x164c2cd89a11125 0x8242c78570965f 0x195c33a42098a72 0x248e29a89229663))) (q (q (w 0x2212599c1271209 0xc4454f4b358ca6 0x159e2e38566953f 0x11ac30081490941) (w 0x104e20987068943 0x8aa383c1d10591 0x124259bc22f004e 0x6bc45944b7896e)) (q (w 0x20a440087e910ba 0x6f43ef4b39907a 0x24c4104b3b836e 0x130c25f88748127) (w 0x2cfe25788a2967b 0x12de28983b9096d 0xeec1de8acb0dbd 0x4ce32d81329683))))) (q (q (q (q (w 0x6e60dc81211209 0x142628585090e4d 0xce62fa83391505 0x5c25a1c3951271) (w 0xec61d880290066 0xa9417e812705c9 0x145c0908492968b 0x19c4470879c968f)) (q (w 0x18143cec7950f1a 0x245c3024b4983a2 0x2d2e0e482ce922f 0x2d36393870b0785) (w 0x2d3e0b780d102e1 0x25125a8c4d1139d 0x3b40b04b5383ee 0x2d5e34a816096ab))) (q (q (w 0x15925acc5950c1d 0x7dc39245658b8e 0xd9c12882768e4b 0x240c1528b53058a) (w 0x151c3628769115e 0x14d40e886c7114a 0x1a4c53d4b5b8afa 0x2d6c10f4b5d8dce)) (q (w 0x2d86093849696bf 0x29ca592c3611649 0x154a5b1c2e70b92 0x208201ac555006a) (w 0x1444e64b658092 0x135c272872680a3 0x2d9e32e80f7139b 0x2af25b4c5931251)))) (q (q (q (w 0x118c53c4b6b88c6 0x14c1e74b6d89f2 0xf3e160847480a7 0x2dbe4ea848f05d1) (w 0x7dc0e885f316bd 0xeec4e34b5f8afa 0x2cc65988070938f 0x1e3e1e081310f1d)) (q (w 0x1da4507ca0f05c5 0x2dbc3924b718dea 0x1da43ca86f503ee 0x174c16747258f16) (w 0x22ac3b489c696df 0x2dce0e482c2938f 0x2dd60e885f30589 0x2d825bbc03103d1))) (q (q (w 0x13543334b618a1a 0x23f42b44b798732 0x46c06e816096f7 0x74c1d0854896fb) (w 0x7e41e089d483a7 0x275628983f283f3 0xf82587c0ed161d 0xe5c1ed4b7f80da)) (q (w 0xfc01e8b62872f 0xddc1c7403d824e 0x2e062808a8496c7 0x19725c1c75502d1) (w 0xe6446e4b858262 0x164092816091bb 0x2e260228222970f 0x12525c5c3c3007e)))))) (q (q (q (q (q (w 0x2e3653483610782 0xfcc1d284c50ccd 0xa0c10846678e22 0xc9436c404f809e) (w 0xe7c51984728507 0x2c441df8428864b 0x22ac22b865d0e4e 0x1d3427444298ed2)) (q (w 0xfc427446d98d9e 0x2e3e53489d49623 0x2e2252ec06d14b9 0x29a41b0849500b2) (w 0xfdc26280da9713 0x115c18b8959077a 0x1e4c390878d11c2 0xf0a06dc42301d6))) (q (q (w 0xd8438c83f316f2 0x2e461cf847296f3 0x2d340fb8b151271 0x100c1cc83a1007a) (w 0x11dc23c8a3f0992 0x1e5434a86f50bce 0x29cc211878d11c2 0x49c59f84ad08ae)) (q (w 0xf6553878b1156 0xc5c06d83f716f1 0x1c843c688e1164a 0x37407584230f26) (w 0xbb41468ab481b7 0x203c50f838706ee 0x191a1c3c84d10b6 0x286a1fbc2230ac6)))) (q (q (q (w 0xd7c1fb8a0b1696 0x27621fbc2a30eee 0x158e3f287e7143e 0xc641c3853b07ee) (w 0x14ec1af898487ef 0xfaa2b1c53b0ac6 0x22441f5c4510b3a 0x19c2b188890f82)) (q (w 0xabc19183f700ae 0x135c26a83930efe 0x11e426884d3098e 0x14ec15e860308ee) (w 0x1e7c3ca86cd0ca2 0x2284090811b022e 0x22ac248855b076e 0x229429a83250f16))) (q (q (w 0xc64553878d11c2 0xc8e2f38457095a 0x1dfa1fbc355158d 0x11c426385491282) (w 0x3643c688a50f16 0x170c14182ae8ac7 0x167630c877e8507 0x179c1fb85630506)) (q (w 0x2a9c3c58457057a 0x1854141877e8ac7 0x5642b1838709aa 0x198c214832301ce) (w 0x14d40e9832514d2 0xaf425684570bce 0x1e54366878b0ca2 0x2a9c3c688a511c2))))) (q (q (q (q (w 0x484092811b022e 0x2612141c3191142 0x158e42b832386aa 0xbd62ff837705e9) (w 0x19442b1c53b0ac5 0x1e34470847709a2 0x2a9c22b84ad0bce 0xbd440745c38632)) (q (w 0xbd644b884d10b6 0x19442e189d98c92 0xc644508121022e 0x9a410145c38506) (w 0xb5a55ac221044a 0x3643288ac787ee 0x1af455a81c901ce 0x56408d80eb0cb6))) (q (q (w 0x228409282830b86 0xc6455387950d9a 0x45c090828313b2 0xa0e18c86511142) (w 0x26ec3d983eb10a1 0x28ac018810e87d7 0x114429745c39446 0x20f43d8884313b3)) (q (w 0xfac27481870b86 0xfae268846d0c46 0x149c5a5c64909d1 0x1f044ec888896f3) (w 0xfac5bc89a710d2 0x108c29386830e96 0x2b7402b8067076e 0x31408d8b7d092a)))) (q (q (q (w 0x132426883930852 0x554301847708f2 0x1e5434a86510a76 0x156c14185071156) (w 0x29743c5876903f2 0xc940e987930e42 0x1e3447088a50a6a 0x115c2568319154e)) (q (w 0x143c21440c58bce 0x74c19280c501ba 0x115c2f3853503f2 0x1e3445288e1095a) (w 0xc64553878b0ed2 0x1640b040c58506 0xf0a1f5ca6906c2 0xfac3898495000a))) (q (q (w 0x144c1f9868514d2 0x1e2c45587950d2a 0x11dc23c84030992 0x238422b84ad0bce) (w 0xe6418c8aa70f1a 0x238422b84790742 0x12b418c8aa70f1a 0x11411044298bce)) (q (w 0x49402c8495008b 0x1af40ac8ab48f83 0x1f0406d865b092a 0x22ac3ca86cd08ae) (w 0x269e06e80eb0f16 0x39c06c8ac71139 0x194421489a70392 0xc645538283018a))))))))) (q (q (q (q (q (q (q (q (w 0x210a52ec5e7095a 0xb542ec891b0a1a 0x2de651183f70fca 0x3640e486491461) (w 0x2a9c21480e7134e 0x29742f384ad0632 0x442062c283018a 0x2cfc3b487250c8a)) (q (w 0x2a9c3c588ab024e 0xc9459341118632 0xaac11181cd04d6 0x1643e082e90b8e) (w 0x44406d81f515b6 0x1e5436686f50bce 0xf43c688a511c2 0x2cfc256845714e6))) (q (q (w 0x2a9c3c588ab024e 0xf641080c50632 0x1de0078077012d 0x1dfc0ed8235055d) (w 0x1af435b84c7156a 0x1b7c03683b90f02 0x29a4532865b0cc6 0x1244092811b024e)) (q (w 0x80a04bc4031156 0x2c5c0ed82230466 0x194442b40c5956a 0x446577822481b7) (w 0x2994101c017003e 0x46c3ca86cd0776 0x22ac24888a1024a 0x11dc23c84030f16)))) (q (q (q (w 0x238422b84ad0bce 0x9ae18c8aa70f1a 0xaf41358203012d 0x1e2c45087950d9a) (w 0x12b42f3847708f2 0x2a9c3c688e108ae 0xeec53242038632 0x1244092811b012e)) (q (w 0xe1a04bc4031156 0xa0e1c0826b8c92 0xabe42689f3101d 0x7bc15785e30505) (w 0x25c00b801f0442 0x179c23b84790406 0x23843ca86cd057a 0x48409381170f1a))) (q (q (w 0x1e2c22b84ad1142 0xe32101c319154e 0x29c1b980b31382 0xb5412182330566) (w 0x72458b81db049a 0xd543ca8681057a 0x19ec0888a230ffa 0x198c35b80c5077e)) (q (w 0x1e54366865b0d7a 0x115c2568491057a 0x9ac553878b1156 0x39c075815702b2) (w 0x36c1c0820301b2 0x49c08d81250242 0x1b3401e88a1022e 0x2ce18c8aa70f2a))))) (q (q (q (q (w 0x299451b842107e5 0x446247811b14d2 0x13a43a585130d05 0xe1444e85270c46) (w 0x213c4ec87b282af 0x55c0df81bd10a2 0x8941cd84d10a0e 0x149c00b86cd003e)) (q (w 0x2e1c20181111432 0x1e4c39084790992 0x11dc3ca8695007a 0x238422b84ad0bce) (w 0x2cc18c8aa70f1a 0x2bb432482ae82af 0x894146822103de 0x55c55387950d9a))) (q (q (w 0x4840888017003e 0x1c8401e8117024e 0x2e1c05984c90f26 0x11e420187950d2a) (w 0x115c25685e708ee 0xc64553878d11c2 0x1b4031893e82af 0x55c24a81610846)) (q (w 0x11dc23c84c90806 0xf425684570bce 0x1e3447087950d2a 0xc64553878b1156) (w 0x144c33341578166 0x179c1b0878d11c2 0xf7409280eb01ba 0x2a9c3c9872108e2)))) (q (q (q (w 0x123c0ac84ad0632 0x90458180988407 0x9740be817f001e 0x67c563819b005a) (w 0x1ffc3f3885b06be 0x138c328817d9076 0x141c268820307f6 0x45c07380d90166)) (q (w 0xf409381570242 0x49428781108407 0x5f4280885a8487 0x192432888510fce) (w 0x48408b80d90a0e 0x90c1fd850d024e 0x115c2f3820308e6 0x1e34470803d095a))) (q (q (w 0xc6455387930e42 0x55c07580e70166 0x8941b9899082fb 0x21143fe81c903ca) (w 0x287c1c38a2316f2 0x1e5436686490702 0xc6401e817d154e 0x45c07380d90166)) (q (w 0x55c0ac8121024e 0xd8458b87c082b3 0x3a0bec6b91712 0x8fc03b420383ce) (w 0x3c12083f908a2 0xacc15a81810132 0x66c0cf81e703ca 0x213c1af8ac705a2)))))) (q (q (q (q (q (w 0x1ffc3f3885110b6 0x2dfc328807790a6 0x1c841fd84e307fe 0x134407380d90f26) (w 0xc64553815708e2 0x108c1f984ad007a 0x3740ac817d092a 0x1e2c455815701d6)) (q (w 0xc6455387950d9a 0x115c25682bd007a 0x5f420080b3098a 0x1b340ab80eb01ba) (w 0x108c15e803d0f2a 0x22ac2568159092a 0x115c18c8aa70f16 0x60605985170166))) (q (q (w 0x198c35e86b70189 0x140403b423f8cb6 0xfec1ca864910b6 0x21443f3850f07e6) (w 0x125421180e701b2 0x3740ac817d0166 0x1e2c455815701d6 0xaf401e87950d9a)) (q (w 0x1e34470818108e6 0x179c22b8319154e 0x2ca03bc651095a 0x2cc28b80770a1a) (w 0x606567852e80ef 0x210c41e884d09ea 0x138c50f8a0d0fca 0x22ac0be850707e6)))) (q (q (q (w 0x13142688457057a 0x9363a78b4a8487 0x1b3456d89410f81 0x9ae3c588ab0f2a) (w 0xba417386450acd 0x9ae1358b2503ee 0x90c12684e3143e 0x108c26287690dea)) (q (w 0x1e2c455817d092a 0xc6455387950d9a 0x90e22b84ad057a 0x90c5bf83ff0499) (w 0x1e4c3908471098a 0x3740be80e701b2 0x1b343c588ab01d6 0xaf418c8aa70f2a))) (q (q (w 0x602121c457095a 0x210c41e84f50a02 0x2834283884d0fca 0x192450f826b143e) (w 0x125421187690dea 0x2a9c3ca878b1156 0x60625684570632 0x6041ca850f07e5)) (q (w 0x1e34470824308e6 0x125421180e701b2 0x3ac06e85e702fa 0x1e54366878b1156) (w 0x12b415e8319154e 0x2c5c11140dd88ae 0x143406e417d8442 0x2cc0ab815900ee))))) (q (q (q (q (w 0xf54532403d807a 0xf5449f4077802e 0x12540b08423002e 0x100c59f84c90167) (w 0x37622b847708f2 0x88a01ec03d1041 0x8e437f415784e6 0x19444134159868a)) (q (w 0xb0c12885a88303 0x20d459081d10473 0x29a43bb87950ce2 0x11dc23c84031142) (w 0x238422b84ad0bce 0x2da121caa70f1a 0x1b54147822304e2 0x714263877f054e))) (q (q (w 0x1e0204ac4e9012a 0x2ad40e5809509ae 0xeec1e983b90dee 0x25c03b8a6502ca) (w 0x1a0436686950486 0xe0409081270f2a 0x1aac534874f0cc6 0x195c33c865b0d7a)) (q (w 0x1e2c45584910236 0x11e420188a1024a 0x115c25685e708ee 0x1924553878d11c2) (w 0x2540768834812b 0x25e28d83f8812b 0x1144011852f086e 0x6f44fb87af0b56)))) (q (q (q (w 0xd6c1ac87e303d2 0x20c441c8377071a 0x20943fd882f1052 0x6341238158838b) (w 0x7144b782c3054e 0x192414684d10702 0x7c110822504d2 0x11e41c9839b0742)) (q (w 0x3ac0318a1908ee 0x48406d80950022 0x115c2f388a1024e 0x19c43668695095a) (w 0x2a9c3c688e10f2a 0x180c0aa803d0126 0xaa41f589d4812b 0x2ca121c1d112de))) (q (q (w 0x13245c388ab0222 0x115c23b84790806 0x19c4ec87ae8167 0x20bc4ae8b8f02c2) (w 0x100c26884c90a0e 0x14ec22b847708f2 0x23843c987210166 0x1e2c3ca86950f1a)) (q (w 0x90c2f384ad154e 0x11e420184c90ce2 0x1c84059845708ee 0x1a543c688e10f26) (w 0x12b4553878b0f2a 0x55401e80930bce 0x2752059c0950c06 0x140429641118a1e))))))) (q (q (q (q (q (q (w 0x256c41789e10487 0x141c01e80b301da 0xe1441340b3812a 0x93432481c4849b) (w 0x28640d18a3f0022 0x11dc1c984d1012a 0x1a540b083a10736 0x11e400f8225051a)) (q (w 0x1e34470845701d6 0x1e5436685e7095a 0x55401e8093154e 0x68e05980630c06) (w 0xb0c1538247164d 0x89413481a312de 0x11e4201801f0442 0x2cc075806308ee))) (q (q (w 0x12b422b85e7012a 0x23843ca86710d9a 0xf40498aa70f1a 0xf6327860302aa) (w 0x2a8422940939042 0x96449682f6812b 0x2ce319838d0b9a 0x1344328856310b5)) (q (w 0x238423b86490302 0x12b422b8aa70f1a 0xc8c3ee41818bce 0x128a0d1c53b0f92) (w 0x2040b6816f01f2 0x45c0e2c3231122 0x68c41a853b1142 0xd4c3d041a38126)))) (q (q (q (w 0x19240d1424d81fe 0x11e423b84d10302 0x115c553878d11c2 0x3120c0c5e7095a) (w 0x1a0c39386b10d7e 0x1dfc16f817c8347 0x1ac436180c484d7 0x68a138c5370dbe)) (q (w 0x32c138877f098e 0x131c13541a3847e 0x1bda11fc6df0d6e 0x131c1e1877f0e2a) (w 0x7c110426b87e2 0x1dc1dd81f714ca 0xe6c1dc893884e3 0x1ae42b0817c8507))) (q (q (w 0x32c26387110efe 0x100c532893f074a 0x288441a43258086 0x131c26b864706c6) (w 0x25944d2884c870b 0xa3441a839106aa 0xc941c3c01f044a 0x1e5436681170bce)) (q (w 0x12441df83bb1142 0x12b4553878b1156 0x8cc1b7432588ae 0xa3410f81db046a) (w 0x15842ae83850c8e 0x1c443bf87030d72 0x32c09484c70e12 0x5c03b893f074a))))) (q (q (q (q (w 0x179c1dd83bf064a 0x100c3cf87950d9a 0x1e2c45584910086 0x228422b84ad154e) (w 0x1ae406240cb8702 0xe9438487110d76 0xee40d140c5870e 0x115c2f380c50736)) (q (w 0x1e5436681170f16 0x2b8c0218403154e 0x22ac24881170196 0x115c2568aa70f16) (w 0x23cc54840c59142 0x2d3421286470c22 0x88417082df04d6 0x13443cf8a65003e))) (q (q (w 0x10c095827100ee 0x198c11f40cb8806 0x115c1cd828306c2 0x10c095827100ee) (w 0x32c41a41a38806 0x1b342f380c50346 0x1e2c45584910f2a 0x228422b84ad154e)) (q (w 0x24c3ec80db0c92 0x1e34470847708f2 0x115c2568aa70bce 0x7cc47440c58302) (w 0xc843bf40cb877e 0x68e32788848303 0x662062c0c50092 0x76e178819986e2)))) (q (q (q (w 0x3c426b84e51271 0x8fe0098a38846b 0x1f72038c0b900e1 0x16dc323426b82da) (w 0x2272170c3f10c32 0x24c3ec43258ca2 0xa3e14786d086df 0xaf406280d91361)) (q (w 0x45c0b6438581b6 0xe1443f88a1070f 0xaf406280d90126 0x21444d88b1c870b) (w 0x3641c28049011a 0xb0a046c2bd018a 0xb82062c1cb048e 0x22d4141823706ce))) (q (q (w 0x72c3bd8a6504e2 0x4ac454836103a2 0x19c436686f5054a 0x1244021879f0f2a) (w 0x100c450878b1156 0x12b42f3847708f2 0x2a9c3c688e108ae 0xa0c5a0859c84e3)) (q (w 0x38c22b8399072a 0xe1606c816c85c3 0x16da1e9c8a1022e 0xb8c32381f7084a) (w 0x8dc1b382ab0c36 0xf560468834846f 0x8e60e882390e59 0x9c2059c4eb0165)))))) (q (q (q (q (q (w 0x55a138c8a9039e 0x1b441b6864704da 0x131c0e5877f054e 0xeec1418ab50dbe) (w 0x1b3411c8a6500ee 0x1e7c45287950ce2 0x179c23b84790806 0x1ddc32e878d11c2)) (q (w 0x10c32d86bd06c2 0x2a9c3c588ab0922 0x4cc4508457095a 0x1e2c45584910086) (w 0x228422b84ad154e 0x17342ec81da80ef 0x22342d686331092 0x55e19781338c6a))) (q (q (w 0xaa416482c703a2 0x19c4450811700ee 0x11dc26886230f2a 0x238422b84ad0bce) (w 0xb0a11ccaa70f1a 0x8e40e783a102ae 0x22843ca8671022e 0x179c23b84d108f2)) (q (w 0x1e344708457095a 0x1e543388271154e 0x282c50d4157954e 0x5a402b8ab5044a) (w 0x1e5436684ad073e 0x1d1a11cc777154e 0x8e4239873d13ae 0x12b422b85e703a2)))) (q (q (q (w 0x2a9c3c688a511c2 0x140409942398c46 0x4ce07987f306b6 0x4ca136c35b0fe5) (w 0x3d432d86bd0472 0x10c06c8acb01c6 0x2a9c3c588ab0922 0x228408b8457095a)) (q (w 0x2e4598413382ae 0x91c12780b9844a 0xd9c30d86468473 0x10942138239068a) (w 0x197437e841f164a 0x93c1cc8a04849f 0x179c0e883a3058a 0xb12127c2a50c46))) (q (q (w 0x1b4405381cb0472 0x2c945a9836906ce 0xb841d283ef07fa 0x197433e8acb0e22) (w 0xfae15280e301ea 0xfc615281cb1169 0x1b7c3bf86110c65 0xd14123821f03ee)) (q (w 0x8dc1f882c5065e 0x93c1f5847309a2 0x4cc53182a50386 0x1c643bd86ad0dfa) (w 0x3d40718acb0cba 0x179c1b7815701e6 0x19c436686f50126 0x1e3447087950d02))))) (q (q (q (q (w 0x1244021879f0ed2 0x12b4553878b1156 0xe0431188a108ae 0xfc2099c3d501b6) (w 0x4cc442415783a2 0x4cc04689e08267 0x1de3248076846f 0x1924426897b101d)) (q (w 0xaa409482c7065e 0x192426b83448253 0x1afc37d8ab50196 0x9a406286d10cd2) (w 0xb0c1108225054e 0x1b340e780170592 0x124402187950ce2 0x100c450878b1156))) (q (q (w 0x12b42f3847708f2 0x2a9c3c688e108ae 0x10c09480768087 0x22842f383250702) (w 0x10e55387950ce2 0x45c32480d904d5 0x9c2021c8a10086 0x1de55387950ce2)) (q (w 0x10c03b83d30fb9 0x192404982370266 0x124188882e8087 0x10e327808d0086) (w 0x1a0c38683b90749 0x100c274874b0e9a 0x21943ba888480ef 0xd6c41d408d8f7a)))) (q (q (q (w 0x135439340c58fca 0xa44147412989c6 0x220428087ee8267 0x217c28087e8846f) (w 0x9ae32f8850849f 0x4cc1348b310441 0x2c42134c65d0da2 0x100c532427187de)) (q (w 0xe2a147c47708f2 0x73c454432586b6 0x71c0ca436f81ea 0xf565b989f687a7) (w 0xa0e1ca83bd0505 0xfcc24a812d1595 0x38c22b83950506 0x112096c5150a22))) (q (q (w 0xec1104045807e 0x11602284950082 0x215c4248a5b1015 0x194428b889b0fb2) (w 0x88a1f7c0430126 0xcec16143f180ae 0x4ac32b44278396 0x13a403b874b092a)) (q (w 0x4ac33044298806 0x1e4c199818902ae 0xb1c56d836f0dea 0x12b42f38477054a) (w 0x22a43c688e108ae 0xc4455387950ce2 0x62428684288313 0x238423b84790992)))))))) (q (q (q (q (q (q (q (w 0x19c41b788ab0f1a 0x2b6c2f3878b0f2a 0x115c2568aa7054a 0x7dc59241898622) (w 0x4b424a842985ce 0xa9422b812f0a2a 0x186c194412d81c6 0x72c16088b506ce)) (q (w 0x19142b542c1854a 0x8e2194c1f716a6 0xc841a28233014e 0x8ce19486df0efe) (w 0xe541fe82c1058a 0x143c289817907e6 0x22ac09681c307d6 0x3cc22b82a50ed2))) (q (q (w 0x195c37d86a91596 0x196c33d80070d2e 0x190c230412d81c6 0x8e617382e503ee) (w 0x8e424783db0465 0x70c0bc82c1058a 0x13a413883ff0a2e 0x19440968473098a)) (q (w 0x238434086cd0dea 0x1e4c39087690f1a 0x1d3c07985e70f16 0x195c37d86a91596) (w 0x196c33d80070d2e 0xdbc021818901c6 0xa9456d87950ce2 0xc4422b84ad154e)))) (q (q (q (w 0x10a2049c09307de 0x1434049412d891e 0x131427440938086 0xe7c08841798a96) (w 0x74422b817908e6 0x446565874f01e6 0x142c28484011721 0x38c565865d0222)) (q (w 0x2b6c04981d11152 0x179c1f782a506de 0x19c402184ad08ae 0x1e3445288e10f2a) (w 0x24e3248311154e 0x4461de805d07b9 0x20ba0bcc1f70ad5 0x222442188511456))) (q (q (w 0x8ce28680428313 0x5f41d2870f0d6d 0x125401d804107be 0x9c600084230842) (w 0x1740be80410929 0x1b4c49f86b7077a 0x154a000c00104e2 0x38411a405d8baa)) (q (w 0x20944fa87fa84e3 0x190c3bf42c18f92 0xdbe296882e8643 0xc841d2c12b0d15) (w 0x23cc42b42ad855a 0xf0c16f84948643 0x7c1cd80170442 0x1bdc156877f06c2))))) (q (q (q (q (w 0xfae28988ab08ae 0xd8400f80170441 0x71c0c84429962a 0x6411282470522) (w 0xd84593801f002e 0xab430d817b0ca2 0x7c40fb86f707d6 0x1aac38986970852)) (q (w 0x1b4c34286cf07e6 0x145c00085130db2 0x11dc23c84c90806 0x1bd425684570bce) (w 0x23843ca86a10d9a 0x1c843c588ab0f1a 0x661838aa70f26 0x64600e82831649))) (q (q (w 0x5f2148c01307c1 0x10de0fa83eb807e 0x4c40fa83eb0929 0x7a21f5c6b30cb6) (w 0xe541e144618b5a 0x4cc12282948947 0x2e2c15586b51422 0xa0c56d8045086e)) (q (w 0x115c1f587130322 0x22ac3ca86cd0dea 0x1b4a0c8c01d0f16 0xab437b87150946) (w 0x1e2c22b8191000a 0x144c28787950dea 0xc1c5538019091e 0xa420c8c5e7095a)))) (q (q (q (w 0x13441b7429187fe 0xfdc3b083208947 0x31c09884a3046a 0x1e2c4558507092a) (w 0x24c00c80d90ca2 0x13440218513007a 0x2a9c3c688e108e6 0x84c31183ef060e)) (q (w 0x8d625685e708ae 0x9c436c829101ed 0x15cc44940f78222 0x176416a86350a9e) (w 0x7bc19085cd0baa 0x3c411083f7111a 0x36418380130036 0x914368401b876e))) (q (q (w 0x2e2c15586b51422 0x1c4c56d8045086e 0x3dc00d83eb164a 0x22ac3ca86cd0dea) (w 0x143c3c987210f16 0x238423984d10a26 0x115c1838aa70f1a 0x8d424784ad0bce)) (q (w 0x188c1f780190ca2 0x84c01e80430126 0x86410a866a8037 0x1c541a183c307c2) (w 0x10241ff87010dae 0x7c41b386f70816 0xe9415686d90472 0x1407080c9162a)))))) (q (q (q (q (q (w 0x1bd43c8878b0036 0x19443c987210f2a 0x143c01e80930032 0x1e3447084730a26) (w 0x188c1f78307154e 0x123c25685e708ae 0xdbc1098043046a 0x179c22b847309a2)) (q (w 0x1e344708507095a 0x24c1f78307154e 0x6e10980430c46 0x2cc410c86dd0265) (w 0x91c1e941118cba 0x186c0bd82690266 0x4440be82df0efe 0x1c34b865d162e))) (q (q (w 0x952099c6570d62 0x29c36a80b90316 0x190c17181f1042a 0x1b3437a877f0c36) (w 0x215a05cc6630d02 0xb7c10f81c9142e 0x2dc0e3418b8546 0x7c412580a7032a)) (q (w 0x5ec1128223116a 0x62c3bf80b90c36 0xe5420284070266 0xc1c2f383f307fa) (w 0x1a0435086cd0dea 0x1a5c1b0847101b2 0x20d400e80c7000e 0xd8433d86ab0dbe)))) (q (q (q (w 0x31c0988b1f07d6 0x6c00e8191092a 0x1e5436684ad08ae 0xc1c553878b1156) (w 0x24c1f785170032 0x143c3118651007a 0x1e10980430a26 0x4b4171864502f1)) (q (w 0x215c1aa82d50546 0xe54088821f0392 0x143c06c865107e6 0x1ac40be84290a26) (w 0x22ac3b4878f0cae 0x1bd458a84ad0f16 0x6400e800703ee 0x1b3401e80430126))) (q (q (w 0xfbc1838aa70f2a 0x24c41a82130c46 0x8fc5b3401b8426 0x2c543c7801b08e6) (w 0x64289800703ee 0x10c25685e708ae 0x1b3437a803d0126 0x22ac3c688e10f2a)) (q (w 0xc1c553878b0ed2 0x1434109862307de 0x602003c2130086 0x84c119401b8556) (w 0x10401d817c816f 0x11458b8b8b092a 0x84c32483ee8173 0x4fc2ff827c825b))))) (q (q (q (q (w 0xd8436d82ac8267 0x144c00083f30e4e 0x12b42f384570a1e 0x1bd410980430126) (w 0x1e2c45587950d9a 0xc1c55387930e42 0x3a000c01d025a 0x5ee0b6801d826e)) (q (w 0x1f744348081008e 0xe54324843b1072 0x24c021848b0002 0x3640038213007a) (w 0x9c407b80b88003 0x1ae438580e101e2 0x24c1f987270db2 0x22ac3ca86cd007a))) (q (q (w 0x13143c987210f16 0x2a9c3c688e108e6 0x10c25685e708ae 0xa7450440b98426) (w 0x5fc016825d0132 0x287c559819f05ae 0xfec27287f71072 0x1f7442d880f0172)) (q (w 0x84c049803d0c92 0x134405b80d9000e 0x1e34470800108e6 0x115c0968307154e) (w 0x10c28984ad0bce 0x84c02185170426 0x5f402b81708003 0x8fc3c786570d62)))) (q (q (q (w 0x1b344558769162a 0x2a9c3ca878b0dea 0xfbc3ee830703ee 0x12b406c80010c92) (w 0x1c109803d0126 0x192400c83ee8003 0x10c01e80010a1a 0x632882130126)) (q (w 0x20ba003c50f1699 0x20ba00cc8891362 0x143444488510f2e 0x84c04980430092) (w 0xb632480010a76 0x94c22380710449 0x29c0e68a1b0efa 0x186c46081f30196))) (q (q (w 0x14d40e187230c82 0x19dc33f86af0e5e 0x1c9c1f98683169a 0x108c28685170a1e) (w 0x38406480c7092a 0x2294455876908ee 0x1e2c366868111c2 0xb455387950f1a)) (q (w 0x12b42f38457000a 0xe841098043007a 0xb6000839f0732 0x1e240f5823b131d) (w 0x20bc00c83550062 0x214444488430312 0x84c0498049016e 0x6632480010a76))))))) (q (q (q (q (q (w 0x213421d813f05e9 0x1c616089b10fba 0x20ec3ff813310a9 0x7e403888270f9a) (w 0x143c28987270cba 0xe841cf802d0a2e 0xf404980430916 0x1da432480010426)) (q (w 0x238423b80d90f16 0x179c00c8aa70f1a 0x23842398457095a 0x115c00c8aa70f1a) (w 0x1a00cc4ad0bce 0x2c5424a81f70846 0x12b422b80050256 0xda45934005860e))) (q (q (w 0x11415582e9039a 0x1e0988adb03ea 0x143c28987270cba 0x11cc1d0839f000a) (w 0x1b3447088ab12b2 0x1e543c6878b0dea 0x115c00c8307154a 0x84c02184ad0bce)) (q (w 0x20400740058002 0x203c09f81c48033 0xdbc19187dd109a 0x5b407c800e805b) (w 0x4fc0a08081008b 0x1f3441d894d0ffe 0xb629d802d104e 0xabc0d6855b009d)))) (q (q (q (w 0x203c09f837705ea 0x13e19187dd109a 0x20e44128a5b0ff5 0x2e0a027c04f0f92) (w 0x1e34470847901b2 0xac45b2813f154e 0x1f3441d88510ffe 0x145c016804f104e)) (q (w 0x12b42f384570a1a 0x10c2838093007a 0x1924000853b0426 0x11e2016c00509a2) (w 0xd6c586404f84e2 0x4dc09e801880e3 0x9c200cc1c51122 0x139400c8479000e))) (q (q (w 0x1f7421d824d0fee 0x14ec2f384570916 0xc1c00284d10c92 0x23843ca86cd0dea) (w 0x2a943c588ab0f1a 0x144c00084ad005a 0xc8c109803d0086 0x1426880010a76)) (q (w 0x141c049836f0426 0x10c05b800509a2 0x632888570426 0x2b6a002c173019d) (w 0xf6a003c2a505fe 0x2b2a00cc4230842 0x2344589402d800e 0x10e1a58688807b))))) (q (q (q (q (w 0x964579862115cd 0x2bb414b835d0d12 0xdc4344409386aa 0xdd2053c3910716) (w 0x2de1a589e50d12 0x14d42a340b9814e 0x12b422b802c818f 0x32650981fe805b)) (q (w 0x20ba065c58f1551 0x1522067c7d301da 0x3cc3e440e18a6a 0x2a62078c95b0f86) (w 0x2b7207bc77100ae 0x4b61898121035e 0x4ce1be837b0481 0x2d8a09ec35b014d))) (q (q (w 0xc2445040438086 0x96c31a4141824e 0x5fe4cb87ca82fb 0x13a0c0c6150999) (w 0x179c22b83b90506 0x12027c4d7095a 0x75416240058552 0x62e0d483f88313)) (q (w 0x2a420c8c0011041 0x90c07841958126 0x10e02180a68387 0xe440e2c29b06e5) (w 0x1a244ed41c78716 0x7e61ac834b039b 0x6540d14219838e 0x1db20c8c8570322)))) (w 0x20d20cac73f11c2 0x9cc10041918322 0x11e400983dc8403 0x2338736))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,544992735355641897),(2,1072080858955935917306779172883),(3,933443362874238885030605004807),(4,900812294652559497),(12,99135754559057272326660164),(13,124825870961233410457559095),(14,716156463525970052),(16,124521868339641412000743429),(17,62871669684270893469147278),(18,792726454291046533),(22,1012748897858443669405427998741),(26,71335183677961894102401192),(30,103064726547790922779271190),(33,1139516820879122591),(34,815235655261012100),(35,10268868743),(36,15099961385),(38,125352446599209),(39,56494644222704111030465741333138128902),(40,11208433799),(41,1035945575865442455),(46,1130533264413204676),(53,812120101089506725772176728081),(56,9335079442971305943188),(59,20605062413339159585956242541011763204),(62,99516071157893),(64,110513066549381),(69,954862087519273109),(70,120952722096144),(71,47189460025189667374672626098035130385),(73,1139534413736353961),(74,76472860066824049839800464),(75,1013432525530955935),(79,5801001898111737049873366395265028),(80,571695147521385064611347100862937682837521),(81,12953550911),(83,106115490046121),(84,36573474445607390108893204),(89,76472675527316921807986838),(91,1139516821281890473),(92,139101174423721),(94,124807187701924),(98,9334903781686459678748),(99,107598678076773038438522916),(100,7261830578286269596025549368918039),(101,1040457421158686884),(102,841834288957424684238159142931),(103,8264952076524132671509),(105,981886983952621719),(107,100067639189659),(109,1572985),(110,3813890259493081893113604594715284416711802900),(111,19275712700806748665472476677243322387),(112,107598678058758090038738980),(120,810733705034899477),(123,108506147186711909504696388),(132,7221164273386064983183097988948036),(136,421962099169876884957109614439758919942148),(138,31133566489239492302766102),(148,1783494178157273166),(150,20106926453279003920802055338839973908),(153,105015642783903),(154,25993897505195122300600324),(158,1139516820879122589),(160,36573843389496063554936857),(165,999917328669073543),(167,999917328870596740),(168,4990002658265853808802149428289682),(171,51508761355088410957428944206399848452),(172,37479061866046405432672284),(173,93996048654502607250948104),(177,693273021061321329719944331281),(179,139101174423733),(181,84122706968597),(188,108202919607636518030991401),(189,716156463324643460),(190,1139540462862180517),(191,6715317487940734992405),(192,126035128804232467466305562),(193,123709488234655),(194,123709488226505),(196,762606126775075623240781414445),(197,1139534415414280393),(200,4464580488033418608692),(202,6957492948538593123541201208361028),(203,2474681780119004701627357191184404),(204,106115691372716),(209,1835129),(212,139103322087625),(220,1906764406487444062654903225622548),(225,76472860125356548122386453),(226,869299743322611871),(227,106115489931423),(230,869296994207998111),(233,881448370657337264749968433157),(237,9076667379610442629270),(238,9334921796642577686697),(252,1139516821281775775),(255,7261830578286269596025549368918022),(256,10847185470977632165894),(257,1031423831544316038),(260,9076870067985376010409),(262,609136625549358441920936198312),(263,1067469673342738564),(268,139101174309023),(275,1049431632984088724),(281,56498842738442446778838866921559474181),(283,9335079443514820132892),(284,4605659275829326494095734590263079093867454486),(287,89464347826474012186419205),(289,139103322226845),(295,9335047906772287815708),(299,9335097462319832506541),(300,1139531664621707438),(303,70126147096801536703266948),(305,1139548159980830924),(306,15906668685),(309,9335047902374241239068),(310,139101174472732),(314,11437233557518980341775),(315,7261357684282907819923501408944169),(319,131404593086639),(321,27204041057644087159070738),(322,959382182505652371),(325,106115020087312),(327,462803294846874055095127097741814030974980),(329,79169199677481),(330,2361444477154332344336),(334,106115355779217),(342,68627683116605125258552477582379900947),(349,19275915527383199544317861489042161672),(353,11363464596172608667668),(358,16712007863),(366,8376892688969619483514553105850423),(368,562165745724109330311541754612762760355846),(373,2535603289261842429467073706270749),(374,104465886920854),(389,92363339276341),(395,99135643833552435346219033),(401,9335079442971306139816),(402,139101174481053),(403,1040449725517078678),(404,59489240615874778846687620244458348585),(405,130307229188301),(406,11363577188362450542617),(412,93090424349583742737989661),(416,1761400),(420,106115557081245),(422,139100905971886),(423,139100905914525),(427,102762421305909871135719444),(430,139100369068205),(432,224851335888900),(441,106115691282591),(444,1720513053747560510),(450,10268885013),(451,10268868631),(459,812120101569158104334538973254),(465,487333532955966191557898434356806246760452),(466,11437373172956122243091),(469,959382182841196677),(471,1031445275242299525),(472,954875284611965081),(474,125359158239381),(483,309521885785468468857410125844),(486,609136020865038158979241525385),(487,841827035254919523731119710245),(490,51180409871725902642736388696281882644),(504,89465565527763906139070502),(505,224306412503116),(512,1837521980522930254),(521,139101979844796),(523,887303695062114436),(524,1139546510713127093),(527,12027736547755672788998),(531,93089354384378223936118804),(534,15101296847),(537,16040648878),(538,2039913),(546,109957673000977),(560,76473302878739515617616004),(570,12544200349672429617172),(574,1072132547803592818863674662937),(575,487338849888236706186831970438570788069413),(591,122060220711062),(592,122060220588179),(594,762606125262424593148619759641),(603,12618117929806504517705),(613,135802303979668),(615,1139534415481462938),(634,139102919237789),(661,1013431976714674377),(678,76473782530143369633038533),(680,9187528004530670469273),(690,108202919607636519171989555),(694,136905171460325),(722,107599010100150317097787465),(723,3481957),(728,9298203974172413624516),(730,4095641104608263618604),(733,15975173132598267756582),(736,945894392933638166542572634174),(737,626461740068109465145184551058),(741,15643388477438490722354),(750,17282053251296826546201529867038933014),(752,9335160511064878760114),(779,344407298485793898796376122307242885414932),(782,1139548706582012052),(789,15101198431),(811,213856219611140),(812,10268885125),(813,216055242866692),(814,218254266122244),(817,222652312633348),(818,107598678076773038304157764),(822,2089320948503085798942478038278166),(823,3514653),(824,3547445),(825,15237262836703147900950),(831,3350799),(832,3547409),(835,6937396204549960823247527316365320),(836,106115355779241),(840,99437395542479395497361416),(841,3514649),(842,3547417),(844,1139547610291904693),(845,3416349),(846,100066162040855),(847,84122639433780),(849,1107986125795221654),(851,3547423),(858,3252517),(868,3481897),(870,3547433),(872,217707194990636),(875,224854020571180),(876,37480242601799905253621788),(879,224307217989731),(881,2531609),(884,2109625644956638050465994297081897),(885,93997819650028871591690248),(887,3481959),(890,3547447),(892,16711999717),(898,1040435979809554582),(899,762606126775057607192803090452),(907,3579060210201176481821),(911,3481929),(912,3514697),(913,15385134060406556999730),(915,217709342736460),(916,15790962430028167135282),(917,1032468592268291441402105470996),(918,7221300422609028972431230869250068),(921,3514711),(922,35062427851553545898213396),(924,3514709),(929,17282053251296826546188019068156821526),(931,1032473428561865710277509947433),(932,1026930674324283433),(936,51177630745803016331848049084952788996),(937,51177630745803016331848049086362189830),(938,8412530547011919970441),(939,1040457421293019305),(940,12654745688531666354198),(941,11437526309087281061919),(943,9335183005420965167254),(945,106115489849489),(948,3383655),(950,6896645719727638112269359454502980),(951,130305081442477),(954,123709823721617),(956,299612924825269208975067521044),(959,15237560107816880586802),(961,12618117933655130808342),(962,139101174423697),(963,860283745827127432),(964,1026924081684324520),(971,1139536063003795624),(972,462800802483534729566910418882472429658118),(973,68916889132195395157598356),(974,7646755650474334818982092440109076),(975,3383679),(978,106115154444445),(980,900803498021822473),(1025,7895918079571503816727),(1046,7896161325634938413108),(1068,8597047495454515265576),(1103,103366958043230825345597513),(1104,36573843389496063554945046),(1105,12617996333166656921622),(1106,3416421),(1107,10367493556174091501590),(1108,11363739315200122454036),(1109,3383639),(1110,103669226351082535891025928),(1111,3383607),(1112,2547993),(1113,26599504225741491178561561),(1114,421966751508429429063767550270623247810564),(1115,693272719272588296476533399572),(1116,2810137),(1117,12617996333166656643094),(1118,93694961032856553415680031),(1119,102762974726247580644745236),(1120,13208364209916567396390),(1121,626473226044009926894504001668),(1122,103366367693365725098336287),(1123,981885336094474395),(1124,139104798736604),(1125,990909030104211609),(1126,16711753897),(1127,810713908456620072),(1129,103669669072943054303297556),(1130,36573474423088291454156820),(1131,2941271),(1132,93998262389909286474366996),(1133,1121496374115369014),(1134,881448370657337257603008897060),(1135,711634716654370846),(1136,3416405),(1137,8596867351469420511256),(1138,11363577185613537116185),(1139,9150274193224595308596),(1141,2040023),(1142,2039991),(1143,117110136283270),(1144,136905708085417),(1145,1139548159443738805),(1146,139104998891581),(1147,3088693),(1148,3136320334185749331972),(1149,2109620692288900960889202582781972),(1150,31131979875570177766735876),(1151,1139527817807241369),(1152,105015844151461),(1153,3416373),(1154,1906764406487444022109312037077012),(1155,103065206019002957306298388),(1156,19275591001400993670928681107156402196),(1157,1785062519713513864012229450694676),(1158,2924885),(1159,19275915559573569796066474858350149652),(1160,2353014557480190524965911041089556),(1161,1785062519713513823478733091405844),(1162,139102986403949),(1163,2454458795566432236774817058455572),(1164,107598235332395619655786537),(1165,1139548159779184797),(1166,139104798605500),(1167,36572293687334791498874900),(1168,968358042658717828),(1169,19275915564526236647572706930163220500),(1170,139101174366365),(1171,1108009218089869510),(1172,16712007911),(1173,110511590154375),(1174,106115489980583),(1175,102762421323924269040902169),(1176,8560320698775009566884),(1177,12618009843965539008582),(1178,93091568128783305247465492),(1179,3449143),(1180,3320765255821304053764),(1181,125351372595241),(1182,93091568025198314727579684),(1183,30226466255621554296102916),(1185,9335097462319832735908),(1186,11437260579666835972134),(1187,1396151622304178214),(1188,1866199586675050582155596822380552),(1189,102762273731957281459183645),(1191,12617996333166656921670),(1192,12654718666383810674710),(1193,130869466852459754039705608),(1194,869299744127836317),(1195,106114684543133),(1196,102762421323925919114084425),(1197,810733700538114069),(1198,8412616116498780954676),(1199,103366375415972),(1200,1040433780048076967),(1201,16711999689),(1202,106115557138606),(1203,7379400237759766667285),(1204,2353014560199572512209739983388680),(1205,103366375415941),(1206,963870386419851397),(1207,93090424309049696622772249),(1208,139100905971740),(1209,9335097462319832473764),(1210,2793753),(1211,10367466534026235920406),(1212,1785067471473744751977227037753366),(1214,19275672138467955724196192034754838548),(1215,6715326459403781218327),(1216,11437233557519181594646),(1217,8560320698775009263749),(1218,9335079442970970595496),(1219,110512261243028),(1220,869299744060948645),(1221,1787959290313760772),(1222,217903744076384856869003640863),(1225,12618036865012607475737),(1226,106115624247441),(1228,841837009925958029095454613524),(1229,1139547610291863733),(1230,567647482688687419338054847308033073520677),(1231,819750800968704151),(1232,117661166788679),(1233,2039862),(1234,106115154436246),(1236,23576857594774246954082331),(1237,19275591001400993670816077920654770184),(1238,2040039),(1239,11437256077716543168550),(1240,139101174407316),(1241,108202919607636520111628361),(1242,117112149426308),(1243,287230502265566441726428758036),(1244,900799093062967305),(1245,6896583826352857004366684597256212),(1246,136905708314825),(1247,12953444519),(1249,100059383668761),(1250,1499256),(1251,1022569908321500267456127115302),(1252,8781695141208258961583),(1253,13208332683068834390054),(1254,1783476585434300445),(1255,287233222348656069942127542292),(1256,99517748945029),(1257,15643230826159879274527),(1258,1837520880809992268),(1261,106114684649631),(1262,1139534415078768788),(1263,109959283810345),(1265,15101296735),(1266,139101174472878),(1267,1062976521021980836),(1268,102763306749625409194074141),(1269,9076870068535266418886),(1270,959382179284066437),(1271,135803981471877),(1272,103366958029716727928602697),(1273,869295344537821334),(1275,9335115476717939490980),(1276,8486322015906839584791),(1277,15100272733),(1278,7896021713497137275014),(1279,157906306158329487247986210662206088093716),(1280,1121500773102297238),(1281,108202698242201285109932073),(1283,93693817303195486557224967),(1287,7261870192367526602089158662348838),(1289,13208337187768711176199),(1290,693273021577830176428195479560),(1294,56494542830464644668688735767208443908),(1297,1139516820879220884),(1298,113944505377854945593819144),(1299,2454458795566284518677898422566920),(1300,107598678076773038438522948),(1301,1139516820879220900),(1302,9335043396581295685780),(1303,9335043399330074755220),(1305,881448370657337264750505599044),(1306,7221164292122016912313637610954820),(1309,1040449725718405270),(1310,139105066926284),(1311,693282995252875096854754394120),(1312,2031713),(1313,8412674679794329354372),(1314,2941239),(1315,12581228961202705154098),(1316,2064481),(1317,794710),(1318,102763306749625409193877529),(1319,1067478469435760772),(1320,123708951306399),(1321,287229897655078177119402115092),(1322,4300366066397728973297321344311428),(1323,524947029589566525060976656528),(1324,1139516820879040662),(1327,87421443178631),(1328,87421443252359),(1330,30225949719762040749342724),(1331,8412530547011919970436),(1333,2231322579063310946033274303594518),(1334,12654934865557425012774),(1335,1031445275242807497),(1336,1139540463198052540),(1337,103366404595866019574505497),(1338,13909124285543915864086),(1339,11437274090465718059030),(1340,120960574963845),(1341,693273020434118519865450110998),(1342,123709958094929),(1343,103065206037019005284663316),(1344,1031427680908943508),(1345,762606126184779812882075762717),(1346,1139540462862344349),(1347,1139548159443738781),(1348,1031441426750709908),(1349,11437841544018766741526),(1350,2056441),(1351,123709957988497),(1352,2064505),(1353,2474741203356326116778611925467156),(1354,1396146124611641369),(1355,117112082899092),(1357,1108007568553951367),(1358,8560081976655523029127),(1359,113643491678306920319852585),(1360,139103322087612),(1361,93091568025198314727579668),(1364,1044962122512498852),(1365,19275591001400993670946697155134767124),(1366,123709823754437),(1367,139104060408019),(1368,139102516814029),(1371,110511187476615),(1372,15348236068659913228344),(1373,1032478869281591418403330236437),(1374,1139534415078768836),(1375,959366238378950809),(1376,110512261243030),(1377,255042852133805447216663412740),(1378,1031427681311695017),(1380,11437508280944943357974),(1381,1842018980395655174),(1382,1013429776953229513),(1383,123709689569481),(1384,126451958227017),(1385,13872496536165005303833),(1386,6937351635686232000508412083757078),(1387,1022566885453503855081363529753),(1388,1139532205316579349),(1390,2454458795566284518677898422566932),(1391,255046176938117856474140295190),(1392,547204559681291156210543935508),(1394,10267844617),(1396,16711983273),(1397,9335097462319832539309),(1398,139101174407344),(1400,20273079937896837933621093754001047577),(1401,1031430430090764457),(1402,693273020434010430175254290440),(1403,8560320698774741164228),(1404,113643491678315717419524149),(1405,139102985756733),(1406,1139548159779242141),(1407,84114183200777),(1408,15385107028912718364722),(1410,92919001415813),(1411,93094261502034655320621092),(1412,12952510513),(1413,8744783632612264747156),(1414,9335079442970970398868),(1415,299612924825381807212760309785),(1417,103366958002694580072947734),(1418,11437373169657520111635),(1420,118209647943827),(1421,125357748330601),(1425,11437373169657520111647),(1428,123709689569425),(1429,1139548159443828909),(1430,1121524411662123108),(1431,1121524414682570823),(1433,1906764406487444022121956890583060),(1434,1835073),(1435,1044931881915957381),(1436,4300366067002634613973448747712537),(1437,711654505246302225),(1438,1117009261793714201),(1439,12617996332616766398486),(1441,222854899623056136557652131844),(1442,11437373172956055117849),(1443,12617969311018800898073),(1444,164715941505293788072680647035595744682004),(1446,30830929165428868883472390),(1447,10268860552),(1448,547204560013328044837371559956),(1449,93695551328666912121331753),(1450,693273021504043199033845661704),(1451,130869466852455905547681800),(1452,16711983305),(1453,735371445984768881072695320617),(1454,765073542712670575809599315990),(1455,31133566349611409837785129),(1456,103366736641765694752874521),(1458,15100870713),(1459,1886474566522255916040699057848324),(1460,16711999657),(1461,1139534415213011140),(1462,1139534415213011077),(1463,135802303979684),(1464,8783305928289494672221831728390182),(1466,93091014622876103306788905),(1467,810742502202318997),(1469,59485062437019034444343754795411193860),(1472,1139540463197888669),(1474,14647106637931078631428),(1475,693273021577830168731614085127),(1478,8296352310013491277394380142559236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2678450,get4 s2678450 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2678450 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20f211ac39b1685 0x23841194247930e 0x8ce3c987210f1a 0x822126c6df1601) (w 0x8262ff87570866 0x146c129c52107f1 0x646328819084ab 0x96e42a8043112d)) (q (w 0x36c05380b71521 0x976021880a816f 0x7b659b81ed0455 0x441080b71091) (w 0x8d41b0824c816f 0xfe2126c39b0732 0x148428d819f0836 0x70c2808b8106b6))) (q (q (w 0x1f143e680f10fba 0x67e06c816d0fa6 0xf6c1b083ff07e5 0x1e4c39082350466) (w 0x7c29f8a648387 0x8ce23c82c90806 0x1c15e81c3033e 0x19443ad88e10ce2)) (q (w 0x144c287864f0c92 0x1e3422b86370e46 0x123c08b8b45074a 0xa9417f863f05ca) (w 0x2dc57c87950dea 0x70e0c885e7095a 0x45c0e1819f08ed 0xaf431f82e5168a)))) (q (q (q (w 0x238422b82a505fe 0x1e5437a875b0f1a 0x6442f384ad15f2 0x193c3248651016e) (w 0x251410086468387 0x1b4419781888403 0xd8c1b483670716 0x186439182010dbe)) (q (w 0x15c1f083ff0db2 0x196c35e80db02d6 0x3d401684710cba 0x1e7c33882a50002) (w 0x45c32487930e42 0x238402783bb096e 0x1e2c455894f0f1a 0x22840958457000e))) (q (q (w 0x1bd432782ff0386 0x179c2568af90f2a 0x11e43ec80b70322 0xa9425b83bb049a) (w 0x1e344708457000e 0x1e2c455894f0282 0x4ac25685e715f2 0x64417f81c31142)) (q (w 0xaf40cf402d816e 0x63c05a808c809f 0x107c2748073031a 0x19d44a281fb04ea) (w 0x18e436887190e9e 0xd8432e86570c32 0x7c12587230036 0xb2416382330806))))) (q (q (q (q (w 0xa9422b804f08f2 0x401684d111c2 0x19c43c68457000e 0x1e5437a875b0d02) (w 0x50432786490ca2 0x2be43c588ab129e 0x4ac08b84ad0bce 0x64417f81c31142)) (q (w 0x13c23b4001816e 0x50445081170002 0x1944324864f0386 0x1e3437a88e10eb6) (w 0x2dc17f8af90f2a 0x12b42f384570322 0x1e14b83488003 0x272a016c0a70f4a))) (q (q (w 0x1f6a027cb1311ae 0x1b62039c7f501ce 0x8d423c408d8806 0x77c4b940b591c2) (w 0x50622783f8816f 0x115c23c8975116d 0x6265368a7282d7 0x14ba0c6c39f0db1)) (q (w 0xf44ac418f8822 0x1ccc06e403d88ae 0x1bb437988e10d26 0x67e2d682408323) (w 0x2b1405e89730481 0x8b41188279069a 0x70e0f180870b32 0x18ba0efc07914bd)))) (q (q (q (w 0xf72100c2630656 0xe641dd8b1315ca 0x24343b6423188ae 0x2d9a084c5f10212) (w 0xf744ac80190026 0x22ac3908739129e 0x4ac098875d0eca 0xeec49181150a92)) (q (w 0xe642f884570a6a 0x1f643098af08033 0x1f62119c5351136 0x11e439888ab14e6) (w 0x17c422b83990776 0x9c637a8a8a84d3 0xb92139c0190fad 0x2d5c3a242758dda))) (q (q (w 0x9f6093811484f3 0x39c18181bf02d5 0xa4630e891a82d7 0x155c2aa8033041d) (w 0x173c2e982d30067 0xf040fe8742841f 0x17c451a84728557 0x1a344578ac8855f)) (q (w 0x1bbc3d385c08583 0x16cc24887410e66 0x226216fc3bf0a26 0x1a8c1a642f58002) (w 0x268c17a4307822e 0x78c10786088643 0x1344529432b8b2e 0x17c41cc876c8687)))))) (q (q (q (q (q (w 0x2a0405e8032869b 0x2f6326889a8067 0x1cdc455871f0461 0x13444ac82318e62) (w 0x12ac2cb8201111a 0x182c432860f0b9a 0x115c59a8893119a 0xdbe17a80bd16d2)) (q (w 0xe641a6816b12e1 0x22320b5c4af08ae 0x2384564816b0656 0x2c4c3a2873f0dea) (w 0x12bc093830310ca 0xdbc44987d9119a 0x2da422b846d06ca 0x2f619082f5017a))) (q (q (w 0xb4c06c823108f1 0x115c1cc80190392 0x219444685f102aa 0x2334195860b0ba6) (w 0x2da4449832108da 0x12ac432401985ea 0x6617a88cd0032 0xb4c0e4827d04e5)) (q (w 0x9a411980d90546 0xeec25584570be2 0x23341958865111a 0xbd45b4846d1126) (w 0x21520b5c0190642 0xd5442b42318126 0xe6413480d90212 0x24c429410988ae)))) (q (q (q (w 0x11b419582310212 0x213a084cb69119a 0x221446681090126 0x12ac46687ce8213) (w 0xc8400c8109095e 0x660b580bd05ea 0x65205ec0691355 0x227c2f8839906aa)) (q (w 0x224c432888d10ae 0x115c23688cd0656 0x194c28684a916d2 0x20d417a801902d6) (w 0x1bbc2b282e48033 0x2c4c3a287410dea 0x13bc27e83f88213 0xe2c2d6837282d7))) (q (q (w 0x7e60fc81958c62 0x45439f88e11339 0x12ac2fa84571626 0x152208ac5350732) (w 0x22943918479057e 0x242a118c5f511c2 0xfc5a6427383ae 0x58459f84950a26)) (q (w 0xfe22b868f0e7e 0x275213ec05b02c1 0x115c01f8b3f171a 0x144c1df8a6a8547) (w 0x1a4c39c80dc857f 0x37637086e71156 0x155a181c127065a 0x166c43143218b9e))))) (q (q (q (q (w 0x1b8c0af432b8b26 0xdbe2008472869b 0x11e21b8c5970c19 0x18942a243758a7e) (w 0x14d41cc8115007a 0x2c4c39f88a50bea 0x17d4555437b88ae 0xf4e32588868787)) (q (w 0xcb41e1839901b9 0xa9407685f508ae 0x254c39d43eb824e 0xfde2cb82cc87df) (w 0xc0a1fec64d10ad 0x226a181c0ed0bea 0x233443243ff87fa 0x101e5b48892880b))) (q (q (w 0x5bc06c80570575 0x115c11942bb82da 0xaec3e582a50776 0xe6447685f508ae) (w 0x101c1bd81170776 0x102620282f48467 0x8ce17a80190466 0x102e5b4802d0fe1)) (q (w 0x7bc42489f31015 0x272c53981170242 0x1da445583bb06f6 0x115c1cc84790e62) (w 0xffc20380ed0bea 0x219400c823305ea 0x2182119c2f5119a 0x165c446437b919a)))) (q (q (q (w 0x8ce17a82330c1e 0x226a1bdcae906f5 0xf0456142338466 0x8cc255840887ff) (w 0x22d400a83dc8467 0xcdc19886f50e3e 0x11e41e1873b0e6e 0xbe415285f51216)) (q (w 0xa3c00f84788663 0x17d448188e10592 0xb2419b81d88813 0x134c1414337858e) (w 0x11e40c684768837 0x17d448188e10672 0x125400f8076831b 0xce4164847908ee))) (q (q (w 0x1bcc48188e10e66 0x17d422b82e50dda 0xe841394077854a 0x107e3ac88a284e7) (w 0x143c1b2818d04e9 0xbe415284570a26 0x108627783f884eb 0x6a4211c52d14a2)) (q (w 0x7f41e089788853 0xa9417c8a768867 0x143c1b28076886f 0x10e40d6407785f2) (w 0x10ee14b82588873 0x6e2223c92506b6 0x17431741b98a2e 0xcb202ec5ab074e))))))) (q (q (q (q (q (q (w 0x107c1c187450ce2 0xc340768b33167e 0x5621c1c127054a 0x9d403b41598496) (w 0x8d213ac12700ef 0x2cbc30743a78c32 0x10dc3798733092a 0x23b442484570916)) (q (w 0x45c1c287d8886f 0xbd400c80ed086e 0x2da44768846886f 0x14ec2e6820088e3) (w 0xdec305885f049e 0x110c0374495919a 0x19d41f983dd07b6 0x63432b83610e3a))) (q (q (w 0xa9411a833104e6 0x4ac247806f85f2 0x144c28780770262 0x188c00c821308ae) (w 0x251a03bc4370466 0x1e9c39186470abe 0x1cfc39986190dea 0xb7c4a7806f0e8a)) (q (w 0x4c409584070776 0xd944328077083e 0x23344d182a505f2 0x17d4109845702aa) (w 0x8cc17a86230032 0x1dc424406f886e 0xbd203bc2f511da 0x6fc046418d88e2)))) (q (q (q (w 0x1a54470815f08f2 0x2c4c4e787450e7e 0x23618685f508ae 0x7fc2e38535066d) (w 0x19433186b70d82 0x19c43b4871f07ba 0x11e439d87310e6e 0x49418685f5046a)) (q (w 0x6341dd808d0236 0x188c00c821308ae 0x143c2898233086e 0x6403b827500ee) (w 0x1de11984370c46 0xe64046c3610dbd 0x17d41e18a930736 0x1be03787d8831b))) (q (q (w 0x22320ffc38308e1 0x11e41cc884907ee 0xeec248873f11c2 0x1dc037838303fe) (w 0xbd400c85f508ae 0x23c44324077886e 0xe0a0ffc8db0bf6 0x1dc03781ff04ea)) (q (w 0xbd421b86230032 0x211a037c6530466 0x1de19582cd1252 0x184447088a5055d) (w 0x115c58981150e7e 0xaba08ac5350732 0x238445282310c22 0x1dac36080c883ff))))) (q (q (q (q (w 0x7fc08d81250cc6 0xe6429a811503ae 0x3b42fa84571246 0xe9c23940c98776) (w 0x2b2c2af84010e46 0xdac0fe85c105be 0x143415285f5131a 0x1d04377873f11c2)) (q (w 0x115c49987330f4e 0x215a0ffc0e30776 0x111c42b42318432 0x4bc0ff89b709a2) (w 0x14342fa82311016 0x1c5c3f989a30032 0x2da444983bb0032 0x8c61b9838a83ff))) (q (q (w 0x294a0ffc1ff0809 0x3cc2688801025e 0x213c24a82010432 0x233429d85cd10be) (w 0x8ce2fa837b0c16 0x1cfc26b80050169 0x273c15582df0e8a 0x1f14097836b118a)) (q (w 0x1f541b885cd03f2 0x115c3e180f104d2 0xeec00c85f5057a 0x1a22002cb690fae) (w 0xd6c57e83910c42 0x1f343e98005016b 0x644d181ff0466 0xe6408b82ba800b)))) (q (q (q (w 0xeec2fa8457022a 0x4bc5a8820083f3 0x1fbc40385cd01e6 0x17d40fc88810c16) (w 0x215c00c8ae90432 0x268c0ff8233000a 0x2d444240058032 0x183c2cb820083f3)) (q (w 0x2144135860b0b9a 0x7fc002818703f2 0x145c0798ae0800b 0x27e440487f10402) (w 0x86405a85970b9a 0x2154441860f0c16 0x2da400c85f5000a 0x160ff89a305b2))) (q (q (w 0xe2c2cb859b1375 0x15c19781c9045a 0x58419688e503de 0x1a5433888e105ce) (w 0x1d1439f83630dea 0x3b422b8493083e 0x61e17e8127054a 0x7164ab81c50715)) (q (w 0x7e62688a8d0c65 0x124c268847d0e89 0x3b42fa8457136e 0x22ac15682a283ff) (w 0x2002116c3a1115e 0x145c307859b0432 0xcbc0518b448467 0x8cc13483eb0322)))))) (q (q (q (q (q (w 0x49c07681550bea 0xdc2051c01905fa 0x214c268832f123a 0x213c134891107d6) (w 0x5542fa80a3119a 0x140c382fd01da 0x145c40440a38032 0x218c1f5832f038e)) (q (w 0x61c0518855119a 0x2da400c800505fa 0x61e05c88488147 0x32442c42338146) (w 0x8cc41d884f059a 0x28c46682130c06 0x2f2064c0050032 0x2cb43dd81210732))) (q (q (w 0x102c16687851012 0x2154423807704b6 0x3245b4862308ae 0x6400285f50146) (w 0x240c1cf822c800b 0x115c19683c30dc2 0x143c15280ed0bea 0x28e3b483a280ef)) (q (w 0xb2447d86e10742 0x17d40e8853516b6 0x55a05ec2fb054a 0xa3410f80c9839e) (w 0x87e4a8849282af 0x8841d18a450221 0xa940e88b5f16b6 0x22d2088c2fb03ee)))) (q (q (q (w 0x8841b38245039e 0x1b1c02b8b530446 0x4c4204816f0dda 0xa9422b81170256) (w 0x8b605e82fb03ee 0x11e40018403127d 0x143c470840908ee 0x25e410f86ed077e)) (q (w 0x238c116843305ce 0xa942fa8457017a 0x10ca001c2fb03ee 0xd644ed422d8262) (w 0xa3449283910fbe 0x1bc428b86c90446 0x45c02b82e7043e 0x444471816d02e2))) (q (q (w 0x3cc07a80e3045a 0x7dc17d800301b2 0x180c22b860f1042 0xe15285f5000a) (w 0xbec0bc863d16a5 0x1d0437a86ef1042 0xeec22b89330e8a 0x276c14e8a54845b)) (q (w 0x8ce1ac834b06b6 0x22ac3b483290921 0x7e2122c2fb115e 0x17d41638477065e) (w 0x96e13d825883f3 0xd6c28089570716 0xe1406787c50f86 0x1b8439881f901e6))))) (q (q (q (q (w 0x25e44c68117048a 0x8b441081f705f6 0x1422b80030776 0x207a001c2a5057a) (w 0x1d8c52a422d935a 0x19644fc823315fa 0x5b42e685f702de 0x2422119c1170c16)) (q (w 0x9a62fa81d10732 0x9ae44186f91101 0x1ce424989fb08ed 0x115c37086e71156) (w 0x1cec138838a84e7 0x9cc16381f9065e 0xaf422b846d0466 0xbec15282d90bea))) (q (q (w 0x1be43eb41f9845a 0x9ac0fc82338faa 0xf44152845704d2 0x2bf20fcc22d05f6) (w 0x17342fb87f106b6 0x2bfc11242718c16 0x1cec37a86cd05ca 0xa34268836308e6)) (q (w 0xd6c4928b0d0716 0x1fb429d81d10732 0x17d422b827104d6 0x3cc06c82fb054a) (w 0x24a42c68b0c84d7 0x3c43eb835b0a02 0x7e406c826b019e 0x24ca067c2bd045a)))) (q (q (q (w 0x1b8430c88ab0506 0x115c16383c3031a 0x106c23c418d8bea 0x22ac39c893308ee) (w 0x7e622b86e10dce 0x1cc437a801b0191 0x124200dc2fb0e76 0x186c14187290e66)) (q (w 0x11dc23c834509a6 0x1b7c37d801b1296 0x92c0e783610cae 0x4c40c681f90592) (w 0x9a428685f50256 0x63622b82a505f6 0x19c416381590591 0x137c1b383690e8a))) (q (q (w 0x6344db841f1146 0xbec28682a50bea 0x1a1c170836e831b 0x22ac38f87391266) (w 0x115c37086e50dce 0x7e656582a50bea 0xb841f9844107c1 0x1c7c49986870c32)) (q (w 0x1cc439b88ab0efe 0x2b2c15285f508ae 0x1fc437c87ee84d7 0x191c0f885b684eb) (w 0x1bb43d1861905c6 0x1004239824d046a 0x22b4248424d8ef6 0xd8c12683b9087e)))))))) (q (q (q (q (q (q (q (w 0x5a402b826b0716 0x143415285f508ae 0x45c07180d905f6 0xd6c11981311596) (w 0x2b2c07986df04ea 0x1a1c3cc42338262 0x1b2c47088ab0e42 0xa3411286c70d8a)) (q (w 0x7e4162832f0722 0x17d422b816900ae 0x74406c82fb054a 0x26b43eb41698732) (w 0x4c40b4823283f3 0x2c1a0b4c1f9022e 0x1bd4338838b0192 0xd8c1b3874503ea))) (q (q (w 0x5a420f88a3043e 0x208417d818d01c6 0x188c22b80cf0a1a 0xc15285f5000a) (w 0x7444838476819f 0x98c079888b09a2 0x218c0d4827116b2 0xbec2e685f71106)) (q (w 0xa942fa822d0c16 0x207c4b1881682d3 0x1b9c39c894a831b 0xcbc1ad82c704ea) (w 0x23400d41f98bea 0x19c416382c9039e 0x6e17d82a50e76 0x7c1c8828d0449)))) (q (q (q (w 0x6c1478479002e 0x17d420486c703f2 0x1fc200dc2fb054a 0xde200fc7e912c6) (w 0xd6c1c5863306c6 0x136c5a68425003e 0x252c23b84d109a6 0x22ac3cf87391266)) (q (w 0x74416486e10dce 0xa942fa84570036 0x4c409582fb0a1a 0x1f3c4b187d68037) (w 0xd8c192801e811b 0x6c4db841f09be 0xbec28682a50bea 0xd8c1c3841e8037))) (q (q (w 0x3cc00f835b0716 0xbec046801b01b2 0x33c0b4850d031a 0xa9400284570006) (w 0x7d41de89788007 0x7e21680968037 0x20f2001c00310ad 0x2bf2046c84712c6)) (q (w 0x17ec42187e5018a 0xc4d140c58b9a 0x1d7436680a28007 0x14d40e885470ece) (w 0x1dbc2d740a3854a 0x5a61aa8834819f 0xd54305899b0831 0x7e620c8834831b))))) (q (q (q (q (w 0x7e45ac899b1051 0x7e600181690c16 0x257440886e91065 0x8961e884191062) (w 0x212434e81f70e85 0x266c41a422d9042 0x173431984d1044a 0x7e40b4860b0bee)) (q (w 0xe42b8003000a 0x49c5998529136d 0x7e607685f50a1a 0x6ee09081bb1209) (w 0x20720fcc1f91091 0x239423c82150a7e 0x1a5433888e102c2 0x1d1439f87330e52))) (q (q (w 0x7fc451821f0c22 0x17d422b8127054a 0xc3c410422581da 0x9a42e3890e8467) (w 0xfc1cf8478849b 0x239437389030e72 0x240c0e888e4807f 0x2d14135c6ed0322)) (q (w 0x9c607685f5024e 0x115c0e88269007d 0xa9409380ed0bea 0x1a5410a8160807f) (w 0x37410f874511ca 0x115c09382a51146 0x228a134c0ed0bea 0x8e4346427584f2)))) (q (q (q (w 0x72c10a86d702c2 0xd9c1b482e711ca 0xa94138819101ba 0x3b42fa8457024e) (w 0x9c63c289b88473 0x17d40e883990499 0x8e611c8268849b 0xfe07680bd007d)) (q (w 0x2122134c2791625 0x296440042798472 0x7dc093804e8547 0x13e41988251052) (w 0xab65b283051085 0xc002823303f1 0x20220fcc60b0bf6 0x16fc10f42af832a))) (q (q (w 0x115c09381f7136e 0x6ec15788490577 0xb4420c84d101b2 0x173441a835511e6) (w 0x14342fd85f70ba6 0x182c2fd80031386 0x6ee002882103f2 0x8e4112850f007d)) (q (w 0x23d423b403f8466 0x1d9433887390586 0x185c2d185470ece 0x211c42281d10a6a) (w 0x3b42fa8457007e 0x6bc482403f8466 0x9e20fcc1210a2e 0x17dc2e6803f0a76)))))) (q (q (q (q (q (w 0xc119860b0bf6 0x1084319403f800a 0x205c19781a914a2 0x8cc29a811500ee) (w 0x49c0ff85170ff2 0xc0c197819480ef 0x145c3fc8077103a 0x204c40f812703fe)) (q (w 0x14119803f1036 0x17ec2fb85cd0006 0x106201fc1bb0c16 0x1124315407786aa) (w 0x13440b5895b0576 0x10a208ac63315fa 0x7e43fd81a904aa 0x4541ad895b0fc6))) (q (q (w 0x20bc4198831009e 0x17dc2e6845700ee 0xdac20f404f8bf6 0x1a6441a41158a2e) (w 0x266c03b404f809e 0x13c412819586aa 0x6ec30585fb0006 0xc00282ad007e)) (q (w 0xe0dd860b0bf6 0xfc00181951021 0x1d4a001c0050c16 0x9ac1734005884e) (w 0xfe09385f5054a 0x13e1618afb0e59 0xfa001c00310ad 0x266c3cb403f81da)))) (q (q (q (w 0xb220cac3550126 0x150423c41bb8192 0x1cfc33888e111ca 0x115c09388a30e8a) (w 0x23920ffc0ed0bea 0x49c01f80dd042e 0xa01fc0ed0bea 0xfc4244003886a)) (q (w 0x3760978114807f 0x4001c0031131 0x85e15280dc822b 0xe2c1c882570331) (w 0x66413f89c8844b 0x14e4112835913ca 0x154c23085568473 0x25b405a811284ab))) (q (q (w 0x72406540b5969e 0x95e17f82168197 0x8240cc82970711 0x1f84280881a8413) (w 0x208211bc2370b0e 0x134410426b8622 0x187c2778632809b 0x6a4528827987f2)) (q (w 0x212444282171016 0xab64ef881684ff 0x15dc327823904fd 0xc156804d04d6) (w 0x44147427f822a 0x1ce4098812b04aa 0xf0c37382730726 0x221442482a5058e))))) (q (q (q (q (w 0x8e429d82bd08ae 0x1fcc079864f0a72 0x13413f832f06b6 0x179c08a857704d6) (w 0x2d44c3426b8006 0x21c10c880502de 0x91c05a8ac084e7 0x29c13982571086)) (q (w 0x86415e848b08da 0x95c41e40b5810e 0x2d410c8801014e 0xc3ec826b0c9e) (w 0x2d6344822e814f 0x200412b82391079 0x2d40438b1b0432 0x29c1ac834b12c2))) (q (q (w 0xc08a857704d6 0x962043c8930fb2 0x202c06c869d0686 0x26c41c5823904f6) (w 0x14e45758aed0462 0x20d402685770bce 0x5a40438003022a 0x258411540a7810e)) (q (w 0x2bcc0f180b70d12 0x24c0d140b58a72 0x29c0438003106a 0x82442440879126) (w 0x86405b880b04ae 0x29e2bb8b1b0a72 0x29c41a80b51635 0x162c4108ad10aee)))) (q (q (q (w 0x4e438240a787a2 0x95c42440b58332 0x202c54e800f016a 0x20d410c8689166e) (w 0xd2c1ac89610fb2 0x20840538ad106aa 0x4542bb80870b16 0x74c1d140878006)) (q (w 0x1bc445286c90dde 0x74429a85f10dda 0x95c0c340a7854a 0x223440581c3106a) (w 0x1f64410821910ca 0xc00085810af2 0x4fc4d240b5810e 0x4562bf8000816f))) (q (q (w 0x21e04380b50006 0xa3a05ac1dd0331 0x19c4470896f0552 0x1cfc0318059043a) (w 0x115c3c182750e8a 0x42c383190bce 0x10e42b7413981da 0x13bc1fc83c50a42)) (q (w 0x14e41bb80b309fa 0x224c2ff888d1016 0x22142c085870aee 0x21244ef864f027f) (w 0x4e408b81270242 0x1e6c51741c38002 0x161c10982370fde 0xfe41e2820c8413))))))) (q (q (q (q (q (q (w 0x140448d805d0b9a 0x14e43f984f50486 0x160410985771126 0x221410489df1446) (w 0x36407380010c9e 0x223202ec1c3106a 0x175458a8849044a 0x1bd447088f3051e)) (q (w 0x134403180590436 0x2a413a87450e7e 0x15dc2f384570f06 0x70c41a85870632) (w 0x4fc15140598002 0x48409388490c9e 0x1740008059022e 0x223429c822480b3))) (q (q (w 0xc642bb8893007e 0xfe00085810b0e 0x14e42bb8aeb0461 0x161c2c08893111a) (w 0x145c01f88351016 0x223201fc00100b2 0xe4c00881e91552 0x1b9c39c8479051e)) (q (w 0x224c092811b000a 0x15dc2f384570272 0x160413385870426 0x4641a83190002) (w 0x14e401a862d0a59 0x15dc449888d110a 0x1434000835506b2 0x256c13680110a0e)))) (q (q (q (w 0xd641ad835513ca 0x161c2c0803f065e 0x202a008c0010426 0x4f402187f303f2) (w 0x16621d838c807f 0x2a420f84d106c6 0xfc4248127054a 0x4418980ed1042)) (q (w 0x24c442403f906a 0x4401f864f1042 0x1bb429e8722807f 0x18fc31b8b45123e) (w 0x422b82a5024e 0x71c405405d8bce 0xfc28b80111042 0x13201fc0870006))) (q (q (w 0x8140f6404d8a76 0x20d40ff88488153 0x42bb853b0152 0x20d402e88488237) (w 0x13434480a90236 0x256c00085770a76 0xc241818834809b 0x2a637182c280bb)) (q (w 0x134410805d030d 0xd2c1ac832f13ca 0xfc008835506b6 0x932008c003010e) (w 0xf5c46a403f8b12 0xc24000827507b2 0x6445a2404d824e 0x179c076804d0c7e))))) (q (q (q (q (w 0x49c18480010b0a 0x162c0c38820809b 0xc41a804d0002 0xca026c011010e) (w 0x11b4410888d03c6 0x16142c5835507a2 0x13400180010aee 0xbfc55140038022)) (q (w 0xe00188568023 0x29c5a940338ca6 0x31a026c3650afa 0xa9c5bd405d8afa) (w 0x6fc1f740878552 0x46e59a8002818f 0x217a09cc96310c9 0x15f405e413d92c6))) (q (q (w 0x224c02689a2827f 0x4e44468003009b 0x7a0c3c0030616 0x7e28082430352) (w 0x67a0c3c1871041 0x175401a419f8c42 0x108c3fe41bf8c5e 0x2d6443241c39086)) (q (w 0x70a0c3c18703d3 0x20d20e1c8430352 0x10441314187830e 0x140437c820083db) (w 0x18d20ffc0f30fe6 0x67e1a78633033e 0x18ba102c6cd07e1 0x1be444641ed83da)))) (q (q (q (w 0x115c001830b007e 0x16b40be8972807f 0x7dc2dd874482fb 0x224c42489f1054a) (w 0x23b429685070413 0x83622b80030a02 0xa9412286e10671 0x1fcc42485830776)) (q (w 0x83447684571126 0xc185811b007e 0x1ef438e806a807f 0xfe4197844f0e8e) (w 0x14cc2168b0d087a 0x223430f85010732 0x3cc06c81ff0fe6 0xc2c49485770df2))) (q (q (w 0x1ae08d803f0006 0x1fcc104850113c5 0x3cc08d806b11da 0xc1858457007e) (w 0x14040cf403f9042 0x61c01f883480d7 0x6e098801a807f 0x2462017c02f082d)) (q (w 0x17a457c41878afa 0x462f4801083ff 0x2a7a104c4bb147d 0xbec5af420d8bd2) (w 0x74e2f881d28437 0xf210ec4b516c1 0xbec13b403d8956 0x8ae2608b0e844b)))))) (q (q (q (q (q (w 0x2d6a117c5f50f39 0x12bc0fc423785f6 0x8e609882aa83f3 0x243a053c2fb014d) (w 0x39409642438be2 0x28e2be80a2825b 0x2872122c4b904d1 0x15ec23f42478be2)) (q (w 0x95e0e883a2849b 0x183a064c2fb0191 0x174424084150a9a 0x182c2e684f90c5e) (w 0x9a62bd89b284b3 0x8da135c2fb16a5 0x39c0fc42378be6 0x29e2be80a683f3))) (q (q (w 0x28a096c4bb0259 0xbec12b40a38be6 0x9b60368a1484af 0xbc2139c39906ad) (w 0x794087813301a2 0x17ec4af896b05a2 0x3fc265410f8562 0x14044c2413386be)) (q (w 0x153c31a427786be 0x9fe1af850112be 0xfe2147c5cd0c0d 0x1bd4591880b14a2) (w 0x115c2f884770e76 0x13f4449888d03ee 0x173410084d109de 0xc180811b0c16)))) (q (q (q (w 0x23b4424896316b2 0x9ca151c82110ca 0x9dc44687f3018e 0xc5403684570b1a) (w 0x31e08d82cd0006 0x202c1228307021d 0x9fc2fd81551126 0x11b416680c70b3e)) (q (w 0x6e403683d108ae 0x212408d8003062a 0x29cc1418478818f 0x22bc45583a51592) (w 0x1a3c346850f11c2 0xd94093826d04ea 0x115c18a806d018e 0x167c30740c78006))) (q (q (w 0x1be41e8860b0bee 0x45c102816e821f 0x7dc4f8866d0e8a 0x3da0dcc4571126) (w 0x4ac2b5816f046a 0x7dc1dd8239022e 0x144c31d88930212 0xd9422b81b90a1e)) (q (w 0x45c530804481ef 0x7dc1dd8743045a 0x3dc149889300fa 0x43c3ec860f0aee) (w 0x115c4d182d906ca 0x224a022c0c70006 0x2d9459a40c78b06 0xa8c4108003008a))))) (q (q (q (q (w 0x15dc0374045807e 0x114037c0030c1e 0x3de25787d8808b 0x70a084ca510315) (w 0x25e52881a9012e 0x802026c9630099 0x2082087c61f09de 0x2cd441a8b65009a)) (q (w 0x13602284ab10ca 0x25a0c5cb590fa9 0x165444640978342 0x6e602681a18c1e) (w 0x10b457e8aa11479 0xb1c3f4824f065e 0x9ac37689030672 0xa941b286f910c6))) (q (q (w 0x20a441e88610bea 0x13447681b9102e 0x12a42558b3516ca 0x2f4440404d808a) (w 0x183c5ac88430aee 0x20bc4b188ed1106 0x95a05ec81b10be 0x5e20dcc7690d92)) (q (w 0x1bb43b582e7091a 0x4fc0c541c383ee 0x258c3eb88ed0f96 0x11b441687c70f9e) (w 0x11425584af0916 0x33e06786308317 0xfa404780850f61 0x19bc0c38393073e)))) (q (q (q (w 0x99c37286e70b4e 0x33c19789e50586 0x107422485310862 0x98c08784d107f2) (w 0x1ff40d485cd018a 0x23404b81d10c16 0x23b45b288131076 0xdac45e408d8a76)) (q (w 0x6a41fc8a511012 0x4fc16486e1115e 0x23e15285f103a2 0x33c45e832f11b1) (w 0x237c0d485cd06d6 0x23c40a81090c16 0x2d9404682a5021e 0x258c2f8853b0316))) (q (q (w 0x12ac254804d017a 0x218a026c835008a 0x20f409f860b0bee 0x23b402688171052) (w 0x2192026c0450956 0x114255804d0342 0xba42468568809b 0x112046c6ed0ed6)) (q (w 0x1dc305408f81ee 0x2cd430788510b2a 0x2f625484ab10be 0x5cc0bb83ff0ad1) (w 0x6cc37881930dde 0x1a74405839f05d2 0x2294528847b03a6 0xfe43f9869b11c2))))))))) (q (q (q (q (q (q (q (q (w 0x115c2f88535011a 0x224c44681f706ca 0x15dc2fb88ed1346 0x13f4268810f0c1e) (w 0x2d6430585cd0402 0x2d6420c832f1042 0x2f4305813316ca 0x215a062c4ab10ca)) (q (w 0x1de3058b5900ee 0x31403b8195109d 0x12ac026808f017a 0x112c3da404d808a) (w 0x23e255840480ef 0x11644c804d008a 0x13639d8b710e61 0x1a32062ca450ad1))) (q (q (w 0xed41f441098ce6 0x171c4bc413382e2 0x22020c3c1270312 0x2d64441828d0436) (w 0x2cd4428813d124a 0x210c41780f30fda 0x46c25480bd1036 0x2f602283d111da)) (q (w 0x46c25484ab10bd 0x12a401940bd817a 0x28b2019c0bd110e 0x2f6280835f0f36) (w 0x182c2e9875502e1 0x4f64b387ce8237 0x6263ec80e70fe5 0x11406c80bd0236)))) (q (q (q (w 0x5fa05ec03f0066 0x5fe06c829111da 0x15bc218842b0a5d 0x62e28083f90b72) (w 0x224a0d0c6eb05d1 0x1b406381a103ee 0x49c0c5836510ca 0x175427a800316ca)) (q (w 0x1f64410891b0b9a 0x26f42d5854f00d6 0x28b42e686350392 0x62e280891b06be) (w 0x6860fb85830bb9 0x3640bf818b0311 0x2f401f8033008a 0x5fe0d08892807f))) (q (q (w 0xd9406c8457070e 0x1be44d188651042 0x11405e803f16b2 0x43c291403f8006) (w 0x149441e8097017b 0x25e280842d0a5a 0x6a40c5c10f07f1 0xb9a0d0c501085a)) (q (w 0x7dc088c1110262 0x38c07a82a5014e 0x218441488630afa 0x11bc25584af0342) (w 0x205c00f80bc8343 0x10b44d680970342 0x2d9424585010a5a 0x1f9200fc4ab11da))))) (q (q (q (q (w 0x20a204bc82501e6 0x1fc205ec7e901e6 0x1fba0d0c83301e6 0x4420d9c83101e6) (w 0x38c07a82a5014e 0x7dc23784ab095e 0x23b404b88350afa 0x12ac05e89630342)) (q (w 0x3cc46740a78366 0x11400f80a70fc2 0xfc255803316ca 0x7c08d80f6803f) (w 0x7e022803f01b2 0xfc00f84ab03d1 0x1bd43778a0e803f 0x2262019c7450e82))) (q (q (w 0x23c037801f803e 0x205a00fc899003e 0x1944001403f8e92 0x2072001c01f095a) (w 0x7e3a4803f0b0a 0x13a01fc9df1041 0x1160e88903114a 0x2a12027c8a702bd)) (q (w 0x82c120406f8a0a 0x148405881ac811f 0xe2c12d8390814f 0x38e20683b28163) (w 0x1c1a07bc2a7058d 0x117c0dd41118be6 0x14341b384930b7a 0x46e15282e703ea)))) (q (q (q (w 0x2c20d6c3ad07f1 0x24ec43241bb86b6 0x7d6093897e83d3 0x7c61b481f11289) (w 0x281a055c0ab0175 0xecc55e40bb8262 0x12cc09c88988263 0xa044f241398962)) (q (w 0x232100c38f0722 0x2dd448181c30c7a 0x7dc152857d0a6a 0x70e2598898811b) (w 0x9aa102c8cd1041 0xe243b983630dea 0xccc146832f044a 0x1fcc10d808d0676))) (q (q (w 0x17445ac88ff111a 0x1f6442b82fb0c16 0x81409c89a31126 0x149459a84b50386) (w 0x20d2046c4b110ca 0x101409cc60f0aa2 0x12c404681c30fb2 0x1194240408d896a)) (q (w 0x3ec00741c389e6 0x7dc084815e840b 0x95a084c127054a 0x1b24377811101de) (w 0xa9437686f11206 0x1b8c008420b85f6 0xb1a112c2ff02be 0x22ac24988bb0b7a)))))) (q (q (q (q (q (w 0x57c347868d1206 0x8b6189812101ca 0x42607281c10211 0x3bc1ce80610041) (w 0xd8404881d5014a 0x5cc1f989a90cfe 0x11041cb402182ee 0x11434740218042)) (q (w 0x1bd44558ad480c3 0x24630287950f16 0x29611d823d06fd 0xfe2077c2fb1041) (w 0x293c24042398b56 0x44211ec62f14f2 0x1d9c3668671047e 0x15f40e880a300ba))) (q (q (w 0x1760fb82a50be6 0x1b4414a805f0cb9 0x2ec0f8824906ce 0x1744a28221162a) (w 0x8dc10d857d0416 0x17e0e882a503ee 0x3940e0834d0221 0x22ac08d8ad68147)) (q (w 0x1a3c3468903115e 0x2a605481648177 0xf7a08dc505150d 0x171406241658d22) (w 0x9b2062c97905ce 0x29843de406180c2 0xf7c07d800f088a 0x5bc02b816d13de)))) (q (q (q (w 0x271c08b869d0e36 0x2d6443289a10cda 0x1fcc0fb805f111a 0x17dc2bb811b1126) (w 0x1f64305860f0b9a 0xb6442b850d0916 0x18406c8b0a80bf 0x224c4b1886503d2)) (q (w 0xd6c03785a300ba 0x223405187f30a0a 0xa3a030c127054a 0x1fcc432811b0b2a) (w 0x18409381090cda 0x143405d826c80df 0x16e451e40a3824e 0xd40cf811b0b56))) (q (q (w 0x2b64072817d0fe6 0x15b429c88650146 0x1bc44989630b1a 0x1434077805f00c2) (w 0x2344d1882110ae 0xd62928b351482 0x6940d3841d0041 0x6d41fc81fd03f6)) (q (w 0x140c56f86a70e3e 0x1d0445587f309e6 0x8f41b5888d0e8a 0x15dc2cb84970236) (w 0x202c2e685d11092 0x182c476860f0d3a 0x2684432850d0432 0x2da4449848b119a))))) (q (q (q (q (w 0xd42928b3510ae 0x860468a41106a 0xd60c385c90189 0x2904329818d10ad) (w 0x2e1c00240218042 0x17e3ca86950ce2 0x18628b81af0459 0x1be2ac8b77090d)) (q (w 0x4bc28b836b0121 0x18625d8060811b 0x58a046c3090119 0x3940084091837a) (w 0x13e453c81308147 0xd609380348177 0xd2010c0211109 0xfe201ac1f70776))) (q (q (w 0x13e4299810f1562 0x43e51e82628213 0x36407280710fe5 0x82038c88d008a) (w 0x1d4055412f8212 0x3ec14e80ab801e 0xbc1a589e508a6 0x2cac5378a790906)) (q (w 0x11940e186330236 0x14cc55883f90c3e 0x2b4a017c0db09f2 0x99c07285e900be) (w 0x27943f98835007e 0x46c4798a6f065e 0x13e430f84650c66 0x17e25d882116ca)))) (q (q (q (w 0xd542ea85d700dd 0x16ac538862f06b2 0x1f6402f83f9035a 0x36c097802f09f2) (w 0x13e4216405f8042 0x17e02f802100df 0x28e3f980a31069 0x97208dc45d1271)) (q (w 0x1fcc41a8849025a 0x4be5688864825b 0x28a017c02f0211 0x16602c832f06b6) (w 0x179404682191015 0xbc3ec84bb111a 0x4b2046c02100be 0xaf42f48849005a))) (q (q (w 0x106407e8150805b 0x77451180430ebe 0xd5447982b1016a 0x23401688351092) (w 0x122c01787d909f2 0x43a021c02100be 0x13e40218b1b0352 0x176416740438042)) (q (w 0x2361aa88f303c6 0x19c45a2836300b1 0x2b4c01687950dea 0xbc3ec84bb106a) (w 0x13e402f8043011a 0xf5c432402d8042 0x1ef431f8775092e 0x1a4c0de8b450412))))))) (q (q (q (q (q (q (w 0x1b9c11288af1156 0x1fcc05180e50dc2 0x20d425d832f06b6 0x13e4021808d005a) (w 0x17c01787d9024e 0x16ac51e402d8042 0x13e453880598c66 0x2124030825c8147)) (q (w 0xcbc1ad802d0fe6 0x10c04688350146 0x8427c802f0fb2 0x8427c842d00be) (w 0x23645a2402d81b6 0xb60168898805f 0xd8c1b38157071d 0x2ea021c26b162a))) (q (q (w 0x1bbc4e9405f8bae 0x7b4558805e80c3 0x2abc55e405f89f2 0x23627c81ad0472) (w 0x2084051c0c710c9 0xb412c8020816b 0x2c4a010c00310e6 0x12e401a402d8b92)) (q (w 0x2ee06c8b0c806b 0x8a01ac5830069 0x2792011c0bf04c2 0x3041c8838f050e) (w 0x81205fc29f0106 0x4ac5c240c1820a 0x1c60388834818f 0x2b72084c39313ed)))) (q (q (q (w 0x215a087c31301ca 0x90a096c8350126 0x16241cc88fb0b92 0x2894302413183a2) (w 0x55e0a680a682a3 0x27a20b1c93508ed 0x5f62f680f314fe 0x61e0e7839b1211)) (q (w 0x2b720cfc4ef0a59 0xc43d41a5823e 0x130425e87ce834f 0x706010886a836b) (w 0x20420e1c37d05e1 0x6bc0a8806d0172 0x77641487fb0fc6 0x21ec0cfc519033d))) (q (q (w 0x2e43cb41e98042 0x173406888c283db 0xa8449682ef05da 0xd540f281990712) (w 0x288c51580310562 0x12842e140d18f0a 0x7b606881ec83cb 0x2b4c261832710b9)) (q (w 0x161c11086c90f22 0x21bc415806703a2 0x1f443db881910ea 0x29c451d8a4e83f7) (w 0x7bc10881fb16d6 0x76c179823b06b2 0x1804475846b0292 0x3400581ed16ca))))) (q (q (q (q (w 0x1e14010887b0572 0x2db408689dc8017 0x13e40dd887b08c6 0x7b4010800b10e6) (w 0x53c28e808c8017 0x7a443d846316da 0x2e4010800b10e6 0x36010887a8017)) (q (w 0xfe40b585ab0c69 0x130459e8866821b 0xe64514414988da 0x76e0d3800a829f) (w 0xddc0ab41ed8682 0x6f40d787b9100e 0x179c3f780e702a2 0x7ee4708ab882af))) (q (q (w 0x7f62f3895b08ea 0x76c005846d03c9 0x7f45a4895c83cb 0x55a0fec95b0bce) (w 0x7f40abc86100da 0x20740fd892e83fb 0x2d940fe87e1102e 0x1f520fdc01f0bce)) (q (w 0x1f2407887c71692 0x6d42f38b6503f6 0x2c28e81e5003e 0x13440f681db0172) (w 0x7a427e83f90a02 0x1f240228ab883cb 0x29f20fdc7c70faa 0x77441483170a3e)))) (q (q (q (w 0x1e343c980450e42 0x79419180f103f6 0x2c2f381b5003e 0x2e45b281db03da) (w 0x6d42f38b650c0a 0x2e400581ed003e 0x113c28f852e808b 0x6f40d787b9100e)) (q (w 0x1fbc1fc806d02a2 0x7ec0f4804510c2 0x7c0f2832301e2 0x7b400585e7036a) (w 0x7f605c8b6503b6 0x18d423c85a30cc9 0x1e3419788e1114a 0x20741cc86050456))) (q (q (w 0x7c2f38811102e 0x1140ab81fc840b 0x2d9407881fb040a 0x2c0da85e703b6) (w 0x79419181ed003e 0x1c43c640458172 0x7c0fd82050c0a 0x6d40f283230bce)) (q (w 0x2c05c8b6503da 0x794022835b0176 0x16ac0f483f8803f 0xac04c40459702) (w 0x534069819d0336 0x14bc225842b094e 0x175c31080450a3a 0x2e0431985ab0b5a)))))) (q (q (q (q (q (w 0x76c30081e906b6 0x1eac53d87ac8057 0x1e5434a8add1676 0x45c0a687d90c0a) (w 0x18cc2eb8045894e 0x23c2ba40718c02 0x97c022408f8a72 0xb0c1c981c9006e)) (q (w 0x1e543c686710e56 0x26c04785a10c0a 0x1c4197834b06b2 0x112c217842b0012) (w 0x18045b2852f007e 0x7b40da85e711d6 0xac078846d0116 0x2c05c801f01a2))) (q (q (w 0x260ed851d07ea 0xb0c39581c90211 0x1e3431a8671065e 0xfe410685ab0f2a) (w 0xde0da87c70f9e 0x1e541c9867107a9 0x6fc2bb86050456 0x179c31a832f06b2)) (q (w 0x3c40da80370472 0x7b45b281e90012 0x2e400f80d10056 0x70c4f240098016) (w 0x5340d580b3118e 0x162c0ee851f06ee 0x243e488111052 0x2d940f4802b01e2)))) (q (q (q (w 0x6d42f381db0c02 0x2e400f80d103da 0x29c3d740098016 0x5441bb814d037a) (w 0x1f8c2c5806d03ba 0x1f24408816b1052 0x6d42f381db16ca 0x2428080f103da)) (q (w 0x2c05c801f01a2 0x1b243c886048057 0xa743d540378bce 0x4d415b81af036e) (w 0x88c0f7804105ee 0x1a5416c815102c2 0x10614686050f2a 0xe34020806d10c9))) (q (q (w 0x172422d8779065e 0x8bc47081cf08ee 0xdc2f386050f1a 0xcec0ec4037836a) (w 0x116439387790d6a 0x11dc1cd83950b92 0x1e3411788e108ea 0x1f8440b841d0c0a)) (q (w 0x2002020c5e707f2 0x58403687e9035e 0x181456e87950d2a 0x179c08b814d008b) (w 0x104138815080e3 0x7a429d84fd0056 0x3c426885e716ca 0x7c06880090a02))))) (q (q (q (q (w 0x2c0f681b50172 0x16b44f388088117 0xb6409a81991426 0x107411a408f86ee) (w 0x6bc08e824f07f2 0x171422c808b011e 0x11d423b80cd0726 0x23843b481c9039e)) (q (w 0x1143c6878b045e 0x1c401b83770c0a 0x2d940f485250082 0x6d42f381db0c02) (w 0x13f4268853b03da 0x344004850101e2 0x2c00180b9003e 0x2e401f87d90056))) (q (q (w 0x6141fc400983da 0x7e0f481a90017 0x21ca004c1db0012 0x6a4005802b834e) (w 0xfe2005c4f903d2 0x7a40d4800b085a 0x26940a285228017 0x114c55089e5016e)) (q (w 0x7a4296842d0a66 0xde00487850016 0x10601b84f90055 0x59c020814514ad) (w 0x13e428080b90f0a 0x26004800b006e 0xde089808902e1 0x15d2020c9bf133d)))) (q (q (q (w 0x1162fe849d0bb6 0x2254425813f111d 0x245a038c823106e 0x176c2ab80710bce) (w 0xb1c4ae408b88aa 0x238423b84750b92 0x18143ca878d0ce2 0x33c038832f0bce)) (q (w 0x22c24e85cd0642 0x2192045c5a1016a 0x176c24e408f897a 0x1c204cc5570642) (w 0x168404c808b011e 0x364018887300e3 0x1f840e889688117 0xe6441a85f101e6))) (q (q (w 0x25c05e81b30342 0x9c04c887300e2 0x1684045817100ae 0x10ac2178041008a) (w 0xdc1fc851d0a62 0xec452b81430276 0x13445b2800911d6 0xde277850109fa)) (q (w 0x6ca020c08f03fd 0x2dd4208840d13ee 0x3cc0e487e107f2 0xa942fa8011058a) (w 0x19c404a832f06b6 0x10b45b280410f2a 0x183c44c4045807e 0x11444c40718aee)))))))) (q (q (q (q (q (q (w 0x14b428c853311d6 0x20d4004884910e6 0xfe42278037806e 0x14b428c842d0a66) (w 0x112c0b5404588da 0x14c428e816a8117 0x11b40458036811f 0x116022808f008a)) (q (w 0x5ac28e8a8f006d 0x2ac4229403789f2 0x10b428c814110e6 0x11401b85330a5a) (w 0x2b41e58054806f 0x3c0a1805100ea 0x14745474045821a 0x40c02282a080ab))) (q (q (w 0x2c44d8827b09de 0xd5458c835d0716 0xde01b8aed0f2e 0x1e1c22780250139) (w 0xd644f280bf0402 0xe441c7892502e2 0x14ca022c29f0106 0xdc02284530842)) (q (w 0x1e340208872808b 0x4b444c80111206 0x17542b885771092 0xcbc4df80090702) (w 0xa5c1c782890722 0x11ac46483cd0c5e 0x1044089813b169e 0x11427e85331562)))) (q (q (q (w 0x249404988eb01b2 0x2482008c037052e 0x46008816d008e 0x26fc00880251609) (w 0x2a82008c037052e 0x67c00883f913ca 0x15dc04c8b1a8023 0xbfc53a8040804b)) (q (w 0x944398849054a 0x22641b1849f022e 0x23ac0048381025a 0xe2c21684f90762) (w 0x14c421583f5006e 0x2c1401880110a3a 0x50c01b89e5001e 0x14c4215849f0276))) (q (q (w 0x8a2012c0110a3a 0x2c140188297137e 0x4ec007802500fe 0x14c4215849f0286) (w 0x7c01b80110a3a 0x7e26086048023 0x71c1a883470399 0x177c24e402596ca)) (q (w 0xd241c540378ba6 0xbe152802e8083 0x1b92022c4ff0a55 0x1d615286e10372) (w 0x14b203fc4fb0911 0x13b42964083881e 0x23e22780c28117 0x171426889150a89))))) (q (q (q (q (w 0x256139832f08ea 0xe2a04bc06d16a9 0x13ec24040999312 0x25e18780968137) (w 0x2a6a053c51d1535 0x2bdc2d840ad8a32 0x5f205ac3e70167 0x237423940b7867e)) (q (w 0x2e62f888e1114a 0x31205dc1f71301 0x71205ec1f70776 0x2d72003c957000e) (w 0x39418988a9023e 0xc60188254817f 0x30e072833f0585 0x1fa062c4670509))) (q (q (w 0x3f4241407f8202 0xa44da40cd88ce 0x1fc02381710906 0x3c44a4402989f6) (w 0x2d9203fc4d10a02 0x16c32e40cf919a 0x17f44f5405b80ca 0xa64057802280cb)) (q (w 0x276130809c815f 0x1f42068c10513d9 0x260c00740d3967a 0x11a42f040fd8406) (w 0x16e22f805a8207 0x2bd201fc03f1131 0xbec02e410981ca 0xd6182803480bb)))) (q (q (q (w 0x7c2056c4690159 0x14040dd410d85f6 0x4762f8814e8227 0x25a00fc5e7003d) (w 0xa9412b4097897e 0x4d62d982be825b 0xba09dc30504d9 0xe6405c402f85fa)) (q (w 0x43e2f4810e8173 0x61a05ec5830179 0x55403f40f581ea 0x4fe257819080ff) (w 0xb9a0a0c0031521 0xb1a09fc2a5027e 0x51615282fd0bde 0x26c0a6c3e50a65))) (q (q (w 0x534240414f89f6 0x17bc19f84a4829b 0xc7c18e82e482ab 0x5c00988fa82af) (w 0x8dc49e822100ea 0x74429a82a503ee 0x18c07581608027 0x147c041818280c7)) (q (w 0x20e28d808a80eb 0x2c4a045c2c113fd 0x9ca075c45711a6 0x10c4029416781da) (w 0x14cc0b781330936 0x2d6422880850a62 0x3a4096405392c6 0x1b2437689030222)))))) (q (q (q (q (w 0x25a042c6f10dde 0x3a622b8b131172 0x44648985c70485 0x4b623284ed14dd) (w 0x17d409381f7027d 0x58410a88e48267 0x87c3a286950ce2 0x115c09380ed1146)) (q (w 0x177c4e8413f854a 0x13b446540d181a2 0x50c55b417d88ca 0x10b455083f88287) (w 0x48e091827c830f 0x21da0c8c9651069 0x2a420cdc0210caa 0x29c1fc419d8042))) (q (q (w 0x2ab424040a7815a 0xc52440ad89ee 0x4c584821a8343 0x208407788930be6) (w 0x23342bb8591111a 0x2194424860f16b2 0x76495801c8357 0xad44c38b5914cd)) (q (w 0x24dc05041b381f2 0x7dc4468b23078e 0x14c4108b590f7a 0x115c44280cf119a) (w 0x1a7c28b864b09ce 0x50c023887b01b2 0x258c44981b3001e 0xdac08b88350102)))) (w 0x538c26 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,16979255381),(2,51177630745803016331848047436289441798),(3,106114214781085),(4,139103321989303),(5,16980385993),(6,2072790),(8,1139534415212847257),(9,2353017036685331495901418404356137),(12,761165517469425716),(13,1785067471473855432441669295087623),(14,905310946544771204),(15,13872496536164804001817),(16,2072663),(17,62871669742819887648219278),(18,1013416031178448953),(20,1013427024684064916),(21,16980295892),(22,103366958002694579468787734),(23,287228385538451353318900047892),(24,5132024103121443017769539025019029),(25,849258302821425414186044153894),(26,3800421132487614603289),(27,122060220711091),(30,31133566511758590756855830),(31,136352864993385),(32,106115624190109),(33,3457018432164416002030596470972149278940905478),(34,1013431975708008605),(35,10268868743),(36,15099961385),(38,844306542664283893086447656998),(39,1906764406486890619787100750528532),(40,11208433799),(41,41376298511991134112859289164301197341),(42,123709488226449),(44,9335119980317566943420),(45,14647106653327596920841),(46,3984960646211910934569),(47,9335079445721427615944),(48,13245154096577637564447),(49,693273021504043192436775895045),(50,8781695141208259223750),(53,1139536614907035805),(55,139103322153167),(56,983145),(57,9150287705672744869909),(58,123709488210079),(59,8301976199304294498320),(62,99516071157893),(63,344403144344229383204526707175761635385352),(64,110513066549381),(65,123709756711071),(66,6308084432911205518516986419945497),(67,59485062437019034444321240645766553604),(69,3133379938927811568712199795238282097907122196),(70,9335083949321390563534),(71,8301958167859664355464),(72,693273021061321328070676889617),(73,1139534413736353961),(74,3969995471396651779237712911663761358972231700),(75,84627943648308485461057558),(76,106115490070693),(77,1013427028241186973),(78,918838238302544004),(79,5801001898111737049873366395265028),(81,126457259827241),(82,105015575683230),(83,9076811512392852275335),(84,1785000614852978234564148115701768),(85,53199193112600499098583172),(86,123709354033357),(87,515044718680813029445344657553),(88,139102986444988),(89,9298203974172413665476),(90,76170886956420412210725060),(91,309511609325692409056575504413),(92,1032473428561973812063675949092),(93,93695551301644764466978838),(94,2089306092919866334079714331009046),(95,299608087904474107049022824473),(96,117108257235078),(97,93091900048575592447320089),(98,117111143178387),(99,1787976884513071108),(100,767540355810700743991263117318),(101,1040457421158686757),(102,120960574726291),(103,136904298799161),(104,959366236701008005),(105,9150539907249797234761),(107,100067639189659),(109,1572985),(110,26599578147827425648984095),(111,19275712700806748665472476677243322387),(112,107598678058758090038738980),(113,1026935627428962436),(116,2089306092920309132497576909807638),(117,2353014556271264705351282738774036),(119,92362802389045),(120,810733705034899477),(122,19275591001400993855396121844251959301),(123,93091568025199964062130196),(126,70126147164364877029589126),(129,9335160511064878801074),(132,693273020434118518765669982216),(134,1396146124611772457),(135,299612924825237672231394549782),(136,17282012686477014779928353361143037972),(137,139103321989277),(138,544992185599828041),(141,26297199087456973920190468),(142,107598382910852910686052425),(145,693273021061321342364328034311),(148,1783494178157273166),(150,1031448024424554697),(151,126457259958377),(152,2048766032816022954160487756275732),(153,17115838902118415606284952703433121812),(154,31435871780660690543042582),(156,1121513416479154228),(157,693273021577906737622934560788),(158,7379400274594278998037),(159,1906764406487444022121958300000281),(160,8120885333),(162,93091900066591091609247764),(164,1117002664724045849),(165,999917328669073543),(166,8597196169225384378569),(167,8597196165376892280989),(168,2454458795566284518677898422550536),(170,93091900048575593386844185),(171,11437256077716543168534),(172,37479061866046405432614940),(173,93996048654502607250948104),(177,56498437090246746967971531993240739860),(178,17281748995341499459411999600389832712),(179,841829755338013664344149499929),(180,139101174472756),(181,139103322218702),(188,108202919607636518030991401),(189,716156463324643460),(190,1013430326977274009),(191,4665172112583960595879384307802134),(192,126035128804232467466305562),(193,123709488234655),(194,123709488226505),(195,1139534415548596412),(196,85772108210197),(197,1139536065151484108),(198,139104932602037),(199,1067476821644902605),(200,106115557081140),(202,1139547610023469237),(203,2474681780119004701627357191184404),(204,106115691372716),(205,954829647966298196),(206,991319),(207,139103322202327),(208,6510272597),(209,1835129),(210,20106926453279002777112930517992546324),(211,16980295765),(212,139103322087625),(213,1121502422301737013),(214,1031444175731146949),(218,900803496478711893),(224,139102583947348),(233,107598235323386772274356229),(239,92919404109959),(250,819741999438700567),(252,3210116305582194663449),(255,13872496536165005320245),(263,74659729681894429093699748),(267,26599578147827425649008671),(268,139101174309023),(269,3800484172986658979881),(270,12618009843414642122777),(275,1049431632984088724),(280,106115489955999),(281,92362802372633),(283,10957829906074121445417),(291,6896269356938044451899889581867012),(294,59489605696771159777096836939048624165),(297,1013432526336262303),(300,139104932864213),(306,15906668685),(308,13208364209366677250121),(309,11437445230550093045801),(313,102762421305909871135760404),(316,1139534414608957628),(325,106115020087312),(330,2361444477154332344336),(334,106115355779217),(353,11363464596172608667668),(366,8376892688969619483514553105850423),(367,31435871735624144177979454),(373,2535603289261842429467073706270749),(395,99135643833552435346219033),(406,11363577188362450542617),(416,1761400),(440,136905708314793),(442,6896306497859711949325325142630420),(469,959382182841196677),(471,1031445275242299525),(474,125359158239381),(487,841827035254919523731119710245),(489,136354475253880),(510,1572989),(514,16711491656),(521,139101979844796),(534,15101296847),(570,12544200349672429617172),(591,122060220711062),(615,1139534415481462938),(722,107599010100150317097787465),(723,3481957),(730,4095641104608263618604),(741,15643388477438490722354),(823,3514653),(824,3547445),(836,106115355779241),(841,3514649),(842,3547417),(846,100066162040855),(868,3481897),(881,2531609),(887,3481959),(890,3547447),(911,3481929),(912,3514697),(913,15385134060406556999730),(915,217709342736460),(921,3514711),(922,35062427851553545898213396),(936,51177630745803016331848049084952788996),(938,8412530547011919970441),(945,106115489849489),(948,3383655),(956,299612924825269208975067521044),(959,15237560107816880586802),(964,1026924081684324520),(978,106115154444445),(980,900803498021822473),(1025,7895918079571503816727),(1106,3416421),(1108,11363739315200122454036),(1109,3383639),(1111,3383607),(1112,2547993),(1113,26599504225741491178561561),(1114,421966751508429429063767550270623247810564),(1119,102762974726247580644745236),(1120,13208364209916567396390),(1126,16711753897),(1136,3416405),(1138,11363577185613537116185),(1139,9150274193224595308596),(1141,2040023),(1142,2039991),(1143,117110136283270),(1145,1139548159443738805),(1147,3088693),(1148,3136320334185749331972),(1150,31131979875570177766735876),(1152,105015844151461),(1153,3416373),(1171,1108009218089869510),(1173,110511590154375),(1176,8560320698775009566884),(1185,9335097462319832735908),(1191,12617996333166656921670),(1194,869299744127836317),(1195,106114684543133),(1201,16711999689),(1207,93090424309049696622772249),(1211,10367466534026235920406),(1214,19275672138467955724196192034754838548),(1221,1787959290313760772),(1225,12618036865012607475737),(1226,106115624247441),(1228,841837009925958029095454613524),(1232,117661166788679),(1233,2039862),(1234,106115154436246),(1238,2040039),(1239,11437256077716543168550),(1240,139101174407316),(1243,287230502265566441726428758036),(1246,136905708314825),(1250,1499256),(1253,13208332683068834390054),(1254,1783476585434300445),(1257,15643230826159879274527),(1262,1139534415078768788),(1266,139101174472878),(1271,135803981471877),(1278,7896021713497137275014),(1280,1121500773102297238),(1281,108202698242201285109932073),(1299,2454458795566284518677898422566920),(1305,881448370657337264750505599044),(1310,139105066926284),(1313,8412674679794329354372),(1315,12581228961202705154098),(1316,2064481),(1317,794710),(1318,102763306749625409193877529),(1320,123708951306399),(1328,87421443252359),(1331,8412530547011919970436),(1340,120960574963845),(1345,762606126184779812882075762717),(1348,1031441426750709908),(1352,2064505),(1354,1396146124611641369),(1355,117112082899092),(1361,93091568025198314727579668),(1368,139102516814029),(1373,1032478869281591418403330236437),(1374,1139534415078768836),(1375,959366238378950809),(1382,1013429776953229513),(1383,123709689569481),(1396,16711983273),(1413,8744783632612264747156),(1417,103366958002694580072947734),(1421,125357748330601),(1425,11437373169657520111647),(1428,123709689569425),(1436,4300366067002634613973448747712537),(1437,711654505246302225),(1438,1117009261793714201),(1439,12617996332616766398486),(1443,12617969311018800898073),(1452,16711983305),(1458,15100870713),(1461,1139534415213011140),(1462,1139534415213011077),(1463,135802303979684),(1472,1139540463197888669),(1475,693273021577830168731614085127)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2678450 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xe2c3c4890116dd 0x23345ac860b0722 0xd4c02987f28143 0x21240508835065e) (w 0x5bc029c80b106a 0x63444d807b1256 0x1ee43281ab106a 0x3e40b6801d00a5)) (q (w 0x226c040807b001e 0x21940d58835031a 0x14e3258884803b 0xa2a00ec8ed0039) (w 0x7e44be880b037a 0x21ec09384af08ae 0x139c02980cf11d6 0x2841a987f30312))) (q (q (w 0x20d40c6889b0bda 0x634524407b8fb2 0x2c8c0d7815a8103 0x29441f4880b00ae) (w 0x2b3c1fc85310862 0x1fcc1da84ed01b2 0xeac056814d14ce 0x174c09381f7029e)) (q (w 0x21ec410860f0ba2 0x23ac466860b16b2 0x224c0408885019e 0x212403d887312c6) (w 0x20d447688650fb2 0xea455e407b803a 0x26f4439889b0ba2 0x240c446813302aa)))) (q (q (q (w 0x7dc17386ed010a 0x20609382a501ca 0x204050c9631125 0x1ec4d187f30fb2) (w 0x233441080cf003a 0x13c41fc408190ca 0x2944296804501f3 0x37409f880b0a0e)) (q (w 0x2232022c2a5095e 0xfe4173812d010a 0x14cc21681f7089a 0x21cc4b184fb1126) (w 0x21241528127008a 0x1f6403d808111da 0x233441080cf003a 0xf8c307404590ca))) (q (q (w 0x17e449385190a62 0x16d447e88c08103 0x64c0ba817302ee 0x1da42d3866f03a6) (w 0xbac37086e50dce 0x184c19f80c3035e 0x13dc44d880b10e6 0xfe41fd81a900ea)) (q (w 0x33c29a857d0102 0x26f444681d1030a 0x39446688210bf2 0x1464566408189a2) (w 0x30e0c2852d0a66 0x2043f984ff01f1 0x6144b188930186 0x219403d804510f6))))) (q (q (q (q (w 0xa52022c01d0fb2 0x944110810d00ce 0x8dc10d8085135e 0xa940fb805d0026) (w 0xe042be88ed1092 0x8cc41081d10be6 0x26f444688cd0142 0xc405a40138bf2)) (q (w 0x21cc1d48a891262 0x143410e8b3f076e 0x16544de85cf0ba2 0x1bcc0428733111a) (w 0x208415e81f705ce 0x28409382a50466 0x4c43d88ed1092 0x11444288cd0fb2))) (q (q (w 0x4e03d801d10ca 0xc60aa86e30211 0x11607684af136d 0x2a44327800b1109) (w 0x17600988651132 0xb940ab826f02b1 0x24548406785ce 0x137427087ea80f7)) (q (w 0x4c42e281108103 0x2860108888810b 0xe642c481d10109 0x2d625c813a810b) (w 0x17e27c805f0a65 0x30e530807d02f5 0x172a067c1271005 0x25a07cc5450b4e)))) (q (q (q (w 0x25e08f8a951162 0xbf40af86e30289 0x201c28f8878821b 0xc4cc889a8223) (w 0x4c61a98834825b 0x171c2e2837512dd 0x1e3447087950ce2 0x17bc551413b81da)) (q (w 0x3fe07f8834827f 0x20d20a1ca011069 0xb4441a414d85a6 0x5561a38834829f) (w 0x20d20abc3511069 0xb5441a4107820e 0x56e16b883482b3 0x20d2085c10b1069))) (q (q (w 0xacc41a415f83c2 0x5d60f1883482e7 0x35a0bdc1e71069 0x265441a40d7857a) (w 0x6264d88834830b 0x20d20c6c9fd1069 0xa2c41a41938eaa 0x6ae47988348353)) (q (w 0x20d20d9cabf1069 0x23bc41a407d80fa 0x6ee15e8b388373 0x20d2078c2bd01e1) (w 0x83c41a40938126 0x6560ca8834837f 0x20d2012c0251069 0x31441a40cd819a)))))) (q (q (q (q (q (w 0x1fe15e807e818b 0x20d207ec0fd1069 0x34441a417d82fa 0x30e061883481a3) (w 0x5423c85c912dd 0x26b44384015802e 0xa94541401790ea 0x7164d280408387)) (q (w 0x4220e3c1cb0585 0xd9c06441cd80d2 0x12bc22b8a4c8193 0x3f42ed8a8883a3) (w 0xf9c1f6804b0372 0x4141d7404b818a 0x3f602e8856818b 0x2122001c0031135))) (q (q (w 0x174c0a640098012 0x240c4708162820b 0x41430541638bea 0x2660b98098820b) (w 0x64c01385950111 0x183c0b88047020a 0x59a013c60b0ba6 0xf4402e416791f2)) (q (w 0x7d4067884082e7 0x64e23283f8819f 0x12086c1270219 0x1934001400583e6) (w 0x23841e780b88373 0x7fc47b88a88173 0x6bc37a806683a7 0x74c0d287790f2a)))) (q (q (q (w 0xa9408f830903fe 0x1f64008800c80cf 0x3c404a81c2834b 0x1f6a04ac3990f86) (w 0x2bc4f240f191d6 0x32057c44b0ec6 0x23ac43d41d98682 0x776037887283b7)) (q (w 0x5442bb8065025d 0x10ac3de8069037a 0x14bc3f9844b085e 0x2392032c51d0986) (w 0x208409783930196 0x54403f89030b16 0x1a408481bd0d1e 0xbf400587f30f7a))) (q (q (w 0x3b40ec84c30bd2 0x19405781a503ba 0xbf41fa800b0226 0x69c0d280ed0bd2) (w 0x19640581d903ba 0x75c05c8a3302cd 0x229447083990276 0x1a54091888d0f1a)) (q (w 0x7c3bc81d30f2a 0x130c2f482fd054a 0x10740d2806501da 0x19458d81d903ba) (w 0x1aa032c1d90016 0x6bc2b987f3040e 0x22cc2fe83c90a72 0x162c4108b1b025e))))) (q (q (q (q (w 0x694261800b0aee 0x1940ec81dd034e 0x774076806500ce 0x6941c086230986) (w 0x1fa2032c1d90bd2 0x1ae00580650226 0xcbc0de87630f69 0x19c40082a50ef2)) (q (w 0x69407685e90982 0x1bc42e86230702 0x1ac032800b03b2 0x22d44e6824680ff) (w 0xec00a81191316 0xccc03f8151021e 0x1bd433888e100d6 0x74c3ca878d0496))) (q (q (w 0x1074152801f0ef2 0x76426085e905fa 0x2c032885d01da 0xfa00ac1a500de) (w 0x14ba00fc6030432 0x22cc28081b700ee 0x5400f88010376 0x21740d384c10a3a)) (q (w 0x1bc0d281d900ca 0x40a00ac00b05b2 0x202a00fc4cf01ae 0x72410c87f3017e) (w 0xfe42d589431702 0x4bc29c85fd003e 0x5400582d91636 0x1742c588210aee)))) (q (q (q (w 0x17400887d90986 0x13a00fc071001a 0x34a01dc1af0a2e 0x2172027c603097a) (w 0x1512027c04f036a 0x200440383990276 0x3f202ec78d114a 0xcbc3ec87790986)) (q (w 0x67c06c83f90826 0xe045b5846313ba 0x3400f8015054a 0x8412c887c80cb) (w 0x23402f406580ca 0x540058065033e 0x21d459e88b280cb 0x23c2d7406b90ce))) (q (q (w 0x28f4319406f84ca 0x29402c806e80e3 0xd6c0b0838d00ae 0x1fd4349829f1702) (w 0x6bc41086f30f7e 0x1ac04b8a95036e 0x203459e80ed023e 0xb64433816b10ea)) (q (w 0x19417e80150016 0x1d41fc405991d6 0x3c402c8015033e 0xd6c0e187c280b3) (w 0x364139406b865e 0x2542a285c51616 0x168c2d587d50732 0x229447084fd0c6a))))))) (q (q (q (q (q (q (w 0x1f4403587cf0f1a 0x13c30287950ce2 0xbfc00f800b00ca 0x1f4403582790bd2) (w 0x18143ca8671002a 0xbfc0058065009e 0x2232035c01f0bd2 0x18d42d185450b56)) (q (w 0xcb4197847509a2 0x11e42e287950ce2 0x1e3445288e101da 0x7c2f482ff0c0a) (w 0x5423a84d100e2 0xcb4197878d11c2 0x1e5403580ed0ce2 0x2c032804f0c0a))) (q (q (w 0x16400f85e905fe 0xcbc00a827880df 0x1e54338806b065a 0x2c032804f0c0a) (w 0x16400f85e905fe 0x2a54088852e80e3 0x13f431a85ab0822 0xcbc37a848b00e2)) (q (w 0x1e54338806b065a 0x2c032804f0c0a 0x16400f85e905fe 0x13f40c7863480e3) (w 0x17203ac51f0316 0x181429d80ed00ce 0x1ba02ec5e905fe 0x14ec03a805d0a86)))) (q (q (q (w 0x2394196832f00e2 0x19c400a83810c46 0x19402786050f2a 0x7c2f482ff0016) (w 0x194439805900d6 0x7c0e081a7003f 0x5ac058401f80ca 0x44015404f802a)) (q (w 0x3ec055402b803e 0x2740c9829d13ba 0x14cc0628ab108a6 0xd6c4f2802b00be) (w 0x7c0b5804f0696 0x70200ac00b002a 0x440d38189020e 0x29c007401f802a))) (q (q (w 0x2dac5b68413019a 0x6ac2e685d7001a 0x540b4887309f2 0x6d40a487da8057) (w 0x540b48186809f 0x5ec3f74059833e 0x4f40738159062e 0x1e5434a816101b2)) (q (w 0x18143ec87930e42 0x22643d4804f0bce 0x127c08b8147001e 0x10ac410803f006e) (w 0x940a58093087a 0x5447581690306 0x1404005801f0056 0x67c1fc80550a3a))))) (q (q (q (q (w 0x24201bc05909fa 0x1cc0d7836b0116 0x1fd440688670f7e 0x1eaa02ec04f0fb6) (w 0x289c0b08b3b01ce 0x179c30287950d2a 0x127c08b805d0fb2 0x14c43d4804f0856)) (q (w 0x2c4108b65007e 0x1344475802b003e 0xfe402a851d0a02 0xdc02c84fd033e) (w 0xaa005c0150126 0x472005c00b034e 0x192444c40158af6 0xde32488748057))) (q (q (w 0x2082008c0111521 0x441a0403f82ea 0x46525887b110a 0xdc441040218042) (w 0x56c04c814e809f 0x1661e880fc80ab 0x115c255817f1091 0x6141b18873135a)) (q (w 0x219409c8117004e 0x20840b9801102da 0x6b42258022804f 0x6cc0f58485152e) (w 0x226a011c07d02fa 0x226201bc169006e 0x8c01b805d8282 0x64414e8185050e)))) (q (q (q (w 0x122c0a9818d01aa 0x5540ab81310022 0x5b4023802700aa 0x17400840238186) (w 0x9c01b805480bf 0x3440238088806f 0x17401b406582e2 0x8c0328011004e)) (q (w 0x89c082402382e6 0xac44d40278c1e 0x154011802702d2 0x9e029889a8047) (w 0x2714011805502d2 0x8e02a81691522 0x1ec41f801f1521 0x8c08380110282))) (q (q (w 0x5e4322804c803f 0x22ac3b481f7129e 0x64398882116ca 0x1fcc2f684ab025a) (w 0x15dc1dd884910e6 0x23b4307889b0026 0x3fc06c8011032a 0x7c44c8023020e)) (q (w 0xf4400e83d28027 0x7e00880030026 0x44473819b10d9 0x8c00e8013020e) (w 0x192400f402b87a2 0x7e008802b0006 0x4c43680211491 0x1cd2010c023020e)))))) (q (q (q (q (q (w 0x221400185ed0102 0x8c08380ff01b2 0x741dd80130042 0x4bc000402b8022) (w 0x7c2ad801110ce 0x82000c02b0042 0x221a00fc0110342 0xac000801f022a)) (q (w 0x600880130042 0x17c00b819d0021 0x460008023020e 0x44009c9ad1125) (w 0x3bc05e40018002 0x3e2008c2a51042 0x14d401e83990c4e 0x115c2fa888d0d3a))) (q (q (w 0x268c00082a505b2 0x5e30785770c26 0x3cc0968535148d 0x115c2fa87f3111a) (w 0x41528017000e 0x183c2cb89a30c26 0x1e20289ad1126 0x22bc16480c904d5)) (q (w 0x88c36386c51206 0x5b40b780d900ae 0x7dc00881170256 0x6c30785770bea) (w 0x415280ef08ae 0xa3444980179042 0x1c4d189ad12ae 0x13409488be8037)))) (q (q (q (w 0xe3c06c836305be 0x45c063828d02da 0x7dc00883bb002e 0x2dc4d687f10023) (w 0x208407a860f0aee 0x268c00380ef054a 0x5e00084570bea 0x5c00d80111011)) (q (w 0x115c2fa89ad01ea 0x1c07780dd1042 0x15dc4d18001054a 0x72003c01d0c1e) (w 0x1e0ed80070956 0x1e003800303b5 0x4644d88eb0019 0x42003c00710e5))) (q (q (w 0x40401440178c96 0x12642e28a028037 0xdac4e980330dde 0x2d9440581f70a2e) (w 0x45c57481371042 0x11c0b68a43001e 0x23ac4d0887b0ba2 0x27bc00e83d10026)) (q (w 0x212430785770c16 0x1c00b888511da 0x22bc3648042801f 0x7dc09f86e10dca) (w 0x23ac43d80130092 0x23b4424860f0aee 0x221400d87f3067e 0x3640008011002e))))) (q (q (q (q (w 0x1c00780c10072 0x8603089ca803f 0x1b841ce811b0efd 0x14d416580e101be) (w 0x16d426c81968047 0x1a243de831b0362 0x7240ea8229053e 0x169413485b30046)) (q (w 0x184c2f785a70dde 0x15dc00e83d11342 0x1fcc19f8849054a 0x36400080110036) (w 0x1a7403c80510072 0x77c405851711da 0x23ac43d800f0182 0x165c4468535000e))) (q (q (w 0x2214307801f1042 0x1ef2009c013002e 0x754114809f053e 0x1b9416581c903ae) (w 0x145c1b580130d4a 0x1e4405869d111a 0x7c41081df0b2e 0x3c06c80c100a2)) (q (w 0xa9400d87f3067e 0x183c476887b1092 0x17bc00b888511d6 0x1e00380010022) (w 0x3a2007c1d10005 0x12ac07540118972 0x5e2fa80448027 0x4ca00dc3bb0041)))) (q (q (q (w 0x189455d401d85f6 0x6429a803d002a 0x1bbc38f824d1042 0x229407080130e82) (w 0x115c2558b130e7e 0xe6400185ed0af6 0x5614d88208027 0x208200cc2971041)) (q (w 0x165c410401f853e 0x8e0af88208043 0x2ca014c2130b3d 0x16544de804b0b9e) (w 0xcd407b402b8752 0xf044bb8b868067 0x2c0044037824a 0x2e0d180db0013))) (q (q (w 0x2a4201cc0351091 0x20c129400b8016 0xe3c00c8040807b 0x10619e81c68033) (w 0x10e3d280150331 0x564ab80150461 0x62021c0430031 0x21a00ac01512aa)) (q (w 0x171c0e781cb0ed2 0x73401880a90d1a 0x3942c1806d037a 0x142b44019867e) (w 0x1cec2e3876b0ce2 0x139c00780b702c6 0x115c07685f5067e 0xdb43a840058006)))))))) (q (q (q (q (q (w 0xcc2da86470c52 0x19c43d380630082 0x13543a287330d2a 0x145c00b8b4709c6) (w 0xdc2f781210c26 0xb1a007c0ed08ae 0x1a3448188ab005a 0x60200bc1610d1e)) (q (w 0x9a016c51102ee 0x3444d402783b2 0xd0443d40318682 0x2ec05a88628067) (w 0x1b8437388af0d26 0xf201bc127028a 0x2ca4298853309ee 0x1ec4002883f0106))) (q (q (w 0x5c00c8125019e 0x211c25c806d0776 0x1240518037107a 0x26b401980e50682) (w 0x1619f85ef1132 0x6f41c7801f0f79 0x12e4017810d06c6 0x1407e884910ae)) (q (w 0x39401885ef067e 0x226447680270066 0x215c00387d8800b 0x1644c8005000f) (w 0x1400bc64d0061 0x163f9801700b2 0x38a00bc0210c1d 0x182c2e8809b14f2)))) (q (q (q (w 0xe400b84fb0a66 0x26b4449800711da 0x21ec326801990ca 0x226400280270682) (w 0x193407e401f8062 0x7e018801f07a2 0x212440582fd042d 0x562578043002a)) (q (w 0x45c40583770389 0x74008800f1092 0x224c00a8049010a 0x3f425780ed135a) (w 0x7c439864d10ae 0xc4013834110f6 0x1a002c899000a 0x7c43980050372))) (q (q (w 0x2c44c834110f6 0x2e0058898800b 0x226c006800f91d6 0xb2008c64d001b) (w 0x2a00ac45d09b2 0x3c43d4017802e 0x34311802a803b 0x2a00fc0050016)) (q (w 0x7c4324027800e 0x5c00e8027006a 0x2c4d688930022 0x5e00588ed1092) (w 0x140a6401f90e6 0xae002810a804f 0x6a2016c0050285 0x140df402f800a))))) (q (q (q (q (w 0x9600280248063 0x2019c005007d 0x140114001800a 0x7c001801c800b) (w 0x1f6400083fc8007 0x6e443940018006 0x840184003802e 0xf4401a804f0066)) (q (w 0x22644d6889301fa 0xc00b88730282 0x2124000800f10f6 0x4476800a8003) (w 0xac00280268003 0x16325800c8007 0x14c00280a10039 0x36000888c800b))) (q (q (w 0x1a4298843d02c9 0xbc056803d037a 0x15ec25c803b1016 0x49c44983bb001a) (w 0x1fcc00388ed1092 0x290c06c801d0032 0xf4401480030ba2 0x174c30789ad01fa)) (q (w 0x4442b80050c16 0x1c9a007c0010016 0x1c8c0ae85a500b6 0xb6c346875d002a) (w 0x6c0d782dd0e7e 0x9440585171326 0x4d452180d9001e 0x184c2f587f30006)))) (q (q (w 0xa409385d10ba6 0x2124305889b0032 0xf4425c857b0776 0x1c47680090c1e) (w 0x14008885701fa 0x26b44498535003a 0x6000800d0016 0x212440583770059)) (w 0x4c08b81270242 0x4442b80fd000e 0x26b4449800110e6 0x6801d0016)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h56 h59 h63 h64 h80 h92 h108 h120 h122
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2678450 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3969,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z959 u17 17),(R u37 Z1908 37),(R u121 Z3041 121)⟩,⟨⟨Z182,Z4133,Z182,Z182⟩,(R u85 Z1166 85),(R (R Z2164 u108 108) u122 122),Z3399⟩,⟨Z498,Z1399,Z2371,Z3604⟩,⟨Z648,Z1606,Z2656,Z3835⟩⟩,⟨⟨⟨Z61,(R (R Z4030 u56 56) u120 120),Z61,Z61⟩,Z1013,(R u37 Z1960 37),(R u121 Z3138 121)⟩,⟨Z308,(R Z1231 u120 120),(R Z2219 u108 108),Z3458⟩,⟨Z519,(R u21 Z1456 21),Z2417,Z3658⟩,⟨Z724,Z1732,(R Z2698 u120 120),Z3881⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4055,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2022,(R u63 Z3225 63)⟩,⟨(R Z404 u80 80),Z1305,Z2239,Z3505⟩,⟨Z546,Z1520,Z2557,Z3721⟩,⟨Z790,Z1785,(R u57 Z2923 57),Z3916⟩⟩,⟨⟨⟨Z154,Z4106,Z154,Z154⟩,(R u85 Z1110 85),(R u57 Z2083 57),Z3323⟩,⟨Z466,Z1358,Z2345,Z3563⟩,⟨Z589,Z1546,Z2610,Z3778⟩,⟨Z923,Z1844,(R (R u121 Z2945 121) u122 122),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3974,(R u65 Z19 65),(R u65 Z19 65)⟩,Z971,(R u37 Z1913 37),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨Z190,Z4139,Z190,Z190⟩,(R u85 Z1170 85),(R (R Z2169 u108 108) u122 122),Z3424⟩,⟨Z502,Z1404,Z2383,Z3632⟩,⟨Z681,(R (R Z1654 u92 92) u128 128),Z2663,Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4038,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1036 u92 92),(R u37 Z1972 37),(R u64 Z3174 64)⟩,⟨Z331,(R u57 Z1245 57),Z2224,Z3469⟩,⟨Z525,Z1470,(R u64 Z2451 64),Z3666⟩,⟨(R Z771 u80 80),Z1752,(R (R Z2777 u53 53) u56 56),Z3895⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4061 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1080 21),Z2042,(R u64 (R u63 Z3265 63) 64)⟩,⟨(R u1 Z414 1),Z1312,(R u37 Z2287 37),Z3512⟩,⟨Z554,Z1529,Z2565,Z3735⟩,⟨Z883,Z1808,(R u57 Z2928 57),Z3923⟩⟩,⟨⟨⟨Z159,Z4112,Z159,Z159⟩,(R u21 Z1130 21),(R u121 Z2102 121),Z3329⟩,⟨Z473,(R Z1366 u59 59),Z2353,Z3570⟩,⟨(R (R Z612 u80 80) u92 92),(R u63 Z1571 63),(R Z2618 u59 59),Z3784⟩,⟨(R Z930 u81 81),(R Z1866 u108 108),(R u57 Z2950 57),Z3949⟩⟩⟩,⟨⟨⟨⟨Z35,Z4017,Z35,Z35⟩,(R Z985 u81 81),(R u101 Z1934 101),Z3105⟩,⟨⟨Z264,Z4146,Z264,Z264⟩,Z1194,(R Z2191 u59 59),Z3436⟩,⟨Z508,Z1409,Z2395,Z3641⟩,⟨Z692,(R (R (R Z1658 u80 80) u92 92) u128 128),Z2681,Z3862⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4042,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1041 u92 92),(R u101 Z1995 101),(R (R Z3206 u122 122) u128 128)⟩,⟨Z335,(R u121 Z1265 121),Z2228,Z3488⟩,⟨Z532,Z1501,(R (R (R Z2486 u80 80) u108 108) u128 128),Z3707⟩,⟨Z779,(R Z1760 u97 97),(R (R Z2803 u117 117) u120 120),Z3902⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4070,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1085 21),Z2055,(R u64 (R u63 Z3271 63) 64)⟩,⟨(R u65 Z434 65),(R (R Z1337 u92 92) u122 122),Z2329,Z3521⟩,⟨Z560,Z1537,Z2583,Z3756⟩,⟨Z898,Z1818,(R u121 Z2937 121),Z3929⟩⟩,⟨⟨⟨Z163,Z4117,Z163,Z163⟩,(R u21 Z1141 21),Z2135,Z3339⟩,⟨Z477,(R Z1390 u92 92),Z2359,Z3577⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z1580,Z2642,Z3791⟩,⟨Z941,(R u37 Z1879 37),(R u57 Z2954 57),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4023,(R u1 Z42 1),(R u1 Z42 1)⟩,Z995,(R u101 Z1939 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R Z296 u69 69),(R (R Z4162 u56 56) u120 120),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1216,(R Z2196 u59 59),Z3451⟩,⟨Z515,Z1414,Z2409,Z3651⟩,⟨Z697,Z1726,Z2689,Z3868⟩⟩,⟨⟨⟨Z88,Z4048,Z88,Z88⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z2000 101),(R u64 (R u63 Z3215 63) 64)⟩,⟨Z377,(R u121 Z1277 121),Z2232,Z3496⟩,⟨Z541,Z1512,(R u121 Z2516 121),Z3713⟩,⟨Z783,Z1770,Z2851,Z3910⟩⟩,⟨⟨⟨Z149,Z4076,Z149,Z149⟩,(R u85 Z1106 85),(R u57 Z2070 57),Z3318⟩,⟨Z459,Z1341,Z2339,Z3531⟩,⟨Z567,Z1541,(R Z2592 u122 122),Z3773⟩,⟨(R Z906 u17 17),Z1834,(R u121 Z2941 121),(R (R Z3936 u56 56) u120 120)⟩⟩,⟨⟨⟨Z175,Z4125,Z175,Z175⟩,(R u85 Z1156 85),Z2141,Z3372⟩,⟨Z488,Z1395,Z2367,Z3593⟩,⟨(R Z640 u5 5),Z1587,Z2649,Z3823⟩,⟨Z946,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3028 121),Z3963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3971,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z962 u17 17),(R u37 Z1910 37),Z3052⟩,⟨⟨Z184,Z4134,Z184,Z184⟩,(R u85 Z1167 85),(R (R Z2166 u108 108) u122 122),Z3408⟩,⟨Z499,Z1400,Z2372,Z3606⟩,⟨(R Z669 u69 69),Z1609,Z2657,Z3839⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4031,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1014,(R u37 Z1969 37),Z3158⟩,⟨Z309,Z1235,(R Z2220 u108 108),Z3463⟩,⟨Z520,(R u21 Z1458 21),(R Z2434 u127 127),Z3661⟩,⟨Z731,(R Z1734 u33 33),Z2753,Z3882⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4056,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1076,Z2024,(R u63 Z3227 63)⟩,⟨(R Z405 u80 80),Z1309,Z2243,Z3506⟩,⟨Z547,Z1523,Z2560,Z3722⟩,⟨Z800,(R Z1788 u33 33),(R u57 Z2925 57),Z3918⟩⟩,⟨⟨⟨Z155,Z4107,Z155,Z155⟩,(R u85 Z1111 85),(R u121 Z2093 121),Z3325⟩,⟨Z469,(R Z1363 u59 59),Z2346,Z3564⟩,⟨Z590,Z1553,Z2613,Z3780⟩,⟨Z924,Z1850,(R u57 Z2947 57),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3977 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,Z980,(R u37 Z1914 37),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u128 128)⟩,⟨⟨Z192,Z4141,Z192,Z192⟩,Z1180,Z2170,Z3427⟩,⟨Z505,Z1405,Z2387,Z3635⟩,⟨Z683,(R (R (R Z1655 u80 80) u92 92) u128 128),Z2667,Z3858⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4039,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1037 u92 92),(R u101 Z1985 101),Z3183⟩,⟨Z332,(R u57 Z1248 57),Z2225,Z3470⟩,⟨Z528,(R u85 Z1488 85),(R (R Z2483 u80 80) u108 108),Z3668⟩,⟨(R Z773 u80 80),Z1753,Z2796,Z3896⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4062,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1081 21),Z2046,(R u64 (R u63 Z3267 63) 64)⟩,⟨(R u1 Z420 1),Z1313,(R u37 Z2296 37),Z3514⟩,⟨Z556,Z1530,Z2567,Z3742⟩,⟨Z894,Z1809,(R (R u57 Z2929 57) u59 59),Z3924⟩⟩,⟨⟨⟨Z160,Z4114,Z160,Z160⟩,(R u21 Z1131 21),(R u121 Z2106 121),Z3331⟩,⟨Z474,(R Z1367 u59 59),Z2354,Z3572⟩,⟨(R (R Z613 u80 80) u108 108),(R u63 Z1572 63),(R Z2619 u59 59),Z3786⟩,⟨(R Z932 u81 81),Z1867,(R u57 Z2951 57),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4018,(R u1 Z37 1),(R u1 Z37 1)⟩,Z989,(R u101 Z1936 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R Z270 u5 5),(R (R Z4150 u56 56) u120 120),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1199,(R Z2193 u59 59),Z3437⟩,⟨Z510,Z1410,(R u63 Z2399 63),Z3644⟩,⟨Z694,Z1712,Z2682,Z3863⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4043,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1044 21),(R u101 Z1996 101),(R (R Z3207 u122 122) u128 128)⟩,⟨Z374,(R u121 Z1268 121),Z2229,Z3489⟩,⟨Z533,Z1506,(R (R (R Z2487 u80 80) u108 108) u128 128),Z3708⟩,⟨Z780,(R Z1761 u97 97),(R u63 Z2823 63),Z3903⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4071,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1086 21),(R Z2060 u120 120),(R u64 (R u63 Z3274 63) 64)⟩,⟨(R u65 Z443 65),(R (R Z1338 u92 92) u122 122),Z2330,Z3522⟩,⟨Z564,Z1538,(R Z2588 u122 122),Z3763⟩,⟨Z899,Z1819,(R u121 Z2938 121),Z3931⟩⟩,⟨⟨⟨Z165,(R (R Z4120 u56 56) u120 120),Z165,Z165⟩,(R u21 Z1142 21),Z2138,Z3341⟩,⟨Z478,(R Z1391 u92 92),Z2361,Z3578⟩,⟨Z619,Z1582,Z2644,Z3792⟩,⟨Z943,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2955 57),(R (R Z3957 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4025,(R u1 Z43 1),(R u1 Z43 1)⟩,Z999,(R u101 Z1941 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R Z297 u69 69),(R (R Z4163 u56 56) u120 120),(R Z297 u69 69),(R Z297 u69 69)⟩,Z1219,Z2214,Z3452⟩,⟨Z516,Z1447,Z2412,Z3652⟩,⟨(R Z720 u80 80),Z1727,Z2693,Z3875⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4050,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1060 85),Z2009,(R u64 (R u63 Z3219 63) 64)⟩,⟨(R Z400 u80 80),(R Z1282 u81 81),Z2233,Z3498⟩,⟨Z542,Z1517,Z2541,Z3715⟩,⟨Z784,Z1773,(R (R (R Z2856 u117 117) u120 120) u127 127),Z3911⟩⟩,⟨⟨⟨Z150,Z4077,Z150,Z150⟩,(R u85 Z1107 85),(R u57 Z2074 57),Z3319⟩,⟨Z460,Z1343,Z2340,Z3534⟩,⟨Z586,Z1542,Z2594,Z3774⟩,⟨(R Z908 u17 17),Z1839,(R u121 Z2942 121),Z3937⟩⟩,⟨⟨⟨Z176,(R (R Z4129 u56 56) u120 120),Z176,Z176⟩,(R u85 Z1157 85),Z2142,Z3384⟩,⟨Z489,Z1396,Z2368,Z3598⟩,⟨(R Z644 u5 5),Z1591,Z2650,Z3825⟩,⟨Z954,Z1905,(R u121 Z3029 121),Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3972,(R u1 Z9 1),(R u1 Z9 1)⟩,Z967,(R u37 Z1911 37),(R Z3076 u59 59)⟩,⟨⟨Z185,(R (R Z4137 u56 56) u120 120),Z185,Z185⟩,(R u85 Z1168 85),(R (R Z2167 u108 108) u122 122),Z3410⟩,⟨Z500,Z1402,Z2374,Z3613⟩,⟨(R Z670 u69 69),(R u64 Z1626 64),Z2661,Z3840⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4034,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1015,(R u37 Z1970 37),Z3166⟩,⟨(R Z323 u5 5),(R u57 Z1239 57),(R Z2221 u108 108),Z3464⟩,⟨Z521,(R u21 Z1464 21),Z2435,Z3663⟩,⟨Z747,(R Z1735 u33 33),Z2770,Z3883⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4057,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1077 21),Z2029,(R u63 Z3231 63)⟩,⟨Z406,Z1310,(R u37 Z2278 37),Z3508⟩,⟨Z548,Z1524,Z2562,Z3724⟩,⟨Z801,Z1797,(R u57 Z2926 57),Z3919⟩⟩,⟨⟨⟨Z156,(R (R Z4110 u56 56) u120 120),Z156,Z156⟩,(R u85 Z1112 85),(R u121 Z2096 121),Z3327⟩,⟨Z471,(R Z1364 u59 59),Z2347,Z3568⟩,⟨Z591,(R u63 Z1560 63),(R Z2615 u59 59),Z3782⟩,⟨Z927,Z1856,(R u57 Z2948 57),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3978,(R u65 Z25 65),(R u65 Z25 65)⟩,Z981,(R u101 Z1932 101),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨Z193,(R (R Z4144 u56 56) u120 120),Z193,Z193⟩,Z1182,Z2179,Z3432⟩,⟨Z506,Z1406,(R u63 Z2388 63),Z3637⟩,⟨Z687,(R (R Z1656 u80 80) u128 128),Z2675,Z3859⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4040,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1039 u92 92),(R u101 Z1986 101),Z3204⟩,⟨Z333,(R u57 Z1251 57),Z2226,Z3471⟩,⟨Z530,(R u85 Z1490 85),(R (R (R Z2484 u80 80) u108 108) u128 128),Z3670⟩,⟨(R Z775 u80 80),Z1755,Z2797,Z3897⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4063,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1082 21),Z2048,(R u64 (R u63 Z3268 63) 64)⟩,⟨(R u1 Z421 1),Z1314,Z2299,Z3515⟩,⟨Z557,Z1533,Z2579,Z3746⟩,⟨Z896,(R Z1814 u97 97),(R u121 Z2935 121),Z3925⟩⟩,⟨⟨⟨Z161,Z4115,Z161,Z161⟩,(R u21 Z1133 21),Z2117,Z3335⟩,⟨Z475,(R Z1388 u92 92),Z2356,Z3574⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R u63 Z1573 63),Z2630,Z3787⟩,⟨(R Z934 u81 81),(R Z1870 u108 108),(R u57 Z2952 57),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4019,(R u1 Z38 1),(R u1 Z38 1)⟩,Z992,(R u101 Z1937 101),(R u57 Z3111 57)⟩,⟨⟨(R Z272 u5 5),Z4151,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1206 u56 56),(R Z2194 u59 59),Z3439⟩,⟨Z511,Z1411,Z2400,Z3645⟩,⟨Z695,Z1723,Z2687,Z3864⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4046 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1046 21),(R u101 Z1998 101),(R (R Z3210 u122 122) u128 128)⟩,⟨Z375,(R u121 Z1271 121),Z2230,Z3491⟩,⟨Z538,Z1507,(R u57 Z2490 57),Z3710⟩,⟨Z781,(R Z1763 u97 97),(R u63 Z2824 63),Z3906⟩⟩,⟨⟨⟨Z139,Z4072,Z139,Z139⟩,Z1102,Z2064,(R u64 Z3276 64)⟩,⟨(R u65 Z447 65),(R Z1339 u122 122),Z2335,Z3524⟩,⟨Z565,Z1539,(R Z2589 u122 122),Z3765⟩,⟨Z901,Z1822,(R u121 Z2939 121),Z3932⟩⟩,⟨⟨⟨Z172,Z4121,Z172,Z172⟩,(R u21 Z1143 21),Z2139,Z3351⟩,⟨Z479,(R Z1392 u92 92),Z2365,Z3579⟩,⟨Z621,Z1584,Z2646,Z3810⟩,⟨Z944,(R u101 Z1889 101),(R u57 Z2956 57),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4026,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1005,Z1958,(R u57 Z3124 57)⟩,⟨⟨(R Z298 u69 69),Z4165,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1222,(R Z2217 u108 108),Z3454⟩,⟨Z517,(R u21 Z1449 21),Z2413,Z3653⟩,⟨(R Z721 u80 80),Z1728,(R Z2695 u120 120),Z3876⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4053,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1062 85),Z2011,(R u64 (R u63 Z3220 63) 64)⟩,⟨(R Z401 u80 80),Z1288,Z2237,Z3500⟩,⟨Z543,Z1518,Z2545,Z3716⟩,⟨Z788,Z1774,(R u57 Z2917 57),(R (R Z3914 u56 56) u120 120)⟩⟩,⟨⟨⟨Z151,Z4103,Z151,Z151⟩,(R u85 Z1108 85),(R u57 Z2076 57),Z3321⟩,⟨Z463,Z1349,Z2341,Z3545⟩,⟨Z587,Z1544,Z2606,Z3775⟩,⟨Z920,Z1842,(R u121 Z2943 121),Z3938⟩⟩,⟨⟨⟨Z178,Z4130,Z178,Z178⟩,(R u85 Z1158 85),Z2143,Z3385⟩,⟨Z495,Z1397,Z2369,Z3601⟩,⟨Z645,Z1596,Z2651,Z3830⟩,⟨Z956,(R u37 Z1906 37),(R u121 Z3039 121),Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3973,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z969,(R u37 Z1912 37),(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨⟨Z187,Z4138,Z187,Z187⟩,(R u85 Z1169 85),(R Z2168 u122 122),Z3412⟩,⟨Z501,Z1403,Z2382,Z3620⟩,⟨Z671,(R (R Z1653 u80 80) u92 92),Z2662,Z3841⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4035,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1031,(R u37 Z1971 37),(R u64 Z3172 64)⟩,⟨(R Z326 u5 5),(R u57 Z1242 57),Z2222,Z3467⟩,⟨Z522,(R u21 Z1467 21),Z2439,Z3665⟩,⟨Z749,Z1750,Z2771,Z3885⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4058,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1078 21),(R Z2032 u56 56),(R u63 (R Z3237 u59 59) 63)⟩,⟨(R u1 Z408 1),Z1311,(R u37 Z2284 37),Z3509⟩,⟨Z551,Z1527,Z2563,Z3733⟩,⟨Z802,Z1799,(R u57 Z2927 57),Z3922⟩⟩,⟨⟨⟨Z158,Z4111,Z158,Z158⟩,Z1129,(R u121 Z2100 121),Z3328⟩,⟨Z472,(R Z1365 u59 59),Z2348,Z3569⟩,⟨Z593,(R u63 Z1566 63),(R Z2616 u59 59),Z3783⟩,⟨Z929,(R Z1865 u108 108),(R u57 Z2949 57),Z3946⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3979,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z983 u81 81),(R u101 Z1933 101),(R (R (R (R Z3104 u92 92) u108 108) u122 122) u128 128)⟩,⟨⟨Z261,Z4145,Z261,Z261⟩,Z1188,Z2188,Z3433⟩,⟨Z507,Z1408,(R u63 Z2394 63),Z3639⟩,⟨Z691,(R (R (R Z1657 u80 80) u92 92) u128 128),Z2677,Z3861⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4041,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1040 u92 92),(R u101 Z1987 101),(R (R Z3205 u122 122) u128 128)⟩,⟨Z334,(R Z1256 u17 17),Z2227,Z3475⟩,⟨Z531,Z1500,(R (R Z2485 u80 80) u128 128),Z3689⟩,⟨Z778,Z1758,(R (R Z2802 u117 117) u120 120),Z3901⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4067,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1084 21),Z2052,(R u64 (R u63 Z3270 63) 64)⟩,⟨Z429,(R (R Z1336 u92 92) u122 122),Z2325,Z3517⟩,⟨Z558,Z1536,Z2580,Z3749⟩,⟨Z897,(R Z1817 u97 97),(R u121 Z2936 121),Z3928⟩⟩,⟨⟨⟨Z162,Z4116,Z162,Z162⟩,(R u21 Z1140 21),Z2133,Z3337⟩,⟨Z476,(R Z1389 u92 92),Z2358,Z3575⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z1574,Z2641,Z3789⟩,⟨Z936,(R u37 Z1873 37),(R u57 Z2953 57),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4022,(R u1 Z39 1),(R u1 Z39 1)⟩,Z993,(R u101 Z1938 101),(R u57 Z3112 57)⟩,⟨⟨Z284,Z4152,Z284,Z284⟩,Z1213,(R Z2195 u59 59),Z3446⟩,⟨Z512,Z1412,(R u63 Z2401 63),Z3649⟩,⟨Z696,Z1724,Z2688,Z3866⟩⟩,⟨⟨⟨Z87,Z4047,Z87,Z87⟩,(R u21 Z1050 21),(R u101 Z1999 101),(R u64 (R u63 Z3214 63) 64)⟩,⟨Z376,(R u121 Z1274 121),Z2231,Z3495⟩,⟨Z539,Z1511,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3712⟩,⟨Z782,Z1765,(R (R Z2829 u53 53) u56 56),Z3907⟩⟩,⟨⟨⟨Z141,(R (R Z4075 u56 56) u120 120),Z141,Z141⟩,(R u85 Z1103 85),(R u57 Z2067 57),Z3317⟩,⟨(R u65 Z449 65),(R (R Z1340 u92 92) u122 122),Z2336,Z3525⟩,⟨Z566,Z1540,(R Z2591 u122 122),Z3769⟩,⟨Z903,Z1828,(R u121 Z2940 121),Z3933⟩⟩,⟨⟨⟨Z174,Z4122,Z174,Z174⟩,(R u21 Z1144 21),Z2140,Z3353⟩,⟨Z480,Z1393,Z2366,Z3589⟩,⟨Z622,Z1585,Z2647,Z3817⟩,⟨Z945,(R u101 Z1895 101),(R u121 Z3027 121),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4027,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1011,(R u37 Z1959 37),(R u121 Z3137 121)⟩,⟨Z305,Z1225,(R Z2218 u108 108),Z3456⟩,⟨Z518,(R u21 Z1452 21),Z2415,Z3656⟩,⟨(R Z723 u80 80),Z1729,(R Z2696 u120 120),Z3880⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4054,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1066 85),Z2016,(R u64 (R u63 Z3221 63) 64)⟩,⟨(R Z403 u80 80),Z1296,Z2238,Z3501⟩,⟨Z544,Z1519,Z2551,Z3718⟩,⟨Z789,Z1782,(R u57 Z2918 57),Z3915⟩⟩,⟨⟨⟨Z153,Z4105,Z153,Z153⟩,(R u85 Z1109 85),(R u57 Z2080 57),Z3322⟩,⟨Z465,Z1355,Z2342,Z3560⟩,⟨Z588,Z1545,Z2607,Z3776⟩,⟨Z922,Z1843,(R u121 Z2944 121),Z3940⟩⟩,⟨⟨⟨Z181,Z4131,Z181,Z181⟩,(R u85 Z1159 85),Z2161,Z3390⟩,⟨Z497,Z1398,Z2370,Z3602⟩,⟨Z647,(R Z1605 u127 127),Z2655,Z3833⟩,⟨(R Z957 u17 17),(R u37 Z1907 37),(R u121 Z3040 121),Z3966⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
