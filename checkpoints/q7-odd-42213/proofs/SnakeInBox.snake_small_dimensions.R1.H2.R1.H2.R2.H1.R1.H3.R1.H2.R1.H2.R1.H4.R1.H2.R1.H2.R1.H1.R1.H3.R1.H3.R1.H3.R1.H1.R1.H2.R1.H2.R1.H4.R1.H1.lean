import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2506472 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 132503030833321) (lf 53332690034719) (lf 141304358904033)) (node (lf 82209907429036952849072140) (lf 69823350956091) (lf 127008828350631) (lf 3162443)) (node (lf 102814874558611) (lf 114912455598217) (lf 69826438291503) (lf 86871082516496)) (node (lf 10773348923200854310916) (lf 132505178579089) (lf 8523800663) (lf 10773348923200854310916))) (node (node (lf 13221601413) (lf 11363716799950764785700) (lf 123710025097375) (lf 3260675)) (node (lf 12013723795) (lf 1581121) (lf 128108608659657) (lf 3375457)) (node (lf 8117288054694580748428) (lf 7315529805) (lf 13577312605488510992432) (lf 1376419)) (node (lf 11879653541) (lf 5839151127) (lf 1153058410315284712) (lf 11879653541))) (node (node (lf 13355835527) (lf 2039977) (lf 12986944728738600452128) (lf 3490079)) (node (lf 30238650327059) (lf 55530236715013) (lf 909419) (lf 3309933)) (node (lf 8191210140627843072142) (lf 14966989007) (lf 958563) (lf 1376363)) (node (lf 12685025453) (lf 16846135515) (lf 14020088513050675216444) (lf 12685025453))) (node (node (lf 13490266249) (lf 35738221912093) (lf 107598678076773038304280612) (lf 3522869)) (node (lf 118208171532423) (lf 113812943986823) (lf 139104396091621) (lf 3187075)) (node (lf 123705863954577) (lf 53331750395921) (lf 2023603) (lf 16644833376)) (node (lf 12819243183) (lf 14832853149) (lf 14093884494345342271550) (lf 12819243183)))) (node (node (node (lf 1597573) (lf 8855301943827497320616) (lf 53332689936415) (lf 141304224686305)) (node (lf 7674566190327676371080) (lf 69823350956079) (lf 8781695141208057757862) (lf 3293515)) (node (lf 837756402579759250) (lf 1044949476249747592) (lf 132507192058063) (lf 11275567132)) (node (lf 6641602578041397330052) (lf 132506252353681) (lf 7986667575) (lf 6641602578041397330052))) (node (node (lf 7231862348606289805445) (lf 12685058213) (lf 140202699612319) (lf 3416479)) (node (lf 29139004465171) (lf 11806208975238779502624) (lf 132506789404841) (lf 3539297)) (node (lf 1302559) (lf 14832771277) (lf 141303419363565) (lf 2031779)) (node (lf 483373) (lf 122609976533143) (lf 8389615675) (lf 483373))) (node (node (lf 1188989884648439812) (lf 12685107379) (lf 1153045214564942032) (lf 3211559)) (node (lf 47832447049751) (lf 15369576645) (lf 2056427) (lf 3244399)) (node (lf 35736342749213) (lf 16040714439) (lf 974899) (lf 16912810108)) (node (lf 11611185293) (lf 1810525) (lf 141304224653533) (lf 11611185293))) (node (node (lf 112710479126669) (lf 68723570810909) (lf 9003074085041039229124) (lf 3506487)) (node (lf 1319063) (lf 127008023109831) (lf 132507057627309) (lf 3416479)) (node (lf 15100813457) (lf 62128917192721) (lf 1126035163149254834) (lf 2031851)) (node (lf 16040452263) (lf 15101304989) (lf 141304358887615) (lf 16040452263)))) (node (node (node (lf 1335443) (lf 3557187603) (lf 69825364418591) (lf 9482770506747171700928)) (node (lf 7674638256168252833928) (lf 69823216672799) (lf 62129454243941) (lf 3424599)) (node (lf 51129237069845) (lf 1679555) (lf 140203773452495) (lf 139648446742556)) (node (lf 56628540137479) (lf 6107619411) (lf 16712130743) (lf 56628540137479))) (node (node (lf 2617434119) (lf 11437512780695877238806) (lf 140202699514015) (lf 3457297)) (node (lf 1220755) (lf 581699) (lf 132506789388489) (lf 3457381)) (node (lf 86441664369572614550765582) (lf 13758931085) (lf 141303419363505) (lf 12886278208)) (node (lf 1925293) (lf 135254360244374) (lf 16980599003) (lf 1925293))) (node (node (lf 11342520455) (lf 1548349) (lf 1153045214564843680) (lf 3244331)) (node (lf 14429642899) (lf 13758931077) (lf 62129722662957) (lf 3408241)) (node (lf 35736342732817) (lf 16040714383) (lf 811059) (lf 16644571200)) (node (lf 15906218125) (lf 53332555702301) (lf 9445872513899808129212) (lf 15906218125))) (node (node (lf 43432789811215) (lf 139101174472861) (lf 9003074085041038983332) (lf 3408193)) (node (lf 87970997764232) (lf 8486430125394151096454) (lf 8855504637150434525356) (lf 3539325)) (node (lf 319523) (lf 132506252353743) (lf 16980582645) (lf 16913465468)) (node (lf 1450033) (lf 16980353229) (lf 9445881521099197104318) (lf 1450033)))) (node (node (node (lf 2483200005) (lf 12550824083) (lf 123710025162959) (lf 3162371)) (node (lf 10134659219) (lf 140200551833759) (lf 1621357445551800392) (lf 3277145)) (node (lf 88521223397525) (lf 1794243) (lf 9372022478413690945710) (lf 16644292638)) (node (lf 127004935774343) (lf 14765555860) (lf 16577781975) (lf 127004935774343))) (node (node (lf 10134560903) (lf 1482921) (lf 9371950412022486253726) (lf 3162395)) (node (lf 1220741) (lf 1630403) (lf 136905372803273) (lf 3539303)) (node (lf 122606218076303) (lf 7449747535) (lf 9445818464107209818288) (lf 14362673238)) (node (lf 1417261) (lf 23086235720) (lf 9372081034554964132026) (lf 1417261))) (node (node (lf 11342520453) (lf 68723570860061) (lf 8634112179769926238370) (lf 3391797)) (node (lf 14429905047) (lf 56630687899719) (lf 68726792429613) (lf 3359091)) (node (lf 88521357631633) (lf 53331750412305) (lf 2007267) (lf 16913031292)) (node (lf 4228243495) (lf 15101305051) (lf 14093884496544902529118) (lf 4228243495))) (node (node (lf 113810124972175) (lf 9298023808194401697948) (lf 108203214755541699262988326) (lf 3522881)) (node (lf 10404369013426366930962) (lf 7047094345) (lf 69826572574823) (lf 3441023)) (node (lf 1859747) (lf 132505178579145) (lf 2072821) (lf 1859747)) (node (lf 62126769446929) (lf 9298167940976811278492) (lf 141304359002353) (lf 62126769446929))))) (node (node (node (node (lf 1106053) (lf 106114751766673) (lf 53332690001999) (lf 141304224751857)) (node (lf 82209907429036952849072136) (lf 35738356211759) (lf 131407143297191) (lf 3195211)) (node (lf 120407060603027) (lf 1044949476249747652) (lf 110620845065368920025317422) (lf 11275468816)) (node (lf 125905692598437) (lf 132506252353737) (lf 8523800631) (lf 125905692598437))) (node (node (lf 11074183301) (lf 11363716799950764785684) (lf 140202833862815) (lf 3293443)) (node (lf 12013756563) (lf 11806208975238779502624) (lf 128108608659625) (lf 3408225)) (node (lf 8117414157133615939732) (lf 7315628109) (lf 13577312605488510795824) (lf 1597603)) (node (lf 15637815465) (lf 6376054807) (lf 2056315) (lf 15637815465))) (node (node (lf 11208417415) (lf 1116998272919437480) (lf 141302345490653) (lf 3178789)) (node (lf 47832446984211) (lf 11953832472922519257092) (lf 1941739) (lf 3342701)) (node (lf 8191210140077751713934) (lf 16040730831) (lf 958515) (lf 1925288)) (node (lf 11879686285) (lf 14832853147) (lf 14020088513050138345532) (lf 11879686285))) (node (node (lf 42333143965709) (lf 68723839311917) (lf 107598678058756990325784612) (lf 3359031)) (node (lf 118209782210711) (lf 127008023060679) (lf 132507057823949) (lf 3219847)) (node (lf 10805813393) (lf 62128917192777) (lf 2056419) (lf 16644866148)) (node (lf 11879702671) (lf 139103053766813) (lf 141304358985967) (lf 11879702671)))) (node (node (node (lf 1204359) (lf 1466419) (lf 69825498701855) (lf 141304224555201)) (node (lf 7674638247921714299016) (lf 69823350956063) (lf 9076843046387410583718) (lf 3342667)) (node (lf 981886983818403986) (lf 1044949476249731208) (lf 132507192058031) (lf 98966515908636)) (node (lf 8412490009117514285188) (lf 8855446076609906966728) (lf 17114800375) (lf 8412490009117514285188))) (node (node (lf 1105927) (lf 1499191) (lf 140202699579599) (lf 3547567)) (node (lf 29139004465157) (lf 1441187619047604256) (lf 136904835915977) (lf 3375461)) (node (lf 52228882882575) (lf 15906513101) (lf 132507192107217) (lf 16912769148)) (node (lf 10994736881380318609442) (lf 135254830145734) (lf 8523833435) (lf 10994736881380318609442))) (node (node (lf 9731907719) (lf 12685107355) (lf 1013431976714698912) (lf 3309863)) (node (lf 47832446984199) (lf 13490495621) (lf 1941613) (lf 3285391)) (node (lf 53328528793629) (lf 13893165199) (lf 1007715) (lf 17047027838)) (node (lf 15906218149) (lf 68725987057755) (lf 9445872513900345131228) (lf 15906218149))) (node (node (lf 112710479093893) (lf 139101174472891) (lf 9003074085041039229092) (lf 3522871)) (node (lf 1237129) (lf 118211393151111) (lf 139104127590605) (lf 3441021)) (node (lf 15101075617) (lf 123709085573321) (lf 8389566565) (lf 16644964464)) (node (lf 12819226767) (lf 139103322218701) (lf 9445881521099734106334) (lf 12819226767)))) (node (node (node (lf 1597587) (lf 3959873587) (lf 123710025195735) (lf 9482770506746634698944)) (node (lf 1543675923) (lf 140200551866551) (lf 57731273498697) (lf 3178841)) (node (lf 51129505521685) (lf 1794253) (lf 140203773452463) (lf 11275583518)) (node (lf 10846928735012479320070) (lf 5839151123) (lf 17114783975) (lf 10846928735012479320070))) (node (node (lf 4764917767) (lf 9076653868811560468630) (lf 9371954918371161194654) (lf 3490067)) (node (lf 10537312403) (lf 680003) (lf 132506789388457) (lf 3359079)) (node (lf 88521357582479) (lf 15906611405) (lf 9445818464107210014928) (lf 1376323)) (node (lf 1532079) (lf 1108007568553853078) (lf 16980598971) (lf 1532079))) (node (node (lf 13490004103) (lf 35738222026805) (lf 1153045214430625952) (lf 3309867)) (node (lf 10671546503) (lf 15369543813) (lf 68727060930637) (lf 3457393)) (node (lf 53330676293661) (lf 8781650092566125265038) (lf 111830139851395718072385586) (lf 138551351017536)) (node (lf 3288719399) (lf 68725987057693) (lf 9335178535360133824700) (lf 3288719399))) (node (node (lf 87420906365063) (lf 139100905906333) (lf 1892455) (lf 3440961)) (node (lf 1269787) (lf 8486466157489704943750) (lf 9298240007368015970476) (lf 3359103)) (node (lf 1351843) (lf 123709085573265) (lf 16712114405) (lf 17047683198)) (node (lf 62126769446959) (lf 14832738461) (lf 9445881518900173848766) (lf 62126769446959)))) (node (node (node (lf 10000343173) (lf 6863008549520194945170) (lf 140202833862871) (lf 3187075)) (node (lf 10403094675) (lf 140200551768223) (lf 1621357445551784008) (lf 3293529)) (node (lf 103914386186389) (lf 1053962173398220994) (lf 1974385) (lf 138549069316126)) (node (lf 6715398561535624495238) (lf 16376365204) (lf 16577650871) (lf 6715398561535624495238))) (node (node (lf 11208302727) (lf 2039989) (lf 1843297) (lf 3293467)) (node (lf 1482901) (lf 1859779) (lf 132506789159081) (lf 3178857)) (node (lf 122606218043535) (lf 7449862223) (lf 9445818464106941382832) (lf 15033761888)) (node (lf 3288703013) (lf 1794139) (lf 2072701) (lf 3288703013))) (node (node (lf 13490004101) (lf 35738221977645) (lf 1876069) (lf 3424565)) (node (lf 100615985488019) (lf 98530627489893313900199942) (lf 110016382146554406048989228) (lf 3391859)) (node (lf 123705863954589) (lf 53331750395977) (lf 2007219) (lf 16644636744)) (node (lf 7449468967) (lf 139103322218715) (lf 14093884496544902529086) (lf 7449468967))) (node (node (lf 113810124955783) (lf 9298023808193998979228) (lf 108203214782563847118569510) (lf 3547567)) (node (lf 10404369013426501148690) (lf 114912455614661) (lf 69826572574799) (lf 3473791)) (node (lf 1351717) (lf 114912724066449) (lf 2007269) (lf 1351717)) (node (lf 132503030849705) (lf 1826911) (lf 141304359002337) (lf 132503030849705))))) (node (node (node (node (lf 1204357) (lf 132503030800529) (lf 69825498701911) (lf 141304224751841)) (node (lf 82209907429036952849055752) (lf 35738356211743) (lf 9076870068535266394310) (lf 3244363)) (node (lf 120409073885339) (lf 936859236700815496) (lf 110621361574202983892762670) (lf 16644177936)) (node (lf 125905424130181) (lf 123709085524113) (lf 7986798679) (lf 125905424130181))) (node (node (lf 13221666949) (lf 11363716796102272647188) (lf 140202699612375) (lf 3326211)) (node (lf 801725406134829203) (lf 1441187619047702576) (lf 136905372803303) (lf 3490145)) (node (lf 8117414155484147122316) (lf 100344827939109294114897932) (lf 13577312605488242360368) (lf 1925283)) (node (lf 8560081976655523119240) (lf 5839052823) (lf 8523849851) (lf 8560081976655523119240))) (node (node (lf 13355901063) (lf 94905178124558541550665754) (lf 123710025113761) (lf 3195173)) (node (lf 30238650327047) (lf 13758963909) (lf 1958123) (lf 3162479)) (node (lf 1318945) (lf 14027448463) (lf 1007735) (lf 16107503728)) (node (lf 15906250925) (lf 16846151899) (lf 14020088509751603462204) (lf 15906250925))) (node (node (lf 86321394720901) (lf 68723839311901) (lf 128108474425541) (lf 3408183)) (node (lf 118209782145159) (lf 118210990497927) (lf 139104396091597) (lf 3375485)) (node (lf 15100813469) (lf 53331750363153) (lf 2056371) (lf 16644882534)) (node (lf 16040468655) (lf 15101305037) (lf 141304358953151) (lf 16040468655)))) (node (node (node (lf 1335431) (lf 3691421747) (lf 52232909938719) (lf 141303956250849)) (node (lf 7674638256168252850316) (lf 69823216705591) (lf 9076870068535266164902) (lf 3391821)) (node (lf 981886983952621714) (lf 12175328519692063703106) (lf 140203907735759) (lf 16644276252)) (node (lf 1368103) (lf 8855378520966094717072) (lf 16712130791) (lf 1368103))) (node (node (lf 1006706695) (lf 11437512784544503578662) (lf 122609976598687) (lf 3383707)) (node (lf 1243008891726479364) (lf 1441187618913386528) (lf 128108608430249) (lf 3391845)) (node (lf 86441664369572614550798358) (lf 14832738501) (lf 132507192107185) (lf 12080971828)) (node (lf 1433773) (lf 122060220711062) (lf 8523833403) (lf 1433773))) (node (node (lf 92918464454791) (lf 12819325083) (lf 1153045214564941984) (lf 3162411)) (node (lf 10256777031044682629126) (lf 125907571875973) (lf 68727060930661) (lf 3342703)) (node (lf 35736342749201) (lf 16040845519) (lf 1007667) (lf 16644472884)) (node (lf 12684992653) (lf 68725718605853) (lf 9445872513900345131196) (lf 12684992653))) (node (node (lf 918828892453707908) (lf 139100906021021) (lf 8707908163813707907236) (lf 3359035)) (node (lf 1319061) (lf 127008023044231) (lf 139104127590573) (lf 3473789)) (node (lf 8265006124671624773776) (lf 132505178595529) (lf 8389566517) (lf 138554572243056)) (node (lf 16040583343) (lf 123709890863261) (lf 9445881521099734106302) (lf 16040583343)))) (node (node (node (lf 873787397950718084) (lf 3691405331) (lf 140202833862875) (lf 9482770504547611443392)) (node (lf 1812111379) (lf 140200551866527) (lf 62129454243913) (lf 3211609)) (node (lf 51129237020685) (lf 1695939) (lf 8855513644349823500462) (lf 117658348077086)) (node (lf 10847144907794593103878) (lf 14832672917) (lf 17114783959) (lf 10847144907794593103878))) (node (node (lf 4765048839) (lf 1499305) (lf 9371954918371161129118) (lf 3178773)) (node (lf 10537312389) (lf 811075) (lf 136904835899593) (lf 3408231)) (node (lf 105014166282391) (lf 15906480269) (lf 9445818464107210014896) (lf 1597608)) (node (lf 1925295) (lf 6510272585) (lf 17114816731) (lf 1925295))) (node (node (lf 9731907717) (lf 35738222026781) (lf 6913040483) (lf 3326251)) (node (lf 14429708439) (lf 8412634141899923931268) (lf 68727060930605) (lf 3482023)) (node (lf 53330676293649) (lf 1712209) (lf 2023669) (lf 2031683)) (node (lf 4228259887) (lf 68725718491165) (lf 9445872510601273245884) (lf 4228259887))) (node (node (lf 96216999387271) (lf 7084401006900703232156) (lf 108203214782563847118798918) (lf 3473729)) (node (lf 32437673631771) (lf 1646665) (lf 9298226494919463764140) (lf 3383707)) (node (lf 1368227) (lf 132505178595473) (lf 2040053) (lf 139654889193596)) (node (lf 35737416605713) (lf 16980353181) (lf 9408965512754617893054) (lf 35737416605713)))) (node (node (node (lf 13221568645) (lf 1482805) (lf 123710025162911) (lf 3227907)) (node (lf 12013707411) (lf 7084410014100092207262) (lf 132506789404901) (lf 3277149)) (node (lf 121508719730843) (lf 1679437) (lf 62129856946225) (lf 139648580960286)) (node (lf 8486322024707362447522) (lf 16376168596) (lf 17249018101) (lf 8486322024707362447522))) (node (node (lf 13355786375) (lf 1581225) (lf 6510338129) (lf 3522845)) (node (lf 10537312389) (lf 1613893) (lf 8855486620552901755048) (lf 3260777)) (node (lf 8191075032088930599054) (lf 7449731087) (lf 974965) (lf 15302197348)) (node (lf 7315234853) (lf 6376087579) (lf 14020088513050675347548) (lf 7315234853))) (node (node (lf 11342585993) (lf 35738221977629) (lf 59930162274341) (lf 3473717)) (node (lf 118208171532435) (lf 118211393167559) (lf 110016824881924623630434348) (lf 3252619)) (node (lf 10805829777) (lf 44535388905489) (lf 2056439) (lf 16644751446)) (node (lf 7449600047) (lf 123709890977949) (lf 14093884496544902398014) (lf 7449600047))) (node (node (lf 927837190414786694) (lf 1564735) (lf 131407277777095) (lf 3178821)) (node (lf 87421711769747) (lf 110514274869385) (lf 69826572574767) (lf 3506559)) (node (lf 55528894341157) (lf 132506252353741) (lf 2023543) (lf 55528894341157)) (node (lf 106114751783057) (lf 53332690034775) (lf 141304358969585) (lf 106114751783057))))) (node (node (node (node (lf 1335429) (lf 7084346957107568115856) (lf 53332690001951) (lf 141304224751809)) (node (lf 6493974569610265067656) (lf 69823350956087) (lf 9076870068535266394278) (lf 3260747)) (node (lf 120407194820755) (lf 1044945627757707400) (lf 140203907735783) (lf 86871887822876)) (node (lf 125906229502117) (lf 132505178546321) (lf 7986798647) (lf 125906229502117))) (node (node (lf 13221798021) (lf 11363716799950764670996) (lf 122610245099679) (lf 3350935)) (node (lf 1220629) (lf 1441187619047702560) (lf 132506789404873) (lf 3514795)) (node (lf 8117414157133615890572) (lf 14027432133) (lf 13577312604388730732592) (lf 2031651)) (node (lf 385069) (lf 103367511432038389123694614) (lf 8389615707) (lf 385069))) (node (node (lf 13356032135) (lf 12819341499) (lf 141302345474257) (lf 3227941)) (node (lf 47830836371463) (lf 125907840344261) (lf 1925347) (lf 3211631)) (node (lf 18144022470673) (lf 14966972615) (lf 974947) (lf 2031784)) (node (lf 12684992677) (lf 1126021967399051418) (lf 141304224768221) (lf 12684992677))) (node (node (lf 95118293082253) (lf 68723570810925) (lf 130307766132933) (lf 3424567)) (node (lf 1237141) (lf 127007083520135) (lf 139104396091565) (lf 3391869)) (node (lf 123705863938193) (lf 62127843385361) (lf 1859763) (lf 2031723)) (node (lf 12819226791) (lf 16980386013) (lf 141304358887647) (lf 12819226791)))) (node (node (node (lf 1597575) (lf 3959857203) (lf 52232641437727) (lf 141303419248833)) (node (lf 7674638256168252850312) (lf 69823216672815) (lf 1908841) (lf 3359063)) (node (lf 1286173) (lf 1695949) (lf 140203907735727) (lf 138548935098396)) (node (lf 56628540203047) (lf 8855446076609906966672) (lf 16712130775) (lf 56628540203047))) (node (node (lf 1543626759) (lf 11437512784544503578646) (lf 140202699579551) (lf 3178761)) (node (lf 10537312403) (lf 565315) (lf 136905372803301) (lf 3424613)) (node (lf 86441664369572614550798350) (lf 15906480325) (lf 141303419363537) (lf 12215189558)) (node (lf 1532077) (lf 135254830145686) (lf 17114833147) (lf 1532077))) (node (node (lf 110510650499207) (lf 12550824091) (lf 9445746397716005126304) (lf 3195179)) (node (lf 10671546515) (lf 15369609413) (lf 62129722662989) (lf 3375473)) (node (lf 53330676293663) (lf 14966972559) (lf 811091) (lf 16644489270)) (node (lf 15906349229) (lf 68725987057741) (lf 9445872513900345000124) (lf 15906349229))) (node (node (lf 25840603766799) (lf 139101174472877) (lf 9003056068993060733092) (lf 3375425)) (node (lf 1220745) (lf 7896134315035445444742) (lf 130307497500845) (lf 3506557)) (node (lf 303139) (lf 114912858284177) (lf 7852564533) (lf 139654083887216)) (node (lf 16040452239) (lf 139103322218653) (lf 9445881521099733975230) (lf 16040452239)))) (node (node (node (lf 872488965) (lf 12282388627) (lf 123710025195679) (lf 9482761497348356702400)) (node (lf 82814444134824463330082835) (lf 140200551833775) (lf 62129454227529) (lf 3227993)) (node (lf 85837127663781805736280076) (lf 1794255) (lf 9372026984762365821102) (lf 131951999451166)) (node (lf 127005338443943) (lf 16376365252) (lf 17114783927) (lf 127005338443943))) (node (node (lf 9597689991) (lf 2039991) (lf 9371954918370892693662) (lf 3277079)) (node (lf 1286293) (lf 1614019) (lf 128108474212521) (lf 3424615)) (node (lf 105014032031895) (lf 1695823) (lf 8892402629997261095088) (lf 13423149128)) (node (lf 1053944579064430754) (lf 23086153800) (lf 17114816699) (lf 1053944579064430754))) (node (node (lf 92918464454789) (lf 68723839311931) (lf 15504023779) (lf 3375413)) (node (lf 14429642887) (lf 1630279) (lf 68726792429645) (lf 3539313)) (node (lf 10805829789) (lf 62128917192783) (lf 2056437) (lf 2031811)) (node (lf 7449485359) (lf 105181121531399715726917660) (lf 2089087) (lf 7449485359))) (node (node (lf 113809185431687) (lf 9298023808194401697964) (lf 108203214782563847118798886) (lf 3506497)) (node (lf 50029859676187) (lf 5436416069) (lf 1957999) (lf 3408255)) (node (lf 1466531) (lf 123709085556937) (lf 16980549861) (lf 1466531)) (node (lf 62126769446957) (lf 139103053652125) (lf 141304359002361) (lf 62126769446957)))) (node (node (node (lf 11074117765) (lf 11363464594523139899412) (lf 140202833862863) (lf 3252619)) (node (lf 10403111059) (lf 9371810785588751548590) (lf 136904835916005) (lf 3318163)) (node (lf 6936696433977169445004) (lf 5436448837) (lf 13577312605488510992464) (lf 1376291)) (node (lf 8486285992611741450374) (lf 1761367) (lf 17249018089) (lf 8486285992611741450374))) (node (node (lf 11208351879) (lf 2040001) (lf 6510321697) (lf 3359007)) (node (lf 1237015) (lf 55530505183301) (lf 893035) (lf 3178861)) (node (lf 8191210140627843104918) (lf 14027448519) (lf 1007733) (lf 15436415078)) (node (lf 11879686309) (lf 14967087323) (lf 14020088513050675347516) (lf 11879686309))) (node (node (lf 13490069641) (lf 68723839311925) (lf 107598678076773038304280644) (lf 3506485)) (node (lf 118209782145171) (lf 127007486189767) (lf 110016824868412175078228012) (lf 3449251)) (node (lf 15100813471) (lf 62128917192781) (lf 2023651) (lf 139652339056726)) (node (lf 11879702695) (lf 16980353243) (lf 14093884496544365527102) (lf 11879702695))) (node (node (lf 927837191354310790) (lf 35738356244535) (lf 128108608413863) (lf 3227975)) (node (lf 120407194837147) (lf 128107132035271) (lf 69826438291535) (lf 3539327)) (node (lf 55528894275589) (lf 123709085556881) (lf 8523800679) (lf 55528894275589)) (node (lf 97318390276241) (lf 69825498701915) (lf 141304358969569) (lf 97318390276241))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dde0a48285054d 0xa443bcc5a50bb9 0x1ba4356477b8b06 0x17542ab85d08d5b) (w 0x165421583aa8ba3 0x1a3e37a868e8bab 0x1b9a3bec6f50cc5 0x1e06351877f8dd2)) (q (w 0x11b6236855908e1 0x186430d86430301 0x7bc03e44718002 0x15842b384868f07) (w 0x1e1e27c85da8f0b 0xe6c270802505a9 0x15e42d885cb072e 0x46404d81088f13))) (q (q (w 0x49c125810c8213 0x2cc00a410d8242 0x4661cb839b004a 0x8ba3c5c5790735) (w 0x172a3c6c0c9041a 0xeba3c7c5790b5e 0x1e4e06a87918b2a 0x1b943cac6f50de5)) (q (w 0x106416e83ac8f2f 0x1e6e165839c8f33 0x1cc23cec77f0da1 0x1cb23cfc7510482) (w 0x19c23d0c74d0482 0x8fc3cf47a38dd2 0x1e9e37186828f4b 0x1e7c3d2823d0e8d)))) (q (q (q (w 0x1e962d785ce8f3f 0x1a8637986f50d41 0x18b631686d90aa5 0x168236cc5710b41) (w 0x8ec3a347a98aea 0x17dc2d042398472 0x196e36f865a8f57 0x195a3d6c6a30881)) (q (w 0x1a9c35247af8efa 0x1ec63d186588d4b 0xec23d9c6a50881 0x16942ec47b585c6) (w 0x1ee620e83ae8f6f 0x1e823ddc2c5072d 0xb941d942398472 0xeb21d9c595085e))) (q (q (w 0xa1c2ee47a185ca 0x1efe37a866e8f7b 0x19ba3e0c5fb0f49 0x90438447c38efa) (w 0xb141cc47c58e1a 0x1f260ab813c8f8f 0x87a3e5c38308a5 0x150c10f47cd841a)) (q (w 0x2ec396421f844e 0x2ee05d874c844f 0x1a223a6c4e10ba1 0x6ac18686530d3e) (w 0x1f4617280148f9f 0x19560d586270ca9 0x1dca231c55108c5 0x10bc3c947d38b02))))) (q (q (q (q (w 0x1104350877a8f27 0x1f560ab80f08d43 0xc6a3ebc3f50f15 0xc223ecc3e107e6) (w 0x19623edc307064e 0x1d5c00a47dd8dd2 0x9043a747578e52 0x8dc39747df846a)) (q (w 0xfdc27285d08fc3 0x1cdc120875a8fc7 0x1f9e17283b08fcb 0xb141f980b30731) (w 0xa4e14981b68fd3 0xab2379c7bf0de5 0xae43e847bf8f62 0x57c1f3844c8fa3))) (q (q (w 0x1fb60b280f08fd7 0x1aca3f7c41d0759 0x9043a546b38dea 0x1fce2d585dc8fe3) (w 0x11223fac5b1078d 0x194c0d547f787d6 0x15e41f387c08ca7 0x57c21184508f83)) (q (w 0x1cec12087608ff3 0xefc196831a8ff7 0x1ffe2ad85ca8ffb 0x52081c103078d) (w 0xa9a400c0d701a2 0x196c37548038f86 0x4663ec8118900b 0x17023ecc6df0dd5)))) (q (q (q (w 0xf4c2e04805900a 0x20261e08568900f 0x184a405c3f30f8d 0xf042fa84f50a6e) (w 0xbec18d83bf07be 0xe741cd82c50592 0x2c400a480d8572 0xae4406880f8172)) (q (w 0x20463d88222901b 0x1ce2409c05f01e1 0xf242e048158482 0x2066169839c902f) (w 0x46416883c107f1 0xe6a08cc39d0736 0x1ff6407839d0ffa 0x1b92407c7970b7d))) (q (q (w 0x4642b4481b8efa 0x39c06888010436 0x466115843b0572 0x17023fec7fd075d) (w 0x19bc37282a7087e 0x160c11686630dea 0x8b2331c5a5050e 0xa1c2c185c11036)) (q (w 0x171c2b448018b4a 0x39c068839b0436 0x200c11645c78ffa 0x46240dc583050e) (w 0x1d0c0d987fd0b8e 0x8ec120872f0336 0x5d415c8575046e 0x120440a82e9008e)))))) (q (q (q (q (q (w 0x1e8c37341198b1a 0x1ea22e3c2a70903 0x46623f858d0232 0x11c0ba82df1019) (w 0x198a241c48308fe 0x1f92331c25f0ada 0x6d40f381df0906 0x8dc120819b035a)) (q (w 0x168411f804702ea 0x11fc2c685750876 0x11ba08cc119076a 0x201411041b58592) (w 0x77e2b6826907a6 0x140c18687a70d8d 0x120e36f869083cf 0x1a460a7828b0555))) (q (q (w 0x199a3d1c5af0bd5 0x8b4333c6f90dbe 0x1b7430e47a78bba 0x13ca3f2c0010ca2) (w 0x1ff6234846f0396 0x201631486e70b81 0x1182406c20d0441 0xf8c1e3481d8a96)) (q (w 0x13ac234481f81fe 0x208e106822c9043 0x9cc0db48258b06 0x93414f426d84da) (w 0x189214fc141027a 0xa1c41246258c4e 0x20962d285c08c4f 0xa9a413c5c70b81)))) (q (q (q (w 0x20ae11188298f62 0x14d419f84e90635 0x14ca274c2b90a76 0x1e32416c53b038a) (w 0x16dc0db478d8b12 0x20c624085be905f 0x16fa419c4d50b7d 0x187400048358a3a)) (q (w 0x15cc234461d8c3e 0x19ae315866a8c3f 0x198241bc197036d 0x1f940d546618c56) (w 0x194632881aa8fcb 0xc3241cc54b08bd 0x12042e246858d0a 0x1b4e36a86d29077))) (q (q (w 0x1db62fb85fd0ed9 0x1db43ba86030edd 0x10a407f83c68edb 0x18ac36b476f8b6a) (w 0x86a315c6790a4e 0x15342ee40a38146 0x186c30c80008eeb 0x186e264882e8c33)) (q (w 0xe6a417c5af0bd9 0xb4c237483d8792 0x200e4018822907f 0x1702420c0fd0245) (w 0x1b9c421c2230a9a 0x18e2314c6290cb2 0x133439e46398dc2 0x1b9e16983988cb3))))) (q (q (q (q (w 0x211639c84050e95 0x2cc423c0fd0149 0x212e2a682229093 0x15b4377865f1085) (w 0x210e02a80888ddf 0x1d22426c3f50735 0xa14411484f8482 0x20a6414822090a3)) (q (w 0x210a429c4cd0b79 0x92c13b484380ca 0x215e09081c110ab 0x9ea42cc0fd0279) (w 0x88a13cc279035e 0x11fc3d4427b8f5e 0xcbc235447f8b1a 0x117c15e83988f5f))) (q (q (w 0x112a42dc54b0792 0x4643fd485d867e 0x11fe23f87f10bfe 0x177242fc145054d) (w 0x14d2430c4110516 0x176229ac53b0656 0x3dc3e7486389f2 0x1b7c37c40f581ea)) (q (w 0x127c22b848a81ef 0x1f6435748658b1a 0x219e20983aa8fb3 0x1f3a434c0df0ead) (w 0x11d2435c4ff0a02 0xddc229486d8a96 0x1aba438c3eb10df 0x3dc35b46af8dbe)))) (q (q (q (w 0x21ce1fd845081ef 0x21d61b8841908a1 0x21de20983dd0899 0x16fa037c06f01e9) (w 0x1b5435840f5899a 0x173627085cc8d63 0x149a43cc03d0915 0x17b22dec5bd0f3a)) (q (w 0xcac229479d8ac6 0x21f619a806c90f7 0xeb2312c6250001 0xa5c149487f8826) (w 0xaa437985e08527 0x115423b429789f2 0x220e17383089103 0x17d2442c41b0f21))) (q (q (w 0x19ec33c488789ee 0x22261b385268cf3 0x11e2445c3890121 0x822446c2d908aa) (w 0x1614446488f837e 0xd4e03c8352911b 0xfe01d803f010d 0xe6a35bc6df0d6d)) (q (w 0x9ac0db46df87ce 0x115c242426f84de 0x203e40787789123 0x186a430c5a510c1) (w 0x186e2f985ef0a1e 0x17c62f8855d0be5 0x6722f9c3510f05 0x5dc10d419d82ea))))))) (q (q (q (q (q (q (w 0x132626485b88437 0xbca28cc4c50a31 0x131428a42f38572 0xbc615c82f08a2b) (w 0xbba22cc2bb08b1 0xadc16a42ef8572 0x66e0ba819a85ab 0x145a0cfc175033d)) (q (w 0x130c27844c5898a 0x13ce26184f289e3 0x62a261c4c309e9 0x5cc0c4418b82e6) (w 0x13d62c787a88313 0x137a051c24f0145 0x12fc26e424f897e 0x136e25f84da89bb))) (q (q (w 0x6520c9c1710325 0xac416d417182e2 0xabe15782c2832b 0x140a158c4c10a09) (w 0x5bc0c042c38982 0xb6e07083b28303 0x210a0dac57b0369 0x15ec41f43b382c6)) (q (w 0x140e249888c89bf 0x1ef2282c57f0f0d 0x160443045178b06 0x6c60d884e88b73) (w 0x1e9a274c3190f11 0x15fc14b47838b06 0x1e26260886a852f 0x20b7c16f08e1)))) (q (q (q (w 0x188400044718c46 0x25e31980968003 0x6aa310c64d0355 0x19b412241ab8c9e) (w 0x188e340830c848b 0xc32319c6830619 0x1a24186464d8d0e 0xc36345830c8c9f)) (q (w 0x154a192c68d0649 0x1bd431f45538db6 0x91637a82448c7f 0x154a192c6e90649) (w 0x1b5431845538dd2 0x190635386408c63 0x18f204bc6a7012d 0x1b84362463d8cf6))) (q (q (w 0x188637086208cdb 0x1912311c6e10c45 0x1b8c0d546458dc6 0x18ce37186328357) (w 0x19fa323c6dd0c8d 0x1b7434b467b8dba 0x1a0636586bc8cff 0x1932000c6cb0001)) (q (w 0x1a7c31d464d8d96 0x1a0e34f869a8c77 0x193a238c69f08e1 0xc5400a464f8d3e) (w 0xade15b8014862b 0x5215cc2b90029 0xc4400a42bb8576 0xc6618c80148623))))) (q (q (q (q (w 0x52343c7350029 0x4c18d40158eb2 0x1a26391831a8027 0xc6a004c0090635) (w 0x1c94344400f801e 0x11660bc84588637 0xaea051c1770145 0x1c84343417782f2)) (q (w 0x5639580148577 0xe72274c31309d1 0x1f0c15146878af6 0x1b7a151c2850f1a) (w 0x97c38746898af2 0x83c3f2468b84ba 0x4c3ab468d8422 0x1a5e3b48009001e))) (q (q (w 0x1a6e14280c9045d 0x173a07ac56b01e9 0x1a9e278869f839e 0xaea35ec2bd0739) (w 0x2222362c0b10172 0xa72365c1f9099a 0x16bc3d185ef03da 0x18c1ae83248dab)) (q (w 0xc9626b83d5057e 0xd7612f82650e15 0x1122353c6a70b95 0x1b7620f86db86e2) (w 0x16bc1cb832f0d4d 0x1b861f385790f1e 0x1dfc2e2885b01e9 0x1b2c26686d10d5a)))) (q (q (q (w 0x1bc09846e38ad6 0x1be0988071025a 0x1e32038c25d0545 0x4c6142820d04f6) (w 0x88213dc25d0eed 0x16bc2f742a38f7e 0x80c0fe81b68dd3 0x80e1ff87f283fb)) (q (w 0xffe1ab835f0619 0x1bd62d88427103d 0x8ba385c0dd0149 0x1654374470f842a) (w 0x1c9621286968e47 0x1782395c33100d9 0xc12148c2910816 0xb742ea473585c2))) (q (q (w 0x1e9e1f887ba8eb3 0x1ef621684270d2d 0x1efe22a84f908e9 0x3d23d0c0e10f41) (w 0x8416a47e58b4a 0x3843f347f38662 0x207e21683ac8fcf 0x96441fc5a90b81)) (q (w 0x210e2cc83aa84b3 0x216e06e80e10ead 0x1372430c0e510d1 0x12fe25f86230d7e) (w 0x1afe2cc82e30755 0x20fa434c5f90f45 0xcc23c483f84ae 0x75c0e988808067)))))) (q (q (q (q (q (w 0xce018803283af 0x117a157c31f055d 0x20e42df486b88aa 0x222601382b69073) (w 0x17bc2fa85070c2d 0x22260b98888911b 0x224e16b83fb0759 0xfe244ac5ad0bb5)) (q (w 0x1e8a44bc39d065a 0x17e43d248998a1a 0x227600982b89137 0x136e32786c109b5) (w 0x121a44fc6cd0585 0xeba450c4a70a0e 0xec2451c59b10c2 0x15142ef48a581ca))) (q (q (w 0xaac37985df8bc2 0xfdc1f186968bc3 0x229e2d985d287ef 0x22a642d87bd0759) (w 0x1e54117854d0a2d 0x1e542ee48ab8efa 0x1f663ec845e915b 0x4ce04881330115)) (q (w 0x22be1b683790d2d 0xe6c1ce832d05a9 0xfe40ac80889163 0x56618b807906ea) (w 0xa1c1bac5c71049 0x22ce00788888b8f 0xcb445ac00905a9 0x1ae245bc39b073a)))) (q (q (q (w 0x99441348b98cd6 0x20c4153482787a6 0x22ee2c185da9063 0x227245ec6ff0bbd) (w 0x8ba44ec2dd05ca 0x22aa45fc66f0efa 0xa1420588ab8b06 0x135441d82ac9183)) (q (w 0x10b41d5483b84c6 0xa1c45548c385ba 0x12140f4819a9157 0x1f6c1c7419b8916) (w 0x131c22c438f8612 0xc2400e830288b3 0x23160f68514898f 0xc12391c7230f46))) (q (q (w 0xfc43c748c78072 0xa2c2f048c989ca 0x17f42d048cb8816 0xd0c26248cd8b16) (w 0x75e0eb82aa919f 0x8b201ac0350329 0x6562c38283031e 0x1a5a468c1910461)) (q (w 0x10941d548d3864e 0x121423f848691ab 0x16fa23fc58b0bae 0xd2417848d784be) (w 0xb240c5447d88fa 0x23661b584508317 0x7ac03e48db8842 0xe7203ec13f027a))))) (q (q (q (q (w 0x165c41748dd8aea 0x33c06982ba91bf 0x238e30485ca91c3 0x172a472c3e70731) (w 0x11f42f548e789c2 0x23a601e82f088fb 0x21e23dcc0d50f71 0xd9438148798076)) (q (w 0x23b61da873691d7 0x1102477c3b50e71 0x1f642e247818f02 0x1f662b7825f099a) (w 0xeba478c3b50e75 0x201437b48f381b2 0xda429348058b4a 0x23de1a382f091eb))) (q (q (w 0xaea47cc3b1075e 0x23ee06780d300aa 0x1cda47ec4f90bbd 0xb2c0c548ef91de) (w 0x121408c84868317 0x127c22b861e8233 0x16062c0877891ff 0x4620c5c18b0731)) (q (w 0x24062c6849f08ae 0x15fc43149038e7e 0x24162c586e890c7 0x1742483c2c9072d) (w 0x3dc2ed490987ce 0x24360e080869217 0x243e2b984570ad1 0xe6a488c2410e65)))) (q (q (q (w 0x15d4489c397004a 0xa9441a85da922b 0x18b433886f70dca 0xacc106825f0aa6) (w 0xace14385a5056a 0x17c215ac15f0899 0xb2c1cc462d8a1e 0x2d40934835817a)) (q (w 0x141c2f5491780ca 0x106442e49198b26 0x1ae035810c90bb 0x246e07880610485) (w 0xec248ec41f0be1 0x72c0c4491f8b32 0x248e16486869243 0x17c23dac5990f69))) (q (q (w 0x602492c50d0862 0xdcc22849278c8e 0xebc1a383b09253 0x24b62c783ae9257) (w 0x2332409c15d1025 0x15c436f48cd8972 0x24be1f8839a8dbf 0x2412498c5711099)) (q (w 0x16342d049058bee 0x24ba49ac4ab1267 0xcb41ce492f8ae2 0x225c1cd49378736) (w 0x24e617485d4912f 0xa9a49dc42b1259 0x169428b493d917e 0x163425285a0927f)))))))) (q (q (q (q (q (q (q (w 0x24ce24f89329283 0x250e1d58045075d 0x384175c2eb0759 0xa140a782aa928b) (w 0x25262c78942928f 0x16824a5c6410cd1 0x11aa4a6c58f0c1a 0x10c1d8494f89c2)) (q (w 0x254e277818892a3 0x1ea2159c56d0565 0x11324aac58d0956 0x8a4235415b82b6) (w 0x17ac46285ee8453 0x2566202893e92af 0x256e106856d0445 0x21323d3c5790f4d))) (q (q (w 0xe6a426c579016e 0xb9c183495d8786 0x239e2bb88e692bf 0x8ba4b0c55d1285) (w 0x17424a5c12d1296 0x106c224487b90f6 0x25960f0853892c7 0x13ca175c0d705d5)) (q (w 0x15dc2e6496783a2 0x10542da83c68b9b 0xd041a185f092d3 0xba420c884292d7) (w 0x15e419383969087 0x25be0af843892db 0x20ca159c5830565 0xa1c117483384c6)))) (q (q (q (w 0xd9c2924971841a 0x19ac45e436783f2 0xe040348090917b 0x25d6164830292e7) (w 0xa9a4bbc2df0611 0xd04182497982a6 0x25ee06b83ad00a6 0x2062488c9110ea9)) (q (w 0xbc41d5497d8172 0x26062bd839692ff 0x8ca4c1c0b11245 0x15e41cb49858b36) (w 0x1e3a4c4c3e7130f 0x17424c5c3e70bf6 0x107c44c498d848e 0x263e0e481889133))) (q (q (w 0xeba4c8c25f054d 0x164c24249938b32 0x141c2c9848c932b 0x26660138188932f) (w 0x158c235861f038e 0x180c270874d0b96 0x11e40ed81929337 0xdbc1a9419388ea)) (q (w 0x5540a7870086a7 0x150c29e822e88f3 0x6dc13688a68a7b 0x42e126810a8a87) (w 0x9361b58377001d 0x6da380c29311bd 0x172c0e788a7848e 0x1a3411141cf8b9e))))) (q (q (q (q (w 0x237e2bd89068d1b 0x1f5246ac59511a9 0x42c09e47d581a6 0x169413488068217) (w 0x1eee1f287ba900f 0x1712483c9270ca1 0xd4428a41bd837a 0x6f4110492783de)) (q (w 0x6f63bf87dd04ce 0x99e0d681b304ed 0xec238fc2410e3d 0x524153499d81b2) (w 0xe240b4808e933f 0x141c2c9882e9343 0x26961a482ee9347 0x11fa4d3c32b08d1))) (q (q (w 0x74427849a98a0e 0xd0422944f1866a 0x26a625289a89357 0x17424d6c0d10f69) (w 0xfac43d49af89ce 0x23ce2cd88f290f7 0x26c60b4838908a1 0x1fca4d9c0a70d11)) (q (w 0xe6c09383990af6 0x26de05c8896936b 0x259a38fc71f0e4d 0x15d41cd4727866a) (w 0x268e2fc89a292cf 0x46236ec6010db9 0xca44b641198b1a 0x243e2c6890e92db)))) (q (q (q (w 0x13a2452c59b1149 0x160c14844e987be 0x1efe24887be8523 0x1c234dc5890d35) (w 0x125c36540718292 0x201e2b688068d97 0x209a370c5fb0dc1 0x1654391482782a6)) (q (w 0x232e0a788ca8e47 0x20e24cdc5731335 0xc3c0ac48398ad6 0x20ee0fb883a82b3) (w 0x10da446c5931119 0x1232219c433062e 0x1efa21bc4890abe 0x12bc4cd44898afe))) (q (q (w 0x1efe04c83b0891b 0x892459c0131165 0x17ec3d1422582fe 0x26e622c85689337) (w 0x11d24ddc32f0ba1 0x22e411849bd85b2 0x8c2281c5890a06 0x1d7a45cc0c3042a)) (q (w 0x1c723afc40b080e 0x1c563af8715080a 0x1c763a785890eb9 0x198a3afc81d01e9) (w 0x26ac2264663841a 0x26fe2fb87a29357 0xa924e0c3ef0ba5 0x73445348bf917e)))))) (q (q (q (q (q (w 0x1f24090812303d6 0xc40664123827e 0xeb2066c22f045a 0x219a09fc039007a) (w 0x220f5c59905c6 0x1b62116c37f06e6 0x1e2236cc58f0c06 0x1c7c30c47898e3e)) (q (w 0x638f80008c33 0x1872312c71f0c49 0x1c7c238461d8e3e 0x194e38f865288e3) (w 0x1952037c71f00dd 0x1c7c32846558e3e 0x188638f86208ca3 0x1f3a0d5c71f0355))) (q (q (w 0x1c7c34647cf8e3e 0x1c7e38f89068d1b 0x1dd2433c0b30575 0xc8c3e745498a92) (w 0xd8c0be84410a4e 0x12b4251875b0ec6 0xa5c27e84fb0eca 0x19d4369848f0982)) (q (w 0xa5e15486770d4a 0xd6c22f83230881 0x14040be87cf057e 0x1d943ad876309fe) (w 0x1dac25484bb0966 0x19dc35686a5052e 0x123c26082a90ce2 0x2bc05a8756852f)))) (q (q (q (w 0x15240a7882a8553 0xa2c20585dd0a7e 0x11041e4878a857f 0x184382875b06ca) (w 0xf242a1436580ba 0x5e4078844102da 0x1384382846b06c2 0x1dac186820503f6)) (q (w 0x13e427f81a50aee 0x5f40b882970ec6 0x194432581b90376 0x76c30e84710c4a) (w 0x2fc04980c5031a 0xd943ef88ab0c4e 0x4a415087690ee2 0x1de42ef84c10876))) (q (q (w 0x16b42a5853f0406 0x5ec053840b0bba 0x1a94337877d0032 0xa2c15f82a70cee) (w 0x5c20b6c911029e 0x18920bcc4710c96 0x2a4096812f005e 0x4ba14bc0ab0222)) (q (w 0x8821b0c12d005e 0x177429f816d0cb6 0x5b6145840b0a92 0x53c0b68673054d) (w 0x194a0b6c7470516 0x1a0434c436588e2 0x1a1227fc3b70936 0xd8c1af83b70cfe))))) (q (q (q (q (w 0x904481873c86bf 0x196e12087e08a87 0x25604980950259 0x2b407c86390c69) (w 0x4b6460865a81f3 0xb0c0be849b0325 0x64e36484c10ca2 0x117a24dc6430301)) (q (w 0x140424d84998932 0x1a141908193034e 0x130419c82af07fe 0x4ba0c9c6bb0cfa) (w 0x44434282af867a 0x192c0c9844107a2 0x31c30e84710c4a 0x152434d83b5074a))) (q (q (w 0x14fc10185df0982 0x2b42ee85ad0a96 0x102c0a780950c6a 0xc320c9c0190516) (w 0xf440888297055e 0x117c2a142978982 0xcc16181a7097e 0x1a14319861d0d8e)) (q (w 0xd7c17c835b05ee 0xedc14b84410672 0x18d434980ad0326 0x152c29f84c109ee) (w 0x1de410185dd0032 0x102c0a780950bbe 0x12640c041938516 0xca0d3c1a70a02)))) (q (q (q (w 0x1944161817d09fe 0x19fc3228681034e 0xc7c1db86950d32 0xd7c311832106b6) (w 0x3e408884410672 0x1864063802f025e 0x130409681930cda 0x1acc00c854b0a7e)) (q (w 0x18fc3be814f012a 0x17742d685df0406 0x1a94488828b0816 0x19bc33886770d5a) (w 0xafc145814f054e 0x15240a7882902da 0xa2c20585dd0a7e 0xce3ef8746805f))) (q (q (w 0x1f8401785830fbd 0xbe01785830066 0xbc37f8679054d 0x26fa017c14f0516) (w 0xd8c29240958b16 0x3e619689ba818f 0x6c096c3290609 0x5b616289371226)) (q (w 0x114a0c9c5650ffd 0x5d441b41a782d6 0x35c09f80f08407 0x88c00c816e852f) (w 0x6cc13a416f8442 0xff434242af835a 0xcac22542bf8806 0x1f0c3bb42c38666))))))) (q (q (q (q (q (q (w 0xe6217bc285045e 0x1e1a17cc2cb0172 0x25244bf431f8b4a 0x5ec23543218b1e) (w 0x11ac4cc8468865b 0x9404d82b88673 0x2d405782b8804b 0x244a04dc16301e2)) (q (w 0x1eaa1adc3e70af2 0x19521afc58b0ae2 0xa921d2c25304b6 0x3541d643b78f62) (w 0xec447480f087a3 0x67402388a487ff 0x11c4a8419d833e 0x126632a86cc833f))) (q (q (w 0x1d0a24dc04705e1 0x24c0b744bf8482 0x834111822f09ff 0x189c41980f50322) (w 0x19ac2d2856d04be 0x1bdc3bf86ff0cc2 0x1e222a1c287063e 0x2dc1fc454b8796)) (q (w 0x150a2b2c39711ba 0x10417845438afe 0x6404983648c47 0x85c06d88488c67) (w 0x85e1c2844a81b7 0xa921c2c5a510c5 0x194a31cc26303ee 0xa04329464583e6)))) (q (q (q (w 0x21b428242898512 0xe62325c4f90a0b 0x2f4373466d803a 0x19f602587d48ce7) (w 0x11da33fc0cb0c39 0x18da0eec1d903ba 0x4f2000c0cd0002 0x12fc3b440cd8082)) (q (w 0x18de2fd86e8897f 0xf5e326869d07ad 0x16fa326c4d90b7d 0x5f410f45bf8b52) (w 0x98c326468184b6 0x16fe12b85be84c7 0x177a326c4a7132d 0xc8c127469389fa))) (q (q (w 0x4540898080849f 0x7e00f898e8647 0x11a204bc0c3012d 0x30c3874695893a) (w 0x13b627681888d33 0x6da34ac4570d29 0x12fc13641b7897e 0x1a7625f87fc84db)) (q (w 0x9ba149c4bf0525 0x12fc004426f897e 0x7f625f81fc8013 0x4a007c4bf001d) (w 0x12fc45b4013897e 0x1b1e25f88b48d77 0x73a364c4bf1139 0x12fc38041cf897e))))) (q (q (q (q (w 0x93625f824c8d9b 0x48a116c4bf0459 0x12fc4594123897e 0x80e25f82028e03) (w 0x5225fc2830ca5 0x4c15d40158026 0xa6c316470f8012 0xa6e14d81b68c5b)) (q (w 0x34c03d810b0281 0xa6032802880f7 0x882085c25f0b89 0x3c00a47438a9a) (w 0x6ec15240158012 0x1c223b4c22102de 0x1d0c2e0477584ca 0x1e1e2fd844c8e87))) (q (q (w 0x1e260fd8201036d 0x1eae38182170e6d 0x882091c0fd0245 0x1c3a12dc25b02fa) (w 0x33c091470f801e 0x13f627e85da8247 0x1e92091c0110245 0x34c3ab47a58bee)) (q (w 0x142c24347d5819e 0x1ff61ee86968a17 0x1ffe1b9837f0d2d 0x113a41bc4210d2d) (w 0x108c35385cb0656 0x1a5a424c5af0bf6 0x7840a048638852 0x1a3e34783a690db)))) (q (q (q (w 0xcac229896f0891 0x1a9c2e5830f0626 0x229e33c86d6913b 0x137623886c109b9) (w 0x18720ddc1bb0a41 0xfb400946c18322 0x229c15548b387ba 0x33602280cc916b)) (q (w 0x168245bc1f30555 0x1ff2460c58b0bfe 0xb1c23647fd87da 0x107c34b48e989c6) (w 0x10c44314903882a 0xc2c19f82f290c7 0xb642444907860e 0x249e49385f492a3))) (q (q (w 0x19843b4496f8282 0x157c23747698cf2 0x242c440498f8aaa 0x242e1a583049103) (w 0x25624cbc3710d2d 0x114a4ccc8250f2e 0x105434b49bb86fa 0x56e211815a937f)) (q (w 0x14924e1c0ff0241 0x7e4155452586d2 0x13ac34b49c582aa 0x272603c808e938f) (w 0x272e1ed83eb0d2d 0x27363b088710eb5 0x12fa47ac1f911e9 0xa2c47e44bf84fe)))))) (q (q (q (q (q (w 0x17b41a686e8939f 0x26940cd46e98b5e 0x274625a85a0934b 0x11ba4dec5851379) (w 0x13b62bb846909da 0x274e3b184970ed5 0x253a021c0430915 0x144c243448b8aee)) (q (w 0x253e1a483048a27 0x164c0db82030a25 0x144e16388208407 0x6da273c4e7036d) (w 0x4141e34821852a 0x143c36649d58aae 0x1522139c26d04e6 0x206c15385498de6))) (q (q (w 0x71c23546cd850e 0x15742af85cd0672 0x12bc30184e10aee 0xce40df846a8b9b) (w 0xa5614a829a837f 0x20ba14dc7950a2d 0x78c10445158a2a 0x1c3a0f1c0910112)) (q (w 0xcac35346f38852 0x14563748514905f 0x172a13ac24704e9 0x26fc22646e9905e) (w 0x15262a4882a905f 0x83414383b70445 0x1cae010872a876f 0x24ca474c4b111d1)))) (q (q (q (w 0x17ec44c49338ae6 0x22e62c488b89133 0x85a34cc5890d31 0x15cc4e849bf82d2) (w 0x25c62c1897093a3 0xc7a112c56f0449 0x85404b431f8afe 0x8562b7825a812f)) (q (w 0x42a12dc56d11ad 0x15ac429410b8ada 0x9ce2fc827290a7 0x1ea0dec56d0379) (w 0x51c037407b8016 0x25e1c9809680df 0x48a03dc31700f5 0x181449a4123815e))) (q (q (w 0x57c46d41478ae2 0x235e1b9870e8727 0x173c2e885b309cd 0x23043a544e784da) (w 0x16c41ed889c91b7 0x20de20b8836913b 0xc22273c62d09cd 0x14441a949d780a6)) (q (w 0x126415843538862 0x12660a687048563 0x2362417c9ab105d 0x20bc4e589d9883e) (w 0x1d842fd875b139a 0x15262a482a6905f 0x11fa4e6c05501e1 0x11fe22b849f0a22))))) (q (q (q (q (w 0xabc28a82470539 0xa7e436829e93b7 0xa1c28088bd0329 0x21b630189408a03) (w 0xae245ec2870e5d 0x6c410149dd85ce 0x94c0b741b18f12 0x2fc4b841a98352)) (q (w 0x87c0bf868c8407 0x1ea2346c56f0d02 0x16c435347898c0a 0x1724011818a8d4f) (w 0x168430f84ed0396 0x1c3a0c5c2c9036a 0x1f5a276c3df07e2 0x8c1cc49df8166))) (q (q (w 0x1e3a4f0c2d309be 0x1a7e2bc85af0d3e 0x6d23c7c0790281 0x1a5a4f1c4570942) (w 0x6da4f2c3df07e2 0x61426f49e783c2 0x98432949e988ae 0xb04231425584aa)) (q (w 0x2102130c17f044a 0x4c15b42c18166 0xb4c167831b001e 0x2106081801288c7) (w 0x2b24f5c2730fc5 0x2b648886190c6a 0x1d1431ac1f90e05 0x226039808893db)))) (q (q (q (w 0x262203ac075010d 0x27be009831b056e 0x13a41be800f0012 0xf9c3e584531356) (w 0x195444f47cb8c12 0x227e16a89888cab 0x3b424f845312da 0xf9c30281470172)) (q (w 0x51e2c686890f12 0xe5a112c0ab0449 0xa724f8c57907be 0x16824f9c1ad035e) (w 0x5ac3e549f58972 0x27e620a891893ef 0x227a4fdc4310c59 0x227e1f385791226))) (q (q (w 0x1d618c804b00e9 0xf9c4fec16b1355 0x2806076845293ff 0x8a2501c3770891) (w 0x239c3a6848d0ac6 0x1b7a114c4af09c2 0x227a246c7cb01da 0x15743c4474d92da)) (q (w 0x242423389888f13 0xf9c2bc85cf0f12 0x1cdc24a873e8f13 0x15542f748e78e8a) (w 0x24944fd8820940b 0x1bce21886f29043 0x12fa4fdc05f0615 0x281e15682a703ee))))))))) (q (q (q (q (q (q (q (q (w 0x1c3a504c4a10615 0x22da505c37b06de 0x193c50382550506 0x18425b830a84ab) (w 0x30c33f48b78592 0x25de1b789768cff 0x139a4e4c36f1391 0x277418344e78bf2)) (q (w 0x27a403089830592 0xcac193846893bb 0x5cc4ee438b8716 0x1e9c007417393c6) (w 0x27c4183833f05e6 0x27761648061116e 0x1cb4384827b0e25 0x1cb605b89b484f7))) (q (q (w 0x23424cfc25d133d 0x12fc32884710cfe 0x59c10b48d184fe 0x6a610781a8842f) (w 0x1d6a107c0930159 0x20a24dac761076a 0x1cda4f4c25d02a6 0x12343a349f191e2)) (q (w 0x227c1878438941b 0x2274224845302be 0x10e61f385790e9a 0x1b8421c86050e8d) (w 0x10e64f88a0d073e 0x1772370c8bd0e95 0x88244ec5ad051a 0x19240bf81ab04a6)))) (q (q (q (w 0x8542b7817102f2 0x208c34c822f0196 0x5c6106866b0cc2 0x22420d5c41b0d7d) (w 0x131c15b42538a12 0x1c6c345802e898f 0x1102324c7530eda 0xf3405644098812)) (q (w 0xf36488861d0d0a 0x1bc42ed851d04b5 0xedc32b86610f2a 0x16942b6820d0446) (w 0x115c196451d8b06 0x44c265873d1052 0x15b4412825b01ea 0xc40bc432d8b4a))) (q (q (w 0x1e544b8862709fa 0xcb437886e50cd6 0x1cfc28e80a90156 0x1d142d285430b06) (w 0x1cec2ff860d0e96 0x90448887490e12 0x834345859f0b3a 0x230439d432d8472)) (q (w 0x1674120832d0dc2 0x90439782370b3e 0x1a6c39c432d846e 0xefc18b83210e26) (w 0x115c164839b112e 0x29c265846b08da 0x88411185c502f6 0x19c43be87dd0efe))))) (q (q (q (q (w 0x1a2c0a982ad0cde 0x1f142b6820d0876 0x29c4b3469b8482 0x1c1c142814f1056) (w 0x15b410683c907a6 0x16a400c871e8e37 0xa1441389e91056 0x1d04384871302a6)) (q (w 0x1c6c34d81f703e6 0x116c106868b0482 0x1d2412087450ada 0x167c11b82390e5e) (w 0x167619682410b3a 0x19c4266877f0b89 0x15b438d827b0e7a 0x8ec2ce87490e8a))) (q (q (w 0x90411b872f0d16 0x1d2a13dc32d0472 0x15b40a983d30b8e 0x1c1c01787108b3b) (w 0x146c2fe86490b3a 0x90411f872f04f6 0xcb411c868b046e 0xa3c0c7888084f7)) (q (w 0x157c34e428f8b06 0x17ec391459d8aaa 0xc5c274838c8c93 0x237c374468b8626) (w 0xf6c2d8868b0706 0x11340b084490af2 0x229c291416187b6 0x1a2e4a182f08a47)))) (q (q (q (w 0x42234dc8150eb9 0x16c434483c70496 0x16c42bc85cf07b6 0x4260b083db089a) (w 0x422023c0470465 0xb741d541618826 0x1ba61a485388467 0x72623581c90671)) (q (w 0x2362119c4190465 0x16544cd47118832 0xcfc00782f08e37 0x1c8e1bf870e8e3f) (w 0xdfc116800f13dd 0x1f2c4b6838c845b 0x11344d58413045a 0x5ac30583e7034e))) (q (q (w 0x1d4e20c8928845b 0x1c3a3b6c5550755 0x1c440b08871047a 0x8b6305816b045a) (w 0x170e2e1853f0b89 0x26522e2c3e10edd 0x5ba3b7c51105d2 0x14f20b7c4d5099a)) (q (w 0xa1c1ba82a70f86 0x135641f865086eb 0x18da29ec4bf117d 0x185231bc5950836) (w 0x18562e885d30b5e 0xaea440c2b90755 0x22b433748918482 0x22f612e802e915b)))))) (q (q (q (q (q (w 0xba45fc49f08dd 0x67c26348d984be 0xb8c2cc89ad0606 0x11bc490861e833f) (w 0x1942237c4af0ae6 0x4444844c78cf6 0x5e2003c00d000e 0x3601880930032)) (q (w 0xa92003c0070e51 0x17dc28a401184be 0x106c38d41798b16 0xe641e485c28a2b) (w 0x23cc47b83b08cf7 0x19ea38dc59b01b2 0x4f222ec2bd08ba 0x1f61d6807d0696))) (q (q (w 0x21ba33dc33f05e1 0x22d4063486f87ca 0xa361468894916b 0xd623b803508e9) (w 0x113223ac3e90731 0x2256209847787b2 0xc6e1f283d90635 0x1fba47bc58f0755)) (q (w 0x224434b47ef81aa 0x13d62fb84f49243 0x24a6106825f1279 0xc4418c83151241) (w 0x12ac0cd4319800e 0x27be20187ce9243 0x1592490c58d1241 0x13e44de45658aea)))) (q (q (q (w 0x10840af807a93e3 0x283620c89428843 0x2652507c4131285 0x158c2da85b70362) (w 0x180448c85070952 0x158e2da85688363 0x1a7248cc5fb0211 0x194a4d3c303134e)) (q (w 0xe72144c2890d26 0x25f40bb46938172 0x157c1d7894301a2 0x7740eb497d8ab2) (w 0x17fc0ad41d788aa 0x4c004889083bb 0x114c20a8377049a 0x22462ff844d1356))) (q (q (w 0x1d0e3ee877f0e85 0x21a129c2e904a5 0xeba1a2c091068a 0x97c4144a11884e) (w 0x1bc40854a138ada 0xf641f2871e942b 0x118a38fc44d08a2 0x264c1d883bf068e)) (q (w 0xd341d54a178b32 0x66a242c599090a 0xf8400440438086 0xf944dd4a1987e6) (w 0x48e0ab81229437 0x21560908855024d 0x287613281510559 0x22fa50fc413075d))))) (q (q (q (q (w 0x1a4a45fc57308ae 0xf841cd46938596 0xa616980289443 0x1b6223ac0b708e9) (w 0x28241794a238972 0x176a504c00300b6 0x1e541e6893f0676 0x19bc00c80a90062)) (q (w 0x284c415893d07aa 0x83440d85c7054e 0x15b414385830b4a 0xa143c6426584ca) (w 0x1cac19a846c8f1b 0x12d44ba433580da 0x1b2416e800888db 0xd74402893e8d93))) (q (q (w 0xc4c1f6806a86bb 0x1cae05a80f080d7 0x1e620f7c1ef00fd 0xe5a388c71101d2) (w 0x242c1d948058aea 0x27d2485c05b06de 0x37444049758c06 0x26a2512c99301c2)) (q (w 0xeba4a0c9410ab2 0x462513c59b01c6 0x27d208cc58b0f3a 0x2dc491479d8aea) (w 0x86610c80a493eb 0x2741d783c50ad1 0x2842b4409d8132 0xe741e08a17078b)))) (q (q (q (w 0x16642bd809d0736 0x166412943c188ae 0x138e271869484a7 0x1a2c46a469588c6) (w 0x7be1a881ee942f 0xc9c180857b05a9 0x1a8216ac3990736 0x13342de43018816)) (q (w 0x1a8619f85d48b7b 0xeba45dc2871175 0x23da514c58f01aa 0x1e542824a2b867e) (w 0xeb2282c4f90d66 0x14c1824a2d8d92 0x192620d8648945f 0x10ac434c59510d1))) (q (q (w 0x12741294a318a1a 0x226025808884a7 0x247a036c1cd00d9 0x2e433641cd85da) (w 0x19b605b87ec893b 0x252449680990571 0x76c32947ed91ee 0xe5c01283c6923f)) (q (w 0x270e1f089c2804b 0x2322519c5b512ad 0x7b43d148c98bf2 0x7b62d785ef039e) (w 0x1fb648a87ed12cd 0x7b251ac1670895 0x20e251bc5790bf2 0x1b4441cc6ad0efe))))))) (q (q (q (q (q (q (w 0x125e26684970a3e 0x59400280b500d5 0x273c07b8488800b 0x91c0e089e680d7) (w 0x15642aa88a081ef 0x22864da875c848f 0x158e2888563001d 0x11a62bd846308d1)) (q (w 0x118c2348953117d 0xc524a9c49f08ae 0x1c3a4f3c0b10172 0x62251cc3d907ca) (w 0xde41854a3b9412 0xf9434b4a3d858a 0x15c44364a3f87b2 0x25062fe894090db))) (q (q (w 0x2462513c41d144d 0x109c5144919882a 0x29060b189169453 0x280a289c5770a25) (w 0x18143c4457787ca 0x5ce25b81728f13 0x25d244ec5831139 0x160c14649758ae2)) (q (w 0xace1598542851b 0xa2114c5730451 0xba42424029817a 0x150e2cc8a24890b) (w 0x28aa4f8c49513e1 0x130432a4a038682 0x5ce0b989dc8cab 0x1d0a0bac175033d)))) (q (q (q (w 0x15fc282419f8ada 0x9862b782608a0b 0x62a1ffc92b07fd 0x276c13c418b8ae6) (w 0x5be2b6816e84f3 0x23420b8c58902e1 0x71c09347438b0a 0x138a00fc01f10aa)) (q (w 0x16d44fc4127858e 0xa4c30d41c78c02 0x2418c42938b2e 0x165e30087f889c7) (w 0x106c2fd876d03d9 0x214e2d288528c37 0x1e1a0eec3e903b9 0x106c4a147878836))) (q (q (w 0x182448448d18b2a 0x276e059839a9213 0x27761b984190895 0x114223bc41708ed) (w 0x1db24fcc44d0652 0x1414337468b8d16 0x28ae106882a944b 0x20d2521c05b0e55)) (q (w 0xb4c3434a4587d2 0x3fc1ee83c68d0f 0x291e1ec88de81ff 0x1d0a177c2ef0335) (w 0x141c08c4743832a 0x10a42f741198bfa 0x7841034a498b6a 0x14ec23384c283c3))))) (q (q (q (q (w 0x27cc1ce81e10a72 0x107c28689b10be2 0x25e20f0c3710c02 0x344442420784fa) (w 0x26c60fc8a1c88cf 0x84e12b82131279 0x11f212bc2d10731 0x17c04d42d18b3e)) (q (w 0xcac51d409b85ca 0x23fc34e89a70396 0x2d44e6447d917e 0x269e14186208b3f) (w 0x21f2423c55b108d 0x16439541d183a2 0x1cae06a85430486 0x188a43ec3171465))) (q (q (w 0x2834007434b8696 0x16d42f74623941e 0x18243fb45ef8b26 0x30406280ac8fef) (w 0x28ee49e8a338032 0xa141068a131056 0x3c402e82429497 0x1f3c0f984da949b)) (q (w 0x1c96215872489b7 0x1a241ad80b10631 0x29461f28256949f 0x21f2529c0d70399) (w 0x2f43cd4a55884a 0x15b42d2880e94af 0x6d4011846e901f 0x6d625c82c91246)))) (q (q (q (w 0x3fa296c52d037d 0x158438540ff882e 0x37405980fd075e 0x15544618a18882f) (w 0x105c18c8a57106a 0x40c3e844178f42 0xeba081c5b5084a 0x1f1a2b0c595084a)) (q (w 0x158444b47a187ca 0x39406f83188f8f 0x39619984c281bf 0x152a00dc01b0629) (w 0xb3c27944c3879e 0x115c2b988bf08d6 0x7322a5c189093e 0x96a0e6c2ed0086))) (q (q (w 0xce2176c0110902 0x50252cc4c5035a 0x148c1564a5b808a 0xce627983388a47) (w 0x96a279c60502c1 0x10542f74a5d8a9a 0x297e16583188bdf 0x26b406b80eb060e)) (q (w 0x3ae25587b505c6 0x88a4d6c37f08a5 0x1dfc3af4a5d94ba 0x1ab6266856b0d5a) (w 0x1d7e252860d0f51 0x142628482e9086d 0xec184852f119d 0x8ac432892103d2)))))) (q (q (q (q (q (w 0x243201dc4570cb6 0x95a0f4c85500f2 0x84a12bc0091432 0x134c26d421384fe) (w 0x7dc2e1883f099a 0x20ac00c867e89b7 0x16244888a13127a 0x20fe12f856d041a)) (q (w 0x215615281d302e1 0x29c3bf881712cd 0xa9c41585450ce2 0x15b4106814f1496) (w 0x10bc2a1481784be 0x121c27b88ba8a87 0x2004372818d0f2a 0x11c245dc5a5104a))) (q (q (w 0x85425f80cb0032 0x8c445c82210446 0x244433586611046 0x24f245cc589041a) (w 0x22ea467c0c9050a 0x199c4b848bb8792 0xec41fd80bf0bbe 0xc62333c2870756)) (q (w 0xa0c158490d81ae 0xa1c39842b1850e 0x2472525c65b0fe2 0x229c365491d8a22) (w 0x108c38948a79362 0x57c4fc870e94c3 0x1cc41428a610e26 0x196c2ff85ef123a)))) (q (q (q (w 0x904525873b04fa 0x1d3422945ef847e 0xef4122474d87ce 0x79e19d865503ce) (w 0x916389866b0f19 0x1fec2c6875f0e89 0x24344c9433b8482 0xcb40b2801e877b)) (q (w 0x115c24f893308d6 0x132c1e4873d0ae6 0x169412d85c10fca 0x8ec11c856d04be) (w 0x13f4006401f909e 0x1e544b886270442 0x1bc4372866b0cc2 0x15b428e80a7003e))) (q (q (w 0x169411c820d04be 0x196c48884730b06 0x1fec0a3884f0676 0x36120823f0bde) (w 0x106c3a98a390899 0x7cc0a281710e72 0xbb441886f10c6a 0x15b412f891101ea)) (q (w 0x18ca00fc4cd0e82 0x88411181f30062 0xa9431c8823045e 0x244433c866b0cc2) (w 0x5c62b6825f041a 0x114c4d584150e45 0x1cda176c169089a 0xbb438186cb12aa))))) (q (q (q (q (w 0x1b5c378810b0792 0x7c2a285a902e2 0x11cc3a0873d099a 0x196c2ff82391266) (w 0x213c19d800d0fe2 0x1fec12085ef028e 0x36120823f0e62 0x24540588a53056d)) (q (w 0x11f200fc967100a 0x115c2b984ab0476 0x5c60d7821a828f 0xbb61de80d11325) (w 0x1d1219dc0d5103d 0x2fc49543bd8482 0x118c04e82b688fb 0x259c4f081cd090a))) (q (q (w 0x196c115858d100a 0x127c22b85730482 0xd4e16f8352813b 0x133441c845d0d59) (w 0x20b414a445d8efe 0x13f62b68238890b 0x242044c15d0111 0x269449a805f0a62)) (q (w 0x16342b984571202 0x34120865b0456 0x7140df4531894a 0x8ec04881e3037f) (w 0x127c48089a500be 0x8ac2c6857308ae 0xa8400682410cb6 0x90439e41c58f3e)))) (q (q (q (w 0x78c29881c483c7 0x1c9a0e2c15d0112 0x24d411d81c90a52 0x72624f84570ae6) (w 0x70c104823b0a59 0x21e4039808f03ca 0x127c48081c9134a 0x8ac2c6857308ae)) (q (w 0xa8400682410cb6 0x71439e815d0f3e 0x158a0e1c5bb0482 0x14a4309854b02e2) (w 0x1634235823b0f52 0x10ec120865b0456 0x115c2b9879f0542 0x2c0068901093e))) (q (q (w 0x195c3ca895882e3 0x83412f82210fe2 0x61c10d82390ac6 0x196c115858d035e) (w 0x240422b85730f3e 0x61e0bd800b001a 0x61c0d7c23b0311 0x5c62dd824102e2)) (q (w 0x11a20c3c241035d 0x127c22b818709de 0x22fa0c3c313061e 0x26940b881870f5e) (w 0x90432d822b0b1a 0x240424f84570ae6 0x21e44414187801a 0x10a42f48142835f)))))))) (q (q (q (q (q (q (q (w 0x256438087f1020e 0x195c47f8795058e 0x62406782210396 0x278c16f82b902f6) (w 0x97c0d7819b0be6 0x24d411d8239041a 0x196c115858d030e 0x15cc3cf80070482)) (q (w 0x34480849f08ae 0xb7c1668a08820f 0x41c001819b134a 0x163422b849f1202) (w 0x34120865b0456 0x13f412081c30e7a 0x66e37885c2820f 0x23fc2358027030d))) (q (q (w 0x15cc297852b126a 0x34480849f08ae 0xe2c1648146804f 0x127c4808343004e) (w 0x41c0f1857308ae 0x16ec006843b0482 0x58c01f402789fa 0x21e41738865071e)) (q (w 0xfe24f84570b1a 0x5ec41482850e25 0x1bc408584cb08d6 0x22c1e48479048a) (w 0x7bc17d82fd1082 0x6fc01f89210632 0x51c16382cd0672 0x179c2f1820d04be)))) (q (q (q (w 0x184c13d823908fe 0x8ac49a81c90476 0xa8421d82410cb6 0x115c2b9879f0b76) (w 0xfe0068901093e 0xc3c189824112a5 0x269400181710476 0x196c115858d007e)) (q (w 0x240424f84570482 0x2364389403f801a 0x1fc40a3c239020f 0x90422b803f1352) (w 0x9c39e879f001a 0x90439c824109fa 0xa1c08c87f0804f 0x1e7c006865b04fa))) (q (q (w 0x2dc384403f894a 0xf841a9870e8233 0xe6c3e2870307e6 0x42a0b8c15302aa) (w 0xab4338877f107a 0x15d43cf825f03f2 0x33c3cd82ba830f 0x61c381881301a6)) (q (w 0x1e7c006824102e2 0x2852069c5750472 0x88c384866107a6 0x5c612f80a7016e) (w 0x10ec4aa80d30c25 0x16ec3cf82a1001a 0x904266817111da 0x2054013856b001a))))) (q (q (q (q (w 0x1e7c11c865b041a 0x15ac40e825a81a7 0x9040698744830f 0x53c064893c81a7) (w 0x83412f8713050a 0x34c11c81af8b12 0x904006879f102a 0x70e28d81bf8cb6)) (q (w 0x25640e2c9410fe1 0x97c153866f0f2a 0x340df803f0472 0x6fe32d88150f3e) (w 0x1bfc3a0867910a9 0x97c48889590cc6 0x90432d8473038a 0x2054013879f001a))) (q (q (w 0x1c5a013c239007e 0x6fc0a7802701a6 0x9e3cf800d0386 0x1962069c2410e25) (w 0x160c143880f1266 0x150c1fd87f10c26 0x1c006843b05da 0x16ec32d82410542)) (q (w 0x6fe013879f04be 0x514120859f0e11 0x1c0c006879f02a6 0x9c12080d5037e) (w 0x8e43cf800d02aa 0x6fe12080d30e8a 0x20c20e1c793004d 0xa1c2d289330cb2)))) (q (q (q (w 0x15b40e187f10c26 0x10ec11c83bd04be 0x16ec32d82410542 0x6fc069879f001a) (w 0x24440b7810a81a7 0x19c43bf87dd041a 0x2b20b7c25f054e 0x24c062816f07a6)) (q (w 0xa144158a130032 0x53c2b6820d04be 0x17041e4801e815b 0x1dfc05689290a8a) (w 0x97c2b682a70ce2 0xa1401380070472 0x1e7c069814f0cb6 0x2b61208745001a))) (q (q (w 0x1c2c09085671175 0x2341888139015e 0xe0403489930112 0x28a406a870f0b3e) (w 0x1c4c38187090a12 0x1c2c68663031a 0x8342b584a5004e 0x5540a7814512f2)) (q (w 0x3415281f1054e 0x2b401f823904be 0x34e32d82410f3e 0x79a090c9410159) (w 0x176c10a831d03b6 0x1e543ee870f0ef2 0x19bc33885091452 0x34c0c687410e26)))))) (q (q (q (q (q (w 0x160c2d2802f0cc6 0x83412f81210fe2 0x90448884730472 0x9c3cf800d0cb6) (w 0x2b401f84a50a36 0x28a42948468807f 0x142422b89011266 0x198c0c6873d0e26)) (q (w 0x196c120823911b2 0x1294013879f001a 0x2b40e2803f015a 0x127c1af884e804f) (w 0x1ce201fc02703c6 0x127c02183b5075a 0x163439e873708ae 0x3432d82410456))) (q (q (w 0x1cf2021c349069a 0x3412080431202 0x172419985648087 0x10ec04e846308d2) (w 0x127c22b8007001a 0x21b452c409d9266 0x78c021809c815b 0x3c11d8952813b)) (q (w 0x163404e82ef0006 0x10c120865b0456 0x10e0f1849f08ae 0x115c2b9823b0159) (w 0x62c00a409d893e 0x144c0938612802b 0x24cc01d8349002a 0x16342b984571202)))) (q (q (q (w 0xa84006843b0482 0x1cf425580270f3e 0x90401f80430476 0x62c0da869c802b) (w 0x8ec2b983130592 0x163400a8457093e 0x243a01dc1e30482 0x16c426281b30436)) (q (w 0xc5c32d822b10da 0xfc013823b0e92 0xbbc005800d1202 0x78c22b849f0076) (w 0x8ac1208015062e 0x7a005c58d0cb6 0xfc003809d0b92 0x344808015062e))) (q (q (w 0x78c00589330482 0x23fc1e088888077 0xec309852908d6 0x24040058933039a) (w 0x78c2b98457093e 0x8ac2c6803f002a 0x3421d82410cb6 0x213a005c79f0542)) (q (w 0x54c3834015804e 0x27b201dc2ab0d22 0x19bc01d81f10116 0xd041a782871156) (w 0x23dc3f880bf07f6 0xba449c833b1256 0x841ef86c7003a 0x7c497884d1162))))) (q (q (q (q (w 0x1c006858d073a 0x116c32d82410f3e 0x5443685710016 0x2c45298318803b) (w 0x7600e80b9003f 0x7422d84390e71 0x5600a800b0482 0x1e54238889d0511)) (q (w 0x5f4054866f0062 0xa9c40d893d02fe 0x54c12e89e90a92 0x24443a0884d0e12) (w 0xa1c2c18241001a 0x1e7c4aa85f70fe2 0x8e42b7865b041a 0x10143a2800b002a))) (q (q (w 0x1fc44ba8241001a 0x163400a89550bee 0x2c07587388017 0x9043a480150482) (w 0x1dd43a4400b804e 0x138a00ac731001b 0x22cc1ee801d801e 0x4c00e402787da)) (q (w 0xee0b389ac803b 0xec43b87530039 0xdfc51a403b82ce 0x144421587a2807f) (w 0x74c0ed88b48087 0xf7c1f8801c813b 0x34e1bb801c815b 0x198435886f1030d)))) (q (q (q (w 0x97c2b682210cba 0x486142892881d7 0x17fc44889d9004d 0x49e3cb87e4804f) (w 0xf644024139870a 0x61e1f489da82df 0x20aa0c5c2871251 0x1cea0dac20d050e)) (q (w 0x59401341bf91b6 0x22444ec8a38804f 0x1c438941c38bfe 0x70c0b4815f0c6a) (w 0x9e39d80270e12 0x295438885770e1d 0x146c01387390836 0x9e2c5873b0bfe))) (q (q (w 0x6a20e2c27f134d 0x8bc31081910126 0x19bc3be81951046 0x60432181c50022) (w 0x97c11082230032 0x24e2c3820d0ada 0x50a0d4c2c911b9 0xefc1e1873b040e)) (q (w 0x1f740078a390ce2 0xcfc02280410e26 0xc1c09882230652 0x8344c087090616) (w 0x2dc029825f0ada 0x6a405386c5044e 0x12d411b82c90e5e 0x11042d389ee8353))))))) (q (q (q (q (q (q (w 0x9642e084d709b2 0x1ccc0b8815307a6 0x1a9405b87090e82 0x88c33086f10cbe) (w 0x5c6053825f0ad6 0x5c439d816f0499 0x1b14029830b06aa 0x88c32b877d032a)) (q (w 0x1cfc053825f0ad6 0x8dc397820d0016 0x5c6165890682df 0xf7c2bc80250735) (w 0x25c411c40258b62 0x1c4c14886ff0cd6 0x13e406c80d50e5e 0x1cc43a587450e76))) (q (q (w 0x181c2fb86030c0a 0x2fc005873f0e92 0x22f43eb8708838b 0xd2451189568393) (w 0x2c04a85af05a2 0xcfc38741cd8b1e 0xea40b0845113f2 0x74e2dd81c501d2)) (q (w 0x1c4c0e981c90e75 0x1e7c06a823901ce 0x15c42d081cd0e96 0x1142dd81c50b1e) (w 0x15fc32540e78752 0x1c3a0e2c6ff0d72 0xa843cf41c9884a 0x74e48a82ba839b)))) (q (q (q (w 0x28e40edc463072d 0x2c38f88f683c7 0x33606682f283cb 0x1a9a0f3c58f0465) (w 0x20120f7c3df0626 0x1e8a103c0ad08c6 0x165421585d50692 0xca41728a2e8413)) (q (w 0xb1444b83970d8a 0x8ee2da88968443 0x23a122c0b71015 0x286417c4259924e) (w 0xa46218878e84b7 0x28e2163c5570739 0xb362288453083e 0x28e438784150899))) (q (q (w 0xb3650d82cd06e2 0x25ea168c2dd0675 0x6ec23042df85ba 0xb0415d41bb89a2) (w 0x2f443342c1922e 0x28dc46481c885df 0x7262ca87211462 0xb3c2258a2111ad)) (q (w 0x1c2423a83e9016e 0x5140a681490e06 0xaea179c57b0e76 0x5b649b816d0f7e) (w 0x5b41cb80390259 0x165438783b1058a 0x8e201cc8d50eb2 0x163c4ce412d8cce))))) (q (q (q (q (w 0x4b4397416d8e8e 0xe43a584f902da 0x2c2ba858f0e7e 0x73439882d70e8e) (w 0x6fc0f084bc825b 0xaec1ba82d30e96 0x1c2405f80d10292 0xfa400686231256)) (q (w 0x1cc449b83c91472 0x15d42c7896711ba 0x10ec1158747039a 0x992006c7130b76) (w 0x734398416d8292 0x1c243a5816d03c3 0x89c36280b711a2 0x363898741001a))) (q (q (w 0x89c2b6825f0369 0x52408c42d3814e 0x1ce20f0c1e105a6 0x15b412f813111a2) (w 0x1d2c05382270d8a 0x7860f081cd0e62 0x1cc4169c25f0471 0x89c3ee895a85f7)) (q (w 0x53c17d82a70ce2 0x1cc414281e10e76 0x1cfa0f0c0a7039a 0x1d1430884f90016) (w 0xfac4dd42fd8e96 0xc32199c8750e1e 0x1bc312840d081e 0x7d419286410322)))) (q (q (q (w 0x2a433286690a06 0xa1406480710156 0x1c0c38481310f1a 0x5a40b2873d0e26) (w 0xb34257873702be 0x1d0439987a90f3a 0x15b42c5800b0e7e 0x8340e6873104be)) (q (w 0x1be11b872f0472 0x17b2038c37d0fed 0x19420b4c50f12ca 0x7843f04325832a) (w 0x24dc217871303c3 0x17f42ba879d0642 0xc862c7830f0016 0x201413182cf0e79))) (q (q (w 0x20942ec83c90986 0x15fc39986f10dfe 0xa042d2800b0e7e 0x38c49683fb0a92) (w 0x236438981b50e5e 0x24dc053856d04be 0x98e0e687310aea 0x6cc47484c91371)) (q (w 0x82c4c2819d0936 0x198410f822302f6 0xfec2a4827d04c6 0x1cbc07183b1125a) (w 0xc4c187800b036a 0x1c4c2b6825f0b1e 0x1d24190874b11b2 0x24dc05381cd0e62)))))) (q (q (q (q (q (w 0x54c08c40e38aea 0x1cc42ba893701c6 0x1eca071c239039a 0x54c39b86ef06c6) (w 0x1c2411083fb07a6 0x89c36280b71292 0x1d14189843b0e62 0x24dc17d80a701c6)) (q (w 0x38e3a481cd0aea 0x24da08cc56d0c51 0x13340cd419d8aea 0x12e434687450cc2) (w 0x674362816f0056 0x19c415382ad03aa 0x97c3a087330232 0x1cc40d4873d058a))) (q (q (w 0x91438483d3039a 0x5be39c83b50e6e 0x15d40b780a7126d 0x1c2405b893682df) (w 0x15d411c816f02a6 0x38c0e687310e92 0x1d2c466874481c7 0x1bc40858825099a)) (q (w 0xab40ea868d0cc2 0x54c08c8671054e 0xac384873d07a6 0x1b1405b856d0352) (w 0x89c39b857505f6 0x1d243a08733076a 0x5be05381cd0e62 0x109421381070e95)))) (q (q (q (w 0x250c06b892b0e1e 0x1c3a083c2270d8a 0x41a0cdca2905a2 0x38c0b787390b1e) (w 0x41e3a481cd0e62 0x1c4c06a819b07fd 0x1cc40058145029e 0x27320b7c58f039a)) (q (w 0x2924387419b82ba 0xf1415d419d924a 0x1c3c17285b50ac2 0x1d64165803908b2) (w 0x109450b41b39246 0x205c11c420b862e 0x364389872f050a 0x225c49d810f01aa))) (q (q (w 0x1d240d9820b0e1e 0x10ec0e687310016 0x23742ba858f01c6 0x62c11c41b3820e) (w 0x24b447980bf0e5e 0x1cfc2bf81cd0e62 0x23ac18042218016 0x1c4c15d872f0766)) (q (w 0xd3c06880d701b2 0x225c4958a03085a 0x1d2411083bf0e1e 0x38c0b7858f0876) (w 0x41c4b383c90aea 0x5be39b81b30e96 0xefc110c42d0e1d 0x1b240508808844f))))) (q (q (q (q (w 0x24b44a488f70576 0x2862ba858f0e42 0x11640508227028d 0x1d2c0b789230596) (w 0x1d2446e89670366 0x38c0e687310016 0x1f6411c40a1820e 0x5be2ba8a56828f)) (q (w 0x123c25c81470e89 0x73439880530612 0xd1c236873d08aa 0x6ce005873f0682) (w 0x23343a28491028d 0x11542ba81cd0e62 0x26620a3c00b0e7e 0x36c397823904be))) (q (q (w 0xaec0a3874b0866 0x5bc46e82bd0366 0x1d24236873d0ad6 0x1ce408381cd0e62) (w 0x10ec1fc83c90142 0xefc3878341068e 0x28439c88ed01c6 0x36e08385750736)) (q (w 0x1cc411c81af0fc1 0x2844774147839a 0x7dc2df87ce82df 0x1ac415681d70dda) (w 0x117443586710d6a 0x6be2b58491099a 0x1d141b684b913ad 0xb8439e8337035e)))) (q (q (q (w 0xaec15e82c90e1e 0x20d41cc8a2113b6 0x1cc43a0873302de 0x1cfc2c280e3039a) (w 0x41c05087390016 0x1c241e783cb0792 0xb4c3a4857507a6 0x5be3a481cd0e62)) (q (w 0x7a20d7c857010d 0xb04387849d0042 0x19f41cc8a210576 0x8e4381821d0246) (w 0x15d40b7814502aa 0x1cc41e483d30e12 0x36c0a380e3039a 0x1d2408380a10e72))) (q (q (w 0x127401081ae82df 0xe64160821d0576 0x19f40a282390246 0x28439c80db028e) (w 0x1c0c0a987090e92 0x41c0e6873102aa 0x1f2447d8086835f 0x476033811d0382)) (q (w 0xa42d185bd0e79 0x223c3a288e70bea 0xd541a18a0b03e2 0xecc09b808702b2) (w 0x3f415d819b00aa 0x6b4033811d023e 0x19f418b843b0016 0x1e40d781530e12)))))))))) (q (q (q (q (w 0x1d2c2c580db028e 0x5bc12f856d1332 0x41c11b872f0e92 0x1cc40aa8703028a) (w 0xa60508739039a 0x23841d98a0b11d9 0x1d2c01482950522 0x1c8412f856d1332)) (q (w 0x1cbc03c831702de 0x1d240508739028e 0x51411b81530e12 0x73439881550e06) (w 0x15d451040298472 0x1c2401480558e1e 0x38c0e6873102a6 0x12144924029820e))) (q (q (w 0x14342fe836d0972 0x124435e87d880cf 0x19c39e874508aa 0xed43a587370352) (w 0x8e412f856d0b8e 0x1cfc39082370e5e 0x1ce40e687310016 0x51c07180550aea)) (q (w 0x1d2408380a10e72 0xc9202ac02902de 0x15342d4883f0efa 0x209c39781b90cde) (w 0x9f414c829512f2 0x1d042c585fd033a 0x1cc4005873f0e42 0x1f82033c56d039a)))) (q (q (q (w 0x19c3a5884506ba 0x1d1411c821d0ada 0x1ce40a381cd0e62 0x1e5c40340678e12) (w 0x4763a58845070a 0x1cf41da81a90e6d 0x1cc43bf810b099a 0x8ec12c411f839a)) (q (w 0x1cdc2ba815d00be 0x7c431a83b506aa 0xa9c156844104fa 0x1cc408f86710d46) (w 0x146c39c81470876 0x54033811d0b16 0x36c0b78029039a 0x15438480e3020e))) (q (q (w 0x1d24005873f0142 0x2ac05486c080bf 0x256c05f82310ca2 0x1cbc4b7820d04fe) (w 0x10ec2ba82370476 0x162c41d851b0b0a 0x2c39f8709023a 0xa9c0ea827d0cca)) (q (w 0xff426d86f10cc2 0x1d0402f84030ada 0x1ce40a3815d0e66 0x19c33882ad0c6a) (w 0x5bc0148055002a 0x38c08380a101b6 0x36e0e687310e92 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,421969742839352174943318742096617521856516),(2,1013422626704695429),(3,163),(4,119860593524869),(5,2040039),(6,569520428081629013334836617271),(7,119860593524871),(8,11806479192865823432752),(9,119860593524883),(10,1135012670489198653),(13,7637681711578803675270),(14,14631420108),(15,127008022634628),(18,9335052420824188600454),(19,42374193255148675507069942786855198773),(20,1135044006570106913),(23,4685909879624235917343),(25,2031670),(26,59489565169092874325779411905010057288),(28,9408938474111940214952),(29,9445746396616157536401),(31,8302034753246612136081),(33,77380661434359820211380431),(35,74356280566225577106915463),(42,1135044006570598497),(47,9298280501822316331061),(51,338956798440169510259981095543964961308704),(53,314470925933374897526839713823),(54,918838238302544004),(55,633902378322679173282125553751),(56,1139543211977195725),(58,4442283510990026350577335271522436),(61,8191286701821508419719),(62,549710363109187388973622886534),(68,936836143399403655),(73,419248647384220790158142244963968107282476),(74,1148557009912447198),(75,15827698258648691277843),(77,64987179291709346206105745),(78,2292169806059954760060801288298528),(80,1135044009724805217),(81,100067639189659),(86,16980353230),(93,16644218932),(99,111225344864159682557190192),(102,569519521350397852855865434266),(105,1013429776953229513),(109,15348826113332917051445),(111,118209782145156),(113,1135044009053716577),(114,1135037413527888044),(115,9335174015815104397463),(117,309517654655852330344134361124),(122,14020088513050473963580),(123,105016045478050),(124,1153060606586691772),(127,1126023616598892701),(129,5172559208745083154613084496306308),(132,1153060607929073883),(133,14020088505352482988085),(134,544759509646406076895413289100),(140,15385147558008749203476),(144,309520675531348156986387849238),(145,999920074226901139),(147,14130777986341253455932),(150,968384432078463047),(152,287228385649131817761157406740),(153,62870636590030026458628232),(156,38388006967746293205286972),(159,122060220211335),(173,9445881507354093281437),(176,1153060607929049303),(180,633902378359595188228338614447),(182,314474552821352054828417933341),(183,1135044006570106973),(184,70126184003803228830482565),(185,9335097462319027396777),(186,8560329699926614810791),(187,124804368744580),(188,77078356174462170967818414),(192,1315106069726666756),(195,134155519369363),(196,810742502202318980),(197,314474553264073912597447180310),(201,1153060608667254963),(202,11437445232199360462895),(207,15385147558008749203492),(211,1153045214430625985),(213,1148544913673740489),(216,77077913371531361771659426),(218,314471831225602389870454767636),(219,102266259734690),(221,7464808182514804135206361469042733),(222,15385147558008279416877),(223,9187577554571059249248),(225,9408960997607634960544),(226,130568674500338612504674366),(227,1148550411634614491),(228,9408979020803512918184),(230,193),(231,633901773896676362166604251298),(232,130302598029444),(233,1121517264769794182),(237,1099004217925517518),(238,1148554809277931677),(239,37783433305389451108974621),(240,1121488676192231455),(241,9003042555994618577064),(242,77380439947316950916989088),(243,1121520016703480009),(245,1040455223679312073),(246,633902378470275654318923940002),(247,9445872510601541746907),(254,869296994543485073),(257,11437661439067005837365),(259,1139547610292109518),(260,1153061709319692495),(261,9408947489558740263112),(263,126113435359428612),(265,37783285587324972227100694),(266,11363649248705133297709),(267,8302034753246343700625),(268,842257802781163667),(269,837769598330101906),(271,1387141674136010772),(272,8228229759804418359455),(274,11363649242107862032389),(276,77380587629366377950445736),(278,139103322169537),(281,1108009217821368521),(284,52),(290,13758963869),(291,9408942992007232037030),(294,1013429776953188487),(295,13429788191944442880044),(297,1085494519158989007),(298,435580207154399965940830382033066233430045),(299,981897979001733253),(301,113263187828869),(304,881506399096678753204311326725),(306,314474552821352054828417941533),(307,1135012671898681519),(310,1139514621251829917),(311,1139516821281816738),(313,77078356138405333248000157),(314,7084410015749225414812),(316,348491517859473674017431342529031705968796),(317,9482761497892609032257),(324,8195039304452853096163089016373292),(326,1720444884026351671),(327,314473646274736963223181254703),(329,77380661380303427321823394),(330,1148522919883980959),(331,999917325514866823),(333,15237582629113283747895),(335,5152281742740121750094793346826382),(337,287221736372624968617094840352),(340,136349979156614),(343,864795044384989340),(344,2251609940124150302693580440264748),(345,38388006967746290789048373),(346,1153045214564941983),(347,887298196832829572),(348,896305396087570564),(351,119687567288493311217205314),(353,1067476821644779680),(355,16845930644),(358,9445881516150521921696),(360,118211393167519),(362,990906826919846020),(365,1148536115969646727),(367,968387732828618887),(373,122060220784775),(374,127008492937348),(375,92369514045574),(376,1035941177416278150),(377,69219194283963765611569183),(379,292173496529775496914805170198),(380,14765596805),(381,105564391579709),(382,77682855991268429306069103),(390,15053020595190753755202),(392,923326993851793540),(394,932334193106534532),(396,9798992004),(397,123709890871459),(399,14093884498193834369086),(401,673467491848248150193405566990),(406,9482761497892474323009),(409,633901773564549399349011218592),(410,70126146921143557438939268),(418,7637744768020833730696),(421,126457260597391),(429,16980385925),(430,3651220004337564696208417439096887),(431,140204713124072),(432,86441664369572614550798343),(434,262463237744553761983627837444),(435,111225344864159680946511889),(457,1153045213558153375),(466,15089914069593136472110),(475,314471831225602389870454898708),(480,1040457422702567571),(486,2535563671855190644012429787316228),(488,122060220711071),(491,2515281263158786803703400460992540),(507,1139547059999326365),(511,74357424376957482424254612),(516,106389051208812818512216095),(523,999917328266420381),(528,1013423726283423879),(539,1071984270166769830),(540,1139536063473451095),(556,15436906723),(558,126035977494082992298827836),(561,125908712800453),(563,140202833797267),(567,616566985794377865346520776836),(568,1823994134176776196),(570,15101100189),(571,1153045214363123871),(574,135254360317975),(576,3121473),(577,3449175),(580,13208440776058035019846),(581,9335137996365948010660),(582,139104932995297),(587,309519166034487785762796896316),(588,1116971876787429407),(607,14905446628856175190060),(611,1472735356159115308),(618,8032775075259130361906439567818796),(622,2515296122367639844610651296153604),(623,1044961022799282309),(627,5172640920344421687581630123991197),(628,1153060609002791112),(630,139103053660328),(632,131957302001805),(633,1139547610023682263),(634,1148557009912398039),(639,419247151880939454853230208444747315585030),(640,38387195225417763256680495),(642,124826276857169123924820030),(644,8892375605649576943782),(645,74357830281905344559308966),(650,1148557009174143191),(651,14093884496543291547703),(652,1144045712428351662),(654,2576175538828136249009048058765332),(657,279807698323392388059114111008),(658,111225344864159682556985361),(666,9445818464106941358256),(670,67128407373934418065678652638176313366),(676,2576153250165031468994611160285204),(681,126035018231867610875183154),(688,140202431144086),(704,14093884498192559169598),(715,1148550411231821983),(718,76171440408285519812329668),(732,14093884498192089227295),(735,14020088509751603241019),(737,1711436585126035516),(738,140202430685341),(739,314474553190408538990576066592),(742,76473745681695617137934504),(744,1153060608667254972),(751,1720444884026638398),(752,38387453479834795660148768),(760,1153061708313116862),(778,5132063721736688662495436910100668),(780,1751936540138848260),(781,631425893670446080635820359842),(782,1787965337157812228),(783,9187541525778134745284),(785,1108009217821343879),(786,1842008532686258180),(789,11843318661460032880688),(790,9445881516150320652447),(792,3481873),(794,756683909819277361),(795,1148557008301646014),(797,3318043),(798,3547421),(799,3383583),(802,122105677222655503525879852),(803,3252517),(804,77078356133924276428005582),(806,9408924972109151125670),(807,14942340130748496445506),(808,1783483730447679532),(809,1819512527466643500),(816,3547445),(821,3547447),(822,123705595445384),(825,125908846616709),(828,3547457),(829,1035942826683719814),(831,14647106643980540108804),(832,11363649248705133256724),(833,3318105),(834,14610298737421724516418),(835,15369142405),(836,16980385940),(837,74357977846845786440712392),(838,51177428023221085793878941840464576518),(839,124825944730198056974729238),(841,16376209541),(842,73753367367593330296340685),(843,136354073264332),(844,1396163717401862163),(845,1753174),(847,1153061709319733421),(848,140202162659535),(850,3514721),(855,3449189),(857,3383655),(859,3449191),(861,9003038048545895153812),(863,127008492937417),(866,11275509894),(868,8043748802220925706402),(870,38386863053417298511839264),(873,3481969),(874,5192928284428498061084938158391454),(876,1139547611097530583),(877,9445818456959444811983),(878,1148550411231920335),(879,139104932864148),(880,1144014372185055295),(881,3002106140506260349597222644973585),(883,125908846542981),(884,77380144848943670346965168),(889,1148540514217558175),(890,1139531116677685405),(901,7932901679850289528979),(903,119860593524904),(906,1144031963700273247),(909,1035946125218472070),(910,136353804632183),(914,1148554259388358860),(917,337598493947176549464216022717710839570589),(918,990901881802064029),(922,7674777890300112208007),(929,3456759802611396243640586916833859183545827332),(934,9445872501804441862304),(939,136349240836228),(940,140202162643145),(948,589388335341408688096406873113190549569542),(950,134705074331846),(951,9408884439714182652111),(955,11806208974138932191261),(956,14093884498194169839678),(957,14093884498192558907423),(958,3383607),(959,3416445),(960,14056855885013754445856),(961,38387896201690914952200230),(962,1071984270166614182),(963,9408979012007419895968),(964,1139547610292166844),(965,16980344980),(966,11437373174605322559519),(968,140202632470678),(969,17114521759),(970,3383679),(972,1013428127551529110),(973,134153908682885),(975,64),(976,123708817088660),(978,9408979025203170083004),(979,16980222153),(980,140754200477928),(981,68010268698575905854390288),(982,15348127970173423058976),(984,2629941),(986,127008023060630),(987,14093884498194169970782),(988,135255031472287),(989,134155519762633),(990,1117015317564457119),(992,140204712927420),(993,2629943),(995,631425591365199694331322220692),(997,139104395993248),(998,11363464595622852853780),(999,262470492037476332793191841836),(1000,7933005284632488460420),(1001,139654620700759),(1002,136350113390724),(1004,2535581006341135292622127065735221),(1005,1044947826982305928),(1006,3416373),(1007,1384502),(1008,16711483446),(1009,9445872508949925167261),(1011,1108003719323312263),(1012,112713432014995),(1013,1153060607929073823),(1014,1121518367771648162),(1015,123709488152735),(1017,125357748953229),(1018,1139532766281162906),(1020,1153061707440586911),(1022,1117016417478754461),(1023,1117016417277452433),(1024,2576175539735826751410799137669158),(1025,292173496603584993958035767328),(1027,14020097521897922011165),(1029,112713432014996),(1030,11363716799950899028004),(1032,11843332145867213127700),(1033,905310946343420049),(1036,134155787731077),(1037,38385793119740276106379296),(1040,77380661380295180246335647),(1041,11437512784544503603238),(1042,14020097521899197399100),(1043,37783433390982034291671069),(1044,287221736446443471758726299680),(1045,287221736446443471758726266900),(1046,9445818464106941382829),(1047,9408979024647776108616),(1048,309521886338974364513270726688),(1049,114852565098911132782436397),(1050,120959769223301),(1051,1117016417612955807),(1053,37783212016539602115731488),(1057,127008694264015),(1058,1144031964371361887),(1059,9039620754780162523283),(1060,5172640920344384821117833140502687),(1061,11363748355934951743508),(1062,2072733),(1063,16913473660),(1064,93696104744499372399837215),(1065,14020097521898996146268),(1068,67101286662874168734933134),(1069,1117010915759415428),(1070,8302025743298712887456),(1071,1441240395807178812),(1072,1117010917370028164),(1073,1148554259388268703),(1076,9408979020804720935127),(1079,1153045213423935648),(1080,9445872500153832251552),(1081,1153045213624926303),(1082,9445818456958974943392),(1083,9445746396066401747101),(1085,9445872500153832145056),(1086,77380661402831324217852123),(1087,1013430327111630998),(1088,74357129229031411410845828),(1090,140202833797270),(1091,9408965512753543889007),(1093,72846082459336082153635976),(1094,5172638446277990141194655717916862),(1097,118207567093831),(1098,1153045214363574432),(1099,9298258014618625736852),(1100,9408979023553701355727),(1101,9408979022454189686972),(1102,1720444882952609847),(1103,1139536065151467720),(1104,136354475983048),(1105,1117014767808471172),(1106,118210789040263),(1107,37783101282021518969380881),(1108,9150553446643297149060),(1110,11843381719552337100862),(1111,1117025213370474697),(1112,1099003666826952836),(1114,2292184663456931848695686485114912),(1115,125908041670825),(1116,71946818293846412130159858474379812902),(1118,4685909879623765975069),(1120,1148554810553598177),(1121,1108003719726309535),(1122,1080995317645164735),(1123,7674750867053080666247),(1124,140204713058509),(1125,4685968444011913281567),(1126,1148554810553671881),(1127,292180145806273338860552585247),(1128,140202833797255),(1129,1117012568382750917),(1130,140202431144134),(1132,4686035998006323879967),(1134,16711712916),(1135,15369732297),(1137,76473782561672966145056988),(1138,139103322013844),(1139,1080990367829262441),(1144,123156577312841),(1145,14899929271),(1146,111225344855152483302383633),(1147,136904097587398),(1148,9076834030390317596806),(1150,14093884491596093440062),(1153,1148554259522642124),(1154,1148557009912316094),(1156,1139543212715417788),(1157,7637857377803532640389),(1161,16376365189),(1164,140204712927451),(1165,614079015092353729869428998292),(1167,14905469169393964777511),(1169,15369576596),(1170,9445881516149314142367),(1172,309520675531379683284700364822),(1173,135254360318102),(1176,139104932307092),(1179,16376242324),(1180,140203236450511),(1182,292173496603584993957834391574),(1183,14093884498192558989367),(1185,135254830145671),(1186,999917328669073543),(1187,11806353092075787255839),(1189,2393557084698662332589892580884502),(1190,9187577559523157352663),(1191,8818480529768602697864),(1192,108203546837467422882717769),(1197,11363757332347545362452),(1198,134155116699796),(1199,8560329692229227577479),(1200,138003609215111),(1201,9445881507354093740240),(1204,1148541614803345562),(1205,1153061706366836926),(1206,16980254925),(1208,11437553318590417379350),(1209,72845344589573134576918664),(1210,1139547611433148617),(1211,8560329695528098078856),(1212,11806353092076257116189),(1214,125909316911319),(1215,74357424408490929240473734),(1217,15369576595),(1219,16980345028),(1220,16980385988),(1221,140204713017569),(1222,9445872506202152755387),(1223,1112516666678870180),(1224,11806479192865823432736),(1226,9408911461862038323398),(1227,9150670551779823460556),(1228,2576175539736011340463570250334263),(1229,9408979023553500029150),(1231,11806208975238309601309),(1232,8892344050210917433480),(1233,1148557009375518910),(1237,1153045214430617760),(1239,9445872508950931800237),(1240,11806479219254303629329),(1241,16980385813),(1242,136354475868247),(1243,9298258014618625736837),(1246,108202919607636519910301769),(1247,1013431976714641553),(1248,76473782561670216627486877),(1249,8080394567646874599564),(1250,11806425167262682431505),(1251,9335169524312118608078),(1252,62569327548896197049720968),(1253,1139547060267884750),(1255,115457101755155197461012511),(1256,1153058410315161801),(1257,1117024664284897353),(1258,9039904516195933970589),(1262,8302025743298712567953),(1263,16979828883),(1266,139104865722574),(1267,113810326331526),(1268,287231407963689860433635999773),(1269,633902378470253114877692625053),(1272,108203546837467422681391177),(1273,864796144030818462),(1274,15369576605),(1275,139104395993281),(1276,1153045214564819104),(1277,1044949476249731217),(1278,1153045214430617793),(1279,1153060607928950977),(1280,1153045214430625941),(1282,9445881521099666866366),(1283,1000352269977598010409483690016),(1286,1108009217821368455),(1287,1108009218089869447),(1288,1108005919286091926),(1289,37781330218939061262123040),(1293,1153054010859167904),(1294,11806479192864883712017),(1295,1108009218089869462),(1296,134155116716180),(1298,97020983006032652906577982),(1299,123709488029855),(1301,287221736446443472858439221268),(1302,67103426737414140121596054),(1304,1148557009375387855),(1305,2029308498338572853269),(1307,77078356160951921304895650),(1308,123709890871464),(1309,160624078421806672051872830817179434975253),(1310,1085495067304075400),(1311,136354543149262),(1312,990895282651799685),(1313,905311496569012357),(1314,123708548292741),(1315,125909182669001),(1318,614076294640315697284552753297),(1319,16980385926),(1320,123708816654469),(1321,15503908999),(1325,67102725648525156399825031),(1326,7708078258235046549356053585633300),(1327,110514140233862)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506472,get4 s2506472 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506472 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x134c0c08647057d 0x67c08580ab099a 0x17c06d877f0232 0x1d04399856d1076) (w 0x19c38487390e62 0xa402a81cd002a 0x1d2407180a102de 0x153441540158472)) (q (w 0x15b412e882702a6 0x1562bd86948053 0x294202fc4e51211 0x87410d40678172) (w 0x38e10e824281b7 0x9da083c21d0311 0x874051411d843a 0x47e10e82668147))) (q (q (w 0x17320a3c21d055d 0x87413c4159843a 0x60610e827482df 0x246a0c4c21d08dd) (w 0x8741ae419b843a 0x67e10e872a833b 0x4820d4c21d1499 0x13e401a41218192)) (q (w 0xfcc00e403588aa 0x26ac00e41ad87c2 0x19c20d7c60b10f6 0x19c450e41b388ba) (w 0x75626688308383 0x2202069c36b01a5 0xd6c34480991286 0x266442841b0b2a)))) (q (q (q (w 0x75e1e98781100d 0x13ac34b818112d5 0x262c48c84490d3e 0x1b9a0f4c5fb0f82) (w 0x1dfc52e421b8172 0xc4210ec56d0fba 0x231c1d840b38166 0x1c188422785ca)) (q (w 0x155411382f90162 0xddc16287a10f76 0x1e6443f800e844f 0x188c18c423185ca) (w 0x8ee05882f9044e 0xe5c15b80d70461 0x2c4003823b0aaa 0xe62118c22705f2))) (q (q (w 0xe6c2aa862314be 0xf1a11dc2270462 0x4c20983af013e 0x15542ab82330476) (w 0x27e11382310736 0xf6400980d10f31 0x131a009c09f07ca 0x1b4c01a828d0376)) (q (w 0x1bb435987950d5e 0x15ac14786e50dd6 0x13e422a849110a6 0x4fc4f340358b4a) (w 0x1d8c1648923060a 0x1dac3b98771006a 0xbd41cf87670e9e 0xd63ac8337000e))))) (q (q (q (q (w 0xe54182813f0035 0x166c01a87648037 0x106442182330afa 0x7406986c903ce) (w 0xf641f383c9000e 0xc5201ac09f07ca 0xb743b6801b0f36 0x27c20c82eb000e)) (q (w 0x6e01a83830026 0xadc18184bb1471 0x3c18d80090572 0x4c01a83830036) (w 0x4e04f83d907ca 0x26244958a1f08c5 0x2c20e819e8037 0x21d44e58452806b))) (q (q (w 0x2ce05a80b2813f 0x24f205ac5710f49 0x41a0cfc20d04ba 0x187c46e80230396) (w 0xc7a011c55f131e 0x1f0c4284107824e 0x9043ae41278eee 0x72e0a581d68377)) (q (w 0xfe20ebc25f1005 0x12d43a341e78652 0x9a41e98118844f 0x93439a801c8463) (w 0x237c1648a4707ca 0x1a4c4c1831900a6 0xdbc39a42338af6 0x90e250895e8477)))) (q (q (q (w 0xc1405683bf03cd 0x35c17282df075a 0xacc3b9424d80a6 0x1dac3b2877110fa) (w 0x9043a886170fbe 0x79c2ce83bf047a 0x12dc0b988b70652 0x93402982430472)) (q (w 0x1a4c4c183190466 0xb244fa88df0af6 0x1dcc38a81ca82e7 0x1d8438687710e32) (w 0x1eb20e5c9d110fa 0x1c64118814b080e 0x52e3b0870d0ee2 0x8fc0f3c27b0e61))) (q (q (w 0x3b409e81cb0296 0xefc1e1869b014e 0x104056801d0b3a 0x8e417f833f008a) (w 0x14c12183c91246 0x260c18c8233049a 0xb244fa857b0d26 0x237c194835502e6)) (q (w 0x72c11383068397 0x1a4c4c1831900a6 0x72e0b982c90af6 0x5cc0e582270615) (w 0xb244c1831900a6 0xae20b9c57b0d26 0x72e185830300a6 0x5dc18380610311)))))) (q (q (q (q (q (w 0x260c00382b90eae 0x15ec34982c90472 0x79a0bbc1730962 0x8c2d080ed019a) (w 0x27d411c823f0482 0xf0c1df82431246 0xdb4194800f07be 0x260c2bd86930396)) (q (w 0xc1c17288df000e 0xb240b984b100a6 0x52c13e81428047 0x1d1c11e87510052) (w 0x8c3b0870d0ee2 0xb9402280410d36 0xc1c1df83c307be 0x8e40bb8053001e))) (q (q (w 0xf2449180a713ea 0xe0c46f832906aa 0x1a4c25881cb06da 0x1c16489830af6) (w 0x114023402382e6 0x116027823a8083 0xa9c023c25d0471 0x54c482827d009f)) (q (w 0x14e3a381cd0e62 0x54c02986e1009d 0x8e2027c1cd0e62 0x286c3874053917a) (w 0x155434540cd90ea 0x11c444e86528287 0x5ce21382208297 0x5de0e48a3109d9)))) (q (q (q (w 0xb9436484250049 0x1e9c2bc87210072 0x62642687088073 0x5cc00e80250755) (w 0x1c843d388c30fce 0x74a0e4c7470b1e 0x10b407080dd09da 0x1d1c2c788f70762)) (q (w 0x1c0c0f8808a81bb 0x1acc3678367018e 0x73439884f90912 0x22e005873f0926) (w 0x98422f821109b9 0x195c35582230d02 0x9f402040c78ade 0x1e5428b85dd0e5e))) (q (q (w 0x94411c85a3018e 0x180c0c985d10b96 0x124c22a808b0e8a 0x118c193832f0e7a) (w 0xf405382bd0662 0x24dc2bf83970056 0x1d2c27682f1063a 0x109c21681730e76)) (q (w 0x1ccc1fd841d085e 0x734398873f0aea 0xb5c39b85bb0b1e 0x1d1c00580dd0696) (w 0x39c1d7403d8392 0x1d1c2c780dd007a 0x1060298708807b 0x1c4c0e687311262))))) (q (q (q (q (w 0x102029c747007a 0x1060e6873105de 0x14e01e871300a6 0x22e3a386c50dbd) (w 0x13d425e8209040d 0x1d2c0bb85f70416 0x2c045873b00a6 0x1cf2029c7470b1e)) (q (w 0x102c020806b1246 0x1cec09680390e96 0x14c4ba80130e8a 0x734398800b0e7e) (w 0xf438987470b1e 0xb2402284ec8083 0x232c39e863511be 0x1d2c09684f900d6))) (q (q (w 0x4c01c87450e76 0x1cc4005873f12ea 0xfec01e8713039a 0x1d1c2c780411286) (w 0x1b0c1d282388073 0x7dc220851f049e 0x22d41b182a703e6 0x1cdc2dd8741029e)) (q (w 0x13e401c88e70516 0x1bec36986ff0cf2 0x1d144e786fd0d4a 0x250c1fd800b0e7e) (w 0x734398858f0082 0x11601e87130e8e 0x1cec2798a0d03c5 0x163c2ba845b008a)))) (q (q (q (w 0xec2022c0410e8e 0x1cf403582d701ae 0x2c39f8745008a 0xf438981cd0e62) (w 0x163c020894307f6 0x35c49540458e8e 0x1044a1843b086a 0x13a401e85d70b1e)) (q (w 0x11401c87470c06 0x1cec0768332807b 0x12bc27488b1007a 0x15d402286030db2) (w 0xe402080030e8e 0x10ac10384bc807b 0x1d2c0bb820b09ea 0x1044a18039007a))) (q (q (w 0xe63a3858f0016 0x17fc44280e903c9 0x1cec009874b0836 0xf63a380390142) (w 0x354479800d0e5d 0x1d242c7800b075e 0xe4050873b0026 0x217c066400d8e8e)) (q (w 0xbec37f860d0cf2 0x104c0f18779097a 0x107420c87130516 0x1cc42ba800d07f6) (w 0x1cec0098749039a 0xf42bf80390142 0x363a3800b0e7e 0xa2c39e82fb020d))))))) (q (q (q (q (q (q (w 0x1064209871303c6 0x1cc4005873f083a 0x1d1401e8749039a 0x28439d800d129a) (w 0xf63a385750072 0xf43f683e90659 0x28439d800d0f52 0x1cc4390858f0072)) (q (w 0x8e2006c747039a 0x1cfc11b872f0566 0x1d1c0e687310016 0xf611b87468073) (w 0x1063a3860d0569 0x28e41b8815f08a1 0xe43a2860d0082 0x17fc15a40398e8e))) (q (q (w 0x1063a380390e96 0x19c411c87dd0125 0x1c0c50e872f0372 0x18d422d8299052a) (w 0x1d1425e896b06e6 0x57c16681c308a2 0x77438480411472 0xe43a581bf0bfe)) (q (w 0x15d439987210e82 0x734398800b0e7e 0x1faa01cc7470876 0x1d1c01c884f0c0a) (w 0xa14064819e8073 0x59438487e10083 0x73439881450472 0x1cfc00687390b0a)))) (q (q (q (w 0xe438987470016 0xa2c17d82a6808b 0x1ce42dc86ff0cf2 0x7343988749001a) (w 0x1cf44a887aa80a7 0x1adc02982f3029a 0x1d2c3a285b90df2 0x18142ff860d0e92)) (q (w 0x2c39f8045089a 0x3439c81cd0e62 0xe438987470876 0x8dc090872e808b) (w 0x16140e687310472 0x2c39f800d0e72 0x1d2438481490e8e 0x1c4c02283e707d2))) (q (q (w 0xe60e687310072 0x15a41ce846508b1 0x4f403d80a30d8a 0x13b41a885af0016) (w 0x17dc390858b03da 0x8dc1af80950aea 0xe439d80150472 0x18d429240458e8e)) (q (w 0x1b4c022815d0e06 0x25e405f87130cea 0x1cbc12e819f0082 0xd7c24782370472) (w 0x1cfc00687390b0a 0x1cc40a9810f0016 0x13dc482827d039a 0x7b4276850d0e8a))))) (q (q (q (q (w 0x15d42fb87210b16 0xe439d8015012a 0x12bc21c40458e8e 0x15d430189750b42) (w 0x1bfc33c804e80a7 0x54005873f11fa 0x1cec00688450e96 0x11401e86e10072)) (q (w 0x13e3a381cd0e62 0x1e54055817d0295 0x15bc33781b513d2 0x25e406180cb0a02) (w 0x9740cf820d0e7a 0x1d14029823902b2 0xf439786e1009e 0x54c022874b108a))) (q (q (w 0x73439887330e82 0x1cfc00687390b0a 0xe439d80150016 0x1cec00a81890e8e) (w 0x280201cc7470072 0xf9c34481ef01a6 0x1d1c28d85750c0a 0x11c4bc40458046)) (q (w 0x1bfc42686790e12 0x2c39f828711fa 0xe41fd81cd0e62 0x11439d872f0e8e) (w 0x54c0208712808f 0xfd41f887090de6 0x1ce42c281cd0e62 0x1d1c005873f001a)))) (q (q (q (w 0x6040bc404f8072 0x1a7c3c580b7028e 0x17dc11c804f016a 0x11439d80470e96) (w 0x146c0e6800b0e5e 0x88a022c03d0e8e 0x9444f8820d0a82 0x1e2435b8239014e)) (q (w 0x1cec33086f90d12 0x1b841da81c511fa 0xfec0e687310e96 0x146c47384390072) (w 0x1ce4022873705b2 0x1d1c005873f001a 0x5ba023c03d0e5e 0x1a243c48423016e))) (q (q (w 0x23c42fb858b0016 0x1d1c0e680470472 0x10e439b851b0072 0xf40068739008a) (w 0xd041a68532807b 0x12bc270822909da 0xf43a286030072 0x227432840458e8e)) (q (w 0x640be87950cfe 0x27a40cf882b0cde 0x15bc12e815312f2 0x123439d4047841a) (w 0x8e41068501008e 0x1b84397884d0e12 0x25d446685910e96 0x1d14022873d0872)))))) (q (q (q (q (q (w 0x15d43998741007a 0x1ce42c281cd0e62 0x1d1c005873f001a 0x25c201ec03907f6) (w 0x1bdc33585530742 0x1b842d285810dfe 0x3439c85850e96 0x11542b5803907f6)) (q (w 0x734398800b0e7e 0x83401e87490e8e 0x9c25e40458e5e 0x11403788c10e8a) (w 0x2c11b82390e5e 0x1ce40e687310aea 0x5439d8749001a 0x9e39e8747007a))) (q (q (w 0x64433586990ed1 0x83449f87830dfe 0x1cbc370856d04be 0x1d2c2d282370472) (w 0x1cc4005873f0e66 0x3439c8747039a 0xf43a4803907f6 0xe62022c02708b6)) (q (w 0x1c4c51c846303c2 0x114211841f082a 0x1cec3a48039004e 0x9e3a3803d002a) (w 0x1cec013844311bd 0xe43a3803d002a 0x1d1417d8138808b 0x17fc3a5860d039a)))) (q (q (q (w 0xfec00a873b004e 0x1cfc01e87490072 0x88a023c7470016 0x8e4018825f09fe) (w 0x15042a78833074e 0xb644de847b0aa2 0x1cf4022873711ce 0x1dfc24186b7008e)) (q (w 0x1bfc37b86f90cc2 0x1d2c3a287b70b4a 0x9c2ff860d05fa 0xf43a480150e76) (w 0x1ce42c2803907f6 0x73439f8731001a 0x3639987470016 0x9b200ac28712f1))) (q (q (w 0xde427287e302d2 0x1f2c0f7801c804f 0x21c41f3802313fa 0xe62bc860b02d6) (w 0x1a5a01ec60b13fd 0x16c40d740458826 0x5ac30585790b9e 0x2c403a404787ce)) (q (w 0x1b400e81fd0d12 0x114c10d896d071a 0x9ac138826f0e9a 0x1c0b583e7008e) (w 0xe4305803d13ee 0xf60af87ca8073 0x11e0b283ef0e59 0xf9c4c380f9113d))))) (q (q (q (q (w 0x974023870c809f 0x13c30282510ea2 0xe411c82f504a2 0x1f744d98222808f) (w 0x227a027c20d0ce2 0x1d5c039808f06fe 0x1741cd80b90162 0xa940f881f90e0a)) (q (w 0x21243b58773050e 0xf9c38c815f007a 0x14c2b7804e80a7 0x13e12087630472) (w 0x61c51087f30219 0x29c386814511ca 0x15bc09882f7127a 0x1d8c1f38589041a))) (q (q (w 0x8e406482850252 0x15e402382f5009e 0x9043a881bb0482 0x271a023c00d0072) (w 0x17ec4c589191356 0x7a411c404f87ce 0x13c27581651206 0x32027c3e71316)) (q (w 0x1f7c0064053846a 0xbd434489b480df 0x7442d885d280eb 0x21c1bf87ff00da) (w 0x524020406d811e 0x14fc14d40418b12 0x6d41d1807b8cde 0xa1c2c4893d054e)))) (q (q (q (w 0xdfc044408b841a 0x7fc14f8335106e 0x38c03681a30342 0x544382804b00e6) (w 0x1c640af87d50116 0x1c343ab825d0082 0x29c05d80b70162 0x86c027877300ea)) (q (w 0x8ac01c80470ea2 0xbd44da83e70066 0x3201cc39f0af2 0x12cc006404b8306) (w 0x106c0d8800c809f 0x22607e870a80eb 0x3202ec05d0019 0x12ec006408b8952))) (q (q (w 0x146028800c8127 0x1d5a04ac1990019 0x1d5a050c0d101ae 0x65c00640b580e6) (w 0x31e39288688177 0x1d8a066c2410019 0xdf40d340d18046 0xf4c2e140dd87da)) (q (w 0xf7c00740e184d2 0x9436440e387e2 0x83a012c2e50f4e 0x12543b240e78032) (w 0x1094215801c81d3 0x3e6300896281db 0x2512083c1a50019 0x2f412b410d885a)))))))) (q (q (q (q (q (q (q (w 0x1561878054817b 0x82a021c5930085 0xfb401f412d8b2a 0x4c61f48216807f) (w 0x22320a5c42b0d7d 0x165430d400b8016 0x5a62b6819c82b3 0x8720b7c4c10561)) (q (w 0x97c28e417384be 0x5e62b788b882ef 0x272090c5890241 0x83429e409d83b2) (w 0x60e0ff800c8303 0x320c4c2010019 0x12b400641938946 0x666102800c832f))) (q (q (w 0x320cec1fb0019 0x18400641a18346 0x16602c800c80c3 0x3202bc0570019) (w 0x614006404d809a 0x616049830a801b 0x1940cc81671115 0x6240ce81b68347)) (q (w 0x1ca4516875a8313 0x10220cec317061e 0x97c4ad41a586ae 0x6be03080f0834f) (w 0x5c20d8c811140d 0x24c18440038006 0x1064022417180c2 0x6e62fc89ea808b)))) (q (q (q (w 0xde04880370119 0x40a046c3c10631 0x1d6412d88d507c2 0x40608082188207) (w 0x22c08081890a6d 0x4062838a530632 0x6020ddc2851455 0x134c342864f0cfe)) (q (w 0x15b42e085c30b4e 0x212c11c418184be 0x1dfc22e80f5014e 0xb9c04a8436837f) (w 0xc6406780a4812b 0x1e1444b869312ba 0x2562838095048e 0x64c22b800d09bd))) (q (q (w 0x23f44498504801b 0x6644b940a58f2a 0x70e19f86e8819f 0x1bd436a89d503d9) (w 0x7162ca842507c6 0x72628686a10a75 0x2ee04580bb0a15 0x72e1f583db0039)) (q (w 0x26320e8c4190db5 0x112400486d50656 0xbb43dc88f302c2 0x10c0e58637045a) (w 0xa4a004c41b0b2a 0x62429c4043935e 0x106c468897e8397 0x17c41a481d38b2a))))) (q (q (q (q (w 0x720ecc41b0756 0x77643a88951436 0x21d443b80dd0039 0xf6406940dd82d6) (w 0x720b5c451089a 0x21bc0b5841f082a 0x14402c831882d7 0xfbc1a1844e80b3)) (q (w 0x106c2fd86490a2a 0x1a403b801c83c3 0x7201bc037011e 0xdc03bc37f06e6) (w 0x78e038801c806f 0x28c40e280270039 0x72013c5af0bf2 0x3540d785610166))) (q (q (w 0x2ce00382d105b6 0x10a013c595004d 0x9cc00e842507c6 0x10e2fc8a310372) (w 0x72004c5fb0011 0x18446a814b0fb6 0x2ca0a5c2e3032e 0x4240f140b382ae)) (q (w 0x106c2ca86011132 0x3b401283aa8213 0x9600385950f4e 0x13602680570631) (w 0x28c451b83df0039 0xbc202bc5951192 0x21a076c34b14b6 0x1fa436440878306)))) (q (q (q (w 0x1d6412d81030fa2 0x7344f941b9800e 0x7240e1804f01ca 0x4d42f585b70312) (w 0x74c0ec850d0dba 0xeac442801300ae 0x1c30081dd0b2a 0x1d6003807480af)) (q (w 0x15e03a88f300ad 0xc6204cc0070131 0x18451e40e58172 0xea44ca41358126) (w 0x1564193832f0202 0x2f405b89370732 0x10ac212801d07e6 0x40600385070116))) (q (q (w 0x165451b88c90e49 0x6d40194189800e 0x1ef416787630ade 0x13c0bd848a8387) (w 0x15bc3ee87630f9a 0x1d3c00a81b50ce2 0x70c4a188a30abe 0x54c12e80b10632)) (q (w 0xe5c05388bd0e32 0x6243b989130736 0x14c06d41c58e1a 0x116430a85690492) (w 0x1a5c2318a53065e 0x2c42b0892b0632 0x244c2d785950142 0x1dcc06dc3970736)))))) (q (q (q (q (q (w 0x7260e2843b0542 0xb5c00a82871449 0x97447983ad0e9e 0xc6452987650386) (w 0x216c0a9825d0162 0xe5c05388bd0e32 0x1dac0e489130736 0x70e2bc870d038a)) (q (w 0x3a424880d10eb5 0xe6c00f80d18eca 0x70c0e2876b1226 0x70e42683c90af2) (w 0x97400a807b0369 0x70e06681c280f7 0xa142c38a3b1425 0x15b412f820d0376))) (q (q (w 0x2f20e2c7650066 0x1e4414e80a113aa 0x2c49c80530176 0x155c3c985950202) (w 0x71405b839b0ab2 0xa843c98719029e 0x1dcc38687710876 0x70c3b883d30792)) (q (w 0xe6c2aa83fe8177 0x40605b80d502ae 0xc620e4c8d90e32 0x284405e855b0112) (w 0x354529839b1256 0x724044c599016e 0x6ba0e4c8d90e32 0x20d442d80b702ae)))) (q (q (q (w 0x2ec46c87190392 0x1dc41e9870d0792 0x53c4c840bb8386 0x3543a78719050a) (w 0x1740b180f100a6 0x19c436888f50e0a 0x1d8c4e984cd08ba 0x97c05b839b0af6)) (q (w 0x7363ad81c98ed6 0x218405381bb0e9d 0x40c34b83b11016 0x1dcc2ca87590372) (w 0x40e003802f029e 0x1ed43b981390ec9 0x105c42d83fb085e 0x20d43b181030e32))) (q (q (w 0x2ec3b581cd0046 0xf4c12f856d0e1a 0x3340e183c90ee2 0x94c02a86968177) (w 0x406044810080ab 0x9e0038043004d 0xa1c3be82030149 0x29645682a68087)) (q (w 0xfec16b806b0ec5 0x228c45287190036 0xd6c2cd8a2701be 0x6e3b580990ee6) (w 0xd1401b80650631 0x1ae026803782ce 0x1ac04880690039 0x13602681670ffe))))) (q (q (q (q (w 0x1a650f855d01fd 0x1dc40d387b10021 0x9f4053811b1382 0x50c14b8961027a) (w 0x1d3c33d834b01da 0x1dac0fc88f3006a 0x74382837d0586 0x217403480d30ffe)) (q (w 0x10743f780d50896 0xd600381650542 0x1c142c1814d0149 0x19b4029805d0e9e) (w 0x106420980bd0142 0x21343b885a507f6 0x5340c540698516 0x1d3c05f87050b06))) (q (q (w 0x112c47983af0712 0x97c2aa877300d2 0x7743b8839b0c02 0x1c640b2884d016e) (w 0xdf40224069806a 0x1ae304809f089a 0xca048c05d019d 0x1c140a680a50b06)) (q (w 0x1dcc2d2828b0122 0x5941fd841b008a 0x1d82048c25f0e32 0x3341e480bb00d2) (w 0x266426861080d3 0x1a420d82a10076 0x33405d87610792 0x16ac3bd83d68077)))) (q (q (q (w 0x19bc27d87950a2e 0x14c3a782ab0bc2 0xec382814d03f2 0x1143b9831d0516) (w 0x1d543b383fb0836 0x1d8401a8719021e 0x1a43b583c90176 0x175c04c403b819a)) (q (w 0x1a40b2844d0542 0x2ec3b083c90076 0x1fc0434099819a 0x2904032811f023a) (w 0x4b4507810505da 0x85c4ee87ff12d2 0x5943c385950896 0xe3203fc46700b2))) (q (q (w 0x6ac0c984570ede 0x161c07a87650ec6 0x2fc00289290a8a 0x1dfc14b80f10632) (w 0xaac0dd8671014e 0x1fc382814d03f2 0x1643b8825f0ada 0xa143b984670f0e)) (q (w 0x112c029874f0132 0x1c64034876b0076 0xa841e48165006a 0xee05d80cd0ec2) (w 0x1c40b081d10039 0x14640e540698c12 0xd6c471801f0b66 0x106430485790d12))))))) (q (q (q (q (q (q (w 0x114272806b088a 0x17c0a3800700d2 0x175c1508069008a 0x15bc0da874e808b) (w 0x118c3b287630036 0x974527898914a6 0x1c640a484130832 0x1b4382401b883a)) (q (w 0xa941b3814503e2 0x13e433786cf054e 0x34414380430696 0x294c3a783ad0eca) (w 0xd6c3ad80d7027e 0x15e40098a4f11e6 0x26cc00d876b04ba 0xf2400dc70d008a))) (q (q (w 0x2ec06687610076 0x177c19e83cc808b 0x18fc3ca812f06c2 0x2a405581110cde) (w 0x5241458549133e 0x1d841fd841d0e32 0x15b412e87670176 0x1c34022877107aa)) (q (w 0x1c1202fc0cd0076 0x5140a8844b0712 0x17c479874f04ca 0x2ec3b087670792) (w 0xec38680450ee2 0x994037405f819a 0x1d9c20e87190292 0x1d3c0a2826480d3)))) (q (q (q (w 0x184403488f3089a 0x175c022877100be 0x1c343b382a10792 0x2ec06687610076) (w 0x740e3812c808b 0x3e436e838306fa 0x241a488c4803b 0x16544cd863702b2)) (q (w 0x17e003801d0836 0x26443b189d30365 0x2e410d8149050a 0x1d6c05087190e9e) (w 0x4c442879311e6 0x743b5805f0ee2 0x97402287730836 0x3343b0803b0e1a))) (q (q (w 0x763cf83c90176 0x62201dc60f01b9 0x171a022ca3113ca 0x6da02fc25f0ada) (w 0x1c0e74069800e 0x1c6003829480df 0x26a03fc00701ed 0x1c3e84087800e)) (q (w 0x26e00384e68133 0x15a003c0071041 0x76a04fc7730836 0x2ee4958a11015a) (w 0x2f635d8913003d 0x16644958a11015a 0x26dc05040cf81aa 0x35e2ca88f9025a))))) (q (q (q (q (w 0x34050801f0f8d 0x1a1a00fc57b01ae 0x19bc00a40d78172 0x14c3a780438086) (w 0x97402140dd84ba 0x3a406e87648087 0x2b423e82f681bb 0x15e43c980db0e32)) (q (w 0x8342ca825d0542 0x24ac07140df8b0e 0x16542bc871b01b6 0xa8406f874f01b2) (w 0x1d6c3b280dd0ee6 0xd9206cc76b0ec2 0x27406080ab0b52 0xbdc0dd88270322))) (q (q (w 0x9740a98285024e 0x2762c3820d0ada 0x20ec04e87930e31 0x54c3aa8767003a) (w 0x15b407487650e1a 0x1dcc06c80330ee2 0x1d6c3cf870d01ba 0x33a04ec7610ed6)) (q (w 0x1dc406a85790176 0x1d9c45e82650e32 0x2b205dc59902a6 0x2b62bc80db1272) (w 0x274c33880a708b9 0x7c3bb81bb0ec6 0x1dc452987190ada 0x2ec3b980ad0f26)))) (q (q (q (w 0x1c3412e81530542 0x1d843b5875b0f3e 0x42a00fc033013a 0x1c6426687770902) (w 0x1dcc01287930ee2 0x8c06887630086 0x1d9412e876b003a 0x10e215819c804b)) (q (w 0x1e7c00f80250065 0xf42012c70d0ec2 0x1dcc45e87190f7a 0x1840cb814b0fb6) (w 0x1e7c00f802505c6 0x6a00fc70d0ec2 0x1dac159877107ce 0xbdc38c4025803e))) (q (q (w 0x2764428793017e 0x161c3cf820d04ba 0x1e7c01287730eca 0xcc3b2870d003e) (w 0x1dc40a4805e804b 0x294c3dc8a4f0e32 0x2ee3a78599003a 0x1d8c0a4828503a9)) (q (w 0x27400687190a8a 0xbb43b8856d0f26 0x2ec3b9841b0012 0x1d3c106825d0ed6) (w 0x7c01280530f3e 0x279405e40098e1a 0x15406b808c801b 0x25f4245401f94a6)))))) (q (q (q (q (q (w 0x1ec10f83fb02f6 0x5433887dd02a6 0x2ac000402584ba 0x92000c20d0152) (w 0x43468763009e 0x6440c7877d0fba 0x5440d866f0ce2 0x1143b988bd050e)) (q (w 0x243aa8767073e 0x54c2c3820d04ba 0x6f41b240258e1a 0x63c33880ab0b52) (w 0x6ec41380c50182 0xa1417b81270eee 0x9943b987930e32 0x1d543b3801d0ada))) (q (q (w 0x54c2c3820d04ba 0x13c0128770809f 0x13e3cf80258e1a 0x4241f3801b0ee5) (w 0x40d3401b8012 0x1bc40c8866b0cc2 0x99441288010292 0x161c106825d050e)) (q (w 0x6c3b8809f0ada 0x1d543b3801d073e 0x1d843cf80090e1a 0x60198765009e) (w 0x7c2848a110019 0x1c642bc818d01aa 0x16643b9802f1036 0x9740048045041a)))) (q (q (q (w 0x1c343b081530002 0x156444b400d8f3e 0x2fc0c68561090e 0x29c2a2893d024e) (w 0x1c6414281bb104e 0x8342cc825d0f26 0x9943b985070ada 0x1d840a987670ee2)) (q (w 0x1e7c00680090e1a 0x2404580330002 0x5b438c400d8002 0x1d9c00d87b90ee2) (w 0x1d3c2cc879f0e1a 0x403a877300a6 0xca000c009001a 0x1d843cf8765004a))) (q (q (w 0x6e06a87b4801b 0x1c343b988bd0f3d 0x3400d87190ec2 0x22bc0ba401b8002) (w 0xb8c00d864d11aa 0x4004800d094e 0x1dc2000c0010026 0x4087884d038a)) (q (w 0x3f403e4009829e 0x6a402c80510f7a 0x40402980f107e6 0x236438c815701aa) (w 0x442680b70ee2 0x363cf87730542 0x343c980090e31 0x1dc2004c7610f3e))))) (q (q (q (q (w 0x1d3c159801b909a 0x7e3cf800100a6 0x1892012c76b0ee6 0x20c040830d002e) (w 0x644060812b0802 0x214411781a50882 0x19dc3be86310d4a 0x27141b4866f0cea)) (q (w 0x53c2c3820d03f2 0x21c1d84017850a 0x1a5c18e80170e0a 0x1d5400e80430ac2) (w 0x1e7c2ca82f50ece 0x5e00080530e9e 0xd141fb89290ee1 0x1c140b180651482))) (q (q (w 0x19bc4a389c503e2 0x8bc49e877d04a2 0xa1400b80bf0142 0x161c0598719029e) (w 0x14c3cf874f041a 0x943b5800100c2 0x5e00487610eca 0x2bc04c87db1151)) (q (w 0x55c06a819b1486 0x30430e40258002 0x236400d402f818a 0x14c01287190037) (w 0xa8404980610002 0x1352021c7610ee6 0x19c4017877f037a 0x26444158019031e)))) (q (q (q (w 0x15b450981d71252 0xa14013877104be 0x9438c814f0086 0x14c3a7820d0b0e) (w 0x1d5400e809300c2 0xa843b080010ece 0x1d9400480170f3e 0x1d9400f876a8013)) (q (w 0x3c408682a8802f 0x59401a80d50ffa 0xfc38240198002 0x6ec175800f029a) (w 0x1d3c3cf80a70552 0x42007c00100a6 0x1c14337803703e2 0x140a6877d0d2e))) (q (q (w 0x2fc0508929045e 0x1c64142800f01e2 0x1dc412f856d0032 0x119c20d81e100b2) (w 0x83400b8773025a 0x14c3a785870f3e 0x1d94000800902ca 0xd2c42c8058800b)) (q (w 0x35420e87ef0032 0x243cf800102ca 0x5e3368000801f 0x5a00cc3ef00d5) (w 0x1c1402e81a30142 0x1d3c00e805f029a 0x643b8879f00a6 0x1dca00bc00102ca))))))))) (q (q (q (q (q (q (q (w 0x1dc4048801700ae 0x1400787190032 0x400481650f3e 0x1dca002c0090026) (w 0x343b04009802e 0x24e40d681c8801f 0x1400080ad0ee2 0x1d6c00782a10ec2)) (q (w 0x1fc29a400f8f3e 0x268c2fc80c70fc6 0x28cc49440138a0e 0x19c43bf85c10a8a) (w 0xa1441582a71052 0x1c6412f856d029e 0x3400987930ee2 0x22c000810f003a))) (q (q (w 0x1d3c3b0879f041a 0x36002800f00a6 0x354044892b0359 0xba43fe400f8b32) (w 0x31407381a68027 0x151c378822f0cc2 0xa142e180eb0cca 0x133422e87d9041a)) (q (w 0x14c3b189d30e9e 0xe6c38c825f0af6 0x2dc00782bd0ee2 0x7423a884d07d2) (w 0x1dac000875b021e 0x1fba007c005001a 0x1400080350026 0x3e007879e8027)))) (q (q (q (w 0x1c6400280750011 0x3c01d87510026 0x2004c00d0002 0x7ac06940018036) (w 0x9438c80010ec2 0x1e7c18487730542 0x65c030814b00a6 0x6002800905c6)) (q (w 0x2002c25d0029 0x1343824001819a 0x263b581f103f2 0x26a006c62b0559) (w 0x4450400f90c6 0x2e405a40138876 0x5640981410162 0x1e54238891f0bbd))) (q (q (w 0x5f405480310b5a 0x67c052866f02fe 0x144f4807b0d9a 0xa1c106815304ba) (w 0x213438640058ade 0x4c0118763000a 0x1f4c3b387550ee2 0x1d743b984050f3e)) (q (w 0x10fc05240058002 0x15b412f85a51332 0x1e7c3e98287000a 0x43ae8773080a) (w 0x5e05880e4800b 0x14019401980e6 0x1a5c12587f4800b 0x1bc34f892500d2))))) (q (q (q (q (w 0x23242d785791136 0x12fa00dc5f90c5a 0x19fc3ee819f042a 0x95415f864f0ce2) (w 0x100c1fe820d02a6 0x3c4678718803b 0xfd4464889b04a2 0x6c2007c75d0af2)) (q (w 0x83400e864f0156 0x100c1fe825d0ade 0x1d0c0cb8764803b 0x7e0bd80a9020e) (w 0x148c0be849102dd 0x15bc10682a3001a 0x185c502400d84fe 0x272416389e50d26))) (q (q (w 0x1f5417c82cb0172 0x7e4382815d002a 0x67c13e800d03e2 0x741d1843d099e) (w 0x1d9c3aa83fb0806 0x1d7400282a10876 0x1d8c000871d0e9e 0x9743b580130046)) (q (w 0x18bc024400d8f3e 0x454042802d0c32 0x88c22080a90646 0x5fc3ee86310d4a) (w 0xa8c33886750cee 0x8340fc8369055a 0x218a00ec25d0ade 0x9f4047814106f6)))) (q (q (q (w 0x29c00b882b00e6 0x279417c839b0faa 0x1e7c10680051392 0x4c01187630ade) (w 0xa012c57902ba 0x1f540d089e512ee 0x88c05388130736 0x7c415686710fba)) (q (w 0x8340008579004a 0x8c3b1856f0f3e 0xe382801300c2 0x8940c681f1003d) (w 0x25e4156880d0446 0x19e4335866102f2 0x133441d80e10de2 0x74001877107a6))) (q (q (w 0x1d9c3aa825d001a 0x83417a80010eba 0x1d8c2b7879f0e9e 0x4c030876b0046) (w 0x17c44b5894e8007 0x1f5449482cb04fa 0x185c4318697017e 0x55c2e281af0ee2)) (q (w 0x1c3405b884d048a 0xa8421d80610006 0x1c743a7879f000a 0x492001c0130002) (w 0x15e41fa861509e2 0x1dc405b825101e6 0x484386893d1296 0x101c02082850192)))))) (q (q (q (q (q (w 0xa8421d80030e32 0x834000871d0eba 0x4c011879f0e9e 0xdb441680068007) (w 0x17e400d89e50a1a 0x12fc2d48826800f 0x3ea006c64f0f9e 0x18f411181170152)) (q (w 0x18ec07086f10cc2 0x3425f84d700c6 0xf4c12e856f041a 0x7d40e0400d8506) (w 0x834006801b837a 0x843ea400d87a6 0xe1c00a813313f6 0x56382815d0332))) (q (q (w 0x67c109827d001a 0x1d541fe84030746 0x438e875d0ece 0x8c3b1879f0e9e) (w 0x1c3b880610252 0xc049813510c6 0x1d9200ec0050026 0x1df404a8653032a)) (q (w 0x5fc05385a908e2 0x32c337818d02fa 0x284c01488270186 0x1d540cf897903ae) (w 0x1c743ae843b0ece 0x15bc3a7820d0002 0x1c3412e80230ec6 0x218c00387710f3e)))) (q (q (q (w 0x4c0018093026a 0x19fc347401f800a 0x5c40bf86e505ae 0xe4445781df0b82) (w 0x1d743aa83bb0b4e 0x1d3c10680010e3a 0x4c01187630ade 0x961e9879f04ba)) (q (w 0x1d9411280a90e85 0x2c33586610232 0x11042da86a90d46 0x3419b83590d2e) (w 0x1d9c3aa8651004a 0x1d7400282a10876 0x8c3b1820d0002 0x4c001813504ba))) (q (q (w 0xa0c13e877107a6 0x6c3cf874f04fe 0xf4c3cf874f041a 0x7c13e80150ee2) (w 0x24c4318007003a 0x4c0028061026a 0x1e38681290006 0x1f5402d82cb0309)) (q (w 0x55c2e281af115e 0x4c0028007016e 0x3c3b840078006 0x1c6402081210e1a) (w 0x1d740028003000e 0x1d3c10680010e3a 0xb2c48540038f3e 0x17140d786970faa))))) (q (q (q (q (w 0x1c3438c80b7048a 0x5540a9814f0e0a 0x143cf8003028a 0x12040c040038026) (w 0xa002c25f055a 0x1ffc1c6400380a6 0xf9c22989ab12da 0x5a403b8872800f)) (q (w 0x5dc0a881130e0a 0x11dc003877104ca 0x1c640af876b0ece 0x43ae870d0082) (w 0x2e0018761050e 0x1d6c00580390c21 0x1dcc00082a10eba 0xe4c43786968017))) (q (q (w 0x1b2006c15f08ee 0x7c40fc870500e6 0xbe40538017076e 0x18442bc83e70736) (w 0x8cc3b1856f001a 0x1c640af825d0ed6 0xa843ae870d0082 0x1dcc00187610002)) (q (w 0x1d3c3cf800b00c2 0x20ec05580048017 0x5440fc827d1056 0x1c1419b896b0ada) (w 0x1ffc34b83c90ee2 0x27e422687f9000e 0x8343b3875508ee 0x108c0af825d0ed6)))) (q (q (q (w 0x43ae80410e32 0x41a003c0030ec2 0x60c025818d08ca 0x179403888230ad2) (w 0x5041cb80a304fa 0x1dc03985b5078e 0x1df433889b10e0a 0x5c0d386570fba)) (q (w 0x438e80f1014e 0x17ec3b8874f0f3e 0x57c211844b0af6 0xc3b0821b0faa) (w 0x3407782d4801b 0x108c0af844b0436 0x1f52006c0030ec2 0x3e2bd80f11032))) (q (q (w 0x19c400280ab0231 0x5440fc89b11076 0x5c007805d0e0a 0xf2451f83370842) (w 0x1dac3b38755001a 0x10438c815f04ba 0x17ec3b8856d0eba 0x1c743cf870d000e)) (q (w 0x1d84005874f0002 0x16fc32240058006 0x25c378852708e2 0xac32f86610da2) (w 0x29c00b81a702e6 0x221c24b400d8ada 0x6a415e8555026e 0x3cc00683990736))))))) (q (q (q (q (q (w 0xd5403b85b5078e 0x108c0af82a10896 0x1334075817f02fa 0x1d0c0b7400d841a) (w 0xa9429080a904fe 0x198436981f1034e 0x1bb404786790cd6 0x42c19b80790de2)) (q (w 0x341e48a3f088e 0x1c140be817f00ba 0x274c26688a701d6 0x8343b387550ec6) (w 0x1c640af825d0ed6 0x1dc43ae875b0082 0x1e7c38680070bf6 0x2c3a780010e3a))) (q (q (w 0x1600280030ec2 0x26c405381730ce1 0x26fc3ea8705035e 0x10438c815f05f2) (w 0x1334000875d0e9e 0xc3b082330ec6 0x68418540078ed6 0x1f5438282cb1392)) (q (w 0x5c33c81af1362 0x111c08584210de2 0x133400383c9147e 0x1dac0b582330ec6) (w 0x20bc3b880610846 0x1c640af800505ea 0x1d743a7870d0082 0x2c3b080010f3e)))) (q (q (q (w 0x26ac46940058006 0x19b2003c47708a6 0x277c33980590faa 0x40038611008e) (w 0x5943cf82a10e9e 0x1d84002847507d2 0x24fc3b840078006 0x104433580390dfe)) (q (w 0x1dcc00387190f1a 0x43cf874f0eba 0x1d8c4e986e2800f 0x1ffc12f800f0e0a) (w 0x48c225877100b2 0x17140ad84230bf6 0xfa43ad81650ed6 0x2e05b80030ec2))) (q (q (w 0x113422983271205 0x61c5108008801b 0x1d8c4e981be8013 0x97c00880090af6) (w 0x342fd87710ada 0x19943be87dd0cde 0x2c38c878d050a 0xfa423a80b7000e)) (q (w 0x1e7c3b5874f0eba 0x1d8400281650002 0x482003c75b0006 0x240c3b881310932) (w 0x594000875d105e 0xc3b0824505ea 0x227434182888013 0x243b984110772))))) (q (q (q (q (w 0x19ac3ee86ff042a 0x1f5438c878d0cca 0x8cc522866d0ec6 0xc3b0875d0ece) (w 0xbd4000876b041a 0x1e7c002800700c2 0x640d440058e9e 0x57c0cc805d1342)) (q (w 0x286c23b8996800f 0x260af86010b2e 0x4ec03c8a3f0895 0x66402e89a1000e) (w 0x9940a887050712 0xf43b880090ee6 0xa843a7876702be 0xc3b080050f3e))) (q (q (w 0x1c0208718800f 0x1d3c3cf80010eba 0x270c4cb844a800f 0x5940338021106e) (w 0x2605b847507d2 0x19b402c8847030d 0xc3b080090faa 0x18040064009816e)) (q (w 0x19ac37f85b90ee6 0x1dc400487190f1a 0x5941f484750f96 0x43ae80070e1a) (w 0x1e7c3a780030ec2 0x8e40668053000a 0x0 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h44 h60 h64 h76 h92 h105 h106
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2506472 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1221,Z2386,Z3298⟩,⟨Z377,Z1557,Z2636,Z3661⟩,⟨Z650,Z1857,Z2824,Z3897⟩,⟨(R Z906 u20 20),Z2053,(R u57 Z3011 57),(R Z906 u20 20)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1310 u28 28),Z2417,Z3323⟩,⟨(R u65 Z446 65),Z1606,Z2676,Z3758⟩,⟨Z719,(R u37 Z1908 37),(R Z2881 u64 64),(R Z3982 u20 20)⟩,⟨(R u92 Z1026 92),(R u44 Z2174 44),(R Z3099 u108 108),(R u92 Z1026 92)⟩⟩,⟨⟨(R u65 Z127 65),(R u92 (R u76 Z1440 76) 92),(R Z2459 u64 64),Z3465⟩,⟨Z524,Z1728,(R u37 (R u21 Z2716 21) 37),Z3816⟩,⟨Z775,(R u101 Z1986 101),(R u57 Z2916 57),(R Z4028 u20 20)⟩,⟨(R u85 Z1104 85),(R u101 Z2310 101),(R Z3181 u64 64),(R u85 Z1104 85)⟩⟩,⟨⟨(R u76 Z187 76),Z1514,Z2563,Z3570⟩,⟨Z556,Z1798,Z2790,Z3866⟩,⟨Z812,Z2026,(R u121 Z2938 121),(R Z4138 u60 60)⟩,⟨(R u85 Z1157 85),(R u106 Z2362 106),(R Z3236 u64 64),(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1230,Z2391,Z3304⟩,⟨Z401,Z1562,Z2643,Z3668⟩,⟨(R Z665 u69 69),(R Z1869 u108 108),Z2838,(R Z3943 u20 20)⟩,⟨Z930,Z2057,(R u57 Z3015 57),Z930⟩⟩,⟨⟨Z87,(R u92 Z1325 92),Z2424,Z3331⟩,⟨Z465,(R Z1630 u64 64),Z2680,Z3764⟩,⟨Z724,(R u101 Z1933 101),Z2887,(R Z4012 u60 60)⟩,⟨(R u21 Z1046 21),Z2214,(R u57 Z3112 57),(R u21 Z1046 21)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R u85 Z1478 85),(R Z2482 u108 108),Z3500⟩,⟨Z531,(R u106 Z1752 106),(R u101 (R u85 Z2746 85) 101),Z3821⟩,⟨Z780,(R u101 Z1996 101),(R u57 Z2922 57),(R Z4032 u20 20)⟩,⟨(R u85 Z1108 85),Z2329,Z3198,(R u85 Z1108 85)⟩⟩,⟨⟨Z288,Z1519,Z2588,Z3578⟩,⟨(R u92 (R u76 Z597 76) 92),Z1808,Z2795,Z3875⟩,⟨(R u76 Z821 76),Z2031,(R u121 (R Z2945 u105 105) 121),(R Z4157 u60 60)⟩,⟨(R u85 Z1168 85),(R u106 Z2368 106),Z3246,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1245 57),Z2401,Z3312⟩,⟨Z405,Z1572,Z2648,Z3719⟩,⟨Z678,(R u101 Z1890 101),Z2849,Z3960⟩,⟨Z956,(R u57 Z2076 57),(R u121 Z3029 121),Z956⟩⟩,⟨⟨(R u1 Z102 1),(R Z1365 u28 28),Z2428,Z3395⟩,⟨(R u106 (R u76 Z489 76) 106),(R u37 (R u1 Z1672 1) 37),Z2685,Z3780⟩,⟨Z749,(R u101 Z1938 101),Z2894,(R Z4019 u20 20)⟩,⟨(R u85 Z1064 85),(R (R Z2220 u105 105) u108 108),(R u121 Z3137 121),(R u85 Z1064 85)⟩⟩,⟨⟨(R u76 Z175 76),Z1500,(R Z2486 u108 108),Z3521⟩,⟨(R u76 Z542 76),(R u106 Z1756 106),Z2766,Z3827⟩,⟨Z791,(R u101 Z2000 101),(R u57 Z2927 57),(R Z4076 u60 60)⟩,⟨(R u85 Z1112 85),Z2344,Z3208,(R u85 Z1112 85)⟩⟩,⟨⟨Z309,Z1542,Z2593,Z3615⟩,⟨(R (R u76 Z613 76) u108 108),Z1814,Z2802,Z3879⟩,⟨(R u21 (R u1 Z842 1) 21),Z2045,(R u121 Z2973 121),(R Z4165 u60 60)⟩,⟨Z1182,(R u106 Z2372 106),Z3261,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z1280 121),Z2413,Z3317⟩,⟨(R u65 Z434 65),Z1598,(R (R Z2672 u20 20) u60 60),Z3729⟩,⟨Z698,(R u101 Z1898 101),Z2858,(R Z3978 u60 60)⟩,⟨Z972,(R (R u106 (R Z2165 u105 105) 106) u108 108),(R u121 Z3039 121),Z972⟩⟩,⟨⟨(R u65 Z116 65),(R u92 (R u76 Z1434 76) 92),Z2434,Z3441⟩,⟨(R u106 (R u76 Z500 76) 106),(R u101 (R u65 Z1698 65) 101),Z2690,Z3792⟩,⟨Z765,(R u37 Z1961 37),Z2909,(R Z4024 u20 20)⟩,⟨Z1076,(R (R u44 (R (R Z2249 u12 12) u42 42) 44) u60 60),Z3155,Z1076⟩⟩,⟨⟨(R u76 Z181 76),Z1510,Z2537,Z3564⟩,⟨(R u76 Z548 76),Z1773,Z2771,Z3833⟩,⟨Z805,Z2020,(R u121 Z2932 121),Z4100⟩,⟨(R u21 Z1140 21),(R u106 Z2356 106),(R Z3232 u64 64),(R u21 Z1140 21)⟩⟩,⟨⟨Z335,Z1549,Z2618,Z3619⟩,⟨(R Z643 u5 5),(R u44 Z1835 44),Z2811,Z3883⟩,⟨(R u85 (R u65 Z875 65) 85),Z2049,(R u121 (R u106 Z2978 106) 121),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1202,Z2379,Z3292,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1222,Z2387,Z3301⟩,⟨Z378,Z1558,Z2639,Z3663⟩,⟨Z651,(R Z1865 u108 108),Z2829,(R Z3900 u20 20)⟩,⟨Z922,Z2054,(R u57 Z3012 57),Z922⟩⟩,⟨⟨(R u65 Z69 65),(R Z1311 u28 28),Z2418,Z3325⟩,⟨(R u65 Z449 65),(R Z1627 u28 28),Z2677,Z3759⟩,⟨Z720,(R u37 Z1913 37),(R Z2883 u64 64),Z3992⟩,⟨(R u92 Z1033 92),(R u44 Z2177 44),Z3105,(R u92 Z1033 92)⟩⟩,⟨⟨(R u65 Z128 65),(R u92 Z1442 92),Z2464,Z3488⟩,⟨Z528,(R Z1734 u42 42),(R u101 (R u85 Z2736 85) 101),Z3817⟩,⟨Z776,(R u101 Z1987 101),(R u57 Z2918 57),(R Z4029 u20 20)⟩,⟨(R u85 Z1105 85),(R u101 Z2311 101),(R Z3182 u64 64),(R u85 Z1105 85)⟩⟩,⟨⟨Z262,Z1515,Z2565,Z3572⟩,⟨Z557,Z1799,Z2791,Z3868⟩,⟨(R u76 Z814 76),Z2028,(R u121 Z2939 121),(R Z4145 u60 60)⟩,⟨(R u85 Z1158 85),Z2365,Z3239,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1235,Z2392,Z3306⟩,⟨Z402,Z1563,Z2644,Z3670⟩,⟨(R Z669 u69 69),(R Z1870 u108 108),Z2839,Z3944⟩,⟨Z932,Z2058,(R u121 Z3026 121),Z932⟩⟩,⟨⟨Z88,Z1341,Z2425,Z3339⟩,⟨Z476,(R (R Z1631 u28 28) u64 64),Z2681,Z3775⟩,⟨Z742,(R u101 Z1934 101),Z2888,Z4014⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2217 u105 105) u108 108),(R u57 Z3117 57),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u76 Z172 76),(R u85 Z1481 85),(R Z2483 u108 108),Z3505⟩,⟨Z532,(R u106 Z1753 106),Z2753,Z3823⟩,⟨Z781,(R u101 Z1997 101),(R u57 Z2923 57),(R Z4033 u20 20)⟩,⟨(R u85 Z1109 85),Z2332,Z3205,(R u85 Z1109 85)⟩⟩,⟨⟨Z291,Z1530,Z2589,Z3579⟩,⟨(R u92 (R u76 Z599 76) 92),Z1809,Z2796,Z3876⟩,⟨(R u76 Z822 76),Z2042,(R u57 Z2951 57),(R Z4162 u60 60)⟩,⟨(R u85 Z1169 85),Z2369,Z3258,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1248 57),Z2409,Z3314⟩,⟨(R u1 Z408 1),Z1592,Z2650,Z3725⟩,⟨Z684,(R u101 Z1891 101),Z2850,(R Z3963 u20 20)⟩,⟨(R Z957 u20 20),(R u57 Z2080 57),(R u121 Z3036 121),(R Z957 u20 20)⟩⟩,⟨⟨(R u1 Z103 1),Z1393,Z2431,Z3408⟩,⟨(R u106 Z492 106),(R u37 (R u1 Z1677 1) 37),Z2686,Z3784⟩,⟨Z755,(R u101 Z1939 101),Z2906,(R Z4020 u20 20)⟩,⟨(R u85 Z1066 85),(R Z2221 u108 108),(R u121 Z3138 121),(R u85 Z1066 85)⟩⟩,⟨⟨(R u76 Z176 76),Z1501,(R Z2487 u108 108),Z3524⟩,⟨(R u76 Z543 76),(R u106 Z1758 106),Z2767,Z3829⟩,⟨Z793,Z2009,(R u57 Z2929 57),Z4077⟩,⟨(R u21 Z1130 21),Z2345,Z3209,(R u21 Z1130 21)⟩⟩,⟨⟨Z331,Z1546,Z2594,Z3616⟩,⟨Z618,Z1817,Z2803,Z3880⟩,⟨(R u85 (R u65 Z862 65) 85),Z2046,(R u121 Z2974 121),(R Z4166 u60 60)⟩,⟨Z1191,(R u106 Z2373 106),Z3262,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1282,Z2414,Z3318⟩,⟨(R u65 Z437 65),Z1599,(R (R Z2673 u20 20) u60 60),Z3730⟩,⟨Z703,(R u101 (R Z1904 u69 69) 101),Z2859,Z3979⟩,⟨Z983,(R (R u106 (R Z2166 u105 105) 106) u108 108),(R u121 Z3041 121),Z983⟩⟩,⟨⟨(R u65 Z117 65),(R u92 (R u76 Z1436 76) 92),Z2435,Z3447⟩,⟨(R u106 (R u76 Z501 76) 106),(R u101 (R u65 Z1704 65) 101),Z2692,Z3793⟩,⟨Z768,(R u37 Z1972 37),Z2910,(R Z4025 u20 20)⟩,⟨(R u21 Z1077 21),Z2276,Z3158,(R u21 Z1077 21)⟩⟩,⟨⟨(R u76 Z182 76),Z1511,Z2541,Z3566⟩,⟨Z550,Z1787,Z2776,Z3835⟩,⟨Z807,Z2022,(R u121 Z2934 121),(R Z4111 u60 60)⟩,⟨(R u21 Z1142 21),Z2358,(R Z3233 u64 64),(R u21 Z1142 21)⟩⟩,⟨⟨Z344,Z1552,Z2619,Z3620⟩,⟨(R Z644 u5 5),Z1845,Z2814,Z3884⟩,⟨Z883,Z2050,(R u121 (R u106 Z2980 106) 121),Z883⟩,⟨Z1215,Z2382,Z3293,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1227,Z2388,Z3302⟩,⟨Z379,Z1559,Z2641,Z3665⟩,⟨Z654,(R Z1866 u108 108),Z2832,(R Z3915 u60 60)⟩,⟨Z925,Z2055,(R u57 Z3013 57),Z925⟩⟩,⟨⟨(R u65 Z70 65),(R Z1312 u28 28),Z2420,Z3327⟩,⟨(R Z455 u105 105),(R (R Z1628 u28 28) u64 64),Z2678,Z3762⟩,⟨Z722,Z1931,(R Z2884 u64 64),Z4008⟩,⟨Z1038,(R u44 Z2179 44),(R u57 Z3106 57),Z1038⟩⟩,⟨⟨(R u65 Z129 65),Z1470,Z2470,Z3489⟩,⟨Z529,(R u106 Z1749 106),(R u101 (R u85 Z2742 85) 101),Z3818⟩,⟨Z777,(R u101 Z1988 101),(R u57 Z2919 57),(R Z4030 u20 20)⟩,⟨(R u85 Z1106 85),(R u101 Z2316 101),(R Z3184 u64 64),(R u85 Z1106 85)⟩⟩,⟨⟨Z284,Z1516,Z2570,Z3574⟩,⟨Z558,Z1800,Z2793,Z3873⟩,⟨(R u76 Z816 76),Z2029,(R u121 Z2941 121),(R Z4151 u60 60)⟩,⟨(R u85 Z1159 85),(R u106 Z2366 106),Z3244,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z1239 57),Z2395,Z3307⟩,⟨Z403,Z1566,Z2645,Z3672⟩,⟨(R Z670 u69 69),(R u37 (R Z1888 u5 5) 37),Z2840,(R Z3958 u60 60)⟩,⟨Z936,Z2060,(R u121 Z3027 121),Z936⟩⟩,⟨⟨(R u1 Z89 1),(R Z1363 u28 28),Z2426,Z3341⟩,⟨(R (R Z481 u12 12) u42 42),(R (R Z1632 u28 28) u64 64),Z2683,Z3776⟩,⟨Z747,(R u101 Z1936 101),Z2889,(R Z4017 u20 20)⟩,⟨(R u85 Z1060 85),(R (R Z2218 u105 105) u108 108),(R u57 Z3118 57),(R u85 Z1060 85)⟩⟩,⟨⟨Z173,(R u85 Z1487 85),(R Z2484 u108 108),Z3517⟩,⟨(R Z534 u12 12),Z1754,Z2764,Z3825⟩,⟨Z785,(R u101 Z1998 101),(R u57 Z2925 57),(R Z4047 u60 60)⟩,⟨(R u85 Z1110 85),Z2339,Z3206,(R u85 Z1110 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1536,Z2590,Z3589⟩,⟨(R u92 (R u76 Z603 76) 92),Z1811,Z2797,Z3877⟩,⟨Z827,Z2043,(R u57 Z2953 57),Z4163⟩,⟨(R u85 Z1170 85),Z2370,Z3259,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z1251 57),Z2411,Z3315⟩,⟨(R u1 Z411 1),Z1595,Z2653,Z3726⟩,⟨Z689,(R u101 Z1894 101),Z2855,Z3971⟩,⟨(R Z959 u20 20),(R u106 Z2161 106),(R u121 Z3037 121),(R Z959 u20 20)⟩⟩,⟨⟨(R u1 Z104 1),(R u92 (R u76 Z1428 76) 92),Z2432,Z3412⟩,⟨(R u76 Z496 76),(R u37 (R u1 Z1678 1) 37),Z2687,Z3786⟩,⟨Z756,(R u101 Z1941 101),Z2907,(R Z4021 u20 20)⟩,⟨(R u85 Z1068 85),(R u44 Z2228 44),(R u121 Z3143 121),(R u85 Z1068 85)⟩⟩,⟨⟨(R u76 Z178 76),Z1503,(R u57 Z2490 57),Z3525⟩,⟨(R u76 Z545 76),Z1761,Z2768,Z3830⟩,⟨Z797,Z2011,(R u121 Z2930 121),(R Z4097 u60 60)⟩,⟨(R u21 Z1131 21),Z2349,Z3210,(R u21 Z1131 21)⟩⟩,⟨⟨Z332,Z1547,Z2615,Z3617⟩,⟨Z621,Z1818,Z2804,Z3881⟩,⟨(R u85 (R u65 Z868 65) 85),Z2047,(R u121 (R u106 Z2975 106) 121),Z4167⟩,⟨Z1196,(R u106 Z2374 106),Z3263,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1288,Z2415,Z3321⟩,⟨(R u65 Z440 65),Z1600,Z2674,Z3746⟩,⟨Z707,Z1905,Z2863,Z3980⟩,⟨Z984,(R (R u106 (R Z2167 u105 105) 106) u108 108),(R u92 Z3091 92),Z984⟩⟩,⟨⟨(R u65 Z118 65),(R u92 (R u76 Z1437 76) 92),(R u44 Z2440 44),Z3458⟩,⟨(R u106 Z503 106),Z1712,Z2696,Z3797⟩,⟨Z772,(R u37 Z1974 37),(R u57 Z2914 57),(R Z4026 u20 20)⟩,⟨(R u21 Z1083 21),(R u37 Z2291 37),(R Z3179 u64 64),(R u21 Z1083 21)⟩⟩,⟨⟨(R u76 Z184 76),Z1512,Z2560,Z3568⟩,⟨Z551,Z1796,Z2777,Z3854⟩,⟨(R u76 Z808 76),Z2024,(R u121 Z2935 121),(R Z4130 u60 60)⟩,⟨(R u21 Z1144 21),Z2359,(R Z3234 u64 64),(R u21 Z1144 21)⟩⟩,⟨⟨(R Z349 u69 69),Z1553,Z2626,Z3632⟩,⟨Z645,Z1848,Z2815,Z3885⟩,⟨Z901,Z2051,Z2999,Z901⟩,⟨Z1216,Z2383,Z3295,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1229,Z2389,Z3303⟩,⟨Z400,Z1560,Z2642,Z3666⟩,⟨Z657,(R Z1868 u108 108),Z2837,Z3940⟩,⟨Z927,Z2056,(R u57 Z3014 57),Z927⟩⟩,⟨⟨(R u65 Z71 65),(R Z1314 u28 28),Z2421,Z3328⟩,⟨Z459,(R (R Z1629 u28 28) u64 64),Z2679,Z3763⟩,⟨Z723,(R u101 Z1932 101),(R Z2885 u64 64),(R Z4011 u60 60)⟩,⟨(R u21 Z1044 21),Z2196,(R u57 Z3111 57),(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1475 85),Z2475,Z3491⟩,⟨Z530,Z1750,(R u101 (R u85 Z2745 85) 101),Z3820⟩,⟨Z779,(R u101 Z1995 101),(R u57 Z2920 57),(R (R Z4031 u20 20) u60 60)⟩,⟨(R u85 Z1107 85),(R Z2325 u105 105),Z3187,(R u85 Z1107 85)⟩⟩,⟨⟨Z287,Z1518,Z2579,Z3575⟩,⟨(R u92 (R u76 Z594 76) 92),Z1801,Z2794,Z3874⟩,⟨Z818,Z2030,(R u121 Z2943 121),(R Z4156 u60 60)⟩,⟨(R u85 Z1166 85),(R u106 Z2367 106),Z3245,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z1242 57),Z2400,Z3310⟩,⟨Z404,Z1571,Z2647,Z3716⟩,⟨Z671,(R u101 Z1889 101),Z2841,Z3959⟩,⟨Z954,Z2061,(R u121 Z3028 121),Z954⟩⟩,⟨⟨(R u1 Z99 1),(R Z1364 u28 28),Z2427,Z3351⟩,⟨(R u76 Z486 76),(R u37 (R u1 Z1666 1) 37),Z2684,Z3778⟩,⟨Z748,(R u101 Z1937 101),Z2893,(R Z4018 u20 20)⟩,⟨(R u85 Z1062 85),(R (R Z2219 u105 105) u108 108),(R u121 Z3132 121),(R u85 Z1062 85)⟩⟩,⟨⟨Z174,(R u85 Z1490 85),Z2485,Z3519⟩,⟨(R u76 Z539 76),(R u106 Z1755 106),Z2765,Z3826⟩,⟨Z787,(R u101 Z1999 101),(R u57 Z2926 57),(R Z4062 u60 60)⟩,⟨(R u85 Z1111 85),Z2343,Z3207,(R u85 Z1111 85)⟩⟩,⟨⟨Z308,Z1541,Z2591,Z3614⟩,⟨(R u92 (R u76 Z605 76) 92),Z1813,Z2798,Z3878⟩,⟨(R u21 (R u1 Z836 1) 21),Z2044,(R u57 Z2955 57),Z4164⟩,⟨(R u85 Z1171 85),Z2371,Z3260,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u121 Z1277 121),Z2412,Z3316⟩,⟨Z429,Z1597,Z2659,Z3727⟩,⟨Z695,(R u101 Z1895 101),Z2856,Z3977⟩,⟨Z969,(R (R u106 (R Z2164 u105 105) 106) u108 108),(R u121 Z3038 121),Z969⟩⟩,⟨⟨(R u65 Z115 65),(R u92 (R u76 Z1430 76) 92),Z2433,Z3427⟩,⟨(R u106 (R u76 Z498 76) 106),(R u101 (R u65 Z1692 65) 101),Z2689,Z3787⟩,⟨Z762,Z1958,Z2908,(R Z4022 u20 20)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R u44 (R (R Z2247 u12 12) u42 42) 44) u60 60),(R u121 Z3144 121),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z179,Z1504,(R u121 Z2516 121),Z3563⟩,⟨(R u76 Z547 76),Z1765,Z2770,Z3832⟩,⟨(R u76 Z804 76),Z2019,(R u121 Z2931 121),(R Z4098 u60 60)⟩,⟨(R u21 Z1133 21),Z2353,Z3211,(R u21 Z1133 21)⟩⟩,⟨⟨Z333,Z1548,Z2616,Z3618⟩,⟨Z622,(R u44 Z1829 44),Z2806,Z3882⟩,⟨(R u85 (R u65 Z873 65) 85),Z2048,(R u121 Z2977 121),(R u85 (R u65 Z873 65) 85)⟩,⟨Z1197,Z2375,Z3291,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z1309 u28 28),Z2416,Z3322⟩,⟨(R u65 Z443 65),Z1601,Z2675,Z3756⟩,⟨Z718,(R u37 Z1906 37),(R Z2880 u64 64),(R Z3981 u20 20)⟩,⟨Z985,Z2170,(R u92 Z3096 92),Z985⟩⟩,⟨⟨(R u65 Z126 65),(R u92 (R u76 Z1439 76) 92),(R u44 Z2448 44),Z3460⟩,⟨Z512,Z1724,(R u37 (R u21 Z2710 21) 37),Z3810⟩,⟨Z773,(R u101 Z1985 101),(R u57 Z2915 57),(R Z4027 u20 20)⟩,⟨(R u85 Z1103 85),(R u101 Z2304 101),(R Z3180 u64 64),(R u85 Z1103 85)⟩⟩,⟨⟨(R u76 Z185 76),Z1513,Z2562,Z3569⟩,⟨Z554,Z1797,Z2778,Z3861⟩,⟨(R u76 Z810 76),Z2025,(R u121 Z2936 121),Z4132⟩,⟨(R u85 Z1156 85),(R u106 Z2361 106),(R Z3235 u64 64),(R u85 Z1156 85)⟩⟩,⟨⟨(R Z352 u69 69),Z1554,Z2630,Z3645⟩,⟨Z648,Z1850,Z2823,Z3886⟩,⟨Z903,Z2052,(R u57 Z3010 57),Z903⟩,⟨Z1220,Z2385,Z3296,Z1220⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
