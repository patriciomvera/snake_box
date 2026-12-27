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
private def s2506472 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (lf 1417379) (lf 13758931085) (lf 9372022478413690945710)) (node (node (lf 87420906365063) (lf 123155906297886) (lf 87420906365063) (lf 87420906365063)) (lf 8855301943827497320616) (lf 794711) (lf 2023543)) (node (node (lf 118209782145159) (lf 15772057652) (lf 118209782145159) (lf 118209782145159)) (lf 139101174472891) (lf 140202699514015) (lf 141304358904033)) (node (node (lf 12953329823) (lf 139652339056726) (lf 12953329823) (lf 12953329823)) (lf 125907840344261) (lf 7584161865) (lf 3522871))) (node (node (node (lf 2483200005) (lf 3473791) (lf 2483200005) (lf 2483200005)) (lf 11879686309) (lf 16040845519) (lf 141303419347153)) (node (node (lf 1543675923) (lf 548899) (lf 1543675923) (lf 1543675923)) (lf 11363716799950764785700) (lf 1810525) (lf 16577650871)) (node (node (lf 102814874558611) (lf 139650191573046) (lf 102814874558611) (lf 102814874558611)) (lf 69823350956091) (lf 1153045214564941984) (lf 3260675)) (node (node (lf 417827) (lf 131956831289446) (lf 417827) (lf 417827)) (lf 118211393167559) (lf 1007723) (lf 3195211))) (node (node (node (lf 11208302727) (lf 15771762704) (lf 11208302727) (lf 11208302727)) (lf 3154436111) (lf 114912724066449) (lf 974931)) (node (node (lf 1220755) (lf 1925283) (lf 1220755) (lf 1220755)) (lf 12953510057) (lf 139103322218653) (lf 2072701)) (node (node (lf 121506840682651) (lf 14362894422) (lf 121506840682651) (lf 121506840682651)) (lf 140200686117039) (lf 128108474179749) (lf 3244315)) (node (lf 125905424130181) (lf 114912455598217) (lf 132507057823949) (lf 3318163))) (node (node (node (lf 110510650499205) (lf 125354795368476) (lf 110510650499205) (lf 110510650499205)) (lf 35737416605713) (lf 14765555860) (lf 2056371)) (node (node (lf 47832447049751) (lf 15436415078) (lf 47832447049751) (lf 47832447049751)) (lf 1548349) (lf 105784551419033653416149022) (lf 14093884496544902529086)) (node (node (lf 122608365592727) (lf 117661166649416) (lf 122608365592727) (lf 122608365592727)) (lf 1441187618913386528) (lf 131407143297191) (lf 3309867)) (node (lf 6715398561535624495238) (lf 1925327) (lf 69826572574767) (lf 3342701)))) (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (lf 1532079) (lf 5436465223) (lf 62129856913489)) (node (node (lf 113810124972175) (lf 15771877406) (lf 113810124972175) (lf 113810124972175)) (lf 3959857203) (lf 1794139) (lf 974903)) (node (node (lf 1237141) (lf 105565330604086) (lf 1237141) (lf 1237141)) (lf 139101174472885) (lf 1843297) (lf 141304224686273)) (node (node (lf 10805813393) (lf 15772418144) (lf 10805813393) (lf 10805813393)) (lf 15369609413) (lf 132506789404873) (lf 3375425))) (node (node (node (lf 11074084997) (lf 9663963152) (lf 11074084997) (lf 11074084997)) (lf 12684992677) (lf 1712209) (lf 9445818464107210014928)) (node (node (lf 10134659219) (lf 13422362659) (lf 10134659219) (lf 10134659219)) (lf 9002857884217955877012) (lf 68725718491165) (lf 8523849851)) (node (node (lf 120407194820755) (lf 117660629778496) (lf 120407194820755) (lf 120407194820755)) (lf 35738356146207) (lf 6913040483) (lf 3350935)) (node (node (lf 1466531) (lf 16108052592) (lf 1466531) (lf 1466531)) (lf 118210990497927) (lf 2056427) (lf 3342667))) (node (node (node (lf 13355835527) (lf 86871887822876) (lf 13355835527) (lf 13355835527)) (lf 91277957943850287122137102) (lf 132506252353737) (lf 1007667)) (node (node (lf 10537312389) (lf 16912769148) (lf 10537312389) (lf 10537312389)) (lf 1482921) (lf 139103053652125) (lf 14020088513050675347516)) (node (node (lf 8117414157133615939732) (lf 15302418532) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 140200551833759) (lf 8707908163813707907236) (lf 3522847)) (node (lf 1368103) (lf 8560226109437932765320) (lf 132507057627309) (lf 3391845))) (node (node (node (lf 11342585993) (lf 138548935098396) (lf 11342585993) (lf 11342585993)) (lf 11216124826914795126800) (lf 1761367) (lf 1024117)) (node (node (lf 12282159251) (lf 16912810108) (lf 12282159251) (lf 12282159251)) (lf 68723570860085) (lf 123710025162959) (lf 141304358887615)) (node (node (lf 8191210140627843072142) (lf 13422649416) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1597507) (lf 9076843046387410583718) (lf 3211569)) (node (lf 92919941079177) (lf 5436448837) (lf 110621361578709332567638062) (lf 3342703)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (lf 1053944579064430754) (lf 7449862223) (lf 13577312605488510992464)) (node (node (lf 927837190414786694) (lf 1376291) (lf 927837190414786694) (lf 927837190414786694)) (lf 12550840499) (lf 6376087579) (lf 7986798679)) (node (node (lf 10805747849) (lf 117659958689846) (lf 10805747849) (lf 10805747849)) (lf 139100905906333) (lf 6510321697) (lf 1157564759124213952)) (node (node (lf 123708011454621) (lf 126459138850916) (lf 123708011454621) (lf 123708011454621)) (lf 1630279) (lf 132506789388457) (lf 3522881))) (node (node (node (lf 11074183301) (lf 100065222246416) (lf 11074183301) (lf 11074183301)) (lf 15906349229) (lf 62127843385361) (lf 9445818464106941382832)) (node (node (lf 12013723795) (lf 15033172003) (lf 12013723795) (lf 12013723795)) (lf 11437512784544503578646) (lf 123709890977949) (lf 8523833403)) (node (node (lf 981886983818403986) (lf 12885778496) (lf 981886983818403986) (lf 981886983818403986)) (lf 69823216705591) (lf 59930162520101) (lf 3547567)) (node (node (lf 55528894275589) (lf 17047576702) (lf 55528894275589) (lf 55528894275589)) (lf 127008023044231) (lf 62129722662957) (lf 3424599))) (node (node (node (lf 7305658333200028598407) (lf 98966515908636) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11745419407) (lf 8855446076609906966728) (lf 2023669)) (node (node (lf 1482901) (lf 12215189558) (lf 1482901) (lf 1482901)) (lf 94905178124558541550665754) (lf 69825498701911) (lf 9445872513900345131228)) (node (node (lf 52229017165851) (lf 1925187) (lf 52229017165851) (lf 52229017165851)) (lf 9371810785588751548574) (lf 1892455) (lf 3326245)) (node (lf 10847144907794593103878) (lf 630851) (lf 8855504637150434525356) (lf 3359079))) (node (node (node (lf 7379454313395251101828) (lf 11275583518) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 132504104607919) (lf 103367511432038389123694614) (lf 8389566517)) (node (node (lf 14429708439) (lf 12080144436) (lf 14429708439) (lf 14429708439)) (lf 68723839311925) (lf 123710025097375) (lf 9445881521099734106302)) (node (node (lf 35736342749201) (lf 139651399532616) (lf 35736342749201) (lf 35736342749201)) (lf 811075) (lf 62129454243941) (lf 3473717)) (node (lf 11342749833) (lf 7315497029) (lf 140203907735759) (lf 3457393)))) (node (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (lf 7315267629) (lf 14027448463) (lf 141303419363565)) (node (node (lf 7674638256168252850316) (lf 12214255651) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550824083) (lf 16846151899) (lf 17114783959)) (node (node (lf 10404369013426366930962) (lf 12214689846) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 9298023808193998979228) (lf 141302345474257) (lf 3187075)) (node (node (lf 8265006124671624773776) (lf 138553766936676) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 56630687948871) (lf 1925227) (lf 3162439))) (node (node (node (lf 2617434119) (lf 109960827043856) (lf 2617434119) (lf 2617434119)) (lf 4228259887) (lf 132506252353743) (lf 958563)) (node (node (lf 29139004465171) (lf 15435874339) (lf 29139004465171) (lf 29139004465171)) (lf 12819292311) (lf 16980386013) (lf 17114816731)) (node (node (lf 51131384602653) (lf 139650862661696) (lf 51131384602653) (lf 51131384602653)) (lf 69823216672799) (lf 107598678076773038304280612) (lf 3195157)) (node (lf 95119098552453) (lf 1646665) (lf 68726792429613) (lf 3211609))) (node (node (node (lf 11342520455) (lf 13087506460) (lf 11342520455) (lf 11342520455)) (lf 16040452239) (lf 12470404365078690807826) (lf 2056439)) (node (node (lf 1237015) (lf 13423149128) (lf 1237015) (lf 1237015)) (lf 12819325083) (lf 69825364451359) (lf 9335178535360133824700)) (node (node (lf 86441664369572614550765582) (lf 16912449603) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 11806208975238779502624) (lf 108203214755541699262988326) (lf 3309863)) (node (lf 127005875314855) (lf 1679555) (lf 69826572574823) (lf 3539303))) (node (node (node (lf 112709673787525) (lf 10603749406) (lf 112709673787525) (lf 112709673787525)) (lf 132504104607917) (lf 122060220711062) (lf 16980549813)) (node (node (lf 118208171532435) (lf 123157382692916) (lf 118208171532435) (lf 118208171532435)) (lf 68723570810925) (lf 140202699612319) (lf 9408965512754617893054)) (node (node (lf 53330676293649) (lf 14362173526) (lf 53330676293649) (lf 53330676293649)) (lf 1613893) (lf 7047274569) (lf 3408183)) (node (lf 368675) (lf 15906513101) (lf 140203773452463) (lf 3252619))))) (node (node (node (node (node (lf 286725) (lf 3473785) (lf 286725) (lf 286725)) (lf 1532077) (lf 15906611405) (lf 1974385)) (node (node (lf 96216999387271) (lf 125354929586206) (lf 96216999387271) (lf 96216999387271)) (lf 8855301943827497320592) (lf 712777) (lf 1040503)) (node (node (lf 7896026205551422750854) (lf 131953475846196) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 103916399665309) (lf 8265145767599913156766) (lf 141304358904001)) (node (node (lf 15100813471) (lf 125359358771296) (lf 15100813471) (lf 15100813471)) (lf 15369576645) (lf 132506789404901) (lf 3522875))) (node (node (node (lf 4630683653) (lf 3506559) (lf 4630683653) (lf 4630683653)) (lf 12685025453) (lf 14966972559) (lf 141303419347121)) (node (node (lf 5570207763) (lf 1597475) (lf 5570207763) (lf 5570207763)) (lf 11363716799950764785684) (lf 68725987057755) (lf 974953)) (node (node (lf 120407060603027) (lf 12885450816) (lf 120407060603027) (lf 120407060603027)) (lf 35738356211759) (lf 9445746397716005126304) (lf 3293443)) (node (node (lf 811043) (lf 138553901154406) (lf 811043) (lf 811043)) (lf 127007486189767) (lf 1941739) (lf 3244363))) (node (node (node (lf 13355786375) (lf 131951059927056) (lf 13355786375) (lf 13355786375)) (lf 7449468967) (lf 132506252353741) (lf 974899)) (node (node (lf 99516339626131) (lf 16107044899) (lf 99516339626131) (lf 99516339626131)) (lf 1581239) (lf 16980353229) (lf 68727732019293)) (node (node (lf 103914654638229) (lf 15033172035) (lf 103914654638229) (lf 103914654638229)) (lf 140200551866551) (lf 130307497435301) (lf 3293467)) (node (lf 125906229502117) (lf 128106595131529) (lf 132507057823917) (lf 3490145))) (node (node (node (lf 11342520453) (lf 126454307012636) (lf 11342520453) (lf 11342520453)) (lf 62126769446957) (lf 16376365204) (lf 1859763)) (node (node (lf 47832446984199) (lf 1376363) (lf 47832446984199) (lf 47832446984199)) (lf 35738222026805) (lf 123710025195735) (lf 14093884496544902398014)) (node (node (lf 7010483411371519295630) (lf 123158724870216) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 12953575585) (lf 9076870068535266394310) (lf 3326251)) (node (lf 8486285992611741450374) (lf 1794243) (lf 69826438291535) (lf 3211631)))) (node (node (node (node (lf 9518817198302440767492) (lf 3219847) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925295) (lf 6376005711) (lf 62129856913457)) (node (node (lf 96217938911367) (lf 131951999451166) (lf 96217938911367) (lf 96217938911367)) (lf 3557187603) (lf 6376104027) (lf 8523800679)) (node (node (lf 10805764233) (lf 12214362166) (lf 10805764233) (lf 10805764233)) (lf 106115557073053) (lf 6510338141) (lf 141304224555201)) (node (node (lf 12953329821) (lf 131956428636256) (lf 12953329821) (lf 12953329821)) (lf 13758931077) (lf 132506789404841) (lf 3408193))) (node (node (node (lf 13221568645) (lf 10939924496) (lf 13221568645) (lf 13221568645)) (lf 11611185293) (lf 53331750412305) (lf 9445818464107210014896)) (node (node (lf 10403094675) (lf 13423108168) (lf 10403094675) (lf 10403094675)) (lf 1499191) (lf 12839366271999406604316) (lf 8389615707)) (node (node (lf 837756402579759250) (lf 123158187999296) (lf 837756402579759250) (lf 837756402579759250)) (lf 69823350956079) (lf 15504023779) (lf 3416479)) (node (node (lf 1859747) (lf 16912449643) (lf 1859747) (lf 1859747)) (lf 127007083520135) (lf 1941613) (lf 3227987))) (node (node (node (lf 11208417415) (lf 10469269532) (lf 11208417415) (lf 11208417415)) (lf 11879702695) (lf 123709085524113) (lf 811059)) (node (node (lf 12147990677) (lf 17046683683) (lf 12147990677) (lf 12147990677)) (lf 1581225) (lf 9298167940976811278492) (lf 14020088513050675216444)) (node (node (lf 8117414155484147122316) (lf 15435874371) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 140200551768223) (lf 9003056068993060733092) (lf 3178789)) (node (lf 56628540203047) (lf 1044945627757707400) (lf 139104127590605) (lf 3424613))) (node (node (node (lf 13490069641) (lf 139648446742556) (lf 13490069641) (lf 13490069641)) (lf 97318524493969) (lf 5839151127) (lf 958565)) (node (node (lf 14429642899) (lf 17047027838) (lf 14429642899) (lf 14429642899)) (lf 68723570860061) (lf 140202833862871) (lf 141304358756543)) (node (node (lf 1318945) (lf 15772221512) (lf 1318945) (lf 1318945)) (lf 565315) (lf 9076870068535266164902) (lf 3375413)) (node (lf 11879653543) (lf 6241787981) (lf 140203907735783) (lf 3375473)))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 14027448519) (lf 13577312605488510992432)) (node (node (lf 927837191354310790) (lf 1376419) (lf 927837191354310790) (lf 927837191354310790)) (lf 12148170899) (lf 14967087323) (lf 7986798647)) (node (node (lf 1319061) (lf 123157516910646) (lf 1319061) (lf 1319061)) (lf 7084401006900703232156) (lf 12986944728738600452128) (lf 1157564758318907584)) (node (node (lf 15100813457) (lf 15301697636) (lf 15100813457) (lf 15100813457)) (lf 56630151028807) (lf 128108474212521) (lf 3547567))) (node (node (node (lf 13221666949) (lf 105562780467216) (lf 13221666949) (lf 13221666949)) (lf 15906218125) (lf 123709085573321) (lf 9445818463007429755056)) (node (node (lf 12013756563) (lf 15033720928) (lf 12013756563) (lf 12013756563)) (lf 11437512780695877238806) (lf 16980353243) (lf 17114833147)) (node (node (lf 981886983952621714) (lf 15772155968) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823216705567) (lf 59930430971941) (lf 3383707)) (node (node (lf 10773132750418740527108) (lf 138554572243056) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 7896134315035445444742) (lf 68727060930637) (lf 3490135))) (node (node (node (lf 9731907719) (lf 100066027552796) (lf 9731907719) (lf 9731907719)) (lf 16040452263) (lf 8855378520966094717072) (lf 2056437)) (node (node (lf 10537312389) (lf 12886278208) (lf 10537312389) (lf 10537312389)) (lf 12819341499) (lf 53332689936415) (lf 9445872513900345131196)) (node (node (lf 86440483642843358226989070) (lf 1925315) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 9371810785588751483038) (lf 61029942616103) (lf 3162407)) (node (lf 96218610196615) (lf 647235) (lf 9298240007368015970476) (lf 3408231))) (node (node (node (lf 15944059559941) (lf 98966650126366) (lf 15944059559941) (lf 15944059559941)) (lf 97318390276241) (lf 122609976533143) (lf 7852564533)) (node (node (lf 12282159239) (lf 13087703092) (lf 12282159239) (lf 12282159239)) (lf 68723839311917) (lf 140202833862815) (lf 9445881521099733975230)) (node (node (lf 53330676293663) (lf 123159664394326) (lf 53330676293663) (lf 53330676293663)) (lf 1614019) (lf 7047274597) (lf 3506485)) (node (lf 15637749925) (lf 7315628109) (lf 140203907735727) (lf 3482023)))) (node (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (lf 4094009381) (lf 14966972615) (lf 132507192107217)) (node (node (lf 7674638256168252850312) (lf 12215148598) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 6863008549520194945170) (lf 14967070875) (lf 17114783927)) (node (node (lf 87421711769747) (lf 15772074038) (lf 87421711769747) (lf 87421711769747)) (lf 1564735) (lf 141302345474209) (lf 3195139)) (node (node (lf 1335331) (lf 139653278580836) (lf 1335331) (lf 1335331)) (lf 56630151012359) (lf 893035) (lf 3211591))) (node (node (node (lf 4764917767) (lf 117657408552976) (lf 4764917767) (lf 4764917767)) (lf 3288719375) (lf 123709085573265) (lf 958515)) (node (node (lf 29139004465157) (lf 15436374118) (lf 29139004465157) (lf 29139004465157)) (lf 16577388695) (lf 15101304989) (lf 17114816699)) (node (node (lf 85835946946058649289785356) (lf 13422362691) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 69823216607263) (lf 107598678058756990325784612) (lf 3293461)) (node (lf 125905692598437) (lf 114912455614661) (lf 110016382146554406048989228) (lf 3178845))) (node (node (node (lf 13490004103) (lf 109961632350236) (lf 13490004103) (lf 13490004103)) (lf 1450033) (lf 16443482309) (lf 2023651)) (node (node (lf 30238650327059) (lf 14362673238) (lf 30238650327059) (lf 30238650327059)) (lf 12550824091) (lf 69825364418639) (lf 9445872510601273245884)) (node (node (lf 105014166282391) (lf 16913031292) (lf 105014166282391) (lf 105014166282391)) (lf 1441187619047702576) (lf 108203214782563297027211302) (lf 3162411)) (node (lf 127004935774343) (lf 1794253) (lf 62129856897103) (lf 3178861))) (node (node (node (lf 918828891648401540) (lf 13087522846) (lf 918828891648401540) (lf 918828891648401540)) (lf 132504104607913) (lf 135254830145686) (lf 2007269)) (node (node (lf 118209782145171) (lf 125356405981236) (lf 118209782145171) (lf 118209782145171)) (lf 68723570810909) (lf 140202699579599) (lf 141304359002353)) (node (node (lf 10805829789) (lf 15772336214) (lf 10805829789) (lf 10805829789)) (lf 55530505183301) (lf 7584161893) (lf 3424567)) (node (lf 483373) (lf 14027432077) (lf 9372026984762366017742) (lf 3375481))))) (node (node (node (node (node (lf 155655) (lf 3506553) (lf 155655) (lf 155655)) (lf 1925293) (lf 15906480269) (lf 62129856946281)) (node (node (lf 113809185431687) (lf 126454441230366) (lf 113809185431687) (lf 113809185431687)) (lf 1466419) (lf 794697) (lf 974951)) (node (node (lf 10805764245) (lf 138550545711156) (lf 10805764245) (lf 10805764245)) (lf 139100906021045) (lf 9371954918371161129118) (lf 141304358772929)) (node (node (lf 123705863954577) (lf 126458870415456) (lf 123705863954577) (lf 123705863954577)) (lf 13490495621) (lf 128108608659657) (lf 3211583))) (node (node (node (lf 4630814725) (lf 3539327) (lf 4630814725) (lf 4630814725)) (lf 11879686285) (lf 16040714383) (lf 141303419314353)) (node (node (lf 5570224147) (lf 1335363) (lf 5570224147) (lf 5570224147)) (lf 11363716796102272647188) (lf 68725718605853) (lf 206716105818216)) (node (node (lf 120409073885339) (lf 13087801408) (lf 120409073885339) (lf 120409073885339)) (lf 35738356211743) (lf 1153045214564843680) (lf 3318163)) (node (node (lf 1351843) (lf 139653412798566) (lf 1351843) (lf 1351843)) (lf 113812943986823) (lf 1958123) (lf 3260747))) (node (node (node (lf 10134610055) (lf 138548129792016) (lf 10134610055) (lf 10134610055)) (lf 4228243471) (lf 123709085556881) (lf 1007715)) (node (node (lf 10537312403) (lf 16107462768) (lf 10537312403) (lf 10537312403)) (lf 1499305) (lf 14832738461) (lf 68727329366109)) (node (node (lf 6936696433977169445004) (lf 15033983072) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 140200551866527) (lf 9003074085041039229124) (lf 3490077)) (node (lf 6641602578041397330052) (lf 1044949476249747652) (lf 139104396091597) (lf 3514795))) (node (node (node (lf 13490004101) (lf 15771861020) (lf 13490004101) (lf 13490004101)) (lf 62126769446929) (lf 16376168596) (lf 1126035163149254834)) (node (node (lf 10256777031044682629126) (lf 1925288) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 68723839311931) (lf 140202833862875) (lf 14093884496544365527102)) (node (node (lf 8191075032088930599054) (lf 125357748158536) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 17248559295) (lf 9076870068535266394278) (lf 3457327)) (node (lf 8486322024707295297670) (lf 1053962173398220994) (lf 69826438291503) (lf 3244399)))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 1106053) (lf 1106053)) (lf 1532067) (lf 7449747535) (lf 62129722695729)) (node (node (lf 113810124955783) (lf 138549069316126) (lf 113810124955783) (lf 113810124955783)) (lf 3959873587) (lf 6241869907) (lf 8523800663)) (node (node (lf 1319063) (lf 13087719478) (lf 1319063) (lf 1319063)) (lf 139101174472877) (lf 53332690051105) (lf 141303419248833)) (node (node (lf 15100813469) (lf 138553498501216) (lf 15100813469) (lf 15100813469)) (lf 15369543813) (lf 128108608430249) (lf 3440961))) (node (node (node (lf 11074117765) (lf 11275468816) (lf 11074117765) (lf 11074117765)) (lf 15906218149) (lf 53331750395921) (lf 8892402629997261095088)) (node (node (lf 12013707411) (lf 14362001443) (lf 12013707411) (lf 12013707411)) (lf 11437260579116744491030) (lf 15101305051) (lf 8389615675)) (node (node (lf 981871590655615122) (lf 125357211287616) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823350956063) (lf 8634112179769926238370) (lf 3449251)) (node (node (lf 1351717) (lf 16913358972) (lf 1351717) (lf 1351717)) (lf 127008023109831) (lf 68727060930661) (lf 3277139))) (node (node (node (lf 13355901063) (lf 10940022812) (lf 13355901063) (lf 13355901063)) (lf 12819243183) (lf 132505178546321) (lf 679987)) (node (node (lf 1286293) (lf 17046986878) (lf 1286293) (lf 1286293)) (lf 105565331554472) (lf 1826911) (lf 14020088513050138345532)) (node (node (lf 8117414157133615890572) (lf 15436636262) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 7084410014100092207262) (lf 9003074083391570215076) (lf 3227941)) (node (lf 56628540137479) (lf 1044949476249747592) (lf 139104127590573) (lf 3457381))) (node (node (node (lf 110512261177481) (lf 10603487262) (lf 110512261177481) (lf 110512261177481)) (lf 132503030849705) (lf 6376054855) (lf 958517)) (node (node (lf 10671546503) (lf 100067638165556) (lf 10671546503) (lf 10671546503)) (lf 35738221977645) (lf 123710025162911) (lf 140203773386943)) (node (node (lf 35736342749213) (lf 131954818023496) (lf 35736342749213) (lf 35736342749213)) (lf 581699) (lf 9076870067985174806694) (lf 3391797)) (node (lf 11342766217) (lf 7315529805) (lf 132507192058063) (lf 3408241)))) (node (node (node (node (lf 1335431) (lf 3506557) (lf 1335431) (lf 1335431)) (lf 3288703013) (lf 14966989007) (lf 13577312605488242360368)) (node (node (lf 6493974569610265067656) (lf 12080021539) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12550856883) (lf 16846135515) (lf 7986667575)) (node (node (lf 87970997764232) (lf 125356540198966) (lf 87970997764232) (lf 87970997764232)) (lf 9298023808194401697964) (lf 141302345490653) (lf 1157563658807279808)) (node (node (lf 15101075617) (lf 15772450916) (lf 15101075617) (lf 15101075617)) (lf 56630687899719) (lf 132506789159081) (lf 3178821))) (node (node (node (lf 13221798021) (lf 9664225296) (lf 13221798021) (lf 13221798021)) (lf 1433647) (lf 132505178595529) (lf 974965)) (node (node (lf 801725406134829203) (lf 15301640227) (lf 801725406134829203) (lf 801725406134829203)) (lf 11437512784544503480342) (lf 14832853149) (lf 16980599003)) (node (node (lf 1286173) (lf 131954281152576) (lf 1286173) (lf 1286173)) (lf 34638307647519) (lf 59930162274341) (lf 3490067)) (node (node (lf 10773348923200854310916) (lf 139654083887216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 8486430125394151096454) (lf 68727060930605) (lf 3539287))) (node (node (node (lf 92918464454791) (lf 105563585773596) (lf 92918464454791) (lf 92918464454791)) (lf 12819226767) (lf 8855446076609906966672) (lf 2007267)) (node (node (lf 12147990677) (lf 1376323) (lf 12147990677) (lf 12147990677)) (lf 12685107379) (lf 69825498701855) (lf 9445872513900345000124)) (node (node (lf 86441664369572614550798358) (lf 16107044931) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 9371810785588483047582) (lf 108203214782563847118798918) (lf 3211559)) (node (lf 127005338443943) (lf 12175328519692063703106) (lf 9298226494919463764140) (lf 3424615))) (node (node (node (lf 42333143965709) (lf 100066161770526) (lf 42333143965709) (lf 42333143965709)) (lf 132503030833321) (lf 135804653068439) (lf 16980549861)) (node (node (lf 14429642887) (lf 109963242962996) (lf 14429642887) (lf 14429642887)) (lf 68723839311901) (lf 140202699612375) (lf 9445881521099197104318)) (node (node (lf 35736342732817) (lf 125358687682646) (lf 35736342732817) (lf 35736342732817)) (lf 1630403) (lf 7584161895) (lf 3522869)) (node (lf 15637815465) (lf 14027432133) (lf 132507191861423) (lf 3359091)))) (node (node (node (node (lf 873787397950718084) (lf 3408255) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315234853) (lf 16040714439) (lf 141303419363537)) (node (node (lf 7674638256168252833928) (lf 12885426211) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1482805) (lf 16846119067) (lf 16577781975)) (node (node (lf 102815008792731) (lf 131953610063926) (lf 102815008792731) (lf 102815008792731)) (lf 35738356244535) (lf 1153045214564942032) (lf 3227907)) (node (node (lf 303139) (lf 15435915366) (lf 303139) (lf 303139)) (lf 56630687883271) (lf 909419) (lf 3293511))) (node (node (node (lf 4765048839) (lf 123154966773776) (lf 4765048839) (lf 4765048839)) (lf 7449485359) (lf 123709085556937) (lf 1007735)) (node (node (lf 1243008891726479364) (lf 1925155) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 9076653868811560468630) (lf 139103322218701) (lf 16846119099)) (node (node (lf 85837127663781805736280076) (lf 13423370312) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 96114251527134608856825886) (lf 125909316706469) (lf 3277079)) (node (lf 99517145063557) (lf 128106595147973) (lf 110016824881924623630434348) (lf 3244381))) (node (node (node (lf 110512261111943) (lf 117658213859356) (lf 110512261111943) (lf 110512261111943)) (lf 35737416622097) (lf 14832672917) (lf 2023603)) (node (node (lf 47832446984211) (lf 15033761888) (lf 47832446984211) (lf 47832446984211)) (lf 16845856923) (lf 69825364418591) (lf 2089087)) (node (node (lf 105014031999119) (lf 17046683715) (lf 105014031999119) (lf 105014031999119)) (lf 1441187619047702560) (lf 135805726957799) (lf 3195179)) (node (lf 127005875364007) (lf 1695939) (lf 62129856897071) (lf 3244397))) (node (node (node (lf 918828892453707908) (lf 109961766567966) (lf 918828892453707908) (lf 918828892453707908)) (lf 132503030800529) (lf 135254360244374) (lf 16443547829)) (node (node (lf 118208171532423) (lf 126455917625396) (lf 118208171532423) (lf 118208171532423)) (lf 68723570745373) (lf 122609976598687) (lf 141304359002337)) (node (node (lf 123705863954589) (lf 131955757547606) (lf 123705863954589) (lf 123705863954589)) (lf 11953832472922519257092) (lf 62129454227529) (lf 3473719)) (node (lf 10994736881380318609442) (lf 14832738501) (lf 8855513644349823500462) (lf 3408249))))) (node (node (node (node (node (lf 286727) (lf 3539321) (lf 286727) (lf 286727)) (lf 1433763) (lf 1695823) (lf 62129856946225)) (node (node (lf 96217938927759) (lf 10604077086) (lf 96217938927759) (lf 96217938927759)) (lf 3691421747) (lf 189122443133000) (lf 974935)) (node (node (lf 10134659209) (lf 139650057355316) (lf 10134659209) (lf 10134659209)) (lf 139100906021021) (lf 9371950412022486253726) (lf 141304224686305)) (node (node (lf 123708011454623) (lf 15033262176) (lf 123708011454623) (lf 123708011454623)) (lf 125907571875973) (lf 128108608659625) (lf 3350935))) (node (node (node (lf 10000343173) (lf 86871082516496) (lf 10000343173) (lf 10000343173)) (lf 15906250925) (lf 8781650092566125265038) (lf 132506789224625)) (node (node (lf 82814444134824463330082835) (lf 1597603) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11363716799950764670996) (lf 68725987057693) (lf 2056315)) (node (node (lf 102815008776339) (lf 109964048269376) (lf 102815008776339) (lf 102815008776339)) (lf 69823350956087) (lf 1153045214430625952) (lf 3326211)) (node (node (lf 1368227) (lf 16107044971) (lf 1368227) (lf 1368227)) (lf 127008023060679) (lf 1925347) (lf 3293515))) (node (node (node (lf 11208351879) (lf 139647641436176) (lf 11208351879) (lf 11208351879)) (lf 7449600047) (lf 132505178579089) (lf 1007699)) (node (node (lf 12147925139) (lf 16912449571) (lf 12147925139) (lf 12147925139)) (lf 1581237) (lf 16980353181) (lf 14020088513050675347548)) (node (node (lf 8117288054694580748428) (lf 15301640259) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 140200551833775) (lf 9003074085041039229092) (lf 3522845)) (node (lf 8412526040113556504708) (lf 936859236700815496) (lf 139104396091565) (lf 3375461))) (node (node (node (lf 110512261111941) (lf 131951865233436) (lf 110512261111941) (lf 110512261111941)) (lf 11215908654132681342992) (lf 134155184144532) (lf 2007157)) (node (node (lf 10671546515) (lf 16107503728) (lf 10671546515) (lf 10671546515)) (lf 33539064504349) (lf 123710025195679) (lf 14093884494345342271550)) (node (node (lf 8191210140627843104918) (lf 126457259802696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 17248559281) (lf 8781695141208057757862) (lf 3178801)) (node (lf 11342766245) (lf 1679437) (lf 110620845065368920025317422) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (lf 1925307) (lf 7449731143) (lf 62129722499121)) (node (node (lf 113811198828687) (lf 139648580960286) (lf 113811198828687) (lf 113811198828687)) (lf 3691405331) (lf 6376087635) (lf 8523800631)) (node (node (lf 1237129) (lf 109963377180726) (lf 1237129) (lf 1237129)) (lf 139101174472861) (lf 6510338081) (lf 1157564759124345024)) (node (node (lf 123705863938193) (lf 139653010145376) (lf 123705863938193) (lf 123705863938193)) (lf 8412634141899923931268) (lf 132506789388489) (lf 3506497))) (node (node (node (lf 13221601413) (lf 98965710602256) (lf 13221601413) (lf 13221601413)) (lf 12684992653) (lf 62127843418129) (lf 9445818464107209818288)) (node (node (lf 10403111059) (lf 14362632278) (lf 10403111059) (lf 10403111059)) (lf 11437512784544503578662) (lf 139103322218715) (lf 8523833435)) (node (node (lf 981886983952629915) (lf 126456722931776) (lf 981886983952629915) (lf 981886983952629915)) (lf 34638576148511) (lf 1876069) (lf 3514795)) (node (node (lf 55528894341157) (lf 17046683755) (lf 55528894341157) (lf 55528894341157)) (lf 118211393151111) (lf 62129722662989) (lf 3359063))) (node (node (node (lf 13356032135) (lf 11275567132) (lf 13356032135) (lf 13356032135)) (lf 12819226791) (lf 132506252353681) (lf 111830139851395718072385586)) (node (node (lf 1220741) (lf 12080971828) (lf 1220741) (lf 1220741)) (lf 4228358203) (lf 69825498701915) (lf 14020088509751603462204)) (node (node (lf 1302559) (lf 876611) (lf 1302559) (lf 1302559)) (lf 9371810785588751548590) (lf 9003074085041038983332) (lf 3309861)) (node (lf 10846928735012479320070) (lf 1044949476249731208) (lf 130307497500845) (lf 3539301))) (node (node (node (lf 13490266249) (lf 10940039198) (lf 13490266249) (lf 13490266249)) (lf 106114751783057) (lf 6376054807) (lf 8389566565)) (node (node (lf 12282224791) (lf 105565196386356) (lf 12282224791) (lf 12282224791)) (lf 35738221977629) (lf 140202833862863) (lf 9445881521099734106334)) (node (node (lf 53328528793629) (lf 138551887888456) (lf 53328528793629) (lf 53328528793629)) (lf 680003) (lf 1908841) (lf 3424565)) (node (lf 11879653541) (lf 6241755205) (lf 132507192058031) (lf 3441009)))) (node (node (node (node (lf 1597575) (lf 3539325) (lf 1597575) (lf 1597575)) (lf 4094042157) (lf 16040730831) (lf 13577312604388730732592)) (node (node (lf 7674566190327676371080) (lf 12080930868) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12282388627) (lf 14832853147) (lf 17114783975)) (node (node (lf 1269787) (lf 126456051843126) (lf 1269787) (lf 1269787)) (lf 9298023808194401697948) (lf 141302345490593) (lf 3162371)) (node (node (lf 123708011454609) (lf 131956697071716) (lf 123708011454609) (lf 123708011454609)) (lf 56629748359175) (lf 1080992019110461608) (lf 3293509))) (node (node (node (lf 1105927) (lf 13087408144) (lf 1105927) (lf 1105927)) (lf 3288719399) (lf 114912858284177) (lf 1007733)) (node (node (lf 1220629) (lf 15302156388) (lf 1220629) (lf 1220629)) (lf 12819292327) (lf 15101305037) (lf 16980598971)) (node (node (lf 51129505521685) (lf 138551351017536) (lf 51129505521685) (lf 51129505521685)) (lf 69823216672815) (lf 107598678076773038304280644) (lf 3178773)) (node (node (lf 99517413531813) (lf 139654889193596) (lf 99517413531813) (lf 99517413531813)) (lf 8486466157489704943750) (lf 68726792429645) (lf 3178841))) (node (node (node (lf 110510650499207) (lf 10469531676) (lf 110510650499207) (lf 110510650499207)) (lf 16040583343) (lf 5839151123) (lf 2007219)) (node (node (lf 12147925125) (lf 1597608) (lf 12147925125) (lf 12147925125)) (lf 12685107355) (lf 69825364451415) (lf 9445872513899808129212)) (node (node (lf 86441664369572614550798350) (lf 16107724912) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1581121) (lf 108203214782563847118798886) (lf 3227943)) (node (lf 100616656707719) (lf 1695949) (lf 1957999) (lf 3457383))) (node (node (node (lf 86321394720901) (lf 105563719991326) (lf 86321394720901) (lf 86321394720901)) (lf 106114751766673) (lf 135254830145734) (lf 2072821)) (node (node (lf 14429905047) (lf 117659824472116) (lf 14429905047) (lf 14429905047)) (lf 33538661785629) (lf 122610245099679) (lf 9445881518900173848766)) (node (node (lf 53330676293661) (lf 126458199326806) (lf 53330676293661) (lf 53330676293661)) (lf 1859779) (lf 62129454243913) (lf 3359031)) (node (lf 8560081976655523119240) (lf 14832771277) (lf 140203773452495) (lf 3391859)))) (node (node (node (node (lf 1089541) (lf 3441023) (lf 1089541) (lf 1089541)) (lf 7315365933) (lf 13893165199) (lf 141303419347177)) (node (node (lf 1204243) (lf 12886237248) (lf 1204243) (lf 1204243)) (lf 11363464594523139899412) (lf 1126021967399051418) (lf 16577781943)) (node (node (lf 120407194837147) (lf 138550679928886) (lf 120407194837147) (lf 120407194837147)) (lf 35738356244511) (lf 1013431976714698912) (lf 3252619)) (node (node (lf 319523) (lf 15772467302) (lf 319523) (lf 319523)) (lf 98530627489893313900199942) (lf 876643) (lf 3162443))) (node (node (node (lf 10134560903) (lf 125353990062096) (lf 10134560903) (lf 10134560903)) (lf 4228243495) (lf 132505178579145) (lf 974947)) (node (node (lf 10537312403) (lf 1335403) (lf 10537312403) (lf 10537312403)) (lf 1499317) (lf 123709890863261) (lf 9372081034554964132026)) (node (node (lf 88521223397525) (lf 14362001475) (lf 88521223397525) (lf 88521223397525)) (lf 140200686117051) (lf 130307766132933) (lf 3293463)) (node (lf 125906229469349) (lf 110514274869385) (lf 139104396091621) (lf 3211615))) (node (node (node (lf 9731907717) (lf 123155772080156) (lf 9731907717) (lf 9731907717)) (lf 62126769446959) (lf 16376365252) (lf 2056419)) (node (node (lf 30238650327047) (lf 15302197348) (lf 30238650327047) (lf 30238650327047)) (lf 9224227824150620029082) (lf 69825364353055) (lf 14093884496544902529118)) (node (node (lf 122606218043535) (lf 17047249022) (lf 122606218043535) (lf 122606218043535)) (lf 1441187619047604256) (lf 131407277777095) (lf 3244331)) (node (lf 127005875298439) (lf 1794255) (lf 69826572574799) (lf 3260781))) (node (node (node (lf 17043571204103) (lf 117658348077086) (lf 17043571204103) (lf 17043571204103)) (lf 7084346957107568115856) (lf 1108007568553853078) (lf 2007221)) (node (node (lf 118209782210711) (lf 12080472116) (lf 118209782210711) (lf 118209782210711)) (lf 106115557187741) (lf 140202699579551) (lf 141304359002305)) (node (node (lf 10805829777) (lf 138552827412566) (lf 10805829777) (lf 10805829777)) (lf 13758963909) (lf 7047258185) (lf 3506487)) (node (lf 1433773) (lf 15906480325) (lf 9372026984762365821102) (lf 3424633))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5b44dcc32506b9 0x24a4240892a9377 0x24442408912937b 0x270635486e2937f) (w 0x8424e1c68f0672 0x1b8a19fc33f0682 0x149a1a0c6410c8e 0x20443e446418e0a)) (q (w 0x2716200807a8f93 0x1b5e36d86530dad 0x1b6e34c84fb08ed 0xaca3d7c81b0f5d) (w 0x1dda4e3c5590c96 0x13544e149c99036 0x2736408880e9397 0x15262a486550a9d))) (q (q (w 0x1c5c38c874b0369 0x964048454f8016 0x19743318564939f 0x274e2ec86e093a3) (w 0x118c2df8033071d 0x19dc35a86d108be 0x4fc055812a93ab 0x53416b8132827f)) (q (w 0x192415849d7828e 0x1dfc4edc6e313b3 0x1ecc396872f103e 0x139c1f2472d8f62) (w 0x19dc23147b189e2 0x277e14382b093bb 0x1acc36849e181c2 0x1a6423d49e38cee)))) (q (q (q (w 0x20624f3c0f113cb 0x27ae40689e99036 0x1a3426e86cb0dc6 0x3b400e49ed8d52) (w 0xe8423c49ef81ce 0xe1423249f189d2 0x1fb24fac0d713e7 0x1fb630886c7139a)) (q (w 0x240c48285bf11f5 0xb2416388d293ef 0x27ee294855493f3 0x27f640c881b0ff5) (w 0x27fe35986ff0da9 0x1e2a500c0d108c5 0x16fc4f14a039022 0x24dc49c8935125a))) (q (q (w 0x281e40587a0940b 0x14723efc7e70fbd 0x1acc36a4a098892 0x1ccc3fa864e9417) (w 0x283638285208feb 0x1dba1a5c34b0421 0x13fc4f2476f9002 0x283e47b8873120e)) (q (w 0x1daa508c5750c29 0x16fc2a24a139392 0x234c1628908942b 0xb0c16588d0942f) (w 0x1daa50bca171433 0xe9c2b44a1b8e66 0x1f0e3e287c2943b 0x11f250fca030ed9))))) (q (q (q (q (w 0x1aa436f4a21874e 0x2896276847a9447 0x117a513c4f7093d 0x1aa43704a2986fe) (w 0x28b635986d29457 0x842517c67f1401 0x6940db81bf132a 0x28c61d48478836f)) (q (w 0x1e22519c3270dc5 0x1bf45054a359036 0x28de2b989829417 0x1e2251cc18b1091) (w 0x3444284a3b9392 0x2154165884e947b 0x21dc1658870947f 0x91412082ae9483))) (q (q (w 0x9161bf84608483 0x149a521c17b02c9 0xa1c1524a458892 0x292618d835e948f) (w 0xa7e153863b053d 0x1faa153c0d1119d 0x1b5a3f5c7d11036 0x1c9439f4a4b8b7e)) (q (w 0x1cbe39787448e4b 0x233a39fc6770da9 0x27e43a2c8ef0596 0x293e0688906949b) (w 0xf543b087c10f4d 0xea400e4a5183fa 0x19e418486d494a7 0x29560c081688613)))) (q (q (q (w 0x1d8a52bc2e10da9 0x23ba3b1c1fd0e52 0x20443fe4a598316 0x13fc4f34a5b8eda) (w 0x29760bd811493cf 0x277251ec0cd1479 0x5ec4384a5f898e 0x233c16288ec94c3)) (q (w 0xb2415f88d094c7 0xfd41e64a6394c6 0x8841084a658796 0x29a6408876c94cf) (w 0x29ae47182c51231 0x1182536c3a908f9 0x29be1bf84c5018a 0x2062538c3430421))) (q (q (w 0x29ce1af8a35946a 0x29d647c819511dd 0x24aa529c37514a5 0x220253bc18d0316) (w 0x1ffa53cc18d02f6 0x29f63c68a7b9002 0x2a061af8a7f8d4a 0x2a0e0c184b90a41)) (q (w 0x216a542c18d0229 0x13b423c4a8785de 0x1f4640d87d09513 0x127a545c6af0dc5) (w 0x12f428e4a8d8d6a 0x1d863b081fc951f 0x2a460c184f30a49 0xf92549c3ff0c51)))))) (q (q (q (q (q (w 0x149c20d849307fa 0x48c24f4a958a4a 0x21bc43d801c952f 0x3c407a80eb10f7) (w 0x25044f7887e9533 0x25824f7ca99115e 0xd7254dc3ad0746 0x1dbc4094a9d9476)) (q (w 0x2a864008812953f 0x1b2a551ca9f0d95 0x13141224aa5894e 0x2aa60358114954f) (w 0x1b22555c38d08c9 0x14443654aad93d6 0x206c3c4880d06ba 0xc9c34782af0eee))) (q (q (w 0xc941ad481b8d52 0x2ac619382ae955f 0xaba559c78906b9 0x2ad63478327153a) (w 0xd74501ca03101d 0x11c439887b4956f 0x19c440d4ab98f02 0xe0c2a5481b85e2)) (q (w 0x1af635e86649577 0xa8255ec4c508c1 0x19c417d84a71546 0xf5450387e29547) (w 0x1bba560c5e7157f 0x20043bd4ac38d66 0x1b8c157877b903e 0x1d7c3fc871c958b)))) (q (q (q (w 0x8b42e94ac78016 0x1b2a564c5450a96 0x2b22565c72b101e 0xa1c1504acd871a) (w 0x2b463228538959f 0x1a3c569c287055d 0xc1c188821095ab 0x1c9e39487268623)) (q (w 0x1eca14ac2950cc9 0x1aa436347298f8a 0x2b561938ad48f67 0x1b2a56bc6b50cc9) (w 0x20343654ad98d52 0x24542d6891c95b7 0x2b7e55b86ca95bb 0xa8c570ca1f06b9))) (q (q (w 0x104c2e483e495c7 0x17261ba86310c56 0x89e31882270c51 0x17524f0c69513c1) (w 0x782572c629044e 0x842573c24b03d6 0x280c3644ae98d76 0x2bae30386c89407)) (q (w 0x1c7638f871d0015 0x1c7e4b285ad12d9 0x1b1a3f4c7630fd1 0x1cc43c04aed87e2) (w 0x2bbe0ea82108f03 0x7f2398c7310ee9 0x16ac3634775958e 0x1d7e3af81fc958f))))) (q (q (q (q (w 0x14da578c64b055d 0x1e8c1ea4af38c8a 0x1fc63f987f08f47 0x8440f086b70529) (w 0x18c4113824b03d6 0x47c24f4af5834e 0x2ac257bc6b909f2 0x2cc14d4ab18d1e)) (q (w 0x2be62e685468167 0x2a57dc6490dc5 0xd8238bc7190e2e 0x16a457447198f16) (w 0x1ae427c86f895d3 0x2bfe35986f095fb 0xab2573c1a715cd 0x1fa2156c2b50c86))) (q (q (w 0x1b8c12385e70642 0x128423142b58dbe 0xe342a54b01816e 0x2c161a486f89607) (w 0x1cce39987770565 0x11ea3bbca9d15a5 0x2c1e06c8a9d899a 0x1b2a584c11b0291)) (q (w 0x1db440782a30c92 0xe34230472b8e56 0x203e06c81688edb 0xa5c062811b0169) (w 0x2c361a286f89617 0x25a587c6490545 0x1a404d4b1180be 0x2c5626384629627)))) (q (q (q (w 0xa8258bc32515a5 0x16b43634b1995c2 0x16d417c86c89637 0xf5450387be963b) (w 0x281e03b8b108f7f 0x2c32588c2d70629 0xbec42a4b0d8d76 0x2c4e13e8b12963f)) (q (w 0xc5e18b82030631 0x147a18cca130545 0x104c28f4b2189da 0x18fe31f85369647) (w 0x2c9626e832d0dc5 0x2c9e31883f90c55 0x1b7a128c2510125 0x11242cb4b298bb2))) (q (q (w 0x207a595c3c70796 0x2a843e54b2d9002 0x2cc62718476965f 0x2cce35080fb08f9) (w 0x84259ac38908bd 0x17fa17fc2ff0616 0x1794528430b883a 0x14ac2b24b378bc6)) (q (w 0x2cee26e89c29673 0x149a59ec6450aa9 0x2d0625e8b3f887a 0x20623e5c8010f95) (w 0x2cb43ea48019436 0x24043d888728fab 0x1fcc3eb47b191e6 0x149240cc5590faf))))))) (q (q (q (q (q (q (w 0x13b42924a1b8872 0x10e42748524965b 0x138c25885209687 0x2d1e2d686c8968b) (w 0x25fc4db84dd1119 0x1f363f987cc9693 0x1ffa5a5c4a108c1 0x2a8636587ff9542)) (q (w 0x2d3603e809900e1 0x299a5a7c5bf0da5 0x3442324a67849a 0x2d4e34e856c96a3) (w 0x149a5a8c67f16a1 0x1c9c0054b5587f2 0x2d5e34b85648e4f 0x222a5acc4e308f1))) (q (q (w 0x2c925adc91d01c2 0xcb44f64b5d8d1a 0xd1e1a38a7093db 0x2792538c5290aad) (w 0x1ca42384b5f89d6 0x176430948239046 0x1e463c9879096c3 0x1bc25b1c5290ab1)) (q (w 0x16241e64b6595d2 0x12e42314b678892 0xc34180821096d3 0x2db6295856296d7) (w 0x1d225b7c02b08c9 0x2ab44e047498f26 0x2dc61d58b66955b 0x2ba2592c6a91649)))) (q (q (q (w 0x2dce37b86f30be6 0x29ca5bac31b0de5 0x2dca539cb25065a 0x1a5c2f58b0d0696) (w 0x2234070891e8697 0x1bd432c86f696ef 0x1bde26e89c08deb 0x27124e7c425139d)) (q (w 0x11c12849c5805e 0x9460d4829a808f 0x180214dc5a90d7d 0x16942fd46018b4a) (w 0xede1ba83b68bf7 0xed22fec5a50bf9 0xddc29643b586ea 0xece1ba83b28a5b))) (q (q (w 0x7821c7c373071d 0x69c0f241e1834e 0x78e0d381e283cb 0x17422ffc5a50bfd) (w 0x168c2e945d18b46 0x17562d185d48ba7 0x71a0e2c1a50389 0xb6c05941c7834a)) (q (w 0xb6e0d28a668167 0x16f2185c5a50615 0x166c2dd45bd8b36 0x73e0cf81ce8b77) (w 0x11620e8c19f03a1 0xdb41cf445986de 0x6ce0ce81b2873f 0xdf22f4c59d0bd1))))) (q (q (q (q (w 0x16742f3437d86d6 0x6d60ce81b48bcf 0x2aea35fc66d148d 0x19d457c4a478cf6) (w 0x281e0c48a0694cf 0x274a55dc67b1605 0x1a0c3714af98d16 0x28ce3478a329607)) (q (w 0x1bda592c68d1649 0x1a3c39646f78d1a 0x2a561b98a948e5b 0x27522e4c2050b91) (w 0x19ec56649d587c6 0x2b163478ac4959b 0x2cda539c68d14e5 0x6742a74b378b3a))) (q (q (w 0x1c8e391800a8a9f 0x2a38dc71b0015 0x1cd4053400b8e42 0x1c863ad81fc814f) (w 0x9220fec75d03f9 0x1e0c16842498eca 0x1cd63cf83d485a3 0xf523adc7a107a9)) (q (w 0x1e9c1ea475d8f4a 0xf563d483d48ecb 0x11623c1c7ab08b1 0x1fdc32744598f5a) (w 0x1fcc124464f9022 0x29e3e280a68493 0xb423a3c7930e8d 0x20243a942d18f26)))) (q (q (q (w 0x1e4e40487988ea7 0x1cd2390c8090e41 0x202c39c47359012 0x1c6e405871a8e73) (w 0x1d6a0fec80b03f9 0x1fe43a6475b9016 0x1d5e3fc87568e9b 0x2a3c1c7f90f05)) (q (w 0x1f9c3ae400b8fce 0x1cee3e0873a8ebb 0x1e5a3a1c7c10e85 0x1f043ce47978f82) (w 0x1c8e3e087228f33 0x1d423b2c7c10ec9 0x254c00e47518f0e 0xf761ee801c8f0f))) (q (q (w 0x721b9c3730039 0xda400e479d9146 0xdd61ba801c86d3 0x721bbc3770039) (w 0xf8c00e43d987b2 0x1e7e46b801c87c7 0x723d0c9490039 0x249400e47a5927a)) (q (w 0x1ea64ad801c8f4f 0x723d5c95f0039 0x250400e47ad92ae 0x1f16486801c8f83) (w 0x723f3c94d0039 0x23cc00e47f3928a 0x1fe641b801c8fef 0xf9200ec8590039)))))) (q (q (q (q (q (w 0x229c1f2401b8036 0x4600883e49013 0x202200bc01707c9 0x23043c343e59182) (w 0x14b60d5852c8f0f 0x1e72059c1a90165 0x22941b4479d8336 0xdde0d5837686d3)) (q (w 0x1e823cfc8930f3d 0x22ac3d247a1916e 0x1e9e44f87a68f4b 0x1eaa3d4c8c90f51) (w 0x23143d647ab919a 0x1f0645787c08f5b 0x1f9a3e2c89b0f89 0x22cc3f947e79176))) (q (q (w 0x1fde44b87f68fe7 0x723fcc82b0ff1 0xf6c4ea401d909a 0x202e33d84649013) (w 0xd62408ca7f06c1 0x20ae19289e11476 0x2a0241bc67716d1 0x16c5b84859865a)) (q (w 0xbbc17888689137 0xa2c14487749147 0x163c1c183ce8517 0xe1c1e748a78892) (w 0xdca46bc58f0892 0xac2479c0f301d2 0x2d1a486c32501c2 0x1bc45349258cde)))) (q (q (q (w 0x20943c082b0927b 0x38414383391676 0x110c31449418d0e 0x13bc00b49458b82) (w 0x8c436a494989ca 0x27824a9c5d1129b 0x296c15149578672 0x11924adc2870d4a)) (q (w 0x29f41ae495f86f2 0x296e177881093ab 0xcb44eac9d50d49 0x304067879e94fb) (w 0x11242ca83cc968f 0x23d41ca88fc96f3 0x240c2ec88fc872b 0xcb4192892096f7))) (q (q (w 0x2474143890c96fb 0x2a061328a8096ff 0x23ea53fca7f1375 0x26d25c0c9030af6) (w 0x24725c1c99b0af6 0x266a5c2c9150af6 0x21f25c3c9710afe 0x25925c4c8830afe)) (q (w 0x243a5c5c57b0b02 0x26ca5c6c9150afe 0x26825c7c9990af6 0x21425c8c5730af6) (w 0x1b425c9c2f105ea 0x19ac4cc495392a6 0x10e428e4b958cd2 0x243a5ccc4ef172f))))) (q (q (q (q (w 0x23ea5cdc87d064a 0x254a5cec66b0cda 0x278c359845f07fe 0x23ea5cfc4b90cee) (w 0x25ba5d0c8f50afe 0x20aa5d1c9990afe 0xc644f0482b85de 0x1e7a18cc325050e)) (q (w 0x26ea079c0f301d2 0x7642b24ba585de 0x2ea62eb86e0974f 0x1b1a5d5c79506f9) (w 0x1f244e685390c8a 0x1acc3794bad8cde 0x9dc1378210975f 0x9de2678a8a84df))) (q (q (w 0xa4c267c0f90169 0xac2061c0c30236 0x1a645d74293851e 0x2ece2d58a2c9763) (w 0x2ed619c84d50dcd 0x276a5dbc3a5078d 0x11dc23e84cd01b2 0x3542314bb98d1e)) (q (w 0x2ef61d086da9777 0x1e9a5dfc4c31451 0x2f0600880170036 0x11ea5e1c649055d) (w 0x5c3d54bc581b2 0x2725e3c9b10022 0x15525e4c07700c2 0x2f362948bcb8bb2)))) (q (q (q (w 0x22d25e7c3330dc5 0x2f460ce81a30a72 0x2f4e42d83a710c5 0x67c0d08bc50565) (w 0x28c607e8a3097ab 0x14da0aac74902a9 0x251c4ac8bd78b5a 0x26aa5ecc36b06e2)) (q (w 0x2f6e2cd85a10d92 0xe3a5eec0b708c5 0x11e25efc401005e 0x1ab43654be189fa) (w 0x1be25f2c2eb17c7 0x19fc4fa4be78d32 0x2fa634e847693eb 0x2fae11c823d0dc1))) (q (q (w 0x11f25f6c6ff1459 0x1f6c2de4bef81fe 0x166c10c83ed0e6a 0x8dc5e18bea87db) (w 0xe9c23b47db8472 0x8642de4bc38d3a 0x2fc637d8ac28b7b 0x14e21a4c349175d)) (q (w 0x1bec5d84bf38b3e 0xb961728be297eb 0x2fde43b84ff1271 0x29c201dc03b0ab1) (w 0x200a5fcc23d046e 0xe401d4bfb8f9a 0x2ff62f586308077 0x55a5ffc5290a6d)))))))) (q (q (q (q (q (q (q (w 0x1c2449141578232 0x1f82600c95912aa 0x16f62cd85bd0ec6 0x1f862d0859d0dbd) (w 0x300e19086b11605 0x301637d86ff1269 0x301449c87091369 0x24dc38189b6980b)) (q (w 0x158a602cc051366 0x13fc43a4c07874e 0x2d8e3428b629813 0x1fd25f9c59b17e5) (w 0x1b22361c6c30a62 0x30244904c0b95e6 0x303601a83729813 0x1e820abc23b02ad))) (q (q (w 0x8ee008801b002e 0x1bcc37c85eb0e29 0x30463428a70981f 0x11e2606c1a51819) (w 0x133423c4c1381b2 0x2f064998bc0982b 0x1be260ac3911829 0xca41af4c178d4e)) (q (w 0x11941fe84ca9833 0x30763eb88029837 0xdd260fc5c71459 0x17ac2b24c218036) (w 0x5c3e04c238b12 0x30964bd801b0022 0x11f2613c65f0df1 0x1a841d48c298202)))) (q (q (q (w 0x30b61bf83c69857 0x1b96373863d0dc9 0x27a415886491465 0xcfc5b946e79392) (w 0xcfc5b24b738e06 0x2d96381827904e2 0x109a617c9e90dc5 0xe4423c4c31886a)) (q (w 0x30d61d383cc9867 0xff41c74c378b12 0x2b6261cc46308ca 0x30ee1938ab7956e) (w 0x303261ec6b70da5 0x441c74c3f802e 0x3106231846507fa 0x310e377865f0ac5))) (q (q (w 0x2b7e25382f515bd 0x15aa501ca0306b9 0x2f1a622c5ed1536 0x1b825e3c9b10036) (w 0x13fc43e4c478d1e 0x13f45e04c4992e2 0x9c41084c4b89ee 0xea4610427184f2)) (q (w 0x5c3d642798742 0xac2610c9a90036 0x1b9a626c7891392 0x31c1ba46e78d1e) (w 0x31461d38478989f 0x314e1d084fd08ed 0xdd40d48ad707c9 0xc9c3734ad786ee))))) (q (q (q (q (w 0x158c12981e08dcf 0x10541e64c558ad2 0x14b62d3852c98af 0x31661e6802b0789) (w 0x17f262dc0c708c9 0x2ec456185fd84ae 0x317601f83c69763 0x278a62fc5f115c9)) (q (w 0x1be2630c5c50986 0x1d440d94c63869a 0x97612e8c188ea3 0x1fa60e587e90bd1) (w 0x1a4c1918bf906bd 0xdec2db85369833 0xffc1c7437b8cde 0x319e01e839e98cb))) (q (q (w 0x1a4c19181cb055d 0x31ae0e682b298d3 0x102620684090aa9 0xe6e1cd81cd0ab1) (w 0x158a636c4f508ed 0xe6a637c5eb0b12 0xbc4364439b8d26 0x31ce20e83b498e3)) (q (w 0x2bc0994c758abe 0x31e62b986a498ef 0x149263dc0e303a1 0x31fe2788c7d8866) (w 0x1fb62ec86a90fd9 0x59c0b282550121 0x320e1ef84e71903 0xd52642c64f1039)))) (q (q (q (w 0x24a1a8c3510412 0xeda1aac423008a 0x1a6c57f4c878836 0x39c076879e9913) (w 0x32362668b029917 0x236a647c7070da1 0x16fc3684c918906 0x32562d68c0a9927)) (q (w 0x289264bc0430769 0x324446c4a2581e2 0x326e24188d89933 0x1e7a64ec48111b5) (w 0xbc464a4c9f81d6 0x3dc23d4c958ce6 0x237c2bd88e69943 0x1aa4565881c9947))) (q (q (w 0x329625382fb1382 0x13c129856103c5 0x158637f8afe83c7 0xed2653c0430f3d) (w 0xe4c2aa4ca98836 0x17643724cab8bb6 0x32be4e088e8995b 0x32c646c857911c1)) (q (w 0x2384659c57511cd 0x32de2c088e6996b 0x2ca265cc52b0a8d 0x19bc5eb4b298d16) (w 0xe0c22f4bd78a52 0x32f625c86d69977 0x32fe29485710a71 0xaba660c4490a49)))))) (q (q (q (q (q (w 0x2562661c19f0342 0x1c14385895d0d52 0x27243fd4cc58a42 0x33262958664998f) (w 0x332e22f803308c5 0x333642b811f10f1 0x333e26e872d08e1 0x1b82668c0ab06d1)) (q (w 0x13744114aeb95d6 0xdbc1b680e1164a 0x33c66848238d2a 0x2352669c46319a3) (w 0x2bc1b44cd58596 0x24ec49f838508f6 0x3344242848108c2 0x126c24b8cd30ca2))) (q (q (w 0x15ec3e38bd899af 0x19ec14389470fea 0x3344517846311e2 0x1c2c4aa89590cd2) (w 0xdbc2908cc50e1a 0x250c0ca868906e2 0x242c24b849b19ae 0x34c1c2846097b3)) (q (w 0x33663288462998b 0x19dc4ac4cdb88f6 0x334e24b8cd299bb 0x2fec29b4cdd99ba) (w 0x1474224880899bf 0x337e66f86a499c3 0xdc41b5866b0af6 0x1dc064814c99c7)))) (q (q (q (w 0x5c40ba8ccc99cb 0xac45e2893e99cf 0x338a5e2c325121a 0x1fd45594ce98b5a) (w 0x1c044ae86a9064e 0xdbc28f851d02d6 0x33ae178828706e2 0x201c43c87811789)) (q (w 0x15fc49f86a5144a 0x33ac224893b0906 0x19ec4a38ce912aa 0xa1c32886690d12) (w 0x242c24b849b19db 0x2f665ec892319ba 0x2f665ec867f11e1 0x334a66ec2c911a9))) (q (q (w 0x121449d4bd997b2 0x33be240893e99a7 0x2f665ec8cd71285 0x17dc66bc3a30ac5) (w 0x17ac3774cf18d2e 0x5543da4cf38d2e 0xe1455e801082ab 0x1ed64a88369025a)) (q (w 0xbc44a3857314fd 0x199c33d885712b2 0x252c26284c311e2 0xe9c2308b5108ca) (w 0x2bc00d847d06fe 0x279c5de88790f6a 0x334434489510d32 0xbc43fa8ada8f6b))))) (q (q (q (q (w 0x2af61b8836f050e 0x255420a83c315c9 0x33a423c8421022a 0x251c057801b0282) (w 0xe0c1b484cb04f2 0x23c45a889f507fa 0x19a43548711157a 0x1a244a888a50d82)) (q (w 0x248c3da895d19a2 0x85c2de41418942 0xd7c60c8537179a 0x1f444f48c0306ba) (w 0x1ff43fd87910f92 0xdb42b986a5100e 0xf441b8836b1142 0xf4633583270d12))) (q (q (w 0x13341e8869d1295 0x9e4057847d08f2 0xe140bb894706d2 0x130c23288570706) (w 0x5044ac8677098e 0x25746688951114a 0x50649189430f6a 0xda413c80af08f9)) (q (w 0x1184328838506fe 0x24ec668814108c6 0x250c240893f090a 0x2f644858951114a) (w 0xda4274801a8283 0x11241c2837f19d6 0x13ac4ae43d192a2 0x1e043278bc50d52)))) (q (q (q (w 0x15fc35288070ffa 0x33a44aa83d11276 0x28944ac894710f2 0x199c33b867b050e) (w 0x118c23088f10ca2 0xdc41b78cd1145e 0x13a459143d18d12 0x6340c1812c8b7b)) (q (w 0x13a4219851e8f6b 0x2c8e34e8c0695b7 0x3841b7836d199d 0xdb40aa84709833) (w 0x91449d415586de 0x33b44ac4ccf8906 0x28bc231883711e2 0xc940708155099a))) (q (q (w 0x60c3da88790156 0x24fc344811702d6 0x120c49d415587a2 0x45403782cc99db) (w 0xda451780af19eb 0x33b46688461070a 0x5040aa83d1127e 0x5564858bd91246)) (q (w 0xf462f884ef0de9 0x4b4097801b05b2 0x6c008836899ef 0xfdc67dc43919f3) (w 0x12ec67b4cfd92a2 0x25443808a91096e 0x33fe66e88f099ef 0x256433486a9157a))))))) (q (q (q (q (q (q (w 0x257434484a10972 0x5040aa8cfd19ee 0x2af6485892317b2 0x2f6633d8aab06d1) (w 0x2d7c67bc483127d 0x1ff44e68ad912ba 0xe0c49d85810d4a 0x19ec5ec80af08ca)) (q (w 0x215c17a8ce9128e 0x128425c84bb12b2 0x1a24491814102aa 0x2af655e89551216) (w 0x2f6633484b912b1 0x5545ec8cd11579 0x1a7423e41418282 0x2af63fe86a482ab))) (q (q (w 0x202a5ecc6a90c9e 0x33540a04cd18706 0x288634e8a208283 0x119267dc44319f5) (w 0x33a44aa4cfd8706 0xe9c1e54d018e1a 0x17c428086f49a07 0x19dc26386d89a0b)) (q (w 0x34263a681b49a0f 0x1acc3fa868f12b9 0x342e1b8836f0d4e 0x1f3a686c43b0a49) (w 0x106c23e4d0f8e62 0x5fc5544d1188f6 0x34563b582a29a27 0xff623183fd08c9)))) (q (q (q (w 0x27260dcc1b08c5 0xeb436d4d1784fa 0x193c14388f09a33 0x3476626835c9a37) (w 0x155268fc2f11245 0x254467d4d218bae 0x348e3548a3299f7 0x3844f086951571)) (q (w 0x13ac43c893f064a 0x13341b7836d09e6 0x1aa46428d229a4b 0x1334692895d0d1e) (w 0x19c4143837106de 0x2dd63538b749a4f 0x2be43eac7d50aa9 0x34a61b8836d0bb2))) (q (q (w 0x34ae21484a10a3d 0x11ea696c4b708c1 0x1742697c477009a 0xebc23c4d3187fe) (w 0x5c69ac0fd1a67 0x4c26084bd025a 0xc940b9835e9a6f 0x34ee025847c9a73)) (q (w 0xe3a69ec17d0a41 0x5a69fc5bf0b8a 0x149c24d84150886 0x3b40b44d418a42) (w 0x1bca6a1c0130f6a 0x15122fec6ef0bfa 0x13446914d458706 0xa1c33882a289a3))))) (q (q (q (q (w 0x352605b82a29a8f 0x251a6a5c2ef0545 0x33f6333866b19fa 0x2efa6a6c4fd002d) (w 0x12740984bbf8cee 0x33458a449d8d6e 0x4b26a7c677162b 0x2efc23c849b1a9a)) (q (w 0x3d46a780130752 0x354621a83ce9a9b 0x15cc0688cd1128d 0x29ec14386a511e2) (w 0x348c40e881f0c9e 0x1a64334895d0d52 0x11f44ac894b099a 0xea46a68a2108f2))) (q (q (w 0x1a241b8836f12a2 0x33544918cd301ea 0x118a669c90b0282 0x334c6774d4d892e) (w 0x8c4517831299a7 0x127436a86d105ae 0x354e1ab86770972 0x12e43368a2f11e1)) (q (w 0xf2a6aaccd31286 0x252c1c18d578756 0x15bc2bd8575128e 0x34447882ef12b6) (w 0x24ec02d8115016e 0x60c0768d550906 0x25541938c1910f2 0x354c37e870712ba)))) (q (q (q (w 0x242c34481410026 0x3066669894310ae 0x4ac24d81870a41 0x1c2c36a82d70262) (w 0x12e433b8c191246 0x4c24e8cd31286 0x19d4649412b8282 0x19dc0668462893b)) (q (w 0x334c4a1812b0982 0x126c276812c8257 0x324e32c8d2e9833 0x1b5a6a0c7071a81) (w 0x353c60c4b5596aa 0x1fac5084d538026 0x20d42ec82650aaa 0x11144aa892312ba))) (q (q (w 0x350438586fd0852 0x34dc00b85210a3e 0xdc44a8836d0f6a 0x252c2bc83af0026) (w 0x11e41d4893b0762 0x18dc35247eb81ea 0x2846344832715f2 0x34de38581950a41)) (q (w 0x2dc33682ef12b5 0x353c6a688f110ae 0x194469b8923145e 0x15e43f584971a5e) (w 0xea41d8893b1296 0x24fc07a8d5308f2 0x242c34481410256 0x1ff2095ccd31286)))))) (q (q (q (q (q (w 0x15e43528a2f1a36 0xea44a586a91276 0x27945ac869d12ba 0xdc41b780f51a5e) (w 0x33b23f5c6690d12 0x148428f870f0892 0x1b7441188790306 0x125c24d895906ae)) (q (w 0xc9417a8ccc99db 0x339c132835f06c2 0x1c042258955106a 0x125c24d85210a3e) (w 0x26ec51d890c999b 0x60c0c6887910ae 0x251c05b8cd099cf 0x25545348ce90546))) (q (q (w 0x148466687010f16 0x23c414382f119ce 0x2574241893b145e 0x2564334868919da) (w 0x1fac49f84970936 0x1fae24b849b12b2 0x23c2666c4ed1461 0x11e46938c190196)) (q (w 0x4c07a83a9022a 0x15bc53240cb80b6 0x1fec4ae86a51292 0x11c443c87af1046) (w 0xdb406c804d01da 0x19a4344836f12a2 0x4523d7c4cd00b6 0x349c47887af01a2)))) (q (q (q (w 0x299400b47af80b6 0x15bc6a18049011a 0x4c45c9895b05b2 0x34406688f1025a) (w 0x19a43448951016e 0x32c49f87af00b6 0x7da096c0130f6a 0x1a940d6825b0ade)) (q (w 0x1e243fd82a106b6 0xb343bc89c914d2 0xa7414382f113c2 0xc941ab86690d12) (w 0x12c076887919fe 0x32c49f812d022a 0x4c4ac87b500b6 0x334c4a1812b0fd6))) (q (q (w 0x33da065c90b0282 0xa1c151412d81ea 0x208e25d84628f5f 0x11f460c8651019a) (w 0x110c28f4ced88f2 0x33425b89551832 0x45400b85791a52 0xec402183af1296)) (q (w 0x2574354832719da 0x2544241893f16be 0x4b400987b50d12 0x25643f580cb1276) (w 0x250c48581410256 0x10f428f40cb99a6 0x32c66a89228257 0x4b613d86328197))))) (q (q (q (q (w 0x11820a0c01719f5 0x165446a47b58706 0x306600b8cf88fd7 0x50261ec5bf1879) (w 0x5061fb843912a2 0x1a9260cc9511831 0x1bc5bc4cd38ff6 0x33b607a8d3299ab)) (q (w 0x1a9246bc06511ad 0x14ac2a54c1d983a 0x33e6278851e99ef 0xd6a5a7c675169d) (w 0x1ae424f4cfb864e 0x105c37a4cff89ca 0x34bc1ba4d1b882a 0x1a645af86db01d6))) (q (q (w 0xe0c49d8483127e 0x257440584ef071a 0x2dc3fe864f0d52 0xdbc452895b0d4a) (w 0x3064336828706e2 0x215c17d84b7095a 0x256467489470976 0xf12693c6890972)) (q (w 0x24ec4a583830746 0x349c2b785810aea 0x25643448ce9128e 0x12dc2568c190972) (w 0x251c49e88d49a53 0x24f61d1894b0ae6 0x24f41e6806f11a9 0x15bc25b84ad1832)))) (q (q (q (w 0xeb42748be8927b 0x120c4a5893f17d3 0x306449e893b0af2 0x2f6249ec4b7095a) (w 0x248a5ecc37106de 0x2a440ca887914fe 0x257438084ef0a4a 0x34a44aa893d17b2)) (q (w 0x256460c885705f6 0x12e425684bb096e 0x24f633682870d12 0x255449d85811a4d) (w 0x12b460c81410866 0xda20a0c93d07ee 0x3d407586511996 0x120c49f847908ee))) (q (q (w 0x105421984131276 0x252c34e8bc4927b 0x29fc3c485791392 0x248c43c82ef1376) (w 0x6340ca818310ae 0x120c49f84e90a3e 0x24f433682870d12 0x1bc1e64bc58282)) (q (w 0x24fc2b788d50742 0x21e41778ce714fe 0x6540c188571246 0x19b41438689031a) (w 0x50449e851f11e2 0x24f64788bc51276 0x2ae60708ab912ad 0x13a443c895d127e))))))))) (q (q (q (q (q (q (q (q (w 0x24f426684f109de 0x23c4344836f06da 0xdbc1b68ab8927b 0xd944914ab98d12) (w 0x1244ad816305de 0x3b41e783c70ade 0x149c42b836900b6 0x2dc06780cd0182)) (q (w 0x3064667843d06fe 0x1a24065818309ce 0x24f447881410cda 0x120c49d890b19ba) (w 0x1c140ca8b3e82c7 0x349427289231832 0x58c43c8ab912ba 0x23c40a084831276))) (q (q (w 0x13344858cdd127a 0x1aa464289c282c7 0x2ae6344837106de 0x1fec1708d0b0db1) (w 0xa1c34486a512b6 0x251c5e2c57f0cda 0x117c05b83ff0712 0x2efc33b8b691276)) (q (w 0x257460c8ab912b2 0x13b427584e310f2 0xa1c2668163127e 0x24f447881410cda) (w 0x117a0b1c90b19ba 0x306255cc67707ea 0x33442b4ccf951a 0x2dc3b582a305f6)))) (q (q (q (w 0x194c35384630fea 0x19b41b8836f093e 0x340468f895a99cf 0x24ec28e89470afe) (w 0x2dc1bf83f50712 0x19b4344846308be 0x147468089229a3f 0x33a44aa844319d6)) (q (w 0x347a675c66d0d12 0x306467589470cf6 0x50449e816319ce 0x1a2466e88f1050e) (w 0x2cd2673c0cb1216 0xffc5e24ceb8cee 0x2da422f893b016e 0x5046758947177e))) (q (q (w 0x339c4ac8ccf0cee 0x504065893d02c6 0x5064858cdd11e2 0x58e34e83a70ad5) (w 0x147a49ec1830a0d 0xc9c1584b6982fa 0xbc41504bc5850e 0x337621a8630999f)) (q (w 0x339e31984170c55 0x10d42c783830789 0x17d43154ceb8742 0x347e1d183cc9a03) (w 0x27ba692c17706b9 0x1a745108bb90672 0x1fac4aa8bcd1296 0x1fec3c087d113d2))))) (q (q (q (q (w 0x1a944a38385100e 0xdb467e8cd108ca 0x15bc49f890b0d12 0x33f620a83c69773) (w 0x349e07a847900b6 0x33c060845d07ba 0x16c1ee4d298742 0x105432e83cd016a)) (q (w 0x34ce1d0847908fa 0x350607a80eb06d1 0x11945dc83851a66 0xe8436d895d1a52) (w 0x1214240893b127e 0x19dc25984c31832 0x5044a180cb114a 0x248c5c983609773))) (q (q (w 0xb2c164816b04b6 0x1bc25a811503ee 0x34cc0e488d51832 0x14ec3f58b63035a) (w 0x1fec3c887c90fa2 0x15cc35288070ffa 0x25546a08a211296 0xff44a3838519d2)) (q (w 0x22941b68cd108ca 0x1a24065837106d6 0x2ee44ac86691216 0x120449f84851276) (w 0xf2a3f5c1411286 0x16c1d4895b0ade 0x23c41b4885705f6 0x33c06080cd08ba)))) (q (q (q (w 0x242c34480b701a2 0x24ec5dc89590cd2 0x250c240893f090a 0xea41b44d298282) (w 0x32c6a0847d016a 0x15540d787e89a67 0x1f4429d86ad16c6 0x1ff43fd87c90c9e)) (q (w 0xdb42b986a517b2 0x253c450836f07a6 0x33a4334837106d6 0xdb648582870d12) (w 0xdb44a585891a05 0x23c44aa8d3300ca 0x195c33f845b19d2 0x33443f589470ca2))) (q (q (w 0x120449d893f1a52 0x1a240a08943090a 0xf4e5dc89591216 0x250a3f4c0cf1555) (w 0x11da3f5c1410902 0xf4c51748a1876a 0xe1432b8d32929f 0x2aae1e9846108c6)) (q (w 0x2ee60a084851285 0x3046a08a6d06d1 0x2ee449d8aab019e 0xe0c1b6894694db) (w 0x194434e845f1296 0x253c47883d314da 0x33bc5dc893b12b2 0x14da1b6c1411286)))))) (q (q (q (q (q (w 0x253e1b8836b0ae6 0xb840bc8ab512b9 0x127c36a892309ea 0x15ac32a81c90596) (w 0x188460c88350ac6 0x30dc21a844d0c36 0x24ec2e2806f074e 0x15ec2bf869d12aa)) (q (w 0x1a9c46a894b0ade 0x1f24327894f0a6e 0x32c1b8836b06de 0xf4c34481411286) (w 0x19ac3f5893f06da 0x20d62d5890b050e 0x72451080d90565 0x30dc30d894f8ad6))) (q (q (w 0x255449d806f074e 0x23542b7857b0afe 0x1a241b8836b0a6e 0x16ac48582870cd6) (w 0x24fc34e88350ef2 0xe9c4a7436b8fd6 0x1a242b7857f1276 0x24fc34e890b050e)) (q (w 0x19ac34486a50fd6 0x253e3fe87791216 0x30645da8a2710f1 0x175c2f585ed12ba) (w 0x250c06585c5129e 0x24fc1e986890282 0x342c41a881d0fd6 0xdb4143836b0f8e)))) (q (q (q (w 0x338a065c90b0cd6 0x252a1b5c90b0d12 0xdac4aa80cb18f2 0x1a242d588350ffa) (w 0x278a065c90b0cd6 0xdae1b683d30df6 0x342c17781771565 0x19dc6a786d910ae)) (q (w 0xdb41e981411286 0x2574193890b050e 0x242c33580cb06d6 0x2dc0bb8ae28f8f) (w 0x19dc6a7846310ae 0x250c19387c705c2 0xa1c1b683d30282 0x32c1b5895d1216))) (q (q (w 0x342c68a436b8cd6 0x19dc23186d1016e 0xdac60086d705c2 0xdb436083d30c06) (w 0x32c48582870cd6 0x256c05b89dc86d7 0x1a241e9836d05c2 0x19dc36c47c79216)) (q (w 0x1fec68583d30f8e 0xdb414386890d4a 0xdac4aa857b1216 0x2802065c66b0196) (w 0x251c06588f10cf2 0x24ea065c36d07a6 0x5044a184851976 0xdb4065867507a6))))) (q (q (q (q (w 0x32c16288d48197 0xdae33d845e8283 0x33421b6c449079d 0x1c1c52543d38182) (w 0x1fae35082bc8f8f 0x1acc2df86fb0da1 0x1bc1e748358cea 0x21e633b845e90af)) (q (w 0x1bf44f1490b8972 0xf6c282493f8972 0x253e27586ee928f 0xd724aac69b1609) (w 0x1841e3495985e2 0xf5c21c8c5e80c3 0x1a7423d495d8e02 0xc740508774944f))) (q (q (w 0x1dd61578c690566 0xf3c20e8043076d 0x1a5c2b14a4b878a 0x159c34e83b294db) (w 0x122c1ea4aab8aca 0x1a7c14a4ab387e6 0x2c1601a81c4852b 0x15542ac8243039d)) (q (w 0x2f662bb8caa9773 0x30060bc8173104d 0x18d631d86350561 0x5a098c2d90261) (w 0x268216cc433087a 0x322231dc5790b02 0xb4c1084c19868e 0x1b54368823118bf)))) (q (q (q (w 0x26a40088c2098f3 0x843938ab29843 0xa8436582a30d92 0xa2e14582a28e4f) (w 0x31b2559c67b1975 0x3b452e4c6d8d32 0x4c609881649913 0x2a9635482fb1549)) (q (w 0x28a2655c2f90d95 0x34243af4a29896e 0xa8410e86ce99c7 0x33a64e68a6905f2) (w 0x333e0ce81a1199d 0x225433882f115c2 0x33be0b5811495c3 0x333a681c06f1121))) (q (q (w 0x3fc4364ccf8ce2 0x342e07b847c9a13 0x1e7268ac5951121 0x17642ab4d2980b6) (w 0x350624288a89a67 0xd726a1cbad0ff9 0x11243164d5382da 0x2ce60ee8b389aab)) (q (w 0x2b1a6acc6a91195 0x64c04d4ac78942 0x2d8c45c4d5b889e 0x35760cf8391074e) (w 0x252400d80110f39 0x19e425c8a009abf 0x28064e48cd28cf3 0x1e72541c4f31505))))))) (q (q (q (q (q (q (w 0x358600880170036 0x358e2f5869715fd 0x35960d0819f1561 0x1162603c52b180d) (w 0x13f46b04d678eba 0x34ca6b4c8bd09ee 0x2242699c1a3033e 0x350c3524d6b8592)) (q (w 0x2fec5e84d438b5a 0x12144584d6d8d4a 0x35c617d884a9adf 0x14ec29c85b706f9) (w 0x19c40d1819d0006 0x2242001cd6b112a 0x35d644e8d738596 0x35de6b5889505e2))) (q (q (w 0x35ac44a86710541 0x35dc0d08a69033a 0x35ac66788949aef 0x14ac2628ac8999f) (w 0x22d433d83830f6a 0x230c2ba857b1172 0x33726bcc56f117a 0x15ec45a4cdd8be2)) (q (w 0xf2c5bc83831186 0x2ac067879d0092 0x1bc0b38169022a 0x22c4454818309e6) (w 0x1a9424084830ade 0x227456a88cb059a 0x1ff46b588950ce2 0x21b406c8cc30636)))) (q (q (q (w 0x1de444c82b301c2 0x35cc0d0819f1aee 0x330e162889096f3 0xfe41e74b7996f2) (w 0x14ac0378ac90a8a 0x22d445c867b0706 0x16042bd85751152 0x35ee46188bd0ade)) (q (w 0x8ce20282330ba1 0x232c2408a831161 0x22545bc88c715aa 0xacc070886d1ad6) (w 0x3582202c1a1033e 0x148455c84f109ce 0x174645e84b90a4e 0x22c2541c5f316d5))) (q (q (w 0x6042e88d7d8902 0x3844368405113a 0x231c0d0819f0566 0x1c2c6be440596f2) (w 0x4522e8cb79118e 0x1bf46be4d7f80de 0x174444e8ad51196 0x2de4463819f080a)) (q (w 0x35f2202cd6b112a 0x29a435f80b7106e 0x231c0ce84050ef2 0x10166b5889516f2) (w 0x34dc2e8c4150a4d 0xffc44e8017032a 0x1e74425890b05de 0x33c06680c10d6a))))) (q (q (q (q (w 0xb8441b8cbd0daa 0x19dc6b58895117a 0xcb41ae4b798972 0x139445e8d5e9afb) (w 0x2f442bd88c29abf 0x357c2e585c5116a 0xd1c60c8baf0842 0x282c4f185ab0462)) (q (w 0x19dc45e819b0d36 0x12e46b588950cda 0x33c060879c8463 0x330e66188989abf) (w 0x1a7c59c4405880a 0x22d42b988b89673 0x101634384049b03 0x21b2570cd6b15c1))) (q (q (w 0x35825eacbd509fe 0x1941e54d61917a 0x3ac5104d83870e 0x361e07a8a209b0b) (w 0xe9c6c18d850f3a 0x34ca6c4c405115a 0x31b43fd88cb0fa2 0x299420a80170d4a)) (q (w 0xea402d8479079a 0x101445688bd01ea 0x1a146b588950cda 0x362e6c488b90aea) (w 0x22543368c1d1a65 0x34ce2ba86851ad6 0x35ac44a866d1839 0x15641c8847c9b1b)))) (q (q (q (w 0x1a140d1819f1b1a 0x34cc46586990aea 0x10144568d891172 0x1df41c888189b1b) (w 0x22643ce82b31b06 0x363406c80f701d6 0x22e434285751b16 0x68c0d0819f1b12)) (q (w 0x29923bec405115a 0x2b0c27d8d611a06 0x30446ae85d718da 0x1df445a857b033e) (w 0x22b469988cb0d32 0xb845d94819880a 0x1cc43e482a117a2 0x232c40c87d90fa6))) (q (q (w 0x19b40ce81a11a66 0x15ec33b8d6b112a 0xaca40cc77d116a 0x36407b88990d12) (w 0x101445681a1033e 0x1e045e8ca211767 0x34a2608c405115a 0x14ec1bc83cb00ca)) (q (w 0xe9c6c28c110f9e 0x22d42bd88191172 0x22b40d1819d0efa 0x35ac44a866d080a) (w 0x226411888ca8efb 0x19b435286890d06 0x12144588d6b112a 0x8c62c087cf100e)))))) (q (q (q (q (q (w 0x67440ccb790541 0x6846b588950cda 0x8c611887311ade 0x1df6461877d1152) (w 0x18ac31984170c01 0x30466a7884a96f3 0x6740d082a105de 0x340e6b588950cda)) (q (w 0x353c42582ef1a49 0x2cb2694cd6b112a 0x5b4414886d089e 0xbbc1ae816b02ea) (w 0x10144568d6b112a 0x34a44588c111053 0x22746818a690f16 0x1b42694c77d1ae6))) (q (q (w 0x13d46b085c50986 0x101445686b309f6 0x96c0bb87189abb 0xa84319884b14d2) (w 0x1b4417083f70992 0x19b40ce81a10da6 0x13262e28d6b112a 0x92c36b822304fd)) (q (w 0x2bd459383f7088e 0xaf4162804f03c6 0x132432f866108fa 0x35a435088b10b8a) (w 0xc9c436889909da 0x22f46ae88cb065a 0x1df433b8405115a 0x35cc44e8d290636)))) (q (q (q (w 0x232c1938cc283c7 0x34a418d81e317ea 0x10144568d73113a 0x29a440c41e38efa) (w 0x35ac44a866d033a 0x27cc45444478342 0x2dc22388b1090a 0x6843368a69054a)) (q (w 0x111e0ce8d6b112a 0x3ac5d9879d0ef2 0x22b433b81e301ea 0x19b46b641e3880a) (w 0x18ca264cd6b112a 0x22a2319c5c50886 0x101445682311442 0x19dc22342319186))) (q (q (w 0x3ac5d9879d0ef2 0x1014456823101ea 0x13d427d8d608463 0x1b5451686ef0806) (w 0xa842ab82e10bae 0x201c3fd87310fa2 0x68c0ce81a1033e 0x15bc6b588950cda)) (q (w 0x22b434c868503c6 0x19b435286b3080a 0x78c2b78d6b112a 0x22e469988cb0d0a) (w 0x8c633b88c30462 0x3282223c4bd16a9 0x101445686618d42 0x1e045d9847a8e33))))) (q (q (q (q (w 0x1a9420288ad100e 0x15bc6b588950cda 0x30cc2ac477d83c6 0x1fec3c087d11766) (w 0x1a7445c86a5100e 0x1c6444c86890efa 0x101445681a3033e 0x15bc6b588950cda)) (q (w 0x113c292471983c6 0x2dc41b477d8326 0x22e42c588908f3b 0x206611881e30d0a) (w 0x78c2428d151151 0x227257ac8c70462 0x5ac0ca82e114fa 0x171422185270dae))) (q (q (w 0x232c6b0886d097a 0x13ac27484ed09c6 0x1c6440c8af51162 0x231c0f1856f0462) (w 0x22543368405115a 0x96c31541e39ad6 0x16ac36f83610bae 0x1b2428585110ade)) (q (w 0x1a0c3548ad90d4a 0x35ac44a82f10cda 0x1ff43c5876b13d2 0x333c398881714d2) (w 0x33446c0423183c6 0x22a45d980cd1442 0x101445686a5090a 0x142e6b588950cda)))) (q (q (q (w 0x22b42428bd11151 0x96c5934511880a 0x156c1b0856f0bae 0xe440b986850ab2) (w 0x21b445c84f51ac2 0x144423d8bbd08fa 0x12144548bb313ce 0x67c11888cb0d32)) (q (w 0xbc420288ad0346 0x1f444e48d6b112a 0x333c534878b0ed6 0x2dd4365423183c6) (w 0x14740b584a115c2 0x22b434c84eb1982 0x2254178866d080a 0x333c39888171ad6))) (q (q (w 0x8c4458844903c6 0x2b642508ab28e33 0x22d445487191196 0x1a1435285730af2) (w 0x35ac44a82f10cda 0x1cc440b8a690ffa 0x288238cc1e3199e 0x20a4454832d1a12)) (q (w 0x1ef42dd84ab0afe 0x123422c87830fbe 0x1b243fa889907e6 0x1aa46b28ad90d4a) (w 0x68c00481a10d06 0x19b420288ad03f2 0x35ac44a82f10c06 0x1ff43c5876b1392)))))))) (q (q (q (q (q (q (q (w 0x333c398881714d2 0x22e411888b103c6 0x2ecc5af40098e32 0x101445680091196) (w 0x78c667876b1392 0x2f7a004c2311162 0x118c0a684610cf6 0x1ff4285884a83f3)) (q (w 0x6846bb8aa30ef2 0x8c66b58895033a 0x1fec150850b1ae1 0x156c3ec87d10e62) (w 0x67c5d9847d0722 0x22b40d1819d0342 0x35ac44a866d080a 0x15bc5b28b268a17))) (q (q (w 0x142c6b085590bae 0x279423e84f50722 0x66c0cf8699177a 0x2444e81a3117a) (w 0x1f4c20288ad1152 0x144445c86851766 0x78c2428d770ef2 0x22e434282311ab2)) (q (w 0x78c6bb87790a22 0x12dc2568d608337 0x138c2218d608347 0x22b45a185210a4e) (w 0x22b45a181a3080a 0x6540cd88b1080a 0x2444e819b1162 0x1a142ba86a48013)))) (q (q (q (w 0x1de43fe85111172 0x35ac44a866d1aee 0x66e0f180091186 0x19b43528d7b1121) (w 0x243608d6b112a 0x3dc5af400983c6 0x1a0c44c88cb0347 0x8c620288ad0d12)) (q (w 0x201c3988ccf1ae9 0x22c40f182310012 0xb840fc40098336 0x227466788c68337) (w 0xe7c3c9879483c7 0x29c45b18003081e 0x1014003819f0ae6 0x22d42d684c88007))) (q (q (w 0x12ec33d8462800f 0x22d400188b88463 0x22b41dc8cd11442 0x30444634003880a) (w 0x103e1508ccf05de 0x103a264c18d1afd 0x19b40ce81a10ed6 0xb2c44e8d6b112a)) (q (w 0x2ac41628898881f 0x6840cf840f1392 0x78a207c2cb113a 0x78e00486fd0e0a) (w 0x2437f8d031139 0x2f52285c40f1196 0x142c3b589c9162e 0x240cf86ff113a))))) (q (q (q (q (w 0x22b420788cb0d32 0x1a246b58895080a 0x357a285c2c51132 0x11f445480030752) (w 0x1f3415980d9090a 0x1dac3b889c90fa2 0x232c34c81a1033e 0xb1444c8689081e)) (q (w 0x142c4638405115a 0x33446bc80068007 0x212c15280b70d12 0xb1444c82a105f6) (w 0x22540d0866d033a 0x227438188c31ad6 0x142c4638003199e 0x350420788cb0012))) (q (q (w 0x1ccc3b540039162 0xc5af81e301b2 0x232c16288990d12 0x22b40d0819f081e) (w 0xd52001c891080a 0x1bec6b1400782be 0x6763808b988013 0x2ae20cfc57316c5)) (q (w 0x19d461e41a187ee 0xd563508c2883c7 0x2ed2202c4b31011 0x15c45e6440f8d1e) (w 0x144634a890c8a17 0xfb22adc16d1055 0x5c412e43ed8c1e 0x1c661f0895c84bb)))) (q (q (q (w 0x2812399c6711549 0x1a244ad4783980a 0x1e5637e8b9e8f27 0x1f6a3dec17715bd) (w 0x1a645d847d38d1e 0x1f6e2ba8a108fb3 0x29f23efc66d14b5 0x1a2453f48098d06)) (q (w 0x20a634188589033 0x1b0a415c66f1815 0x1a5c60746c38d8a 0x159c32d856a8d8b) (w 0x142e345850a8acf 0x32922b5c66d0f25 0x2a423e47938ce2 0x216600d8c3e9097))) (q (q (w 0x1b5c119c2330299 0x1d7c2d885e890db 0x1f9600187e50b3a 0x2b0a448c1b10549) (w 0x343c29d48958dfa 0xd2244cc673054a 0x2bc42ab43498d36 0xe3a11cc23d0472)) (q (w 0x15061fe80350a82 0x1df211dc9950475 0x644293477d89d6 0x227638684490976) (w 0x22a607a80eb0f55 0x35e23180d7189d 0x22b606e828f0565 0x22c634186891241)))))) (q (q (q (q (q (w 0x2e2c4cb857f12d9 0x1a1c3448910916b 0x22f656889249173 0x39c3f948c38b5a) (w 0x12144b048c781da 0xa1c40d48cb8902 0x17462e885209037 0x148e22184bf0a45)) (q (w 0x243611b82430c29 0x1a3c1438c4d06b5 0x8bc62f495b864e 0x290c0a3814904aa) (w 0xe4072495d82ce 0x11e2502c2b1055e 0x11e2508c04b009e 0x1a92521c03f0086))) (q (q (w 0x1a0c4e18a5b93fa 0x13b407c8a2694fb 0xfc42d88a5094ff 0x2a8e001853b0a72) (w 0x2a9634e83a71661 0x2ac619c80e10559 0x1b7a030c38500c1 0x1cb255cc6af09ae)) (q (w 0x136c5284adf96fa 0x42570c00309ae 0xd22578c4450876 0x19542334af58dfa) (w 0xad600182b496ab 0x1c5a59bc003166d 0xc00547178006 0x1c6e001871a8017)))) (q (q (q (w 0x1c8a38ec0030e39 0xc3b047238006 0x1d8e00187628ec3 0x1c823afc0030ebd) (w 0xc0fe47218006 0x29460018a5083fb 0xa2a3bac0030ee9 0xc393428b8006)) (q (w 0xe0018ce28e4f 0x218a321c64315f5 0xe141e54afb9a9e 0x190c0b98ae296c7) (w 0xcb426a86e30c6e 0x1c8c3ac81d096cb 0x37c12185530eb3 0x13543738ad50142))) (q (q (w 0x15cc48b4b759392 0x334461b8b99922a 0xb144df890f123a 0x128428984290c12) (w 0x1826242850913ba 0x243a5cfc2c5123d 0x2e7c30482c500de 0x5043528b75090a)) (q (w 0x1b8c31b89c10dca 0x1e2401080b709aa 0x1e3c3e1878d14f6 0x5cc1968b6506ba) (w 0x18243b782a08c13 0x135432186e30c6e 0x1e341ae4609865a 0x182619681730c12))))) (q (q (q (q (w 0x106c3b7c4930a09 0x19dc23d846308fa 0x236c46880f70d42 0x23a4352848116ea) (w 0x2dc284814f0dba 0x1614603478f8282 0x27043c786e496eb 0xcb426a86e30c6e)) (q (w 0x843c68a7b0f12 0xd743c58a690542 0x18dc32181730c12 0x2d9419684d50dc6) (w 0x1e3e39187608c13 0x18223a5c74b0369 0x1e441ae46098d06 0xcb43048b65904a))) (q (q (w 0x884316460982e6 0x1d040ab4b9f845a 0x55e391871d0ec2 0x73e3af8757039d) (w 0x6c00880170fe5 0x2a0c2b047419312 0x2a0e1fb83c68ac3 0xdfc1fe8ccb004e)) (q (w 0x1a0c34289a49763 0x2ed60ca85269767 0x452577c1a715dd 0x12aa5e6c0f51486) (w 0x11e25e8c7350f76 0x153a5eaca27076a 0x153e15082a30042 0x177c36f840b0c21)))) (q (q (q (w 0x200c3f887fb13d2 0x7fc10483128817 0x76c1d8856897eb 0x8f42f34c058d3a) (w 0x302e1a386f8980f 0xc941588a3b1375 0xe140678460981f 0x118401383c69823)) (q (w 0x11243144c29870a 0x3512619c5a30b4a 0x168c33d8c3d8b0a 0x1a7c5d34c3f8b4e) (w 0x31362c18564974f 0x313e2b2804f0ac5 0x1a924e9c6a913a5 0x19ec2a24c5f94f6))) (q (q (w 0x32962d385a30706 0x2a863548aa10d49 0x25aa661c5b514a1 0x164c6524ccf8906) (w 0x340e240897a99c7 0x2192684c6970de1 0x1512687c9ad1a0e 0x15aa582c547160a)) (q (w 0x28944c44d15816e 0xe9c34e896b090a 0x34ce16588e49a53 0xa026a0c0c106e9) (w 0x82c10285890b1a 0x5b44144d459a66 0x26c433588651ab3 0x149c3be89950976))))))) (q (q (q (q (q (q (w 0x64c31286270b06 0x82c102827f0502 0x15bc699893304b6 0x2624512888903ea) (w 0x25ac241848512f6 0x7ac2b2427f9a8a 0x23942d385a504fe 0x145428d880e83d7)) (q (w 0x2504231895b1112 0xdd448080c105e2 0x1c1c1c282c9135a 0x9f4619836d0122) (w 0x96c1f0820b1182 0x12044c48d331266 0x246241896b00de 0x325406088371359))) (q (q (w 0x24043e489cd06ea 0xb243fe8379070a 0x15ec22586a5079e 0xeac04889a90506) (w 0x1a0432888c1040a 0x26c4105820f069e 0x24cc34f891b0d2e 0x351424089891a66)) (q (w 0x1bc61f89950cd6 0x25ec241896b11ca 0xa0a048c1eb0d3a 0x2445b383cd0896) (w 0x25ac6a288e500de 0x25ec24084831312 0x82c10281eb0d3a 0x2ac1ba40919a66)))) (q (q (q (w 0x19dc36841eb8066 0x151a13fc5a30b52 0x83c1058995036e 0x2e9a0dbc5a70b46) (w 0xaba140c5a70b4a 0x1fec3c089e90c86 0x19dc6654283900e 0xbc468742af8972)) (q (w 0x168c2d482e105de 0x146e03683ce869f 0x189e4d884ff0df1 0x16942d484eb0df1) (w 0x265433e81b68efb 0xc9c3138888836f 0x16942d4831b064a 0x86c10f85388c4f))) (q (q (w 0x203e34c89b08437 0x24cc12d862719f6 0x1bc4b548c19a66 0xc9c4074ba78906) (w 0x2d8c3c346278c4e 0x45407680e7076e 0x15ac19280b71112 0x1e441ad82c51236)) (q (w 0x1a94408880702d6 0xd3c65289950ae6 0x25ec2418ba712d6 0x267c342825b07c2) (w 0xb24480866d0122 0x246a407cd331266 0x96c1ad88c1058a 0x25aa460cd331266))))) (q (q (q (q (w 0x15cc2bc8995194a 0x201c3c888c0974f 0x1a141a78ba70d4a 0x24043368091133e) (w 0x203c69989330592 0x16a434c894e8123 0x287c1ad480f8b4a 0x24604888e49183)) (q (w 0x24604881f511c9 0x1d7a0fac66b0d49 0x22220d9c1b30e9a 0x1a6c279891b064a) (w 0x16a418d86f10dea 0x325c08a494f8b4a 0x19841a64a1f88fa 0x83c10584eb0efa))) (q (q (w 0x34ea105c9e70d32 0x6dc472477d809e 0x30ce2ee8a50836f 0x2b5261fc6a90d91) (w 0xa042b2891b0392 0x2102140c5a70b4a 0x1aac5284c9780d2 0x343e06684ca994b)) (q (w 0x16c62d885af14a1 0xed269dc3791695 0x112c28f4d458092 0x1aac24586c69abb) (w 0x32963568ca49abf 0x358635682e90d91 0x294213fc4b904fd 0x1aa45944d63842e)))) (q (q (q (w 0x1a0c52d89c09acb 0x7f43aa4d698cd2 0x1b1c1f586109ad7 0x1fc43fe89cd0b66) (w 0x35ac0e843eb9006 0x1d826b7c5e11adb 0x2be26b8c32b0642 0x5d41ae4d73967a)) (q (w 0x23926bbc8411aeb 0x1c1c13f4d798592 0x360616288e49af7 0x20a26bdcd7b1359) (w 0x64c444884104ca 0x2404336816b0306 0x325c08a4d839af2 0x15ac67d80b704ca))) (q (q (w 0xc9c15880d90f22 0x19b435288070f02 0x360c1a782870d06 0x35e44808d7b1352) (w 0x360448d88e51312 0x35bc3724c979266 0x35ee1708d149adf 0x2f426c1c02b08c1)) (q (w 0xd74208848b026e 0xc9c691856b0dc2 0x2b641f98d811236 0x325c35482f10d92) (w 0x1fec3c889cd13d2 0x24cc35288070ffa 0x19b434189510b32 0x1db264bcd791202)))))) (q (q (q (q (q (w 0x14c6444d8981a6 0x46c01789c50f0e 0x3342308149029a 0x325a3c3c2050976) (w 0x1bf413f4c979a66 0x219417a89ba84ff 0x362e0c1818d1112 0x33a410a8d2b0c2d)) (q (w 0x1ab44924d2b843a 0x1664695854f0ebe 0x19b415089cd12a2 0xac411b80390e3a) (w 0x1ff44a8835b15a6 0x362c40187f10f02 0x1cc415080210f22 0x19b414386a5100e))) (q (q (w 0x32524a8c2f10ad6 0x1be4001865112be 0x254418d831d0646 0x16642d285a91a56) (w 0x1ff44e687c9016e 0x1e446c588030fe2 0x15ac39882a10042 0x144444484f305e2)) (q (w 0x26b435288070f02 0xa1c343866d04fe 0x113c4a78d768007 0xc4d487010c5e) (w 0x22243c388650172 0x1e443c08d8b0a22 0xbc4352856b100e 0xa1c13f89ad062a)))) (q (q (q (w 0x8144998d811236 0x2442d1820f0b4a 0x1a1c64b89b11312 0x34cc6bc89010cda) (w 0x203c382820a8007 0x325c4d8800312f6 0x15fc0db40039312 0x16946aa42058ade)) (q (w 0x15bc4c480910b46 0x15ec0db420b8006 0x8144b5820b1352 0x25aa0dbc0030ade) (w 0x15d42bc89a91aaa 0x262404885a30b4a 0x25aa102c0030ade 0x15ec2c0899519c6))) (q (q (w 0x333a107c00311ca 0x82e10789a90416 0x21041a781711af9 0x18b4694844f1112) (w 0x27242c087891352 0x2c8c140856312d6 0x1694105897b0d3a 0x262404885a70b46)) (q (w 0x15bc4728205133e 0x24cc0db89010006 0x16044d440919a66 0x203c591870112d6) (w 0x2444d8820b12f6 0xc2b78205133e 0xe2d385a51312 0x1d7a048c0e30e39))))) (q (q (w 0x91c2ab41b7863a 0x12040014205847e 0x2814005873c8417 0x3c40668d12841f) (w 0x5e444488651082 0x1e441ae817302ee 0x265433586a5100e 0x2394242896b19c6)) (w 0x360448d86890c4e 0x82c4bd80031266 0x20b9a66 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1925216),(3,122607224676495),(4,1148557009375518910),(5,1805979735667294212),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(29,108203214755541699262603271),(35,113260906135695),(48,936859236700397701),(72,119989097627488584571437060),(83,129660319644891343849947155),(89,100067639189659),(97,968373436358566035),(101,1491011),(107,9003002009301837693062),(121,100616589467780),(149,8302034753246612496544),(150,77380144848956864553558185),(152,4503234731599910820776388678795406),(159,837758051981418645),(160,67),(170,127008023036054),(171,1753254225954763819422961832527388271059811970501207703556),(177,8781695141207319584934),(205,8117468200329144336445),(206,1148550411231920335),(207,1612345298226036774),(208,16980254925),(209,140202833797303),(217,32038674276312695781498884),(218,1315106069726666756),(219,119687567144360528807575596),(226,810742502202318980),(227,1026919682631049348),(231,32038674285319895036256262),(232,1324114368627269638),(240,819750800968704134),(241,9445872508951535780027),(242,1035927981531652230),(245,7342691439533838475398),(250,206716105719909),(252,8117468215722508525716),(254,1769972931565568044),(258,108203214755541699262930991),(261,15771435068),(263,421969742839352174943318742096617521856516),(269,107598678058756990325727277),(275,9445818464106941382829),(280,125909182161044),(281,594282856124500891624589729940),(284,7261870196598804012843447135625254),(285,1026940575633997924),(288,11437512780695877312527),(290,120960038019220),(292,128452426897000134244352014),(296,837769598330101906),(302,1441187618040832017),(311,8633945523490613641361),(312,8892384591956164354210),(315,14093884494344469831742),(316,579421832775745762476176982148),(321,113945944503149959179591718),(325,419247152002633912475140212974032112369668),(329,11437512784544503349267),(330,9224471042172615352503),(333,1144052860663316666),(335,1387141674136010772),(339,11275509812),(342,1396149973036613654),(343,16980385925),(346,519972560624373217060128007931352217821228),(360,130870721258093759498174490),(364,8634089656273023344775),(365,1053947328648847525),(370,14020088509750529499195),(383,8633945525139679756445),(388,9445872513898734166197),(389,1144046262788087982),(392,9335106447525364908189),(395,1135012671898681500),(396,287228385649131817761157406740),(415,9408893426020367302818),(416,1720444882952806462),(419,9408893424920318804130),(420,9445881522747390484639),(421,5192928280801277920932169986097311),(423,129196978839605),(424,1144019871287656606),(426,118210789040263),(436,80273342496835),(437,15369732292),(438,8892375602350102446216),(441,887298196832829572),(442,896305396087570564),(443,124804368744580),(445,107599010100150317097787465),(446,1459208065542299652),(455,1026932878649892996),(458,8486403092793753395252),(461,108202698242201285713911815),(463,12027664488512367419398),(473,963883583378350214),(474,1035941177416278150),(475,1035945575865442438),(488,9445881516150522241214),(489,15369576595),(490,15053020595190753755202),(492,923326993851793540),(494,932334193106534532),(497,986377388634980484),(498,119860593524899),(501,933444573054567718107344601165),(502,37480722203630075017445425),(510,16376242324),(514,1153060609002791112),(516,108203214755541699263078479),(517,933445177517486532621052477519),(519,14093884489946423025695),(547,9445872500153832145056),(556,1801489334743490578),(590,9445872513900143747292),(612,8301940149613669564564),(615,7932901679850289528979),(616,115457101809195093984813111),(645,13208440776058035019846),(648,11437373174605322534943),(653,8560226109437798326417),(657,77380144799411770892746909),(662,15436906723),(672,9003060556647823089812),(676,1062977070777794724),(679,51177630844841242047513453179290402822),(685,26296534901074886576562205),(688,5172640920948884651417298712109218),(691,1071984270166769830),(693,468407350286786580),(728,2292182188181463838263381710028846),(733,13429734148748914294828),(734,8302025743298712887456),(740,633898146676441616215547707565),(744,1153045214430617760),(745,1135039063399170220),(746,1135037413527748780),(755,13503521126143398363182),(756,13503584177088541343790),(765,1144046262788341966),(766,633902378359595187678180262094),(767,1144046262788145326),(768,1144045712428351662),(772,4685909879624235917343),(793,77380587593332632860598448),(794,1396180210076278806),(797,131956831232073),(799,107598788793268476805161028),(800,9408852908468268966048),(801,1720444882952634419),(807,126035018231867610875183154),(816,14899929271),(828,16980385973),(862,9076897086833690108082),(863,1387138925356941332),(865,8376944686985294753913264056713253),(866,631425591586592153365460287678),(875,1153060608667254972),(877,140202162643142),(882,1720444884026638398),(883,15237582613718174720022),(890,1153061708313116862),(891,14093884498192089202719),(907,1751936540138848260),(908,77078319244940828349309135),(909,1769950938648330244),(910,1787965337157812228),(911,8855464086055177527368),(912,1751958533056086060),(913,1823994134176776196),(914,3318039),(915,284377893859581743626061815833913518716677039432286214),(916,3514711),(917,126035128903311657187844116),(918,12655038443398636167190),(919,3514653),(920,3547445),(921,14020097521897922011165),(922,14352044320389790793794),(924,3219733),(925,3318037),(927,1153060609606779068),(928,1008926177124515936),(929,3318043),(930,12080119860),(931,3547421),(932,3547423),(933,1747451633954234372),(934,3252517),(936,1842000837849948164),(937,3186983),(939,3252519),(940,30830043577577798159613956),(941,14499618272979467206722),(942,14794766178158820032578),(943,1783483730447679532),(944,1819512527466643500),(945,1842030525603495980),(946,14942340130748496445506),(950,125908846542981),(951,9371954918371362455710),(954,28317910111549796070685366212282779530186689921028),(955,292173496603584993958035767328),(957,3137847),(958,135254359990407),(960,3547447),(961,66498004196050639363276864),(967,262463237744553761983627837444),(968,3547457),(969,314474553264218049226603929629),(970,1148557009308385505),(971,3318085),(972,3318087),(974,16980385813),(975,92368775725188),(976,1026900988382969956),(977,14610298737421724516418),(978,900800198816596040),(979,864771401797632064),(980,1134987379439861884),(981,1143994578694602878),(982,1080944183911415920),(983,11363716799950899027988),(984,8302039248048467902494),(985,14020097521899197530204),(986,125908846977172),(990,37783433390982034291671069),(991,12950091770787864870978),(992,963850593599782998),(993,3514721),(994,819735405523927094),(995,9335137994716412084412),(996,3416421),(997,3449189),(998,3481957),(1000,3383655),(1001,14094708658021262041135),(1002,115759001155155279460712518),(1003,3481959),(1004,633902378470248625024578281678),(1005,115466288296759797763022903),(1007,35667148894162008299274269),(1008,1720444884563615838),(1010,980486596373007170792585642030),(1011,1035908187637710950),(1012,16376438917),(1013,7932955736241568268438),(1014,2576175539736601708340871393149008),(1016,3481969),(1017,1008886589873487968),(1018,124826092412252981700476978),(1019,810728206269186100),(1020,657604719426961424),(1023,3121529),(1024,3137845),(1028,38387674885799676314124319),(1029,15369535636),(1032,35667591791666760671166496),(1036,35062685984358542472372253),(1037,38388006895667805359087654),(1041,134155519369364),(1044,38387674885799675508817951),(1045,940942028867007175288410374204),(1050,1148557009375502556),(1051,16980385940),(1061,1108003719121903763),(1067,1044949476249731241),(1068,8634058124478226407589),(1078,5192923328738667914020240177209492),(1084,16980345028),(1085,711649014467035166),(1096,93091568209844249846513669),(1098,9408979023553500029150),(1100,257522057164172478927826354196),(1101,1085494518890438791),(1102,1085491218744877213),(1104,74357424408490929240473734),(1105,1134992872366907445),(1107,1085493419378811016),(1108,1144032512986611838),(1110,11437512798288398827539),(1112,17047142519),(1114,131956697792617),(1116,14362787959),(1118,63145550647122476797166260155119534116),(1120,1391648023146627120),(1121,7708197100478817968401885266673700),(1123,1008893737839919200),(1125,14362935393),(1131,1085493419378811013),(1145,887309742778802308),(1157,16980385988),(1158,13577312602188096593959),(1170,14020088513050473963580),(1182,76775091584784699926102177),(1183,140204713017569),(1184,4686035992508094652447),(1186,77380144857964065217847501),(1187,9371954918370355814558),(1188,9408893443614701092999),(1190,77380587633871627382128813),(1193,633901773896676373164203933900),(1194,9408965508355497320607),(1195,11437553330685045284895),(1196,11806479192865823432736),(1197,38385793119740276307787798),(1198,38884422116383384638206448489983033492),(1244,11806208974138932199455),(1245,11806208974138932191261),(1246,123159665180736),(1247,123159665098806),(1248,14093884498194169839678),(1249,14093884498192558907423),(1250,108313439240333),(1251,7261870196598804012851693875413014),(1252,3383607),(1253,14093884498192760234015),(1254,3416445),(1255,131401304367238),(1256,1071984270166614182),(1257,115457101809206640602046526),(1258,35667591791666760805482528),(1259,544759509646406076895413289100),(1260,11437535333329435811862),(1261,945879886451055134943434170390),(1262,16980344980),(1263,11437512784544503603222),(1264,11437373172956055117855),(1265,1153061709319864540),(1266,140202632470678),(1267,17114521759),(1268,3383679),(1269,3137917),(1270,314474553190408551085539557407),(1271,83021986971678),(1272,1013428127551529110),(1273,134153908682885),(1274,13490364549),(1275,8744567407048492089396),(1276,1482816),(1277,108203214782563847118823494),(1278,3137913),(1279,9408979022452780179644),(1280,170981977915496),(1281,309521886338974364513270726688),(1283,936835043887792261),(1284,9445818456959444811977),(1285,9408979022453115945148),(1286,9408852909568585900192),(1287,6641503475754548494366),(1288,122060220457095),(1289,2548021),(1290,76473561187228334476247236),(1291,524342),(1292,1581110),(1293,9445818456959444705440),(1294,74357498236005668642955430),(1295,609136020496062739608161665172),(1296,127008023060630),(1297,14093884498194169970782),(1298,135255031472287),(1299,127008492937366),(1300,134155519762633),(1301,14093884498194169970750),(1302,9445881522748867313852),(1303,1802421),(1304,999917328266420359),(1305,14093884496543291547703),(1306,3137857),(1307,1026943867390058592),(1308,869283249371987996),(1309,2629943),(1310,9999646748),(1311,10469507100),(1312,10603724830),(1313,122060220211335),(1314,9445818456959310438560),(1315,1044961022799585444),(1316,1441256888481480736),(1317,72241878047169870420320452),(1318,524340),(1319,139647976980532),(1320,262470492037476332793191841836),(1321,7933005284632488460420),(1322,8191223667919399600270),(1323,9445872513900344999997),(1324,810736454149341236),(1325,210564396515432),(1326,716158662482231432),(1327,16979828884),(1328,92369782546462),(1329,442420),(1330,1044947826982305928),(1331,9335097462319832473764),(1332,3416373),(1333,876598),(1334,9408911461862038323398),(1335,112713432014995),(1336,108203214782563847118823462),(1337,38388006850631808615448607),(1338,810736450055700532),(1339,88521222914112),(1340,88521222914078),(1341,3449209),(1342,38388006981257641373130783),(1343,1040455223410417811),(1344,292188912289551139880153907217),(1345,8154384229017440518280),(1346,1013396237888684168),(1347,7379400230612471619637),(1348,1013428126947205270),(1349,14093884494344268505150),(1350,1139532766281162906),(1351,9445872500154973159629),(1352,1153061707440586911),(1353,77380144857964063808397509),(1354,77379886544987041975279776),(1355,9224371956933029240979),(1356,118207634505758),(1357,1040445326731427912),(1358,135254359851103),(1359,3121461),(1360,38388006990271438369030204),(1361,32519705027659348935003224510071125509804759826468),(1362,1040455223679312073),(1363,112713432014996),(1364,905311496099233937),(1365,589329584920792348176835461254),(1366,2576175541550174941234547688718396),(1367,11806208974138932330527),(1368,11437553330685045162015),(1369,15369732297),(1370,38385793119740276106379296),(1371,314474553190408538990710325280),(1372,14093884494345342246999),(1373,1044961022799282309),(1374,228706338373736),(1375,13540387581146570522690),(1376,2271904730338006202848682145497134),(1377,9445881522749001547998),(1378,38387896201690914952200230),(1379,14020592970635370512500),(1380,5111771407403575510474127448834244),(1381,15385147574505182036028),(1382,623994323983129723818510745733),(1383,11363716799950899028004),(1384,107598936367221066481573924),(1385,11437512784544503603238),(1386,11437553318590417379366),(1387,5132058769975276998248388126359684),(1388,14020097521899197399100),(1389,8302025743298712903840),(1390,8855464076159572877366),(1391,6957495422603290617428008413421590),(1392,2576128491667288936085707345477676),(1393,287221736446443471758726266900),(1394,5192920853161189796119410466488524),(1395,100067437764742),(1396,1148555905367113890),(1397,520014597561169297226174272228399463759921),(1398,114852565098911131373248581),(1399,8634116660276118233255),(1400,8634089656273022886021),(1401,107598936367221066481573956),(1402,9408979012007553851551),(1403,1148538865956675741),(1404,14093884496544566927422),(1405,139103656787996),(1406,9408947493956786569375),(1407,9445881522749001547966),(1408,16375324693),(1409,1720444884831944766),(1410,604186074354943536044875022504),(1411,135254359400471),(1412,66497856775239681491239059),(1413,824246153520529555),(1414,9408947493956987871391),(1415,11363748355934951743508),(1416,9298023808193998979227),(1417,8892267485169968095374),(1418,16980541597),(1419,93696104744499372399837215),(1420,287221736446443471758726299680),(1421,114852565098911132782731356),(1422,114852565098911132782338093),(1423,7084252354570109820981),(1424,8302025743298779676831),(1425,8781695141208057897161),(1426,14093884498192089227295),(1427,9445818464106941358256),(1428,14093884496544566927454),(1429,569521335144933125875760955528),(1430,9445746393866908729503),(1431,3121509),(1432,1108009218089869510),(1433,118210789040275),(1434,134155788320973),(1435,314470321470415540720478142508),(1436,8781695141208258961583),(1437,14093884498192089145375),(1438,108203399286036679835312198),(1439,9445746396615486808224),(1440,9445872500153832251552),(1441,9445818456958974943392),(1442,9445746396066401747101),(1443,11275509894),(1444,9372081014208897974367),(1445,13154549853),(1446,2319555204292862317121194632880257336800755844),(1447,9445872513900143747260),(1448,1605813),(1449,8781690634858913120422),(1450,124809335308436),(1451,9408911461862038323366),(1452,1013430327111630998),(1453,8855256897381701705751),(1454,14093884496542821785631),(1455,140202833797270),(1456,111225861386506744800010288),(1457,1044945627757215877),(1458,1724914395572043808),(1459,8892371098750475092104),(1460,8302034753246813479069),(1461,9335106449725394895010),(1462,9076870068535266418886),(1463,134150351822981),(1464,8892371098750474584199),(1465,631423777865834847792350462114),(1466,9076870067985376272585),(1467,9297978755151536250903),(1468,633902075796053850299794063534),(1469,8855473082259450224692),(1470,1144014365272825887),(1471,6288141243361353542473613765419039),(1472,1080989266974941236),(1473,1144046262049292393),(1474,1080989267109158966),(1475,1144039663100477545),(1476,1026930676807311390),(1477,125357748265065),(1478,1026930678417924150),(1479,1135039062794535017),(1480,131956831232101),(1481,810733703222796349),(1482,16913301621),(1483,9445818456959444811983),(1484,1035953270835454006),(1485,7379517371482253041727),(1486,15302295669),(1487,8892402627796626940069),(1488,1026930678283706420),(1489,1135032463845720169),(1490,11806208971390018904093),(1491,129208186380391),(1492,14094388902452215595070),(1493,1747438441694011396),(1494,126035128867289459990429732),(1495,9445881522749001416894),(1496,1098991022510751877),(1497,17047535735),(1498,1153045214430625985),(1499,7674777890300112208007),(1500,7261830582517546880698291272990726),(1501,134155184021661),(1502,140202162643145),(1503,16980222153),(1504,981897982156210240),(1505,127008492937417),(1506,93696437024588977114882070),(1507,1144034165945630846),(1508,62871559003799854209179781),(1509,886403455877045606638934573126),(1510,999917325514866823),(1511,115457101795695840444506143),(1512,262472305979671133941301526556),(1513,7932996253789706584092),(1514,8191322755910046236806),(1515,107599010140684363347304516),(1516,108203214796074095909396553),(1517,1711506404651393084),(1518,16376365077),(1519,125357748953229),(1520,968387732626989206),(1521,14020088509750529458235),(1522,14020088509750529450013),(1523,9408965508355497582782),(1524,127008694264015),(1525,14093884496544902029359),(1526,9408979022453853921468),(1527,1108003719122182303),(1528,9408979023553701462238),(1529,13134604256868827963428),(1530,864795044384989340),(1531,8228216236355917185054),(1532,108203214755541699464142895),(1533,3088741),(1534,77380661380308928101482672),(1535,107598678076773038438522948),(1536,711647912471830561),(1537,1720444882952659003),(1538,8560329705974398263431),(1539,13503521126143398363185),(1540,8228216230858358964254),(1541,5172633493308538258687149508755618),(1542,108312969494662),(1543,292173496529775496914805170198),(1544,14765596805),(1545,122060220710935),(1546,118207567093831),(1547,9408947493956987895931),(1548,633902378470239620021729198242),(1549,9298258014618625736852),(1550,197370256982120),(1551,77380661434358721370620077),(1552,1080983771162443888),(1553,77078097884011393944461478),(1554,981902380337037398),(1555,9408947493957323702462),(1556,990906280721301637),(1557,118210990366855),(1558,936861435925414024),(1559,15237582629114894598206),(1560,72846562281873423742845070),(1561,18777597050402363529304283675741339692),(1562,8560329699926614810760),(1563,8892371093253386739848),(1564,1099003666826952836),(1565,314474553190408538990576066592),(1566,9003074084491283415241),(1567,14020097521899197530172),(1568,73753109099659451361198228),(1569,633902378211985201893505482950),(1570,609139345669368572183893950536),(1571,14093884496544365264951),(1572,8228216240753963761694),(1573,8228216242957416915008),(1574,74357830308926942525276326),(1575,9076870068535266394247),(1576,1040453574143320214),(1577,1108003719726309535),(1578,609136625549358428175966994566),(1579,8560293666731079549064),(1580,1044949476249747589),(1581,134153573408915),(1582,7674750867053080666247),(1583,231455117443176),(1584,1153061709319905485),(1585,42374213577183544972308164667814297758),(1586,1067478469435760772),(1587,12027664488512367419431),(1588,11437445232199360462895),(1589,93696104915636158038458375),(1590,140202431144134),(1591,77078097884011393944461510),(1592,114852565098911132446892085),(1593,1076486768202145926),(1594,1076488417469587590),(1595,981886983952621719),(1596,5192923331761572821935160869372066),(1597,88859811269309688327757847),(1598,9445746397715132653728),(1599,9445746389468392456351),(1600,549707643026093256057979797638),(1601,557139212270719285252192338054),(1602,115759148765143262890180658),(1603,1035950524204638342),(1604,716158662347915399),(1605,92369648279684),(1606,1720497661725851710),(1607,76473782561672966145056988),(1608,14362673225),(1609,138003609215111),(1610,7708197100478707247403394881036341),(1612,14362935464),(1613,13423149143),(1614,14362673249),(1615,968366288995926148),(1616,135254830145719),(1617,131956697530473),(1618,309522188201359284755134529580),(1619,896308694622478468),(1620,1035950523265114246),(1621,114852565098911131373051949),(1622,14093884491596093440062),(1623,115461713688884800104677438),(1624,126457260343401),(1625,131952670482535),(1626,131956831748201),(1627,131952670482505),(1628,9003074085041173471396),(1629,134155788320969),(1630,1153060608667295932),(1631,107598678099293235598630948),(1632,9445818456959444656288),(1633,20771479616327491572077834781940203566),(1634,120959769223301),(1635,3088695),(1636,9224480056519031562418),(1637,16376365189),(1638,1013428127148531847),(1640,15369576596),(1641,226507315118184),(1642,1085491218744918185),(1643,74357719601440902302261449),(1644,16577691796),(1645,999920077984940180),(1646,77380661380308926490812592),(1647,35667591809702602409263172),(1648,77380587593328784368697563),(1650,8117414157133615865989),(1651,9445818463007429746864),(1652,126035128903311656718057517),(1653,1085493418707771593),(1654,122060220784775),(1655,82473305309217),(1656,9408884439714182586569),(1657,9445881521099398504670),(1658,60755606805113519463383188),(1659,9003056070092773687460),(1660,8302025739450421870751),(1661,11806488200064943972400),(1662,8228180212511533465736),(1663,1148541614803345562),(1664,77380144848956864486310063),(1665,15772336225),(1666,9445881516149314142367),(1667,1139548160517439645),(1668,9445881521099197178046),(1669,135254360244407),(1670,9445746397715132317841),(1671,9298167940976811278485),(1672,135254360318102),(1673,905310946343420049),(1674,671093523109830709),(1675,72845455238512378637287560),(1676,140203236450511),(1677,1153061706366836926),(1678,292173496603584993957834391574),(1679,8560329696078257004680),(1680,108207678930658481849253958),(1681,14093884498192558989367),(1682,11806353092076257116189),(1683,7933032307332180639879),(1686,123708817047700),(1687,135254830145671),(1688,1080994217999245484),(1689,1925313),(1690,999917328669073543),(1691,1139534415682830529),(1692,11806353092075787255839),(1693,9932873797),(1694,9445746397716004724893),(1695,9335137999112780685444),(1696,896305396288897156),(1697,309520677413177289325327122468),(1698,1035941177416278159),(1699,11363757332347545362452),(1700,11363865449525263376434),(1701,93091568047714663261249556),(1702,134155116699796),(1703,2072733),(1704,8892375592454497796232),(1705,11806208975238779363357),(1707,8560329692229227577479),(1708,38387674885799675508809757),(1709,8892344050210917433480),(1710,8302034753246343725201),(1711,14020088509751603486811),(1712,14020088509751603191861),(1713,2150158270771006118243477641109550),(1714,14093884498193834369118),(1715,262470492332655769768214151186),(1716,572025879132880958),(1717,1328620168083259436),(1718,32040297616812779986280454),(1719,519972560441801817043562673931108825227270),(1720,14905541226988472623148),(1721,63477898215840277688793395428265082942),(1722,11806208975238779346961),(1724,1925301),(1725,851262250169065525),(1726,11806488200064943783967),(1727,905316444572663956),(1729,120956212289669),(1730,127008023060627),(1731,127008023060615),(1732,125908846616709)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506472,get4 s2506472 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506472 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2942123cd791201 0xd3c123427f8856 0x82e699820b1266 0xa123c04902c9) (w 0x79c2a340039a06 0x25ac2bf89950cf6 0xc6028b231556 0x15bc5d3899f11ca)) (q (w 0xf842d185a70416 0x13cc57a40038b4a 0xa063c2833c8417 0xcf636c86a70dbd) (w 0xa7a1a7c2650c2d 0x6bc14f43e185de 0x11241e2442b85da 0x77c2b445998b12))) (q (q (w 0x60c0c988268b47 0x169e3588bce8b4b 0x16a6224858f0789 0x142313c5e10dc9) (w 0x14ac53646df8102 0x291239ec5830bd6 0x1a6c15e4785831a 0x16fc2c785488f0f)) (q (w 0x209e1618912901f 0x210618f83290ebd 0x262a432cd5b105d 0x1e12444c6fd0df6) (w 0x60c42447858982 0x2406385898e91cb 0x246e37f86fd1255 0x240648d89011271)))) (q (q (q (w 0x29a3fac2890fe9 0x17ac62640a781ba 0x2042499c6970a56 0x1c1c481494f82ea) (w 0x197c2a2495191f2 0x25ae2c1854492bf 0x712149c0dd0525 0x14ac4b5497b8b9a)) (q (w 0xcfe001833e92d7 0x2a52108c0030421 0xc56649898006 0xc460018310932b) (w 0xbfa4cfc0031591 0xc57242ff8006 0xd2e001834a9353 0xd1a16dc00305b5))) (q (q (w 0xc5b543478006 0x460018010935b 0x5a137c00304dd 0xc00d40178006) (w 0x252600189488037 0x2dca4d8c0031881 0xc1384a058006 0x9e6001827884e3)) (q (w 0x306254ac00318f1 0xc16c4ac98006 0x2b360018af085b3 0x21624aec00312b9) (w 0xc60548598006 0x2bbe0018aee95cb 0x1fda001c0030ac1 0xc8c3b045618022))))) (q (q (q (q (w 0x4400d87c495e3 0x6c00b87e695eb 0x1b41e34b238022 0x2dce2c683c496d7) (w 0x2e9e38287031315 0x2f3e037859506d9 0x6c605c0170ac1 0x6ec2e185469833)) (q (w 0x6c3cf4c418b22 0x60451c4c4d8022 0x23409881689473 0xbc4367413181da) (w 0x325e32482a098f3 0x33da667c179108d 0x8541ad4ce38b0e 0x1d8267bc2a10a9e))) (q (q (w 0x213a681c2e305da 0x325c3654d2985ea 0x34ce294853a9a57 0x345e0c9844f1a2d) (w 0x239653c88e510bd 0x1e7a530ca61109d 0x3243f94d5580ca 0x9d41084d77817e)) (q (w 0x5ec43b4d7984da 0x63442a4a399472 0x10842814d81832a 0xf2a281cbaf15fe) (w 0x22c0284d8b8b2a 0x5c00e408b83a6 0x25720e9c0110036 0x96c524495d8236)))) (q (q (q (w 0x13e428087409493 0x11242ca86309b1b 0xbb40d782a09b1f 0x20b40c68aa89b23) (w 0x3132554c84f11b2 0x5c57a4c4d802e 0x364e13287de95eb 0x1fda6cac23f03a1)) (q (w 0x231c4404d978152 0x2576073895c918f 0x1b826ccc80910e1 0x644ae4d9b8bc2) (w 0x27411581c692bb 0xa8204ec1f71792 0x112c04e4bc9843a 0x1c1c49b409d80da))) (q (q (w 0x17843094d9d8e1a 0x16fc33a895e9b3f 0x15924afc49d0b22 0x16b44814da18616) (w 0x299e0dd8a669b47 0x320a2f7c5ef0ac9 0x17d43174c838252 0x3696383849c8beb)) (q (w 0x151a59ec5d91679 0x1f126d3c5bf0b22 0x2bcc58d4da981ce 0x149c49e851c95e7) (w 0x1b441eb83db07f2 0x175c2b2493d92a6 0x2fac6cf4dab8dc2 0x17740e585569b3f)))))) (q (q (q (q (q (w 0x330e2d98cc28bbb 0x6a6d6c5b915c1 0x2a8a6d7c4b1097e 0x1341234db18c8a) (w 0x36ce12186e0848f 0x22526dac7810c69 0x1bca6dbc5f70d2e 0xe042a44db9869a)) (q (w 0xd146bc4dbb8b82 0x12c46d78c0a868b 0x12bc25e8c189817 0xf3c20983b69b5f) (w 0x17dc1d94dbd8796 0x1e443988cf69b7f 0x36a60768da89b83 0x370e07680e70f55))) (q (q (w 0x2f3a6e2c1c90565 0x26262248cd51312 0x34f26e3c4430a4d 0x7343c74dc989e6) (w 0x5e4132835e9b97 0xa9417681b49b9b 0x1fc430b4dcf8546 0x9cc13582109ba3)) (q (w 0x2bc618e8af084d7 0x34026e9c32d1959 0xc1e18383111af2 0xc1c0f18d7919cd) (w 0x1e9a0f1c5910b7e 0x1b52183c0e701da 0x369c4624ce78622 0x1241d94da7834a)))) (q (q (q (w 0x1bc42108bae9bab 0x6bc6b54baf8d66 0x17b42b34d6b83a2 0x37660c388709baf) (w 0x1b8c2f085df1b61 0x152a6d8c5a70dca 0x25ee33a854512f6 0x260a025c04b0ad1)) (q (w 0x15926edc98b0af6 0x36842b44ddd8bf2 0x4400b87a49b43 0x15cc4704ddf8036) (w 0x265c2ba89909bc3 0x375e1d18dd6932f 0x1a5c1088aef1bb9 0x37762e3821095df))) (q (q (w 0x378e2e382230c55 0x37963298125093d 0x190a66bc5ed19ad 0x2ad41ae8de7946a) (w 0x3bc15e4de9864e 0x37b64f48a329bd7 0x340a65cc5831971 0x36341a44def8e46)) (q (w 0x36363b28d708693 0x254a677c0d919dd 0xb4c1894df187f2 0x37c66f886d085a7) (w 0x2ce26f9c6a714ad 0x176c6194b398bf2 0x379e6f38ae29867 0xa8a099c49b0265))))) (q (q (q (q (w 0x230614383271182 0x28e25bac69d16e9 0x3bc6d44a39826a 0x36ee2c78dba9b53) (w 0x2ae26ebc5891bad 0x1c1c319468d8d1a 0x22b634a88ac8c67 0x1eca55cc6831445)) (q (w 0x1c1c3c247b38cd2 0xa4e34a82928f0b 0x345a6aec1931ab9 0x1a3c5e24d1780d2) (w 0x369e0d58da6978b 0x335a3d7c66d0f5d 0x19c46554cd78b12 0x224633988909957))) (q (q (w 0x274a5b0c57516c1 0x1a6c57249d38d16 0x2c763388b1c95cb 0x3642053c28f014d) (w 0x19c46384d918ce6 0x31e63388c7898e3 0x320a58dc66f1635 0x1a4c2ee4c838026)) (q (w 0x82e10583488bbb 0x35a1a4c67119d1 0x1a3c14140d78cfe 0x4c600981308507) (w 0x16c2661c59b1985 0x167461945b18b36 0x29f63368a7c9867 0x2b7a11cc1cb0471)))) (q (q (q (w 0x63c04e4adf8556 0xad63f082b4813b 0x1dd23f0cbf31545 0x19c439347758d26) (w 0x2a8e33a8da68e4f 0x4c2053c457014d 0x2fc4ae413187be 0x8e6349823888af)) (q (w 0x31fa4aec6dd15bd 0x1adc6ee4adf8306 0x18a263fc6d50dae 0x12bc49e4a4b9496) (w 0xd1437a493d8d6a 0x17fa1a2c5f119ba 0x22c1e685670832 0x22e1d581db00a2))) (q (q (w 0xf3220cc58f1429 0x379c1ae4a1580b6 0x252400d856099d3 0x369e277856189ca) (w 0x16742cf8c850dc1 0x1e045e2459f8b42 0x37766f088de990b 0x378646c857f11bd)) (q (w 0x33e265bccb711b1 0xc9c4684cf98866 0x37d61d583749bcf 0x2bbe6bc85c915dd) (w 0x37de4cd85731349 0x37e647d857311f9 0x262251bca371309 0x15cc45d4dfb8306))))))) (q (q (q (q (q (q (w 0x15cc4b34dfd916e 0x15e44c84dff8afe 0x2d5a6ffcdff12ca 0x69c0d588cd0bd6) (w 0x265e5c8899696af 0x2e4632f86550da9 0x3806430857b10cd 0x380e462857b116d)) (q (w 0x3816481857511f9 0x7ee0fd82e30a9d 0x3082703c0d91789 0x1bc4b64e0989ca) (w 0x25b42ba89669c17 0xa7c0d8828a9c1b 0x254a145c6730856 0x1ad4368442b8d6a))) (q (q (w 0x384621d851e9c1f 0x384e25984c31899 0x1b7a70ac0c514bd 0xc4230405780ae) (w 0x1acc4a689e29c2f 0xeac02b494d8cee 0x1bec4c7405783be 0xcac6cd4e198e0e)) (q (w 0x14ac2c28a469b37 0x172c1c4854c9c37 0x85430b454d8cee 0x70455d421d843a) (w 0xbdc3b04e1d8a56 0xfd41c74e1f85ce 0x15602a86de9c43 0xf3a711c2890545)))) (q (q (q (w 0x23e2712c3830896 0x3145844e278902 0xa7c10a83609613 0x98c4604e2985da) (w 0x300c6b74e2b85da 0x2f1456a80e308de 0x31ec56a4d6f864e 0x131c6734c7b978a)) (q (w 0x1a9c6d54ce78cee 0x18426d5c6590cbe 0x6c1b94e2d8b02 0xe341c483e5002e) (w 0x12cc2618c189c5f 0x38ce16b83129c63 0x38d6017802b012d 0x2b54071825f0eb1))) (q (q (w 0x1e043c88bc519f6 0x1d7c3ab8c7a9c6f 0x1c5c39b80bc8eaf 0x1e5c1be47178282) (w 0x19246cd473787e2 0x366e132882c98f7 0x2e43914e3991ce 0x30406787f29c77)) (q (w 0x38fe1558a629c7b 0x74720c2ef0f5d 0x16340454e438f8a 0x219c720891c9c8b) (w 0x16946c988e49c83 0x16960c1816b1116 0x2526c9c2cb0f3d 0xbbc42f40838106))))) (q (q (q (q (w 0x391e05b80cd0f5e 0xbbc3d780bb1c6d 0x1e045e280dd0e62 0xa840108e369c93) (w 0x1cc4143866d0f5e 0x38de3c08bc501ba 0x21b46d5853f08cd 0x38dc17086d50dae)) (q (w 0x392442f88e5098e 0xc9c38981c91c8e 0x5042a8835715aa 0x1cc44c586870cee) (w 0x14fe4c7878112ae 0x1b5447286a716b9 0x242a436c2e105de 0x6c1f28e4b86e6))) (q (q (w 0x110c00b80111c9b 0x291429385d1080a 0x1c8a727c7070972 0x242a728c0b90176) (w 0x394470f4e53871e 0x395633a8cb89ca3 0x224272bc0c108c5 0x12cc22f48918176)) (q (w 0x2dc3d74e598cee 0x113404d4e5b85c2 0x93e127834c9cbb 0xe186833f0005) (w 0xc360d481ab0cc9 0x14b418982d50cc9 0x140c2598835129a 0xb5635986770012)))) (q (q (q (w 0x88e2e382230c5d 0xcfe48482ef10a5 0x17cc36a8ce705a9 0x19dc2818aff0966) (w 0x105411142d58d66 0x7fc101834c8447 0x257c35a8e2e869b 0xffc2304503893a)) (q (w 0x1acc33b89e312a6 0x171e0ca8e4e8a5b 0x17d22f9c48312c5 0x9c618089ad04e2) (w 0x1a6c105834705a9 0x2b0a105cc611166 0x17c434d8ac90446 0x220412d855a8447))) (q (q (w 0x17c468d8d050c5e 0x23ac2728ce085ab 0x139467943478972 0x23ac25c819c8beb) (w 0xd1e2e28347189a 0xd1c25c89e311d5 0x1a6e4d68c7e868f 0xc624afcd4f17e9)) (q (w 0x1b541708ac997ba 0x2a3257fc6770d66 0x2204682874109f2 0x2a5410882d715fe) (w 0x23e4105891312be 0x260c33588b308d2 0x1b544a68c611256 0x13e651786770d66)))))) (q (q (q (q (q (w 0x19dc1058223183d 0x10d41e6420b9166 0x258c1d1806f0447 0x260c2b7857f146e) (w 0x156c1a2888092bf 0x33741e6825b0836 0x258c2ca806f086a 0x23e410589130906)) (q (w 0x263c49588b308d2 0x12cc42f87410592 0x263c63084f9098e 0x12cc26187408417) (w 0x84227cc503068b 0x1adc5338d791a02 0x156e2c885bf0cbe 0x1ade13d8d011359))) (q (q (w 0x299e41b89491a81 0x306418982d719fd 0x6346308a0b129a 0x12e433b89071c9e) (w 0x377c63089708627 0xbbc5644a8d880a 0x299c49c886b111e 0x33545e78c1106fe)) (q (w 0x19dc727818d0306 0x120c5468a090972 0xc4e1898b9d0972 0x2b2663082c515e9) (w 0x2f1c28384430a39 0x393c0c184051592 0xb144904ac98972 0x30441bf8a6715ff)))) (q (q (q (w 0x2b245048cd5179e 0xc4e25c84690626 0x249a533c48312e1 0x44c2314ac98906) (w 0x12e40ce8a6697bb 0x282420d8cd497eb 0x394a5fac4b917ea 0x307e25c86771996)) (q (w 0x24aa63fc55b0a05 0x338646e8cdd8596 0x242a673c1950c81 0x34dc2728d019c5e) (w 0x353c7194d058972 0x12e45058cff145e 0xdcc22f4cff8cee 0x3040d083e5002e))) (q (q (w 0x20dc293893d019e 0x24f625c8677032a 0x20e1f180530105 0xb4a69bc1950ba1) (w 0x14740c68d1b145e 0x37c268dc4ef0ba2 0x12e433b8ce71a0a 0x18ec7064d058d66)) (q (w 0x350625c8d368c77 0x24f2706c4330a39 0x1472719c4b91a6e 0x78c27c4e53887a) (w 0x171c49741e39166 0x39860d08c1e9cbf 0x398e21c84f10a49 0x26226dbc4ef1b6d))))) (q (q (q (q (w 0x12042f94e65832a 0x399e24088dc8be7 0x1512734c06b079d 0xc6c5d74e6b8b56) (w 0xd741318af0975f 0x8cc6834e6d86c2 0xe644fd4233898e 0x33423043998bb6)) (q (w 0x234c38488e69cdf 0x110421b8c4c9ce3 0x39ce0ef80508883 0x2c5633b8b1510cd) (w 0x4e609c81370ad5 0x21ca73ac0210e2d 0x90c3ab4e778592 0xb244814e798dca))) (q (q (w 0x39f6162891c9cf7 0x4b273fcd4f10a9 0x2ec2b5412d8e12 0x164c1e74e8185de) (w 0x242741c38300de 0xc740fe409181ba 0x3a1632f856c81bb 0x23d2743c4371a3d)) (q (w 0x2043d54e898592 0x3a362c98a469d17 0xf4c1c18df50795 0x249c6face1d00de) (w 0x15bc2bd8581125a 0x395c1b94e8f913e 0x30441e683cf0756 0x15bc45a8e0300de)))) (q (q (q (w 0x24742c0890e9caf 0x386c0d28df49d23 0x3a3e74789349beb 0x3a4e49785731259) (w 0x3a56496857f124d 0x5a74bc57f10c1 0xf2c20983b7177e 0xe0c0378e831cb2)) (q (w 0x15bc4cb863b1d33 0x24bc2bc89269d37 0x26942bc89709d3b 0x23f42bc88f49d3f) (w 0x24d42bd892c9d43 0x3a962e388d29d47 0x2e944384ea79cce 0x201c3c888cf109e))) (q (q (w 0x1c1c52287850306 0x1a9446e88d10972 0x37742408687173a 0x1e1433c8e668f0b) (w 0x23d23c2cc9b1d4e 0x2dc2b58ba58906 0x32f417084b913ba 0x12e42df8ab30e0e)) (q (w 0x1e145598cb111a2 0x12e45178e670972 0x376446947859cce 0xe0c2c78a4a9bb3) (w 0x1c1c1a34a4b8b7e 0x60c4368d98868f 0x1a943fd89e902d6 0x19dc46783470d0e)))))))) (q (q (q (q (q (q (q (w 0x12e43838a450902 0x37cc5ae4347973a 0xafc1a34d999afa 0x11245258ddd1d4e) (w 0x1e1473387071936 0x33fc5e0478588d2 0x282c4a685cb1a36 0x292e25c8677127e)) (q (w 0x23aa6f9c48312cd 0x3a9e47388df0a16 0x3962754c0cd03f1 0x313449e8eab8706) (w 0x65469b8b411a0a 0xa8a49ec4b90e16 0xbbc63dc28b18f6 0x213c05b82a71d5b))) (q (q (w 0x3a9c1ce8d4f08c6 0x1f444f4879511d6 0x1a9440387fb0e62 0x1a1c33b88df0cd6) (w 0x239c47188d51966 0x237449e88d30972 0x11a43c28c9b0902 0x120446e84b91566)) (q (w 0x10c1e247859936 0x1e144704043879e 0x73c0d787e08f0b 0x32b42d3839d047e) (w 0x255c2858a710d1a 0x19ac34385d909ba 0x1f2440387810a52 0x1fec4f487d10ffa)))) (q (q (q (w 0x1e142408cdc927b 0x19dc5ee8e4e9967 0x33766598bdd8972 0x6547198e610c81) (w 0x11a456484b90e16 0x38ca753ccb319ba 0x12e43858d371a0a 0x20cc21786109c67)) (q (w 0xb9c02a8a510b62 0xa9415187a7035e 0xa1c2ee80b70182 0xc1c4848d7f1cfe) (w 0x72443b82c50306 0x29c4346893d0722 0x27a43f883990a16 0x1fec40187310fa2))) (q (q (w 0x304434386a5100e 0x14a433589310972 0x24e449689350bb2 0x1e5452684691c66) (w 0x32cc0a087851d4e 0x1e3a02accdd132e 0x23946c888911806 0xa4c06c846f022a)) (q (w 0x255c14381cb039a 0xc9c56a8bc51c8e 0xb1448942a5930e 0x1cc44f482a5085f) (w 0x1a9440387fb0f02 0x17cc164806f11f2 0x19ac1ab86870416 0x23e2419c4811306))))) (q (q (q (q (w 0x27a4152893d8592 0x201c3fd87810e62 0x386433586870d4a 0x10bc2f9806f0902) (w 0xa9624089831066 0x2bc47368cef0561 0x3a042b580b90e46 0x297c6c8885f05de)) (q (w 0x262c4c38e47050e 0x20ce39887810f22 0x31aa659c2ef1aa5 0x2bc43af87230122) (w 0x33bc1ae4091863a 0x15ac05c80910562 0x353c42f82ef1d02 0x261c72382871b22))) (q (q (w 0x1cc43c087910902 0x19ac34386a5100e 0x1fec3e885dd127a 0x14a433586870d4a) (w 0x1204152898b1306 0x28dc21785f300de 0x50402a87850902 0x24f6177856a854b)) (q (w 0x118c6a780b710d6 0xb244834cdd8cee 0x1c1c5fa831299df 0x21bc33c83129aa7) (w 0xd5c193832517ea 0x19e46a943138e0e 0x33541db80151aa7 0x1e142348bf5151a)))) (q (q (q (w 0xd72546c7070906 0x1fec3c889e910da 0x1a1c33686a5100e 0x36d4412486d82d6) (w 0x1e243fd8d990d4a 0x39dc26e80e10dce 0x60c1898a8d10da 0x19dc3838e4f02d6)) (q (w 0xd5c3c284810d0e 0x3374677486d8972 0x2dc7204a8d8972 0x382c58a8115026a) (w 0x169406c846f195a 0x1cc44f489e1178a 0x1a9440387fb0f02 0xaac24086870cda))) (q (q (w 0x1b9a5fac3270906 0x32b266ec4dd01c2 0x39ec236c50b08da 0x1a943fd87d113d2) (w 0x33be19386870cd6 0x2fd467782c911f5 0x1e144368795151a 0x243a436c2a500aa)) (q (w 0x2f741524cef858a 0x1e143ca8afe9b33 0x36d66cc886d054a 0x1f840e7821516c1) (w 0x29c4346839d0b62 0x24642ec850b0732 0x14a43358687123a 0x27a43e887fd0f92)))))) (q (q (q (q (q (w 0xb1440187f10ff6 0x1a1c35283210656 0x11b473e43998cd6 0x1a943fd87d113d2) (w 0xe661cc866b0d0e 0x36d41cc82c51229 0x1543c2886d1b32 0x2f744cb40558282)) (q (w 0x4202ac2a500aa 0x1e0a152c435087e 0x12e43e385030d6e 0x16fc2c8852f0d82) (w 0x2fb21ccc6031546 0x24ac4c784f90d6e 0x16fc2c886770732 0xe663018aa31c32))) (q (q (w 0xb1442f82d51225 0x16fc4c781e309f2 0x369216ac3991c32 0x180c55184b918fe) (w 0x17c46f182d2873b 0x78c27c82d5145a 0xe641ab839d131e 0x19dc2c885bf1c32)) (q (w 0x120467041e3853a 0x292c6a08d0485a7 0xe66165893885ab 0x24040f182d305aa) (w 0x164c74c41e38902 0x15423485f305ab 0x33fc680446d8f0a 0x19dc50586fd1a36)))) (q (q (q (w 0x13e649f85cd0972 0x11a427c82d514cd 0x1e1402a81e306ae 0xb2c49341e388da) (w 0x15423482d50906 0x1c1c1ce45b18f0a 0x120c5fa8cee873b 0x16c40f1846905aa)) (q (w 0x1e1402a846d073a 0xe7474c896283c7 0x11b62b78e9b0af2 0x78c16a84831d11) (w 0x154234848108da 0x13bc70440558f0a 0x7ee14481fa83c7 0x38cc16ac2d51be5))) (q (q (w 0x1e14234892f1cbe 0x11b602a8481130a 0x1e144d28d530f29 0x15445d8481130a) (w 0x2bea2d8c46d06ae 0x11b402a894b1c92 0x11b4162891688db 0x19ac34386a5100e)) (q (w 0x16c45ee89a11322 0x1543c28481130a 0x11b416488fc88db 0x1e1416a80550f0a) (w 0x3a6a16ac05508d2 0x26143c2846917ba 0x15616a80550902 0xeca16ace3d08c5))))) (q (q (q (q (w 0x11b62b18565009e 0xd14035844d1a3d 0x19dc0ba8463107a 0x2ebc15845b18b12) (w 0x20cc29680e3068a 0x1e041ab89430416 0x391c143898f0d2e 0x1a1c35288070e62)) (q (w 0xb4c47c89830cd6 0x154240896300de 0x3a1c1a2420b9cce 0x19dc0ba8463107a) (w 0x7dc0718dc48a5b 0x1f7c736825b0e46 0x1bc10588890a5a 0x261c4a189630b1a))) (q (q (w 0x391c4c787811cce 0x15ac05c8e8100aa 0xa1c15081ad0f22 0x1a1c35288070e62) (w 0x260c33582d305de 0x10bc241848111f2 0x217a105c4811cce 0x1204105842f9a9e)) (q (w 0x391c2d8835c8417 0x154240853f064e 0x1b744f487310f22 0xb14489842f05de) (w 0xb4c47c820b0be6 0x1a943fd88071cce 0x12044c1866b0d0e 0x383a105ce670592)))) (q (q (q (w 0x159c3a0861d0c36 0xeac0ed8a65079a 0x257c037834505aa 0x376c46e856f0cee) (w 0x82c4c1857f12c6 0x234a105c0550902 0x82c2348ea51c66 0x82c1a38c9a85a7)) (q (w 0x1e5447542d585a6 0x213c01b8eac868f 0x238c46f88e7168e 0x20dc06680b70282) (w 0x1fec16a834713d2 0x1a94403873105a6 0x233c1058b9d0d0e 0x22c06087a685a7))) (q (q (w 0x255c43b8307106e 0x3044037858d1272 0x12e44778483124e 0x24243528cc700aa) (w 0x2f747198795058a 0x82c5ce868708d2 0x10141f2408b85a6 0x1bf46db8c611aa6)) (q (w 0x82c02a86dd0f2a 0x11bc6018e7885ab 0x2f1456a83271b22 0x25a447a8971050e) (w 0x154416a848312ca 0x354a183c35700aa 0x15436e879516ae 0x1ad452b43478416))))))) (q (q (q (q (q (q (w 0x106c189850706ba 0x28246fd8cd502d6 0x19dc23487071c9e 0x16341a3820b0972) (w 0x1d5a189c35700aa 0x2dc121856b05da 0x4542cf8c030dca 0x169406c846b08de)) (q (w 0x1e041438bc515aa 0x337419389e9100e 0x11ae34386a50ff6 0x3043fb80ed1c89) (w 0x3374235887308c6 0x30441a38313151a 0x27a4183858d00de 0x1fec3c887810e62))) (q (q (w 0x1a1c33b86a5100e 0x2e7425c85510902 0xd5c169820b00aa 0x120c67743078116) (w 0x31ea189c30705a6 0x24543e2833f006e 0x27a41ab891d1232 0x1a9440387fb0e62)) (q (w 0x30406682c511da 0x2f7457f8837016e 0xc4c2c68c11068e 0xb4c0458357060e) (w 0x1543438b9d0282 0x82c33c820b0972 0x120c5438ce88117 0xb545c384dd065a)))) (q (q (q (w 0x2e2441b80b71592 0x393c0b5818d0306 0x82c5ce8ba10b8e 0xb240458de1116a) (w 0x22aa169c08b1bc2 0x2d9a16ac8b70afe 0x20dc060811106ea 0x328c3838a451136)) (q (w 0x44625c8c111126 0x20fa183cbdd0415 0x2b8c0ba88430af6 0xc9c1438e0105de) (w 0x3a3c5c182c5170a 0x2e0471987950896 0x2dc06683071cae 0x11a45ce8111106e))) (q (q (w 0x22c25c80550cee 0x442183c20b05a6 0xb4c04583070592 0x1c5a045c0550416) (w 0x284c6b741118142 0x38dc71587af104a 0x216c1778cef0cda 0x25c441b80b7019a)) (q (w 0x25b4165892709f2 0x50424189691d12 0x22c2f9839d0aa2 0x399a105cc9b00aa) (w 0x15410585851bea 0x12e455940558116 0x156045820b00aa 0x22e17781771631))))) (q (q (q (q (w 0x23aa105ca8b1b61 0xcc437142d39bce 0xb8c15043078d62 0x1d643aa81b103fa) (w 0x38c6c8867303a2 0x1cc456982930562 0x2882189c2870f02 0x16342b4433181ee)) (q (w 0x13ac5e14347874e 0x13e63ff86a488d7 0x14b647f8c711261 0x2db229fca350dc1) (w 0x31641b9459f8bda 0x10fc3008b9e8b4b 0x144a2d8c1ff07ae 0x129438b44d389a6))) (q (q (w 0x17360a0871d0f46 0x180627384ad0a3d 0xaf230ec4f11c21 0x229c4b7468d81ee) (w 0x267a35bc98d1332 0x1f623abc6510cb6 0x101422947838dfa 0x37c2202c3db07be)) (q (w 0x1ad420284491566 0x61428e8677095e 0x236a202c4af0a42 0x11ea3c2c911058a) (w 0x34bc1da47a38ca2 0x1f6617788088f8f 0x4fa3f0c0551251 0x1ad441b849f05ae)))) (q (q (q (w 0x1ad433b86d5095e 0x4fe20284af0a42 0x24e444789b91241 0x1016271813e85af) (w 0x38323ffc3a108ed 0x1074317483389d2 0x151c1158b0490db 0x1ffe27487fe9113)) (q (w 0x1662480c4e918f9 0x3084591837304f2 0x246600b801b0022 0x1e7a4a5c6a11a15) (w 0x5c1da495f81ea 0x111462649b98826 0x2b3400b8e4c9417 0x6842294a13888a))) (q (q (w 0x17442718a131c9e 0x1c2c25c8bb50a42 0x13a46864a13832a 0x292e3288476945b) (w 0x10145a082cb1899 0x1c2c0ca8a131202 0x284e32c847c9203 0x1b3636686370d9d)) (q (w 0x9e252bc4b515ed 0x29c6425847b0926 0x2a1e2fb83ad14d9 0x2a2e08080fb06e5) (w 0x2a362da85ad0a9d 0x24ce39e804f1265 0x38bc551c4b708bd 0x1a9c646847a959b)))))) (q (q (q (q (q (w 0x195c1fe4af78cb2 0x2db61ba8476960b 0x1a925cfc4cd1ad1 0x19ac53d87cb0c7e) (w 0x1f2431e8abc8c7f 0x204c335882b0d92 0x18d435247cb8c7e 0x1e243c689c914f6)) (q (w 0x2ebe61787888c6b 0x18225eec2ef0c11 0x1aac661460985e2 0x2fb62538be50d96) (w 0x19ec36584a11975 0x69c0d5856897eb 0x3086457869d074e 0x30be27d84f51831))) (q (q (w 0x36141e2877d0b49 0x23da2d2c3a70d3a 0x69c5a94c7b80aa 0xbc41ad4b538356) (w 0x31fe2df8e5498fb 0x5400780190f3d 0x32ee33b830c991b 0x1a943fd89e91b56)) (q (w 0xb5416287c5064e 0x31fc3d0866b191a 0x694466830b0d06 0x1a742b28569040e) (w 0x3c46480550f82 0x69c0d580150032 0x31fe3598cba8617 0x1543e0869d0616)))) (q (q (q (w 0x6400a800f1192 0x1eac4f3886e8617 0x1a343e28327064a 0x6a400c8c8d8636) (w 0x69c34e8015001e 0x126428e88b2998f 0x186430d8485092a 0xc3465c85eb0536)) (q (w 0xb542c0867b0f5a 0x1e9445d820d034a 0x1b0400c8015001e 0x1a0c52d86e08537) (w 0xe3a16ac6690d52 0x19fc1fe84ad1c5e 0x225c0688a2f16a2 0x3643e282b1050e))) (q (q (w 0x64275847b0cc2 0x1f1230cc015001e 0x13ac30c86610d12 0x201c3c084851166) (w 0x6400a800f0f4a 0x1f142758ca08c33 0x1a9424286891166 0xa6c16a87ab0c32)) (q (w 0x15941d685d7198e 0x6ac0d3869d0ad2 0x6400a800f0f4a 0xa6e45d830b0cd2) (w 0xa6c185c483115d 0x5400787a50f4e 0x19fc154429b8032 0xbc417a8897147a))))) (q (q (q (q (w 0x18660d281a905c2 0x54007830b0f49 0xfcc5e8461b8032 0x1b244dd89cb09b2) (w 0x27a43e289ef15b2 0x198423d8791139a 0x104440387fd0ff6 0xb546b486a5099a)) (q (w 0x229433486190d52 0x640078469117e 0x2bda650c683002a 0x15ac4f487c501ee) (w 0x1fdc35282ef0ff6 0x1e8451780b70cd6 0x742a684c307fa 0x353c33b8cbb15ae))) (q (q (w 0x6943418ca11192 0x5400c800f0356 0x1f140d188b28a9b 0x1fdc00e856b0f7a) (w 0xff405b80d1019a 0x194c35386b907ca 0x19a400a800f0032 0x13ac3308c629943)) (q (w 0x186465084851166 0x1eac4f38c7f1192 0x1e9c10682070a9a 0x323400a8019001e) (w 0x643d381a70352 0x13822a6c015001e 0xb243cf44e18f7e 0x2d4c1d6854c8f7f)))) (q (q (q (w 0x1e9445d861b0d3a 0x15bc00c8015001e 0x1a343e2454d8536 0xb5230dc31b064e) (w 0x13ac4f788cd065a 0x1214459847708fa 0x15742eb856f001e 0x393c2ff468d88d2)) (q (w 0x31fc23e8421020a 0x12144598477106e 0xb143cf4c63840e 0x6a400c861a991b) (w 0x186e0d38015001e 0x1e9c3468c631191 0x31d400c800f0f4a 0xa6c2a6855d002a))) (q (q (w 0x643d2830b1176 0x1e7a14dc015001e 0x3c00c830b8b1a 0x215c449454d802a) (w 0x1f2c30883790852 0xfcc6d6455d8b5a 0x2ae4190832b0d92 0x2d5c16a86a915b2)) (q (w 0x27a43f8855d0f5a 0x1ff43fd8803139a 0x186470d86a50f42 0x642a68c210d0e) (w 0x22940d28015001e 0x33ea2aec669117e 0x96c3e283270a7e 0x1aa403781f7058a))))))))) (q (q (q (q (q (q (q (q (w 0x386c7018b571126 0x5400780190c32 0x308434381a7034a 0x37aa29fc55d0ade) (w 0xcb43e2886f0d3e 0x6a400c831b064e 0x6a60d38015001e 0x1e9a2aec53f1175)) (q (w 0x5400780190a7e 0x1e7a29fc29b1176 0x1543e0869d068e 0x69c2eb853f1192) (w 0x5400780190356 0x2d4a29fc29b1176 0x16dc55f468d874e 0xd6c3648925180e))) (q (q (w 0x386c3c889cd0f42 0x136c26b88070ffa 0x6946b486a50c32 0x1a0c33488bf114a) (w 0x1aa445d81a90aba 0x6400a80551192 0x1344459455d801e 0x1e2408a89e90306)) (q (w 0xd6c43780d9016e 0xbc44a0895b1182 0x7dc164825b0fee 0x19a40d381a500de) (w 0x6400a80551192 0x22bc2a6879f001e 0x3c00c80150d1a 0x15720d4c8bb0352)))) (q (q (q (w 0x6a43e244d18ade 0x6426885650d3e 0x6ac0d38015001e 0x6a645d868d115e) (w 0x134623084a10d99 0x1eac34b830b0ac9 0x22ec14d853f0352 0x643d381ab034e)) (q (w 0x1eb20d4c015001e 0x1e8449288930b2a 0x1fdc151864917ea 0x3c00c80b701a2) (w 0x543df429b802a 0x1b3229fc00f0032 0x23142d68c951a76 0x33443d088930b2a))) (q (q (w 0x273414d853f0fee 0x201c3fe87310f92 0x1a142b786a50c32 0x15446486690352) (w 0x5400780190f4e 0x36f4037879e8537 0x540d4855108d2 0x5322a6c00f0032)) (q (w 0x5e442688b30976 0x1fe44e2816b02ea 0x7dc12d827d1022 0x14fc18a889300de) (w 0x186410681a70402 0xde45ff85ad0f5a 0x1a943fe87c90a9a 0x37f433486850f4e))))) (q (q (q (q (w 0x15446481a90aa2 0x6ac0d28a470f42 0x5e600a800f0032 0xa1c44982c50f89) (w 0xc5600a800f0032 0xa8a0bcc29b02f1 0x1a944038731062a 0x34452387f71bfa)) (q (w 0xa6c0bc80b70c32 0x1a142a881ab034a 0x15446486690352 0x5400780190f4e) (w 0x5e424187a482f3 0x5e600a800f0032 0x3dc3308ca908f9 0x14d4268429b8d42))) (q (q (w 0xe6c3ae431586f2 0x123405184590016 0x14a445f88a50d86 0x2dc49e400b8fa2) (w 0x1e9c6a78837003a 0x154414d87c50ae6 0x6400a800f0352 0x13ac3808db88737)) (q (w 0x1eac353869913ce 0x2c3d68ad90d96 0x6c418a87cb192a 0x1f244e68acf06f6) (w 0x1ff43fd80b70e62 0x1864352856b100e 0x1214459839b1192 0xee414d87c5050e)))) (q (q (q (w 0x1a142a8820d040e 0x6400787c10f4e 0x15cc294866d002a 0x2abc43d420d8352) (w 0x1eac0fb89e704b6 0x2c3d68ad90b2a 0x1f2c64a806f0b6e 0x2b3c0d883151126)) (q (w 0x18640d381a5050e 0x1f2440387310f22 0x1a943fd87fd139a 0x1f0433686850ae6) (w 0x2e00a8019001e 0x2c0d3cc8d0f89 0x2e00a8019001e 0x3c00c856b034d))) (q (q (w 0x2dc00541a7802a 0x2e2b98619034e 0x2f7443789ef17c1 0xf945de83a1119a) (w 0x277441b84b31166 0x1f046a7801d177e 0x69e0078019002a 0x64350856b0f89)) (q (w 0x2b5a1cdc015001e 0x5400780190742 0x25c60088b288b3 0x1054083810519d2) (w 0x133400384e909fa 0x11dc1f2861b08fa 0x31fc35a88cd08b2 0x69c05b839b1976)))))) (q (q (q (q (q (w 0x19dc03e801d05de 0x2c4648bbf1a9e 0x8042b9820d1156 0x1f043d381a9040e) (w 0x19b400a8019001e 0x15e452388aa800f 0x2e0d581a50ade 0x1eac35386990619)) (q (w 0x118c2508ad90d96 0x3c30c87af016e 0x69e33680150032 0x2dc41b84851165) (w 0x69c4648d4f1c86 0x3c3d2829b0f8a 0x1e7a0d3c0150032 0x1cc44e681a71d1a))) (q (q (w 0x2c35288070ffa 0x19b400388b70cf6 0x1a142a881ab034a 0x643d387c10352) (w 0x225a003c015001e 0x3c00c80070f7e 0x178c2704007802a 0x1e0bc80068017)) (q (w 0x11e4640841f02c9 0x69e20f816882f3 0x2cfa0d4c4130769 0x646c941ab896e) (w 0x3e0038015001e 0x99a00ac5ad1ba1 0x1552100c1fd0ed2 0x3082103c55718ce)))) (q (q (q (w 0x12ec230420d8616 0xc2e0c38b2c84cf 0x1482186c3f70a41 0x1166271839b895a) (w 0x12361ef84e31141 0x33ea268c5ad0f95 0x19a4354832715d6 0x12dc25683e48a6b)) (q (w 0x15360788a888a7f 0x2db22aec00f1c95 0x176416a461989d6 0x1f9c3d5861b8aea) (w 0xdd423b869d0d32 0x1a362ae87a9001e 0x207c334857518bd 0x1a0434e89c10fce))) (q (q (w 0x2f145a887f68d87 0x1f1469188250f02 0x1b0c23e80d901ee 0x1a3426684eb0f56) (w 0xdd41b9855d0f52 0xdd423e455d801e 0x353c3d4468d801e 0x1eac2ba85d905aa)) (q (w 0x1a3434e86990fce 0x5cc0bb81d313de 0xf741f1855d0e82 0x1576234800f07b2) (w 0x1a643e283270f55 0x2fbc43d468d8d42 0x1eac193832d0f8a 0x1574346800f06ea))))) (q (q (q (q (w 0x27bc27f847e8ebb 0x2136234817310f6 0x1d7442686190e81 0xdd41f1855d0d1a) (w 0x157600783d907ba 0x2d4400e82ef0fed 0x42423246199a9e 0xdd41b9867708fa)) (q (w 0x342a3aec699001e 0x213634c800f06ea 0x21be14382f11a39 0x11f406c8b510fee) (w 0xdcc42687c50d12 0x3c34c855d06ea 0x2db23aec75d0f52 0x1f14192887b09fe))) (q (q (w 0x1d740078699109a 0x21362258b6a8ebb 0x242c2c08d690f51 0x1fe43cf884d0f4a) (w 0x1b9c3c4835f04ca 0x1574007837506e6 0x14143e2875d0f56 0x11f406c80f101ee)) (q (w 0xf8c1ee875d06ea 0xd72282c4cd001e 0x186641287910c32 0x1b0c3f387a9195a) (w 0xdcc26685050d3a 0x3c3ae87ab0aba 0x1e0460982b08a0b 0x1f6c57c88070c92)))) (q (q (q (w 0x176416a87a90c32 0x15741ba83730aea 0x1eac3418505001e 0x1a743e287e70eba) (w 0x3c2828b6d0d42 0xcb44f7847c8a0b 0x1d743d585050d1a 0x1416234800f06ea)) (q (w 0xf742828d931781 0x141600783d907c6 0x15a42b182530bfd 0x186633f845e8abb) (w 0x2d2a346c94b0f89 0x6bc64b46c3816e 0x1d763398b1d05f2 0x6bc35584a91865))) (q (q (w 0x358449286cd0c22 0x1f244e687f1197e 0x16b433987fd1006 0x1f9c308c6a505f6) (w 0xf2c00e84290b1a 0x15ec0378e6f078e 0x117c33b87a90d0e 0xda41b587a10ce6)) (q (w 0x1414612837506e6 0xf641ee83e31bbe 0x1b323e2c79f001e 0x12ec00e82fb09f2) (w 0x12043a047f98942 0x1ea42bd85ad0ff2 0x199c33d86770f42 0xf741f18505184a))))))) (q (q (q (q (q (q (w 0x1fe63e2800f07b2 0x141461280551a1d 0x3c1ec83dd07c6 0x18443d0484d8f8a) (w 0xf2c214856f0b26 0x74338806f078e 0x213448584bb0f52 0xdd41b9836908ca)) (q (w 0x1fe43e2879f1bbe 0xf742828c250d22 0xda600783e307b2 0x1f9c2c6806f0795) (w 0x377c1ba837306d2 0x3c1ec83dd07c6 0x1efc3fb43698f3e 0x367c528436986d2))) (q (q (w 0x12a425282eb05fa 0x3094241836885d7 0xf8c1ee83d90a0a 0x60c0984369801e) (w 0x13a4697413189e2 0x1efe2718d2e8c23 0x29b23e2c1951419 0x197c35c86bb15de)) (q (w 0x1c0467985eb0b16 0x4fe37e813e8ff3 0xfe40e280290791 0xf264cf8545045a) (w 0x1d8c66182fd0d91 0xfe6067846485fb 0x34bc07587e906ed 0x1fa632a865b08f6)))) (q (q (q (w 0x1ecc20582eb1249 0x1ff44e685ad0d52 0x200c3f887fb13d2 0x21364f48cac85d7) (w 0x14a41028bf906b1 0x1fec3e888070f22 0x1c0425d8dc8840b 0x2484143889886b3)) (q (w 0x29a44e68d2a9133 0x10ec2228bc6914b 0x167e1d6859e9157 0x7fc110822d16f1) (w 0x15062a08464916f 0x3a2a45fc0351c2d 0x5fc08a80950182 0x231627b847a9183))) (q (q (w 0x232633882f11631 0x232249ec26115e1 0x28364908b7d050e 0x26d44cd8b831185) (w 0x2e1c35248c3936e 0x198452588b10742 0x2e0a544c4e908ca 0x1a942b78b8706da)) (q (w 0x2a2654489810d0e 0x1ff454481c111d5 0x12b425b88a50022 0xd401888bf0942) (w 0x2a2633681ad0052 0xbc44528b01053d 0x2abe40387310ffa 0x20dc43580b707c1))))) (q (q (q (q (w 0x1cc455789b71a9e 0x15bc35243e1900e 0xea45d983cb155f 0x22a43d58a2100b6) (w 0x3344018838307a6 0x14ac60288ea9573 0x241a55fc56f1d3e 0x19a433689b70cf2)) (q (w 0x38bc5518bc695af 0x2bae33d84e909c6 0x2afc47581c10f55 0x1a9433088b0957f) (w 0x12144c78ad715d6 0x3ac575847a95df 0x2afc34e8485131e 0x23aa55fc9711d3e))) (q (q (w 0x2ae43368907037e 0x25c255fcabf1573 0x2ae655f8aef1572 0x1afc3d58c2b1241) (w 0x2dc0d68a4f07a6 0x26da55fccd10062 0x29c443584c305f6 0x30ac3d580a9018a)) (q (w 0xa7c35f89210d42 0x2afa538c0b7119a 0x2afe55c88070e62 0x2bac577c485131d) (w 0x12dc4dc4af98cc2 0x2cfe2908525095a 0x1afc53487fd1571 0x2dc5278af91242)))) (q (q (q (w 0x2be655f8971035a 0x70c08a82db1699 0x60c0b48127037e 0x20641f0888f120e) (w 0x2b5c0d682f51572 0x20dc4db84bb10d6 0x198449083fd1372 0x107c55f8a271d3e)) (q (w 0x38bc1d787ab016a 0x197423c8463095a 0xd44548aeb08f6 0x70e33d8af908ca) (w 0x1c41b388890131 0x45429282cb058e 0x107c0e18939032a 0x289c71789b9075e))) (q (q (w 0x118c57584ad08f2 0x14f455f854107fa 0x119401a88a90a86 0x25c2038c67b15f2) (w 0x263c55f8099890a 0x106c717407180e2 0x1a74513847d0926 0x158c21084768387)) (q (w 0x108423c42db8d3a 0x12c62a43e1883a 0x131425a80108097 0x51663b81448a7b) (w 0x22fc25b84ad0021 0x22264f888588a83 0x2ae627184ad19b5 0xd4c50681d90fd5)))))) (q (q (q (q (q (w 0x5340b581911272 0x1eac1da80b5025e 0x2b3c4904353911e 0xbec3e78731058a) (w 0x52c294886b0a76 0x4c1d88133134a 0x21641bf8b8706a6 0x7fc10182290456)) (q (w 0x241c0e3841b09da 0x19fc22d847d08f6 0x19ac0d686510cae 0x26dc01a83791336) (w 0x30e2009cab9106e 0x2ae400983fd1112 0x7d44cd4013806a 0x4ce5108df71766))) (q (q (w 0xea432e80b50f55 0x124c24b847908f6 0x1f243fe813286a7 0x26946fb85290a76) (w 0x266c33581ad1442 0x4c4c7809906f2 0x17fa009c0351152 0xb14475413384b2)) (q (w 0x23ac527801288b7 0x14a444c47cf80e2 0x266c0d689a508b6 0x23ac00980b706f2) (w 0x1eaa22dc7cf00e2 0x1a7423e83b10182 0x1f3c6fb845a8f9f 0x1c44758013006a)))) (q (q (q (w 0x2d52009c0351152 0x1eac1a384930152 0xa401f81e9178e 0xf141e58435087e) (w 0x1a7451083a71786 0x15bc5c38b831bee 0x116e33f8c5a83d3 0x71c45b82cb0e21)) (q (w 0x21aa22dc7ab08b6 0x12d43cb88a51c3e 0x22fc1be89070942 0x90c22d801f037a) (w 0x14e42ac89fb07e2 0x1fec3e487d10a76 0x39644db86a50ffa 0x26945d98bc70a52))) (q (q (w 0xe841d383a9087e 0xf2c1e7836d0722 0x6b44d7859500de 0x4c0f4899b0cd6) (w 0xfc61dc807111d6 0x22c45d981d9068d 0x16b45d687fd0d4a 0x194432a8677136e)) (q (w 0xc445f84650942 0xd1e4da866b035a 0x1eac32a884b08c9 0xf2c20a805d0aba) (w 0xe9c5e1858d16e6 0x350c4db445b8d3a 0x118423284a10cee 0x32fa2acc9b50cd6))))) (q (q (q (q (w 0x26dc2d686a517f6 0x293a2aec9b50cd6 0x1a94403873114e2 0x15642ae867708be) (w 0xd1c22d89a51766 0x266c33581ad07e2 0x1c4475801303d2 0xfc64858aee868f)) (q (w 0xbc449082c11271 0x293c05b829f0d7e 0x1a944038731035a 0x19ac475801303d2) (w 0x2bba14fc0711336 0x229417d886b0976 0x1194250867f120e 0x1a943fe829f08c2))) (q (q (w 0xd1c4b8866b035a 0x266c475801303d2 0x12dc6e3407180e2 0x1c41f889b683d3) (w 0x4e009834712e2 0x23ac00982c51161 0x1b2c2508a2e8027 0x303c48389cd0c92)) (q (w 0xb5c0708a0d0f16 0x19a434381ad111e 0x1544db82f506ae 0x226c6fb40718556) (w 0xa7e4db86691186 0x38944da8265108d 0x3043d5829f114e 0x205c6bf83610d4a)))) (q (q (q (w 0x370c3e6878b0ffa 0x2a243b88a690e62 0x7cc1648907159e 0x1bc57f80710306) (w 0x120c2408971131e 0xbd43348687035a 0x4c4c08055136e 0x1bc533407191d6)) (q (w 0x115a14fc98111d6 0x120c4c042c182f6 0x223c1628a0c85af 0x8a4115814b0236) (w 0x6b45178907038e 0x263a114c3d3019a 0xfc625d83478902 0x26dc16b89710452))) (q (q (w 0x2602114c98100aa 0x283448342d787e2 0x263c26482c911e6 0x39bc644888f0902) (w 0x33402a89b7119a 0x8a43d582d714ce 0x8a614f8981035a 0x241c1788a89068d)) (q (w 0x1544db8229037a 0x1c443580131302 0xb403e407191d6 0x22404d80970442) (w 0x12dc2568bc71156 0xfec74189708443 0x8ac03e81c70906 0x7bc1648dc31182)))))))) (q (q (q (q (q (q (w 0x263c0348221117e 0x5b40bb8847111e 0x71e0b5886b02ea 0x2744478171108d) (w 0x7bc1648dc30f6a 0x25c44c781f303ce 0x5ac2418481022a 0x53204ec1c7019a)) (q (w 0x6e40f3c1471622 0x15404e802d037a 0x71c066816b06ae 0x23ac0f881c707e2) (w 0xe64009898100e2 0x5d41b0401391d6 0x138c23d402d85ea 0x2761d3859880e3))) (q (q (w 0x1fa20dec38507f1 0x36ec6758bc70926 0x4c2c78a4708be 0x2602009c67b0706) (w 0x118a009c0130902 0x43c5b141c7896a 0xe9c2c48a211152 0x21ac6a789b6821f)) (q (w 0x340c011873683e3 0x2b3c35f853b0a72 0xbbc0f841f38ce6 0x9e411141f185e2) (w 0x11942598385178e 0x23345df867713ba 0x11f41a98cd88443 0xe1421a88a9178e)))) (q (q (q (w 0x88e1e583cd14ca 0x96c13e8ccf1021 0xe442aa85d70c56 0xc5441585ab0446) (w 0x2dc11089b70e22 0x31a40f981f10ad6 0x1cc43e489cd0fa2 0x201c3fe87fb0f02)) (q (w 0x14a434982870d4a 0x24e44d289210ae6 0xb2c08782c500de 0x26041dc8509135e) (w 0x4c4cd86730902 0x23aa009c8eb0b2a 0x26400989070592 0x26606682668027))) (q (q (w 0x118a087c4bb0a3d 0x1b82063c67f018e 0x27a42e68d230822 0x1e2401080b90072) (w 0x23245718d1d0952 0xa1c55a8c3b06ba 0x19c4193868f0d52 0xc944f041f385ea)) (q (w 0x88e3808bfc8443 0x132a114c0eb08f9 0x42115c3d707be 0x3062133c2790742) (w 0x9e6249841507ee 0x129c14fca3d08c5 0xe2469642d78942 0xd4e2568c18868f))))) (q (q (q (q (w 0xe66222843b1831 0x24a064c0c90229 0x27ac58d425984b2 0x233a1f8c6a91386) (w 0x3ac3fb43f980b2 0x1bc46743fb81ea 0x116e6cd802c88af 0x117a264c18111dd)) (q (w 0x99c23e453b8986 0x3fc5df847b09ee 0x157637387888ab3 0x289c07e80f916d9) (w 0x36bc6e38c1881fb 0x30622e6c4051686 0xe6239bc4390886 0xe66290852709c6))) (q (q (w 0x12c451684bf1831 0x14821ccc18f0732 0x148e5a185231816 0x1cda3e7c4ed02fa) (w 0x2166290852709c6 0x2932444c4491749 0x3fc23d489986ae 0x7a41a940ff8d42)) (q (w 0xd521a9c8591686 0x128460848598762 0x21cc47684d507e2 0x22a607883fb01ee) (w 0xe441d3850b11f9 0x12dc2778c188a17 0x13c57348ab8926 0x233a45bc5630aca)))) (q (q (q (w 0x29d41a948bf84f6 0x5c4414435391f2 0x230e0668cd09183 0x233647c848511ea) (w 0xe0c04c47cf8f9e 0x120c24088f511f2 0x21cc3e788f711e7 0x1e4401688511182)) (q (w 0x19a434186a5100e 0x1e2c31e8aca8f9f 0x2e4c0ba802d1022 0x148a460c66910a2) (w 0x23dc46684eb031a 0x13ac3fc452391e6 0x1a1c47c88fd11ee 0x230440884a70d0a))) (q (q (w 0x5d45c98669112e 0x1f3c48348c190a2 0x23bc12d88c10f9f 0x230429187ce9183) (w 0x22fc477825b119e 0x1f3e14c80b48a47 0x22fe33d8acd1831 0x2b423d84990cc9)) (q (w 0x2c433240ad8152 0x118c23284950386 0x14ac34e867b015a 0x2c634e859e815b) (w 0x70e71785c112d5 0x1fdc05680b11832 0x233c4818c051c3a 0x23d475085810a56)))))) (q (q (q (q (q (w 0xf122cfc67b0ade 0x23065e183a704f2 0x19c02e8d9708f1 0x23361e283cb04f2) (w 0xf4c479c0cf07c5 0x33ac44b843f1832 0x334455988cd0752 0x38144678e830706)) (q (w 0x167c1c18ab31182 0x1bc61b459f8ade 0x233660883fa9183 0x2f0c51088c104f2) (w 0x2e845c08df9119e 0x824128459f8b3e 0x15b41aa86650bfe 0x34bc1d88499185e))) (q (q (w 0x8261ed869d0efa 0x11940188ce3119d 0x2b410487f7071a 0x11f2104c52b0cf6) (w 0x1a743fb83b107f6 0xd562c388ce84a3 0x38bc22f84030a8a 0x14ac33d82091832)) (q (w 0xeb41aa82da8413 0x1192104c52b0412 0x19ec06080ad1c5e 0x14ac6028e1d0fee) (w 0x233c10485830162 0xd5661789e48413 0x18b224cc7c718d9 0x15b633d854703de)))) (q (q (q (w 0x19a4332c4f90f65 0x12842b685ab13ee 0x104c3fb80c108c6 0x14bc2cf83e119da) (w 0x82447e86850cf6 0xe241aa89070c06 0xfec23c87e9119e 0x148c41743e1871a)) (q (w 0x150c0fb827d0c46 0x148e301852f13ee 0xe742a1c48511f1 0x20bc17a8d74873b) (w 0x1c4455c8d5b147a 0x16402481ef0c56 0x133423c82d50bae 0x167c48389051ad2))) (q (q (w 0x1fa43c8854717aa 0x35a435284cd100e 0xc9c1ce89050cd2 0x167c1658a4d14c6) (w 0x82447e86850cf6 0xd54483838311ea 0x233c1c4838d07f6 0x138c2a141ef9c5e)) (q (w 0x284402c85228adb 0x38bc0f7856d17aa 0xfec1c188f50b3e 0x150a0f7c8cf071a) (w 0x7bc1f0852389d2 0x9620f7c38311ea 0x16044814259884a 0x19ec1c743e191ea))))) (q (q (q (q (w 0x118c1fa83c10adb 0x6f41fd43c188c2 0x9e4311c4791496 0xfea388c41318f6) (w 0x121423c88f9055e 0x104c38888f518f6 0xeca388ce3104f2 0xf821d9c73d1266)) (q (w 0x12b460c87370866 0x167c47b8e2707ee 0x19ec295899e8e7b 0x15bc5c088c18706) (w 0x30642198e269267 0x9e45e188f707ee 0x25ac2568e2692d7 0x25ae13c8bc311ee))) (q (q (w 0x23e42568be91831 0x23d4241848511ee 0x33ca4b5c3f712d6 0x22a447d49f78e06) (w 0x11e4481890719a2 0x99c21a8bbd019a 0x9e444b8c190996 0x22a6284890507ee)) (q (w 0x28363348b931031 0x23b407888730e8a 0x23ca508c8510cc2 0x11ec32884650182) (w 0x225c1d483bb1422 0x12d4482873d04f2 0x23d431187111152 0x9e4240848511ee)))) (q (q (q (w 0xce45bd82d48c47 0x1b6c4768873120e 0x120c47b86610a9a 0x1cdc209843311ea) (w 0xfdc13c84ad1832 0x25ac39e8711120a 0xb5213cc62311f2 0x104c36d46238672)) (q (w 0x1cf61938c468e23 0x191436582f5053d 0x1f441728c330aaa 0x1a943fe87fb139a) (w 0x122447886850cd2 0x15dc33d85b30b6a 0x16b447d8ab311ea 0x35c416a429f84f2))) (q (q (w 0x1d9463689070bb2 0xe441ca839311ee 0x2acc47a8577053e 0x16d42d685b311f6) (w 0x122413c88ff11e2 0x1340d4429f8aa2 0x120c47b8c6d06aa 0x19a43f689070aa2)) (q (w 0x23d42ba829f0852 0x23341aa439387b6 0xf6c13c848111ee 0x185c62f87ee872b) (w 0x112c417857784ca 0x241c1c9839511f2 0x15d434286690fda 0x14fc29f0852)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,77078356160951919358484642),(3,1573027),(4,1148557009375518910),(5,172881887584468717800025651669693069017118),(7,163),(8,119860593524869),(9,139654150996065),(10,128452980529036716476596272),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(22,11806479192864883712017),(29,108203214755541699262603271),(33,1044949476249731207),(35,113260906135695),(37,609136625549358428175966994583),(42,2072663),(43,69822882498108619129757831),(48,936859236700397701),(56,1108009218089869462),(65,4442283510990026350577335271522436),(69,287231407963689860433635999773),(72,231980319633815932900298316118758548457986450704711684),(76,15101100189),(78,8892371098751414640836),(83,15827698258648691277843),(86,1040457422702567571),(88,8892375605650516533455),(89,100067639189659),(97,968373436358566035),(99,14765432979),(100,720662262109503621),(101,1491011),(107,990901331576504454),(110,118780872779649556926545964),(121,100616589467780),(126,74357461301979073706451076),(127,122060220588191),(135,1013431975908999325),(136,126113435359428612),(149,8302034753246612496544),(150,76473450484245892672528553),(152,1013423726283423879),(153,1144046262788145295),(156,3837341632337058996253),(159,1148557008301703387),(160,67),(162,4422030815271789737242769453383820),(170,127008023036054),(171,1753254225954763819422961832527388271059811970501207703556),(177,8781695141207319584934),(188,549710363109187388973622886534),(205,8117468200329144336445),(206,1148550411231920335),(207,1612345298226036774),(208,16980254925),(209,140202833797303),(211,67103020836979225140650134),(212,1035942826683719814),(213,1153045213423935648),(217,32038674276312695781498884),(218,1315106069726666756),(219,119687567144360528807575596),(222,16376209541),(225,73753367367593330296340685),(226,810742502202318980),(227,134155116716180),(231,32038674285319895036256262),(232,1324114368627269638),(233,981897982155915292),(240,819750800968704134),(241,9408920465212465315952),(242,1035927981531652230),(243,5111711971772587458231506138464396),(244,1153054010859167904),(245,7342691439533838475398),(247,72846340952474134397747252),(248,1143983578947231797),(249,314474552821352054828417941533),(250,206716105719909),(252,8117468215722508525716),(253,6247269390239409452149403950399494),(254,1769972931565568044),(256,32038895664264827462058000),(258,7646760605861822893731833157378080),(259,59489565169092874325779411905010057288),(260,1040457422433845300),(261,285878856063415881603858892392999180880836598174089247),(262,69822882408029478682918998),(263,421969742839352174943318742096617521856516),(264,102266259734690),(269,107598678058756990325727277),(270,13577312602188096577573),(272,11437373174605322559519),(273,77077913376038260135559344),(275,9445818464106941382829),(276,135254360244371),(277,1135030266232430748),(280,125909182161044),(281,626473226597592412882832957588),(284,108210298305266000844955695),(285,1026940575633997924),(288,11437512780695877312527),(290,120960038019220),(291,8191250673024489439367),(292,128452426897000134244352014),(295,7084410014100092149918),(296,8523364134939542978612),(300,131402243891334),(302,1441187618040832017),(307,8043748802220925706402),(309,837766848812695697),(311,869296994543485073),(312,5192923329041194462796328870584482),(315,14093884494344469831742),(316,121510062096436),(319,17614238560735380151424580822902341649),(320,118479379190005248588890142),(321,13909417040410885677094),(325,51177428023221085793878941840464576518),(329,1396163717401862163),(330,9224471042172615352503),(333,1035946125218472070),(335,4442365216542411189439485031489588),(338,1085487370991116421),(339,11275509812),(342,1396149973036613654),(343,16980385925),(346,63473212966842433723142138420552802348),(352,999920074226901139),(360,130870721258093759498174490),(361,1144014372185055295),(362,572025879535616062),(363,1098947035065458740),(364,1013429776953188487),(365,8560329705974398574790),(370,14020088509750529499195),(373,62642445476904501575201048702302568477),(382,37363872916020383205422857533858124810202204454941),(383,869298643609600157),(387,14093884494344268242999),(388,9445872513898734166197),(389,9445746393866908999839),(390,9445746397715266904224),(392,1139514621251829917),(393,4828271966373406593117130012688183737151037486),(394,114853413662641073013882917),(395,1135012671898681500),(396,287228385649131817761157406740),(408,127008023060663),(414,63475768852545530715811022044098576478),(415,7084369465202650300469),(416,1720444882952806462),(418,1139533865859792992),(419,125909182554260),(420,15385147558008279416877),(421,633902378027486230457500319903),(422,864796144030818462),(423,111225344855152482161532945),(424,1144019871287656606),(425,77380144754352677559205940),(426,9408807863674022838324),(428,1148550411231420573),(436,80273342496881),(437,15369732292),(438,8892375602350102446216),(441,887298196832829572),(442,896305396087570564),(443,124804368744580),(445,107599010100150317097787465),(446,1459208065542299652),(455,1026932878649892996),(460,77379554458542322947858484),(461,1153045214564933792),(462,76473450452692105360384052),(463,12027664488512367419398),(473,77077913371533560258347208),(474,1035941177416278150),(475,1035945575865442438),(480,990906826919846020),(484,2810226050486519311394213848618445100086001829),(488,9445881516150522241214),(489,15369576595),(490,15053020595190753755202),(492,923326993851793540),(494,932334193106534532),(496,1080973873812152372),(497,986377388634980484),(498,119860593524899),(501,933444573054567718107344601165),(502,37480722203630075017445425),(504,314474553079768622890031177759),(508,98965241520180),(509,968372886065676340),(510,16376242324),(514,1153060607929049303),(516,108203214755541699263078479),(517,933445177517486532621052477519),(519,14093884489946423025695),(524,76473561187226685007274180),(533,633901773675297423283573186764),(535,139103254085660),(544,981899631222128785),(547,9445872500153832145056),(555,110512999309364),(556,1153045214363574432),(557,792332405340292495669318623249),(565,1148544913673740489),(566,609138438975003871660595593416),(582,74357424422003927749820550),(588,631423777459952433327421112520),(590,9445872513900143747292),(612,810736454283558964),(615,7932901679850289528979),(616,4612194982366663966780),(617,106389051208812818512216095),(624,2150173131189928875084353894891550),(636,209464884887656),(641,77380587593330983257620649),(642,968354193227153521),(645,7261635013080055775785534513520692),(648,11437373174605322534943),(653,8560226109437798326417),(657,8228216244605878345780),(662,114855037223830736656498795),(666,63478344906699133715551532805798723639),(669,139104597156036),(670,121509860581509),(671,123709890871459),(672,123708883902597),(673,123157382504500),(676,1062977070777794724),(678,123709488152735),(679,51177630844841242047513453179290402822),(684,76473634857093993485058207),(685,633901773933556344464017268898),(686,11843381704155617222678),(688,77077323039681759478710324),(691,1071984270166769830),(693,468407350286786580),(694,1103494072315191428),(699,292188912289569175720348360721),(716,8892371098750475092164),(719,118209580441652),(721,74357498236005667501957255),(722,70126220901798828530000034),(723,14093884494344268242975),(724,8892362091551220351172),(728,628946386297930151885490462885),(733,13429734148748914294828),(734,8302025743298712887456),(739,139104395993281),(740,633898146676441616215547707565),(742,633901773564549397697394901044),(744,1153045214430617760),(745,1135039063399170220),(746,1135037413527748780),(750,108203030288100962167349295),(755,13503521126143398363182),(756,13503584177088541343790),(759,74357830281905344559308966),(761,15034024023),(762,77380661420846272550281435),(765,1144046262788341966),(766,633902378359595187678180262094),(767,1144046262788145326),(768,1013430326641557663),(772,4686035998006323879967),(776,1108009217821368455),(780,14765555893),(781,572025879736934462),(782,8302025738897511932049),(785,4686036005155766722591),(787,14093884491595489198127),(793,9335137996365679403184),(794,11843341177256327700502),(797,131956832010345),(799,1896074823731028036),(800,9408852908468268966048),(801,1720444882952634419),(807,126035018231867610875183154),(816,14899929271),(818,38388006990271438637563996),(828,16980385973),(838,7932991744694669049910),(845,633901773675301922483341738146),(859,76171218578922891765350472),(862,9076897086833690108082),(863,1387138925356941332),(865,13154099221),(866,631425591586592153365460287678),(870,1711436585126035516),(875,1153060608667254972),(877,140202162643142),(879,59847953106111429574983815),(882,1720444884026638398),(883,15237582613718174720022),(890,1153061708313116862),(891,14093884498192089202719),(904,140202162659535),(907,126112335646474244),(908,77078319244940828349309135),(909,1769950938648330244),(910,1787965337157812228),(911,8855464086055177527368),(912,1751958533056086060),(913,1823994134176776196),(914,3318039),(915,34714098371530974360876913147404806476809793323014),(916,3514711),(917,126035128903311657187844116),(918,12655038443398636167190),(919,3514653),(920,3547445),(921,14020097521897922011165),(922,14352044320389790793794),(923,8892344073304956895284),(924,3219733),(925,3318037),(926,14093884496544365289527),(927,1153060609606779068),(928,1008926177124515936),(929,3318043),(930,12080119860),(931,3547421),(932,3547423),(933,1747451633954234372),(934,3252517),(936,1842000837849948164),(937,3186983),(939,76171440408285519812329668),(940,30830043577577798159613956),(941,14499618272979467206722),(942,114859316620751259287593005),(943,1783483730447679532),(944,1819512527466643500),(945,1842030525603495980),(950,125908846542981),(951,9371954918371362455710),(954,3456759802610970310560007358970267057571020804),(955,292173496603584993958035767328),(957,3137847),(958,135254359990407),(960,3547447),(961,631425893449107672498691563726),(962,14362001462),(963,9408695262138332397718),(967,262463237744553761983627837444),(968,3547457),(969,314474553264218049226603929629),(970,1148557009308385505),(971,3318085),(972,3318087),(974,16980385813),(975,92368775725188),(976,1026900988382969956),(977,134705074331798),(978,900800198816596040),(979,864771401797632064),(980,1134987379439861884),(981,1143994578694602878),(982,1080944183911415920),(983,1387141674270367764),(984,8302039248048467902494),(985,1711437685778645084),(986,125908846977172),(990,37783433390982034291671069),(991,1108009218089869447),(992,963850593599782998),(993,3514721),(994,1148541614937571521),(995,74357424408490929240473799),(996,3416421),(997,4612172464368527114300),(998,3481957),(999,842257802781163667),(1000,3383655),(1001,14094708658021262041135),(1002,115759001155155279460712518),(1003,3481959),(1004,314471832664470944517015724061),(1005,115466288296759797763022903),(1007,35667148894162008299274269),(1008,139102583783488),(1010,980486596373007170792585642030),(1011,1035908187637710950),(1012,125909316911319),(1013,7932955736241568268438),(1016,3481969),(1017,1008886589873487968),(1018,1022575349041176426090307477557),(1019,810728206269186100),(1020,77077913371531361771659426),(1023,1108009217821368521),(1024,3137845),(1028,38387674885799676314124319),(1029,15369535636),(1031,9335137994714801275044),(1032,35667591791666760671166496),(1036,35062685984358542472372253),(1037,38388006895667805359087654),(1041,134155519369364),(1043,123158255108150),(1044,38387674885799675508817951),(1045,940942028867007175288410374204),(1049,9445746396616157946057),(1050,1148557009375502556),(1051,16980385940),(1056,14610298723676822274079),(1061,1108003719121903763),(1062,15237582624166085640254),(1067,1044949476249731241),(1068,127008022913159),(1074,596755107654527193536763691024),(1078,77380144848943670346965168),(1079,309520675531379683284700364822),(1084,16980345028),(1085,711649014467035166),(1092,8892344068355207651380),(1096,11363649242107862032389),(1098,9408979023553500029150),(1100,1581108),(1101,1085494518890438791),(1102,1085491218744877213),(1104,74357424408490929240473734),(1105,1134992872366907445),(1106,126035128903311657187844132),(1107,1085493419378811016),(1109,9408852910118408716340),(1110,1396163716931960851),(1112,17047142519),(1114,131956697792617),(1115,74357719601440902302056625),(1116,14362787959),(1118,63145550647122476797166260155119534116),(1119,8449622215535726329908),(1120,76171182117839141103829193),(1121,15369576605),(1122,1108005919286091926),(1123,1008889338518044702),(1124,37781330218939061262123040),(1125,14362935393),(1126,8117535776865086791732),(1131,1085493419378811013),(1138,88517128732700),(1152,139103322169537),(1157,16980385988),(1158,13577312602188096593959),(1164,4564081967666118052877509807964262),(1165,1157565308946088000),(1170,14020088513050473963580),(1177,623994323872323143190436454452),(1182,122105418783589787157012497),(1183,140204713017569),(1184,4686035992508094652447),(1186,77380144857964065217847501),(1187,9371954918370355814558),(1188,1148541615004549255),(1189,14430027959),(1190,1153061709319733421),(1191,292188911957334103418195910673),(1192,9482765963555997745204),(1193,633901773896676373164203933900),(1194,9408965508355497320607),(1195,11437553330685045284895),(1196,11806479192865823432736),(1197,38385793119740276307787798),(1198,103670074928323276749135894),(1199,968366288996024452),(1213,626467786025566774630070681732),(1220,9445818456958035108000),(1226,76171182117838041390874757),(1227,131956832239721),(1231,623995533130310267332200071364),(1236,633901471333153050184327495884),(1238,1139516821281816738),(1240,9003038048545895153812),(1244,8486484173537817460935),(1245,11806208974138932191261),(1246,123159665180736),(1247,123159665098806),(1248,14093884498194169839678),(1249,14093884498192558907423),(1250,108313439240333),(1251,7261870196598804012851693875413014),(1252,3383607),(1253,14093884498192760234015),(1254,3416445),(1255,131401304367238),(1256,1071984270166614182),(1257,14093884498193834369086),(1258,35667591791666760805482528),(1259,544759509646406076895413289100),(1260,11437535333329435811862),(1261,945879886451055134943434170390),(1262,16980344980),(1263,11437512784544503603222),(1264,11437373172956055117855),(1265,1153061709319864540),(1266,140202632470678),(1267,17114521759),(1268,3383679),(1269,3137917),(1270,314474553190408551085539557407),(1271,83021986971678),(1272,1013428127551529110),(1273,134153908682885),(1274,13490364549),(1275,9408965510005369061569),(1276,1482816),(1277,108203214782563847118823494),(1278,3137913),(1279,9408979022452780179644),(1280,170981977915496),(1281,309521886338974364513270726688),(1282,77078097884006443927306402),(1283,936835043887792261),(1284,9445818456959444811977),(1285,8302016732800855900305),(1286,445705566861856298027951841309),(1287,6641503475754548494366),(1289,138003139313814),(1290,1044949476249747591),(1291,524342),(1292,1581110),(1293,9445818456959444705440),(1294,74357498236005668642955430),(1295,609136020496062739608161665172),(1296,127008023060630),(1297,14093884498194169970782),(1298,135255031472287),(1299,127008492937366),(1300,134155519762633),(1301,14093884498194169970750),(1302,9445746393866841620625),(1303,1802421),(1304,999917328266420359),(1305,14093884496543291547703),(1306,3137857),(1307,1035953273654026336),(1308,88521222651934),(1309,2629943),(1310,9999646748),(1311,10469507100),(1312,10603724830),(1313,122060220211335),(1314,9445818456959310438560),(1316,1441256895997812768),(1317,134705074331846),(1318,524340),(1320,262470492037476332793191841836),(1321,7933005284632488460420),(1322,8191223667919399600270),(1323,140202430685341),(1324,810736454149341236),(1325,210564396515432),(1326,716158662482231432),(1327,16979828884),(1328,92369781506076),(1329,442420),(1330,1044947826982305928),(1332,3416373),(1333,876598),(1334,9408911461862038323398),(1335,112713432014995),(1337,38388006850631808615448607),(1338,810736450055700532),(1339,88521222914112),(1340,88521222914078),(1341,3449209),(1342,38388006927208945669283871),(1343,1040455223410417811),(1344,292188912289551139880153907217),(1345,8154384229017440518280),(1346,1013396237888684168),(1347,9408884439714182652111),(1349,7932987261437885997188),(1350,419248647587069647715527728422756395663366),(1351,9445872500154973159629),(1352,1153061707440586911),(1353,77380144857964063808397509),(1354,633901773896676362166604251298),(1355,9224371956933029240979),(1356,118207634505758),(1357,1040445326731427912),(1358,135254359851103),(1359,3121461),(1360,38388006990271438369030204),(1361,134155519762628),(1362,1040455223679312073),(1363,112713432014996),(1364,68008276134952970284662800),(1365,589329584920792348176835461254),(1366,2576175541550174941234547688718396),(1367,206723823353972),(1368,11437553330685045162015),(1369,15369732297),(1370,38385793119740276106379296),(1371,314474553190408538990710325280),(1372,1013430327111237780),(1373,1044961022799282309),(1374,228706338373736),(1376,2271904730338006202848682145497134),(1377,9445881522749001547998),(1378,38387896201690914952200230),(1379,14020592970635370512500),(1380,109964048392256),(1383,11363716799950899028004),(1384,107598936367221066481573924),(1385,11437512784544503603238),(1386,11437553318590417379366),(1388,14020097521899197399100),(1389,8302025743298712903840),(1390,8855464076159572877366),(1391,1153045213558153375),(1392,2576128491667288936085707345477676),(1393,287221736446443471758726266900),(1394,77078245444448234050519202),(1396,1148555905367113890),(1398,114852565098911131373248581),(1400,14905446628856175190060),(1401,63145550647122476797166260155119796292),(1402,981897982156128310),(1403,14094442994028134785086),(1405,139103656787996),(1406,9408947493956786569375),(1408,16375324693),(1409,1720444884831944766),(1410,13758783636),(1411,135254359400471),(1412,8117414157133750182035),(1413,824246153520529555),(1414,9408947493956987871391),(1415,11363748355934951743508),(1417,8892267485169968095374),(1418,139104327958556),(1419,93696104744499372399837215),(1420,287221736446443471758726299680),(1421,14020088513050473963612),(1422,14020088513050473570349),(1423,7084252354570109820981),(1424,8302025743298779676831),(1425,1035947774888738918),(1426,14093884498192089227295),(1427,9445818464106941358256),(1428,14093884496544566927454),(1429,569521335144933125875760955528),(1430,9445746393866908729503),(1431,3121509),(1432,1108009218089869510),(1433,118210789040275),(1434,134155788320973),(1435,314470321470415540720478142508),(1436,9408884439714383716527),(1437,14093884498192089145375),(1438,886403456061535570322036416582),(1439,77379738971042148947386528),(1440,9445872500153832251552),(1441,9445818456958974943392),(1442,9445746396066401747101),(1443,11275509894),(1444,9372081014208897974367),(1446,2319555204292862317121194632880257336800755844),(1447,9445872513900143747260),(1448,1605813),(1452,1013430327111630998),(1453,8855256897381701705751),(1454,14093884496542821785631),(1455,140202833797270),(1456,13577375657532561612848),(1458,1724914395572043808),(1459,8892371098750475092104),(1460,8302034753246813479069),(1463,134150351822981),(1464,8892371098750474584199),(1465,8523332621290513662121),(1466,1071983720276877513),(1467,9297978755151536250903),(1469,8855473082259450224692),(1470,1144014365272825887),(1471,6288141243361353542473613765419039),(1472,1080989266974941236),(1473,1144046262049292393),(1474,1080989267109158966),(1475,1144039663100477545),(1476,1026930676807311390),(1477,125357748265065),(1478,1026930678417924150),(1479,1135039062794535017),(1480,1153060608063275196),(1481,810733703222796349),(1482,16913301621),(1483,9445818456959444811983),(1484,1035953270835454006),(1485,7379517371482253041727),(1486,15302295669),(1487,1004372544281444414),(1489,1135032463845720169),(1490,109963243085876),(1491,1157565304919687264),(1492,14094388902452215595070),(1493,1747438441694011396),(1494,126035128867289459990429732),(1495,11843381719552337100862),(1496,1098991022510751877),(1497,17047535735),(1498,1153045214430625985),(1499,7674777890300112208007),(1500,7261830582517546880698291272990726),(1501,134155184021661),(1502,140202162643145),(1503,16980222153),(1504,981897982156210240),(1505,127008492937417),(1506,11437553318590417379350),(1508,93091568245876895357747245),(1509,886403455877045606638934573126),(1510,999917325514866823),(1511,1085491218744901801),(1512,262472305979671133941301526556),(1513,7932996253789706584092),(1514,8191322755910046236806),(1515,107599010140684363347304516),(1516,108203214796074095909396553),(1517,1711506404651393084),(1518,4685909879623765975069),(1519,125357748953229),(1520,968387732626989206),(1521,14020088509750529458235),(1522,14020088509750529450013),(1523,9408965508355497582782),(1524,127008694264015),(1525,14093884496544902029359),(1526,517249969260299925194123394567616422330397),(1528,9408979023553701462238),(1529,13134604256868827963428),(1531,8228216236355917185054),(1534,77380661380308928101482672),(1535,107598678076773038438522948),(1536,711647912471830561),(1537,1720444882952659003),(1540,8228216230858358964254),(1542,108312969494662),(1543,292173496529775496914805170198),(1544,14765596805),(1546,118207567093831),(1547,9408947493956987895931),(1548,981897982156111924),(1549,9298258014618625736852),(1550,197370256982120),(1551,1139536065151467720),(1553,77078097884011393944461478),(1554,981902380337037398),(1555,9408947493957323702462),(1556,990906280721301637),(1557,118210990366855),(1558,936861435925414024),(1559,9408843898519966613556),(1560,72846562281873423742845070),(1562,8560329699926614810760),(1564,1099003666826952836),(1565,314474553190408538990576066592),(1566,9003074084491283415241),(1567,14020097521899197530172),(1568,9003096601389706879145),(1569,633902378211985201893505482950),(1570,609139345669368572183893950536),(1572,8228216240753963761694),(1573,8228216242957416915008),(1574,119860593524904),(1575,9076870068535266394247),(1576,1040453574143320214),(1577,1108003719726309535),(1579,8560293666731079549064),(1580,1044949476249747589),(1582,7674750867053080666247),(1584,1153061709319905485),(1586,1067478469435760772),(1588,11437445232199360462895),(1589,93696104915636158038458375),(1590,140202431144134),(1591,77078097884011393944461510),(1592,14020088513050138124341),(1593,1076486768202145926),(1596,14020088505352482988085),(1597,139102583685172),(1598,11806479192865823432752),(1601,68010157747890537482051728),(1602,15975452360722967076886),(1603,1035950524204638342),(1604,716158662347915399),(1605,92369648279684),(1607,76473782561672966145056988),(1608,14362673225),(1609,138003609215111),(1610,7708197100478707247403394881036341),(1612,14362935464),(1613,13423149143),(1614,14362673249),(1615,968366288995926148),(1617,131956697530473),(1618,309522188201359284755134529580),(1619,896308694622478468),(1621,14020088513049064284205),(1622,14093884491596093440062),(1623,115461713688884800104677438),(1624,126457260343401),(1625,11806208975238309601309),(1626,131956831748201),(1627,131954818482281),(1630,1153060608667295932),(1631,107598678099293235598630948),(1632,9445818456959444656288),(1633,309519165997544756919495245870),(1634,120959769223301),(1636,9224480056519031562418),(1637,16376365189),(1638,1013428127148531847),(1640,15369576596),(1641,226507315118184),(1642,1085491218744918185),(1643,9076883578784056991945),(1646,15237582609869884022815),(1647,35667591809702602409263172),(1648,15033172032),(1650,8117414157133615865989),(1651,1148541614803255489),(1653,1085493418707771593),(1654,122060220784775),(1656,9408884439714182586569),(1657,9445881521099398504670),(1658,60755606805113519463383188),(1659,3568538478916780642102079643193135147400708102),(1660,8302025738900263403679),(1661,11806488200064943972400),(1662,8228180212511533465736),(1665,14905446628856040955950),(1667,1139548160517439645),(1668,9445881521099197178046),(1672,135254360318102),(1673,905310946343420049),(1674,671093523109830709),(1675,1085491216597000332),(1676,140203236450511),(1678,292173496603584993957834391574),(1680,108207678930658481849253958),(1681,14093884498192558989367),(1682,11806353092076257116189),(1683,7933032307332180639879),(1684,756690507694350397),(1687,135254830145671),(1688,1080994217999245484),(1689,107598678058758090038738980),(1690,999917328669073543),(1691,1153045214430617793),(1692,11806353092075787255839),(1694,9445746397716004724893),(1695,9335137999112780685444),(1696,1153060607928950977),(1698,1035941177416278159),(1699,11363757332347545362452),(1700,11363865449525263376434),(1701,93091568047714663261249556),(1702,134155116699796),(1703,2072733),(1704,8892375592454497796232),(1706,905315893877219462),(1707,8560329692229227577479),(1708,38387674885799675508809757),(1709,8892344050210917433480),(1710,1013431976714641553),(1711,14020088509751603486811),(1712,14020088509751603191861),(1713,2150158270771006118243477641109550),(1714,14093884498193834369118),(1715,262470492332655769768214151186),(1716,572025879132880958),(1717,2150187988282608288812496662601734),(1718,32040297616812779986280454),(1721,63477898215840277688793395428265082942),(1722,11806208975238779346961),(1723,1008892638194090080),(1724,1085469776657326242),(1725,851262250169065525),(1726,11806488200064943783967),(1727,905316444572663956),(1728,123705863176220),(1729,120956212289669),(1730,127008023060627),(1731,127008023060615),(1732,125908846616709),(1733,8892235975917911220360),(1734,2576128490155799620174094575067180),(1735,77380144857960215047700649),(1736,11363649248705133297709),(1738,1324114369768120326),(1741,756683909819277361),(1742,1157557610485874752),(1744,628947897750361596845895303334),(1745,8855247872040303894580),(1746,9335178533710396661980),(1747,9408852910117267865652),(1748,87421308928054),(1751,9335065932723052249140),(1753,115457101795695838296924199),(1755,1148557008704381135),(1757,1085493418036633764),(1758,70126184003803232857030790),(1759,77077839584549018143350918),(1760,589388335341408688096406873113190549569542),(1765,17614360195764928077432756408097587204),(1766,11806425167262682431505),(1767,6247705149970195563058398654267396),(1769,115457101755155197461012511),(1770,963883583378350223),(1771,1085494517682479270),(1772,1013402285940146206),(1773,1080989269927731296),(1774,126459139391593),(1775,981897982156275784),(1776,125357748715625),(1778,9039904516195933970589),(1780,38386863053417298511839264),(1782,15237582629113283747895),(1783,2150098845719558045365482201071620),(1785,126457259802711),(1786,1044962122512539817),(1787,1144040764491153513),(1788,1035953270701236276),(1791,126459139653737),(1792,1080989265364328476),(1794,1080990366486569012),(1795,11437661439067005837365),(1801,139103053660328),(1802,16979828883),(1804,1157564208629399648),(1805,127008962584740),(1808,1026935627428962436),(1809,11363716799951167463444),(1810,8560320698224447987848),(1812,96725429056282854917668884),(1814,13577312605488510795849),(1815,125908712800453),(1816,1139532215585505332),(1818,7674732831760427630725),(1820,1080956279209861169),(1821,122406174444905658178387972),(1822,123155302629472),(1823,1499188),(1831,139104395993248),(1832,262463237855265752723526688774),(1833,9445746397716005101769),(1836,16980336836),(1837,1387212599078608949),(1838,72845197015620544095174792),(1840,1139536065151508680),(1841,9445818456958437687455),(1842,9445818456958035304617),(1843,15033761879),(1844,1044949476249731217),(1845,9003056068993060733037),(1847,14765555869),(1848,1157564203730337856),(1849,69822771817639228533178503),(1850,166648580784930822),(1855,139101106339868),(1857,125908041670825),(1858,9261373541367915528358),(1859,8560329695528098078856),(1864,1080973873946370102),(1865,1035953271506542656),(1866,1026930679089012800),(1867,1026906483994468380),(1868,76473118415829319271653545),(1870,1035937878343753792),(1871,1144040762612105321),(1872,1035937877538447412),(1873,1080989267780247616),(1876,990901881802064029),(1877,139103590637769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506472 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ec41785ad0aed 0x9e42148ab30896 0xe4e33486850aea 0x941ea82630ea1) (w 0x2ffc1bd8bd90c2e 0x1f243e887f1197e 0x16b43fe87fb1006 0x23c447d86a50a52)) (q (w 0x15d4244842911fe 0xe4c47a86690d0a 0x3b42418a0e86f7 0x23b44dd853510e6) (w 0x30417a83e31c7e 0x9e444b8463147a 0x201c3c8867b11ea 0x1fec4f487fd139a))) (q (q (w 0xdec1c686690d4a 0x117c2ba86850726 0xdee13c837b0cf6 0x454466848111ed) (w 0x21440358a3d0312 0x23e42288455094e 0xf7c13c829f06f6 0x35ca0c4c60307b6)) (q (w 0xa7e2ec87d113d2 0x1a943ed86390fa9 0xe44193829f0ff6 0xfec330847911da) (w 0x138c3c189070bb2 0x15d42a8860307be 0x1c4a1bdcc7b0d0a 0x2acc1dd895318da)))) (q (q (q (w 0x3964665837b08a2 0xf6c1ef835704f2 0xdee63d86b50c06 0x6260c489050cee) (w 0x254c5e186fd08a1 0x19dc63d8209185e 0x1ae41ed83df04f2 0xb846728b928727)) (q (w 0x1f2c5c9818f072b 0xf8c067846106f2 0x114c23d87bf015e 0x127c5e185ad08a2) (w 0x167c1048c2f11f6 0xf6c1ef8279112e 0x114635c86970c06 0x1226230856d08c5))) (q (q (w 0x11442b6cba511ed 0x23f43018393120a 0x1a0c55043938312 0xcc447644518cd2) (w 0x15de342868911fa 0x21cc30784d317d9 0x27343e189e70d9a 0x1ff4402890704be)) (q (w 0x15dc35284511022 0x120424288f711ea 0x19a447884a702ee 0x62452644d385ea) (w 0x1b622d9c8fd1206 0x241417086d50c42 0x16cc5268d691012 0x23e4439816f0672))))) (q (q (q (q (w 0x2e7460c84e309ee 0x23b451e837f0b3e 0x1a84231845f120e 0x133420a86510d32) (w 0x288423c847d1426 0x105613c8ab3119a 0x240c2d9ca5b1959 0x1bc20a83cd0b2a)) (q (w 0x23f45ce86830b3e 0x183e24288f48b6b 0x233a30bc59510ad 0x15bc40c46218b2a) (w 0x9c4314885111de 0x9e42608daf05c2 0x1a9c2eb8da5169e 0x225c19c86e30dca))) (q (q (w 0x1c4e48285bf0d06 0x21442b7825b1ab1 0x9e426086290c5e 0x1b9435385d71b4a) (w 0xb0c477832d1606 0x24142df871311da 0x31ec0c185cc8c5f 0xec6354713920a)) (q (w 0x1d461fd8a208077 0x1d9627b84fd1831 0x2aca3c1c59f18f5 0x99c1e247d584f2) (w 0x225c7558bbf0706 0x233a3eac7d518f6 0x15523eac7d50b26 0x94c2b447ed8722)))) (q (q (q (w 0x1a741d3852b0b0a 0xf1a129c5fb0bfe 0x1a8423b45fb80b6 0x276439e45ff98f6) (w 0x17fc47683271153 0x36434189c913d2 0x1e0c6698c7b08f2 0x133434187d5173a)) (q (w 0x17fc60e850a8bff 0x2e7447d878318f6 0x1562285c6830faa 0xcb443986a1112e) (w 0x1a943fd89e90dca 0x1f545ce87830d06 0x73a2accc7b0a16 0x27f4372403d807a))) (q (q (w 0x156447683270d4a 0x1f545ce87830a16 0x163446741cf8d06 0xa0c285c1c90ace) (w 0x73c5bd83a70bae 0x1a94476832718f6 0x2e7430187830d06 0x31445bd45598faa)) (q (w 0x13343018c7b039e 0x142c15645598ab2 0x201c3c0855901b2 0x1e0c47683270d4a) (w 0x175c34187d5173a 0x180c0e78b7b074e 0x28845bd450b98f6 0x3dc63d8603039e)))))) (q (q (q (q (q (w 0xe620e7cc7b0a16 0x23e4428882f0dfa 0x31ec0b9816d02e2 0x7dc60683ca8733) (w 0xd7c12d88cf0b1a 0x1e0415681c90732 0xc943528635100e 0x23b443980650d12)) (q (w 0x3c46c283fb01ea 0x1e0c63d83a701ee 0x73c48387d5173a 0xa3c3c7450b81b2) (w 0xab415881cd051a 0xd7c3c0826304be 0x1a941cc8635100e 0x23b4439801f064a))) (q (q (w 0x23c407b80f107f6 0x2e743c18c7b11fe 0x3640e789070faa 0x97e28588fd0d0a) (w 0x97c63d8bbf06a9 0x1fda0e7c1cf120e 0x30444ee825f8182 0x73e0e78a4c84c7)) (q (w 0x2fc21afc3d7128d 0x38c413143998d32 0x142e63d83a90742 0x233a2acc2e11011) (w 0x188450a45b58b6a 0x31ec718841504c6 0x98e28581cf1206 0xfec2ffc62118b1)))) (q (q (q (w 0x98c21a850b08f2 0x188663d81cf1206 0x2ccc61585ff0fed 0x73c48184350a16) (w 0x16d22ffc26318f6 0x23b419c84cd0a16 0x13ec48387d50bfe 0x98c31084fd10e6)) (q (w 0x1694622450b98f6 0x225c285869d0b12 0x10d41dc8c7b08d2 0x73e0e7890304c6) (w 0x98e2f884fb0731 0x183a058c5830161 0x156436b4399839e 0x23bc60c816b0b8a))) (q (q (w 0x36bc20285cd10e6 0x23e44a887131202 0x73c47a857f0732 0x1b045ce8c7b11f6) (w 0x1cdc28e450b8c06 0x31ec6d784eb027e 0x241c2a185598df6 0x142e0e788f50a16)) (q (w 0x14822d2c22f00f9 0x359a2ffc52504f2 0x2812051c48f0146 0xec40aa448f8d32) (w 0x2d424d826682ab 0x225c466822908f6 0x195c328846106fe 0x167c6b4462188c6))))) (q (q (q (q (w 0x21cc19c85b48daf 0xe0c1bf89070eca 0x11e41e38699099a 0x1d4407a841508fa) (w 0x30ac1d488ed00b6 0x2e7a20ac8f5001a 0x16d60e789050b3e 0x1b5e0e786d71209)) (q (w 0x9e42568267078d 0x1c4e44b8c11070a 0x30423c8ab904cd 0x225c38987f707f6) (w 0x28a446687a28e27 0x135447c8713096e 0x115c19c85b50dae 0xb2c1b38b4c8b6b))) (q (q (w 0x80c4778a750bfe 0x12ec428812f141a 0x2d441b8463120a 0x53c28487f70182) (w 0x1b5e0678b6e86cf 0xd944778b9308a1 0x241425085ff02d2 0x20dc231811b0306)) (q (w 0xd9c06080b510e6 0xf7c20f86d70fee 0x1a741da81a907ae 0x11e423d86510cba) (w 0x6a633088ed0b3e 0x1c341b3ca0d11dd 0x214447d82eb1206 0x26440586670d4a)))) (q (q (q (w 0x1b5c2ff8873120a 0x3c408382af0056 0x23b40d483fb0216 0x167c47f88f10cc2) (w 0x41c6c1402b8d06 0x33c6c141a987f6 0x1c4e19c8d688daf 0x23bc3a8c32d1ad1)) (q (w 0x241438988ed0586 0x1b5c3fb80c1106e 0x13b460c8873096e 0xac26684e909c6) (w 0x2142015c3f90b3e 0x12ec482870506ce 0x21cc15785ff11da 0xfec08580f70352))) (q (q (w 0x241c5af84eb13ce 0x233a015c59f0056 0x23d2085c3fb00c6 0xd9e24281a988ae) (w 0x2ae459984b704cd 0x16d406088ed0c42 0x16c03289070fee 0xd9c47c802b16be)) (q (w 0x2ac23243f9912e 0xefc32881790fee 0x60c02d806b00ca 0xac2a68a2509da) (w 0x23e2015c3f910e6 0xae085802b06ce 0x23ea085ca0d10a1 0x362468b86c91b46))))))) (q (q (q (q (q (q (w 0xb3425d8077072a 0xd5c24288f90326 0x19a435287fd139a 0x1de476810b0d12) (w 0x5640a984910231 0x1d843a1872300fe 0x5c412e89d505e6 0x42c09a8077105e)) (q (w 0xac4324828d051e 0x1a9440387810e92 0x23fc47883250c6a 0x19a44768689003e) (w 0x1fe38285fe80ef 0x21cc2cf80771499 0x3641fd80f701e2 0x2414157854280ef))) (q (q (w 0x1a9203bc3fb00ee 0x23b42cf8b9d0d12 0x1dc47a8cd101ee 0x6ca08cc3fb019e) (w 0x1b342ee86ad0436 0x27345d687d11636 0x4643fe87fb0f92 0x233c30b89030b5a)) (q (w 0xf1c1d388fd0a52 0x128413c88fb173a 0x23346688385120a 0x167c03b88f5039e) (w 0x3dc00f80cf11da 0x1de01588ff07f6 0x86c2508ca51635 0x27343e4831508c2)))) (q (q (q (w 0x121420a411986f2 0x33c060850502a7 0x56603b8b5f11f2 0x16b45ff8119197d) (w 0x5641fe8677120a 0x167c47f88f10bb6 0x1f2403b835507ce 0x296442841198a52)) (q (w 0x87c0fe8be505ca 0x1aac25186cb0d8e 0x23c42f487e30eb6 0x91447a415991fe) (w 0x103428984850942 0xf9c08a816b02b2 0x20143e187fd139a 0x3040a987f682b3))) (q (q (w 0x24140ac8153819e 0x90c08c89030a16 0xac34289fb033e 0x344436e83550b3e) (w 0x27942668b5f11f2 0x1dc34c847d0722 0x14bc3fd87d10ffa 0x23f41d3860e8233)) (q (w 0x23e434c847d0232 0x119208cc07716be 0x23ec33d8e2f02a6 0x23e434c8d110232) (w 0x1dc4f284f516be 0x23d42bb86a48233 0x23e42cf8119090a 0x14ea08cc07716be))))) (q (q (q (q (w 0x19a45ce89051c5e 0x344427a81190cce 0x1dc34c89e506aa 0x138c1cc88f88233) (w 0x199c718845f1c5e 0x5663348905173a 0x7ba0bcc3991209 0x2dec0d9c8cf0b22)) (q (w 0x18e4341859f0aaa 0x7be5ce820911fa 0x23d45ce8da50a85 0x86e3348905039e) (w 0xc6c19c8a5510e5 0x2dec3ed86e111de 0x1fec410821b1206 0x1240f787d10fae))) (q (q (w 0x198423c88ed0722 0x38bc3fb86b502b2 0x332c231845f0182 0x241c34180771c62) (w 0x241431b86670232 0x2e7410488fd0cd2 0x200c3ed84c882b3 0xc6c19c887302d2)) (q (w 0x15543eb88210dc2 0x148c23c8391083e 0x23f4341890316f6 0x86c25c854283df) (w 0x19a448281cf11ea 0x1a8447681ef0cb2 0x73c47a81591a22 0x2e741048669120a)))) (q (q (q (w 0x46448386370c72 0x117a0acc0770b3e 0x27040bc41b38366 0x23b419c87fb13d2) (w 0x7be08c89070d06 0x242c3178c65191d 0x23e44a882af0972 0x1a9c0e7867703de)) (q (w 0x27a44e086e3120a 0x180c0ac86830ff6 0x23b408c89070672 0x130c59a850a83df) (w 0x54c08a42098cee 0x241469188ef0302 0x13f427688f90412 0x13340f788730eca))) (q (q (w 0x27a447680770056 0x1a0c0ac86a50ff6 0x54e2cf8119120e 0xd6c0ba825b10c9) (w 0x1ef417a88f913aa 0x82635288070f22 0x8244288a3d1911 0x60c26542098092)) (q (w 0xff42318d4d0236 0x194406080b5022a 0x2e4c61d421b8cba 0x454250816b02f6) (w 0x86c3fb80cf1996 0x1a0c36086a90412 0x150a104c3270ca2 0x86e0e788f5106e)))))) (q (q (q (q (q (w 0x1fdc676839d0a15 0x23d410d80cf0182 0x233c1048905039e 0x564476802b149a) (w 0x11e42cf8119120e 0x82603b815308f6 0x23e4477870d06a5 0x87e0668a848437)) (q (w 0xb844a884b90da9 0x21440858819120a 0x135447c821b043e 0x1964104887303de) (w 0x1a940a9847b0ca2 0x167c03b802b11da 0x56408c89070d06 0x6cc28541538c06))) (q (q (w 0x1d420d9c6771c62 0x23ba0f7c4cd0b3e 0x7bc48342098586 0x214451e8a5c83df) (w 0xbd425384508437 0xac0f788730436 0x6cc48282090b3e 0x198403b86a11a22)) (q (w 0x7be08c890702a6 0x21445c9816d1011 0x23e4512821f10e6 0x6cc482820903de) (w 0xac0a986a11a22 0x464483859f00ee 0x42c531415382b2 0x167c03b802b043e)))) (q (q (q (w 0x23e426a8d688367 0x241c2cf832d0366 0x60c2ff41b38232 0x86c26988f909da) (w 0xd5c38781b310e6 0x4642cf80770056 0x293436081531206 0x23bc48085428057)) (q (w 0xac48281cf11ea 0x5e601581788367 0x23f41fa837b1371 0x13b40c1869d0a3e) (w 0x19dc0e7854d144a 0x374a0e7c90b0972 0x334c4f4829f182a 0x94443988fd065a))) (q (q (w 0xabc41b80c1039e 0x24140d9817911f2 0x5640a989030056 0x1dc08c89070d06) (w 0x12dc60c402b8b3e 0x466121876080ef 0x127a0a9c70d03d1 0x30fa0acc45f03d6)) (q (w 0x1ae42fe41798cd2 0x73e37d8c608367 0x1bcc54a82571585 0x63c28f41eb8d66) (w 0x19dc37d81ea83df 0x86e12a80928413 0x20aa03bc4ad00ed 0x39ca128c7c9139a))))) (q (q (q (q (w 0x2a3212ac05b0756 0x1b2c36786450076 0x1e0439889cd0fa2 0x201c3fe87fb0172) (w 0x19a42ba86a50ad6 0x95e17d82870d12 0xa3e32a86511845 0xc7e194831f0e41)) (q (w 0x168a1a9c3690f59 0x1b621aac69f0762 0x15446d43678986 0xdee196887086d3) (w 0xe5641e81711101 0xe6633d8e2f0a89 0x7f41b783710fe9 0x8642f387e30eb6))) (q (q (w 0x122c11e860b07e6 0x2b646388bdb0822 0x2c0c370835b0d4a 0x27a43c587fd102e) (w 0x1a0c3b58a690e62 0xbc435486690d82 0x10442458ac086e3 0x2c0c370823d0c0e)) (q (w 0x201c3c8868306b6 0x1b045ed87fb13d2 0x2b643548c7107e6 0x1ff44e6866905e2) (w 0x30409480b4847b 0xe141bf8373189a 0x180c4f582b48253 0x23ac38786a915b2)))) (q (q (q (w 0x273c2b1865f12aa 0x128415b83c302d2 0x13c467c88e9022a 0xd5c41b818315be) (w 0x101c0ef869f0aa2 0xbbc46f86730746 0x344c1c182bf119e 0x38e401642b583b2)) (q (w 0x344c115882d0b32 0x4d41d188e908c2 0x30406783dc856f 0x2c2c03283dc873b) (w 0x21c4530884f022a 0x2abc1e243c3873a 0x8ac3c6843314f6 0x11841e18135056e))) (q (q (w 0x1a1c43883a3073a 0x236c02a88e90cd2 0x12dc62642b79442 0x118473383c3895a) (w 0x4545858d5487f3 0x2d1c4388a61109e 0xdcc14b812887f7 0x2d1c43883f9070a)) (q (w 0x366c651894e8253 0x344c17a8383105a 0x21c45a383fb056e 0x15447486690d0e) (w 0xfe64738a2111b6 0x375c1fc808d04a9 0xbc43e5408d90e2 0xafc2d688cf04ab)))))))) (q (q (q (q (q (q (q (w 0xde41c188df1946 0x54401440d91ce 0x15bc2c286a511be 0x10341e383cb0852) (w 0x5633488e71b36 0x16c00a889b1ccd 0x23a434383ab00ae 0x4a451088db00aa)) (q (w 0x21c451088db011a 0x180200ac357000e 0x16241e540578306 0x2361ba837306a6) (w 0x10361bf843f079d 0x8b40e280cf19a1 0x161470d83830a8a 0x2b82116c67b0a56))) (q (q (w 0x1d1c15a813d00ea 0x205c19583210426 0x49c56c8ab70422 0x2d425088eb022e) (w 0x118c60d870102ea 0x198c4d4882d0f3e 0x4d41c285890caa 0x335c2f684351a26)) (q (w 0xf5c1ef82b707f2 0x1a1c0948b4707f6 0x7740ef867105e2 0x5411688cf11b6) (w 0x288415f82c511c6 0x3bc0a786c10d3e 0x561ab80070282 0x24ac49a87f911a5)))) (q (q (q (w 0x9345744075913e 0x3322077c22319e6 0x365415941278cf6 0x348437c41298562) (w 0x23da09ec6a70c8a 0x86436441dd8906 0x29ca0efc2f306b6 0xce4562421982da)) (q (w 0x12e41a2422d850e 0x3fe27680fe849b 0x394a09fc4e5027d 0x1c3473242b5896e) (w 0xafe2c98df4856f 0xc1a179c6711ac1 0x19dc1b343078d1e 0xd9e007855a868b))) (q (q (w 0xb6a1fcc7090d35 0x1a7407e42db875a 0x9c6384827081fb 0x18d215fc2bf1d31) (w 0xf9448c43fb8d12 0x105633888a487cb 0xea14fc68b053d 0x344450f403b8d26)) (q (w 0xbae2bd82ea887f 0xc4a22bc6830a69 0x2fcc10543138d2a 0x24634880908417) (w 0x12464b785791345 0x128e44285731105 0x13264d185731331 0x134e4878579122d))))) (q (q (q (q (w 0x79a282c5751345 0x14144d9450b938a 0x1c340ca8cc08a0b 0x14b62cd852c8a47) (w 0x14d638086b90be9 0x65429184931489 0x150e54989a88a77 0x197c574824b0ac9)) (q (w 0x10e4213424b8d2e 0x2c8c2bc8dde8ab7 0x216c2bc88628aef 0x168e00883528b3f) (w 0x330c17e84ab0f65 0x1eec1ea86a90cd2 0x1c0454842fd8e6a 0x16d61ba868c8957))) (q (q (w 0x2c6a2aec55d1af9 0x3d43f945db8d52 0x161450e45e781d6 0x34ba2f4c69d0a56) (w 0x377a2fac69909d6 0x32f2303c4ad096e 0x10e4387460b8e0e 0x18b2307c5d10a3e)) (q (w 0x15bc2d589e91752 0xd744ea8a030f12 0x118a30bc6690d52 0xc345964621818a) (w 0x4043f5430d89da 0x130c25985768c5f 0x1c2431584170a06 0x37fc2b785bf025a)))) (q (q (q (w 0x4b631d8cb104f6 0xe6a2bbc05511d1 0x1c44292439b89ce 0x14841fb85248c57) (w 0x18e63e38a4a8c6b 0x34f2333c28715c5 0x194064468d8976 0x1a6e25d8cc48193)) (q (w 0x271a34fc38d1015 0x201c3fd87810fa2 0x47c258849e8d5b 0x1b1e2568ab28963) (w 0x25ba048cc690121 0xb844ea46cf8906 0x2b3c72886be8daf 0x1c0c5fe46fb8cda))) (q (q (w 0x386c1c183c88e13 0x23a21e4c67b0a56 0x12b451747438592 0x1d460b588108e8f) (w 0x2d7a3b2c33913b5 0xe941e6476b81d6 0x15cc2948cde8f07 0x1124255478d8cd6)) (q (w 0x120401588f68957 0x15441dc8ea08f1f 0x7a46d385fe8f47 0x13ac0ee47ad8e02) (w 0x2f3c46741dd91f2 0x30640ee88f506fe 0x77647c84e509de 0x1bd439b822701dd)))))) (q (q (q (q (q (w 0x1c0444b85eb0a6a 0x1e8c0d488a681df 0x3bc47e8ea11bf2 0x29d403f40ef8ade) (w 0x233a03fc8f911de 0x1b342d688fb1d06 0x9e424184f911ea 0x23dc34386690942)) (q (w 0x17fc38089030056 0x1c0450441a991f2 0x1e8e132802c8e6f 0x1e443d18d5d105d) (w 0x1a1c33486a5100e 0x2eaa3dec8f50f77 0xe2c23047358e6a 0x1e3e3c788f88717))) (q (q (w 0xa561088ae90529 0x235c2d88bcf0389 0xe062c78dbb0702 0x147a2d8c17d0bfd) (w 0x1dc09547c79112 0xc8c390412b9832 0xf262c283c88e43 0x15623d6c7ad0f1d)) (q (w 0x42c4828c7b04c6 0x7740c6887301de 0x38fc47687ad0306 0x1572077c78f0a12) (w 0x38426e89051726 0x21cc01588f718f6 0x23b40b58183031a 0x3bc4838e3f0f1e)))) (q (q (q (w 0x13343e341dd91de 0xac4f488f71382 0x30ec1ae84a10f12 0x23b4193878f0d12) (w 0x19a407789071c7e 0x97c08a45599726 0x147c60c815f00f2 0x2043c780770c02)) (q (w 0x345c0348b130112 0x5d4439882f089e 0x21443c7855902da 0x31ec38385cc80f3) (w 0x1934288415f8f1e 0x257441284710f02 0x13343d880d91a46 0x43c5538d7f0722))) (q (q (w 0x23b4344844919aa 0x28f407789071c7e 0x4d43c7802b11ee 0x2e940af890500f2) (w 0x23bc0ee802b11ee 0x26244674079919e 0xac47b848311ea 0x1e41ab8a750e1a)) (q (w 0x158203cc78f0a12 0x1e3c38287c51a6e 0x57e6d3878e81df 0x112c3f7834f105d) (w 0x2e042d683930c7e 0x2414231867b11f6 0x10a403c890318f6 0x1e3c13c846106f2))))) (q (q (q (q (w 0x30642198ba483bb 0xfd407788ef03ba 0x9e43c788f708c2 0xf84085887283bb) (w 0x38fc47684330262 0xe4a12fc0790f1e 0x1a5c0938b810f76 0x62424f88fd0166)) (q (w 0x23bc12f8c190d72 0x240c71f80ef02be 0x9e463d890500f2 0x3043fb8a3d019a) (w 0x1e3c47b81dd019e 0x2cc21e8ba48167 0x7ba059c78f11ee 0x22ac32040ef8976))) (q (q (w 0x1e3c38281970bfe 0x23b404c810a8313 0x31ec482878f1c7e 0x15bc28d88ce832f) (w 0x57c439837f032e 0x624477856d09e6 0x38920afc78f0166 0x15bc4678b8100da)) (q (w 0x6a2036c0790f1e 0x42c3de8873030a 0x3bc4288b9300da 0x23bc2b683b902be) (w 0x142471f88ed0312 0x31ec482878f11ee 0x1b605980791206 0x42e279817d021d)))) (q (q (q (w 0x1a2419281711501 0x21cc2798b68821f 0x1e8c42884bb021e 0x1a2435288070f22) (w 0x19a43c78e3f11da 0x1e44818c7b120a 0x1b6036882f0166 0x24cc1c1867b1545)) (q (w 0x1e41f08e051702 0x339a0afc78f18f6 0x57c03688ef0166 0x13bc03f40b38f1e) (w 0x57c03680b300ee 0xac483878f0a12 0x1fe1ef81b280db 0x2ce482802b18f5))) (q (q (w 0x10f41bf8b73119d 0x2cc36089330f1e 0xb520afc07907c2 0x2cc03c8b7b1c0a) (w 0x38fc4768745064e 0x16c4439418580da 0x23dc22b8b3b1726 0x13343c889cd13d2)) (q (w 0x201c3fe87fb0056 0x6140af86a51ad2 0x1d141ab83270e1e 0x1a2405986c10cd2) (w 0x1b743c78e3f11da 0x57e03c890300da 0x115c387868d1725 0x1b0436e878f06ae))))))) (q (q (q (q (q (q (w 0x1ff44e688070f22 0x1a2435287fb13d2 0x240c0368e3f11da 0x28f20c4c66900f2) (w 0xeec47d846105d6 0x1dc095851f0d8e 0x1a2447888ff0746 0x240c0368e3f11da)) (q (w 0x2e943c7815f00f2 0x21cc0c488ef030e 0x27a43c788f70dee 0x23b434486a50ff6) (w 0x35a426686691c7e 0x1d12015c02b00da 0x38fc476802b064e 0x1b1c45f402b80da))) (q (q (w 0x1e3c1f08b810746 0x2cc015815f00f2 0x69c1da402b830a 0x3512036cbcd01e2) (w 0x13bc50d4077883e 0x2ce13886d280f3 0x1f12095c2fb0f5d 0xfbc576415f89ca)) (q (w 0x13942778c24830b 0x108456386288313 0x5a0cbc4390ba2 0x2a3a0d3c7bf0c22) (w 0x37c38b41a98e0e 0x2b8c68e802101b6 0x1a416641b39192 0x120c4b241dd822a)))) (q (q (q (w 0xa4c19181b683df 0x1d3c3a6873b017a 0x8ea0dbc021036a 0x29da12fc4e709e2) (w 0x1f2c170814d090a 0x297c49b85ad0afa 0x24aa138c9350a7a 0x242449c89290346)) (q (w 0x1a243418687090a 0x1ff413cc5810d4a 0xbae49389370cd2 0xd4a1c9cb3d1651) (w 0xeee41b82af0182 0xe2a1f0c2c511a5 0x9c458f444f896e 0xbc49685ad1056))) (q (q (w 0xac230876d06f2 0x113c5e08747095a 0x180c06782af126e 0x9c65f489cd0f92) (w 0x69c1f180eb00e1 0x53222bc89f1782 0xb8417d88551b02 0xde420085ad1056)) (q (w 0x24dc1a38461125a 0xac4e687c9106e 0x552200c4b7145e 0x3041ec851b81ea) (w 0x2fa413884570802 0x324a138c89f0d3a 0xffc36c833d099a 0x19dc48585d913d2))))) (q (q (q (q (w 0x9e449b89390ff6 0x19b417082fb0bea 0xac2b5885507b2 0x28bc05b80cd0182) (w 0x1a2444f84b70802 0x9c449783e11212 0x121449584831252 0x10c4100433d8b02)) (q (w 0x16ac5b08e2d0472 0x1b643c087d10fe2 0x1fec40184b90bb2 0x24e43288659100e) (w 0xb8417b82e7126e 0xbec2fa81a704f2 0x21541a9866d0ad6 0x34406680c10056))) (q (q (w 0x24243018931016e 0x24a4138892f07c2 0x1604242892b0906 0x13346764201867a) (w 0x24e455c8d651782 0x20dc49b85f501ea 0x21dc0c18b3e85cf 0x274c274833908f2)) (q (w 0x2ae449c870f1782 0xb9c1a980eb0ed6 0x19a413c87fb13d2 0xcf41008837126e) (w 0xf8448483b90c06 0x120c4948271125e 0x8062c084851256 0x21dc2a6818300d9)))) (q (q (q (w 0x359418d8339099a 0x2932173c92f13a6 0x128425d8a3f04ae 0x2f04209810d0a3e) (w 0x13ac5af848d08ee 0x27a417389390d32 0x24dc33482790ff6 0x3406782af089e)) (q (w 0x2424138892f0402 0x24a42c0892307c2 0xee4242892b0906 0x19e4336802a8403) (w 0x8043fe82eb04f2 0x8061dc84851256 0x27ca138c4f500fd 0x1aa4556427981a6))) (q (q (w 0xbae27384b085cf 0x46c23d865d099d 0x14f217bc0f9018a 0x9e4662865118a6) (w 0x9e651882f706a6 0x17940e582390491 0x92211cc3370482 0x9042f281cb0fa6)) (q (w 0x2a5c5294241866e 0x239a124c6b909ea 0x3a1437c42f78596 0xacc11f8dca867b) (w 0xf86143868913be 0x100634c84f508f5 0x344122c4b70489 0x13c02083c688af)))))) (q (q (q (q (q (w 0x40407d8352891b 0x12c627c81788203 0x3162201c4030ba9 0x109a27cc589074e) (w 0x12c2213c3a109d2 0x25da2acc66d05f6 0x16622aec6870d0a 0x1c413345618746)) (q (w 0x3ee35080fb1666 0x119a2b6c2f314a1 0x9c1ee44678cf6 0x166602a89768afb) (w 0x2bd22d8c05512e5 0x12c0aa45cd99f2 0x1340b445d58762 0x180635e801a8bff))) (q (q (w 0x149a308c64918e1 0x5c44184445888a 0xa2e01b828a8c53 0x3132308c6110545) (w 0x273445e463f86fe 0x19062d6866f0f92 0x19362f5865f1a11 0x2bca346c53d1995)) (q (w 0x16b433787c9139a 0x1a363468c388d7b 0xe2e008853d0715 0x1c8a369c2370625) (w 0x364457880e30042 0xacc45682a10546 0x32c3c0873115a6 0x38e34a82870556)))) (q (q (q (w 0x31e22b6cb1d0ad9 0x2cbc2ed46f7939a 0x1c5e07a83528bb7 0x1cee25c8e610a4d) (w 0x148238bc717144d 0x139450547458786 0x64c29085270ba2 0x1c5c0758a268e9f)) (q (w 0x1e3e0788be08e2f 0x16b412883150c81 0x3344274251939a 0x19bc5688c70862b) (w 0x1eb6263885c8c83 0x1ec64698d2911d1 0x26c04b822500f9 0x6c00b85a2812f))) (q (q (w 0x11160c78444844b 0x11145a28a2d0449 0x1dec39e4445831e 0x1dee1718d6c8b47) (w 0x1eee25984c30449 0x7246b682351b41 0xa6430042358aa2 0x127c05583728533)) (q (w 0x2f12055c45f1996 0x8922d1c6a90b46 0x205c3204601887a 0xa843b887310f9a) (w 0x21ba320c2f10ce2 0x2f243644771864a 0xa8a17cc67105f2 0xa1c0f98ad9026e))))) (q (q (q (q (w 0xaa09bc2f50ce2 0x12ec31042c98592 0x1b26193886e8c43 0x1ef6143832715c5) (w 0x1e0e11282d90f05 0xf2a390c31d0e41 0x33445a383a900b6 0x377424088db0706)) (q (w 0x1e8c47347bf8ade 0x112e2258449105a 0x31323e2c3851b79 0x1a6403f47c789c6) (w 0x1f4e65a82d48f9b 0x12cc33b815908c5 0x384c39f41598d6a 0x54c7318c4c8e7f))) (q (q (w 0xd5c4388dd90736 0x1f5e717845e8fab 0x10aa123c247076d 0x13ac2fe442b87b6) (w 0x2f5a3edc653177a 0x12cc21545718ae2 0x1b6c20e8ac28857 0x34c23f1c69909f6)) (q (w 0x117c00184f51c5e 0x1cfc4f181eb129a 0x236c34c87e31c26 0x1bfc35980550cee) (w 0xea42fd40039126 0x306c22f8b4707ee 0x3d46aa41eb86fe 0x17ee23e8229078e)))) (q (q (q (w 0x1c740e584090fc9 0x1b340cf89fb0a26 0x1f443e1803b17ca 0x1fec4028781139a) (w 0x2e405d88070ffa 0x3774294856b03ea 0x23541c883a711c2 0x121446c86690d12)) (q (w 0x237c17d8287094e 0x1e7c1fb8c10833f 0x11f411485fb01ea 0xac0f5867b033e) (w 0x121446c837f16a2 0x13d44388c4d02de 0x4d428484cd09fe 0x67e475869911d2))) (q (q (w 0xc6c403878113bd 0x237c6ee86f303ea 0x1194668802b0ca6 0x34bc3448b4716a2) (w 0x2f0c34c847b01b2 0x7ae24288d88397 0xe140f541cb8396 0x11ec69780eb0f3e)) (q (w 0x27e20e5c1cb0d32 0xe9c0f5422986ae 0x8a4015825711c2 0xc47484a711aa) (w 0x1c0c473869908ee 0x23ac001819f0396 0xac18d89de833f 0x1a24329867f0df2))))))))) (q (q (q (q (q (q (q (q (w 0x72c5a38c1a8397 0x107435288070f02 0x1b6c6588d2f01b2 0x346427d8bbd1a22) (w 0x142434c819f07be 0x23a433481350d12 0xe64e88eb0006 0x1a946588ab31bb9)) (q (w 0x12145de88d8833f 0x10260668aa68397 0x30422fdc48511b2 0x1b365de853d8a7a) (w 0x2794075879f03d6 0x1bfe0c580cd179a 0x13ec27a85fb1899 0x23ac001884f0dfe))) (q (q (w 0xb0c4684003993a 0x1cfe32984648dff 0xf0a001c0030dfd 0x1f96292852709de) (w 0x23ac00188dd0e0a 0x10cc3638c4c8fd7 0x1fbe65b8ca3087a 0x10cc62683c302bd)) (q (w 0xc46e88eb087a 0x13ac388874482bf 0x1fac0af88d91922 0x23ac00188dd0e0a) (w 0xe00188dd032a 0xf0c62684e50a41 0x57e0f487e50872 0x148c29d81970a0d)))) (q (q (q (w 0x35a44e6856f032a 0x137459d8339103a 0x19a435487d5029e 0xc36e88db0aee) (w 0x65e16188d10e1a 0x3774271863f0139 0x1c341e18ab31412 0x2e7c47444dd832e)) (q (w 0xc19c8bbf056a 0x21c416188d109ba 0x65c38684490616 0xad43e38a08856b) (w 0xad60cb870d0786 0x65c15a81951685 0x327446e41978e1a 0x327a185c197056b))) (q (q (w 0xe84676847918b2 0xc2e2b784350616 0x1e7c6c28ceb1bb9 0x10d462c83cd00b6) (w 0x3274185841b0ade 0xaa185c19711ba 0x234436a89dd1cb6 0x39c416186770612)) (q (w 0x270437188e90d4e 0xc301868306ae 0x1fec4f488070e62 0xc2419c86fe8613) (w 0x65c46e84d50942 0xfa439a44dd8006 0x144c29c8537004a 0x213c059816f0b56))))) (q (q (q (q (w 0x191473884c70cee 0x9dc18488e90d4e 0x238c46a89c10dc6 0x180c1dc83571126) (w 0x19ac26a8435080e 0x1fec4f487fd0f92 0xc2c0fa88050f86 0xc341819711ba)) (q (w 0xce44a588d08167 0x237c0fa84dd0166 0x120446d83a119d6 0xc0cb88dd0d06) (w 0xe843c740b38616 0xfa64388c9d0617 0x2ce0cb88dd0166 0x3d40758c110f3d))) (q (q (w 0x19ac26e819f1442 0x1a0c2508ab311be 0x36144af44dd8006 0xce450b45239442) (w 0x3044291819f0612 0x237426a868306ae 0x237c3358003032e 0x39ac3d943099566)) (q (w 0x273433d83830fd2 0x35a440e856f1bba 0x2f0c46883391396 0x384c474876f0cc2) (w 0x2cc36e84dd0612 0x65c46e84d5029e 0x65c46e8c9d0006 0x58e2c481628613)))) (q (q (q (w 0x16c08f80b50f3d 0x118c08a8c4d0cae 0x39bc0668c8b06fe 0x28c4055411f9822) (w 0x277462686b509ee 0x384c33b88db177e 0x137644988e90aee 0x213c3fe89cd0e65)) (q (w 0xc341811f033e 0x288444c81810cd2 0x137424088db01e2 0x2374059830910e2) (w 0x4ac37f4181832e 0x1a946ee8cd1016e 0x205c409873114f6 0x19a400186830e66))) (q (q (w 0x236c0788a211132 0xc2443884dd0902 0x67e0cb88dd0166 0x213c2fd84b51899) (w 0x23740598181033e 0x135453e40b3832e 0x28640158ca310e2 0x12d45178cd1023e)) (q (w 0x62c0598003189a 0x35a20c0c0cd154e 0x28643da83391946 0x62e06680b30006) (w 0x237c2b788c11969 0xc19c83f11ad2 0x285c36080b311ce 0xd5c26a818b0942)))))) (q (q (q (q (q (w 0xfa40668aa70006 0x95c47041818302 0x235407888991442 0x129c64e80b311ce) (w 0xd5c50b8181109e 0x67e1538cd08317 0xce41f8879311be 0x21c426a82c311a2)) (q (w 0x60442784a70316 0xc05988e70d06 0x62e1558a188303 0xc47085d90fa5) (w 0xfc616430991ce 0x2fa451082d9189a 0x21c419c8309154a 0x2cc0018ccd0752))) (q (q (w 0x62c468818111ba 0x1e7c0918c4c87d3 0x213c6088adb0292 0x12c42ac84a105c2) (w 0x237c65185ad0cca 0xb1c1228cd10056 0x1a0c1f48195168e 0x19a405988e70006)) (q (w 0x213a163c18111ba 0x194c438855905d6 0x328c23189410b5a 0x28bc3da802b11be) (w 0xc34183c3189a 0x62c46880b311ce 0x2d1c12282c711b6 0x1a921f4c18111ba)))) (q (q (q (w 0x29ec1d183c91946 0x1b2c12b881311c2 0xbec4388cf90942 0x1a0c46a802b1282) (w 0x19a436080b311ce 0x60446e80030d52 0xb1c46d818b11a2 0x21c425d8cf88793)) (q (w 0xac1e48941109e 0x234400183e90452 0x65416388db0316 0x21c2114c18111ba) (w 0x27a42508b3b19f2 0x237c3fe87fb0d7a 0x15bc1bc83830d4a 0x10cc1d28783078e))) (q (q (w 0x239c34183d707be 0x234433480030166 0x65416388db0316 0x8a402d818111ba) (w 0xfa65598ca28793 0x45452680b70255 0x21c408f80ed109e 0x1fec39889e91676)) (q (w 0xf0c1f486a5100e 0x654114805b0792 0xc059868306ae 0x23440c088dd0cd2) (w 0x60616388db0316 0x12dc3cf80c70389 0x15144cf80290b9e 0xe0c70d852b079e))))) (q (q (q (q (w 0x328c65a87ef0cf6 0x101462640298ade 0x2efc25c870b1066 0x604474857711b6) (w 0x23a45a389dc818f 0x35ac15341c58302 0xa0c1058cad0bc2 0x30ac4688339081e)) (q (w 0x13542d381c5006e 0x238c46a84dd10e2 0x23a44ee80c711ba 0x27a43fe87c90cd6) (w 0x2acc46f81f50ff6 0x239c0c0857711b6 0x71600186830166 0x16c676859718ad))) (q (q (w 0x236c05983a10a46 0x2d1c105c1810aee 0x2acc66589dd038a 0x7160c088e90cee) (w 0x238207cc0f908f1 0x7d429187fb109a 0x237c1c284d50672 0x2344668846510e2)) (q (w 0x1a0c1618b470616 0x19dc00180b311ce 0x31c46e857711b6 0x60447481c51c26) (w 0x8a61d08d26818f 0x31c006820b0706 0x236c47481c51c26 0x12a063c1810aee)))) (q (q (q (w 0x386c29580310202 0x334451083a70d3a 0x31c2b78ca3196a 0x2cc0c0857711b6) (w 0x32c40588de08063 0xa60148cb68097 0xf0c28f84491935 0x237a059c8dd0306)) (q (w 0xe0405b8b470516 0x91400a87b10056 0x120c46c811f08ae 0x201c169832b0e62) (w 0x35a40a986a511a6 0x13cc27388eb189a 0x238c46a80b3099a 0x23a433486870786))) (q (q (w 0x2ce46e81831c9e 0xdac53283ab1bb9 0xdfc2308b4700b6 0x3cc16640c78ade) (w 0x14ac61e4101822a 0x16ac2d688df0cf6 0x2ec4425879e82a7 0x1b9c475418187fa)) (q (w 0x31340fa8bbd0ff6 0x33441fe88df1946 0xc446986030d12 0x234419888e0838b) (w 0x7d4105c6890d0a 0xac17882510ffa 0x23a401888d30cfe 0x19ec65188df0cee))))))) (q (q (q (q (q (q (w 0x3dc468428b8c06 0xbc414580b70ad6 0x11f4474802b1946 0x194433b867f0cf6) (w 0xa2e01888d30c06 0x60422f803f1505 0x1a64626847d06fe 0x33f462642c7977a)) (q (w 0x3d43cf8181004e 0x11f423b84651096 0x11740e288d0804f 0x124c01383851516) (w 0x11dc266828b1126 0x1fea013c47d01b2 0x234433586a50dce 0x2acc54588df1946))) (q (q (w 0x364013845f1996 0x224c23b847d099a 0xa2c01888d30c06 0x257a013c8eb0d06) (w 0x6062318ccb0152 0x33b422080610f3d 0x23746e6882d01d6 0x60470984b90966)) (q (w 0xa2c06c847507f6 0x1f4c4748cb511a2 0x1a7447588e10bb2 0x9c35082d30c06) (w 0x67a0c0c03111a6 0x7d435288df0cda 0x1334656881f14f6 0x238465a818108f2)))) (q (q (q (w 0x9c350869d05a6 0x234c30188eb0d06 0x31b416340278062 0x9e14580270303) (w 0x22a20cfca2f0055 0x201c3fd878113d2 0x7d20e2c68f064e 0x1a92145c8df1bba)) (q (w 0x237447486690f7e 0x239a163c3c31c26 0xb1c1d08ceb004e 0x16a2013c28b1566) (w 0xdb446b83d3194e 0x2374352856f196a 0x236c2bb84810cd2 0x1a3c1458383004e))) (q (q (w 0xac33c88dc804f 0x19a4336848511d2 0x9c46c8cb10d4a 0x2d1c23140278d1e) (w 0x14ac33d82c78baa 0x19b4352856f1bc2 0xb4e34e8a2f0056 0x14ac33d83c3058d)) (q (w 0x32c46f0869d17d2 0x20dc65742c78ade 0x55423d8b47099a 0x1e044f482b101b2) (w 0xac40387fb050e 0x21c451782d30672 0x1a745f48a250786 0x213a169c6890556))))) (q (q (q (q (w 0x6540c688d3141a 0x292c51285bd10e2 0x23a451784630ca2 0x2062198c4e9106e) (w 0x23a433488d30f62 0x1c345a1436b909e 0xc0ca83390612 0x1142184c8e906d6)) (q (w 0x2cfc47583650f62 0x60c2a689e700da 0x128425d830910e2 0xaac16384e90662) (w 0x23aa036c83711d2 0x292c26684eb14fa 0x28bc23188710056 0x1b41da83c30a9a))) (q (q (w 0xb1c5a3883711d2 0x2e7c31c43098556 0x23ac23183390ca2 0xc2403685f50786) (w 0x1b643882ab058e 0xa8c53487fd004d 0x17d442788eb05f6 0x2d1c0668671050e)) (q (w 0x1b603680b7054e 0x15ac07a81551961 0x2d1c4a082fb11b6 0xc5405b82a70062) (w 0x19c417887bc8663 0xc521c0c0b7054e 0x234a1c0c38102da 0x236a198c3810662)))) (q (q (q (w 0x19c417883190bea 0x23ac05b82a7168e 0xe06198800311a6 0xbc406ac0d50055) (w 0xf2646986c10f62 0x1e2c1538a691a8d 0x23740b983c906ba 0xc46983250702)) (q (w 0x6a2153c0b70662 0x19c439541a98886 0xf7c27a84988663 0xfc627e8c4c8703) (w 0x182a0e1c67b0385 0xb843d883fb8b8a 0x113e067844e8883 0xa161428d491609))) (q (q (w 0x236c08982451935 0x110c3f2851d09d6 0x110440488eb0e02 0x1544d5444186ae) (w 0x346068802a88af 0xaa154c2a90055 0x19f401544758cfe 0xa46148802a8933)) (q (w 0xaa181c3030055 0x6fc0154305860a 0xb3614e82cc837f 0xaa18bc29d062d) (w 0x30c01544dd96a2 0x139e4fa802a8187 0xaa29dc6790055 0xa744bd40d781ae)))))) (q (q (q (q (q (w 0x16a614e8cf48a8b 0xaa0f3c29d03cd 0xa7429645c58c32 0x142e14e850a8a5b) (w 0xaa2e7c29d1419 0x1d0c01545d58e8e 0x77614e81dc8c33 0x402015cbbb0055)) (q (w 0x3843b84101853a 0x86e0ae821a853b 0x81a0cbc2b7032d 0x1382103c5290bb2) (w 0x1aa437089c10822 0x12d42628224856f 0xb3c5f58d628c73 0x12c420586131abe))) (q (q (w 0x200c3f887fd139a 0x1fec4f48a2305aa 0x19a434186a507d6 0xcec17e42cf8d52) (w 0x136426f84e10666 0x111c2e8822485fb 0x19b43ec440b8e16 0x13863d1883e888f)) (q (w 0xaa2300c4330c01 0x1f5a148c2910606 0x33c3b643038cf6 0x29a44e686108c27) (w 0x2acc4cb46118ce2 0x14cc464446b88d6 0x19bc19382871406 0x1cda31fc2f10d52)))) (q (q (q (w 0x215c6ee467989d6 0x3141ec467d8ade 0x2cc430040c5998a 0x304122467f9852) (w 0x16d200cc01901f6 0x30ac1558c11000e 0x892003c0190586 0x24ba00cc3e50c06)) (q (w 0x2694386816b0d92 0x112433c8a090a3e 0x2a9448b84e30d12 0xfbc1be40fb800e) (w 0x190464a8c790362 0x9e4442437d8b5a 0xee42ac833917a6 0x1c143e642798d12))) (q (q (w 0xdf44978279134a 0xbcc11f87610f2e 0x27344ef82b30eba 0x1ff43c087310f92) (w 0x26842d681f5100e 0xa1c4d180fb132e 0x11ec06b815901b2 0x26741dc81a71662)) (q (w 0x22ec3448ab31322 0x1c552891709c6 0xea407a847881af 0x194432c84630156) (w 0x2a9427188bb01ae 0x24bc48089a28157 0x175c0fa81c505aa 0xf3421383390ade))))) (q (q (q (q (w 0x33345218045110a 0x194423180a90fce 0x3646148991122e 0x1ffc1d089a51766) (w 0x27c421984e917d2 0x35e0038ab3177a 0xbc44cb889d125d 0x4ac3d781f510c6)) (q (w 0x1de44e48a690ff6 0x2c8207dc6891322 0xce44978885030e 0x61e34489df178a) (w 0x13b4442867d14f9 0x61c06c847b099a 0x1c48b8ab301f6 0x17145df89a3087a))) (q (q (w 0x194412280b706fe 0xbd449740fb9452 0x31438288630ad6 0x17d433c846b0fb6) (w 0x2dc32880fb134a 0x91451489a30b8a 0x1c48b8bbf06fe 0x2ac00c40079176)) (q (w 0x1e003801981ae 0x2a41e3803f06a5 0x27451083a70cfe 0x9145148651000e) (w 0x1e00c843d06fe 0x661d48c5d08f9 0x3044060800f06e9 0x30400783d8807f)))) (q (q (q (w 0x28a432880191822 0x6621e837f048a 0x1d6c3e8879b040d 0x1a942cd85af0ff6) (w 0x27626f84d90f1a 0x2a64db85ad0f19 0xea44f88b59002d 0x33540838b2a8157)) (q (w 0xfc1a9837308fa 0x642a88ab3034e 0x1c00780c11822 0xdcc07a80aa800f) (w 0x3c003865108be 0x1e00c8c110182 0xe1401fc00f06e5 0x19440d384610157))) (q (q (w 0x31600c800708c6 0x138c23d80af093d 0x194c3ff80c50036 0x6400384630ca2) (w 0x6638d87b8800f 0x19bc2d689970cc9 0x268c4d289911342 0x266c05489b4818b)) (q (w 0x247c2ed85708153 0x35e4908915123a 0x12b400d80eb13e1 0x15f207dc007096e) (w 0x3344083c3c71486 0x117408341878706 0x26643118882820f 0x81e17b8934834f)))))))) (q (q (q (q (q (w 0x1a943c681c50b5a 0xce404e85b2838b 0x69c0e2888d1366 0x265c06b80a9172a) (w 0x32c5de83b908d2 0x11941bc800f030e 0x109c2eb80c51496 0xe141a98ccd008a)) (q (w 0x1a840c3810708ca 0x1ffc06c8a4b0d02 0x2ef44f884e917d2 0x3c112860104ce) (w 0x12dc25684b90942 0xf7204ec0fb000e 0xe84525810713e6 0x1c2748ced001e))) (q (q (w 0x2a604e844901f6 0xdcc1e285950785 0x5c29f801106ea 0x3ec04e84490152) (w 0x1e00384ad096e 0xb546b484a50015 0x12a4228400b88a2 0x1bba005c2f50016)) (q (w 0x27634c86b909ea 0x242a054c2870565 0x1c30582af1a7e 0x34440388e2e818b) (w 0x13ac31540d79216 0x3c4086814481f7 0xaa4148865d1a22 0x30e44d8802f006a)))) (q (q (q (w 0x11d406a81c709ba 0x37041768d6c806b 0x3472083c73103f6 0x25fa0a2c28705de) (w 0x61e17882ef0f5a 0x1b2c63883f30b75 0x2c5a0d3c2f10ce2 0x1d2a0e2c9bb1476)) (q (w 0xbc43bb41fb8e42 0x334095885c847f 0x10ec04b4279816e 0xb2c494429187ae) (w 0xbc422842af91b6 0x236c46988eb0aee 0x61e0c389288567 0xbc445184bb1319))) (q (q (w 0xdf61fb84ca85ef 0xcc617d84a70661 0xfdc22a83690455 0x2174198897e86d3) (w 0x1eec73383e592e6 0xda41e383a507df 0x19b42ae86a50ffa 0xb645db822486d3)) (q (w 0x2acc1c186c7096e 0x6f41e9835300b6 0x10dc5db42d98cf6 0xda435287fd07de) (w 0x19b402d80b70aba 0xe962c28d5686d3 0xf1c3dd849306f9 0x3d41d4822908f2))))) (q (q (q (q (w 0x32d41b4422980b6 0x6ec03e43698452 0xb7c13581f7012a 0x1fc089816506a2) (w 0x198c1658715062e 0x267c2498497092a 0x13c02484550eae 0x8ac1fb837d009a)) (q (w 0xb1415f8e830796 0x137400783690b26 0x8a402d83a519a2 0x6f41e9835305b2) (w 0xe0c4618ab30cf6 0xf1402d83748093 0x44c123407d879e 0x244c0ba829c80ff))) (q (q (w 0x217c41e892b1102 0x26ea04ac9730d6e 0xf940c3887f0f16 0x12044de89bf10ba) (w 0xb14165807f012a 0x230c26e83b90a5e 0x11342248cd1016e 0x5c25984970926)) (q (w 0x6f403e843507ee 0x2acc00783d30cf6 0x163c1e583a90aba 0xe0c02d83a50092) (w 0x16c1e583a9056a 0x6f42c7807d0892 0x12400783d30cf6 0x1bc2a2407f8706)))) (q (q (q (w 0xf8c1bb83cb0996 0xfdc224807f06ea 0x6f4024858f00fa 0xf4c26e88c31566) (w 0x1261c1867b001e 0x309a03ec4b90b61 0x256280807f8cb6 0x44e6ee80491961)) (q (w 0x5965a181e91899 0x378402581c31899 0x14ec30c404b9962 0x23420c3c66d0cd2) (w 0x41407b883706d6 0xc380815f16be 0x138c0b2410591d6 0x234c33081950e1a))) (q (w 0x35a44e1832d11a2 0x5ac22388d282cb 0x8a629d8e4f1202 0x198446882d300d9) (w 0x8a44748165099a 0x1a0c35287fb13d2 0x61c003884f020a 0x105829e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,12953387134),(3,15101255881),(4,1148557009375518910),(5,1416267478904535608512830372912762623734562845),(7,163),(8,119860593524869),(9,139654150996065),(10,8523301086194899591233),(11,119860593524871),(12,1553778156534546436),(13,119860593524883),(14,702641815212294172),(19,1693479915003830327),(20,9298240000766516445289),(21,134155183824948),(22,11806479192864883712017),(24,13490462888),(26,8412683681495220723764),(29,886458763716739102561779728391),(30,32039153918684608174850087),(31,108311694327940),(33,1044949476249731207),(35,113260906135695),(36,1876169),(37,8892312546457693782121),(42,2072663),(43,123709756670111),(48,936859236700397701),(54,569520428081629013334836617271),(56,1108009218089869462),(58,77077544396099341609861184),(59,126457260597391),(60,9445881516150522241184),(62,139103053725792),(63,1148548762098712766),(65,4442283510990026350577335271522436),(69,287231407963689860433635999773),(70,69822882403525879189782660),(72,3456759802611396243640586916833859183545827332),(74,9408911459111648346271),(75,515044717463179285298995593348),(76,15101100189),(78,1153061708313092311),(81,262472003489930288054682533909),(83,15827698258648691277843),(84,11437512780696078565398),(85,110514140233862),(86,1040457422702567571),(88,1085494519158989007),(89,72845381447031931664072791),(97,968361341596360756),(98,1139543211977138364),(99,990904631453614185),(100,905311496569012357),(101,1491011),(104,1220660),(106,10537312308),(107,9335160512714548895894),(110,118780872779649556926545964),(113,71946818293846412130159858474379812902),(119,1013431975908974737),(121,100616589467780),(124,999917328065093779),(125,9445881507353758130336),(126,8523395679379462021252),(127,123709488029855),(128,58034638168168280162861109),(130,72846082634980866405498911),(131,324019664058660849744756606079627233096837794954887174),(133,1148541613997547677),(135,35063018201395003490820113),(136,126113435359428612),(137,15436415081),(140,14905469169393964777511),(143,66498521042678867761029277),(147,1126035162276864178),(148,767611684758568444479169282054),(149,11363757329598631878676),(150,1139537162985283689),(152,1013423726283423879),(153,1144046262788145295),(155,7708078258839841491549495354630173),(156,3837341632337058996253),(158,59488125434957518210115935308151054406),(159,140204712927451),(160,67),(162,292173496603562474858977927190),(169,8523301077946280583277),(170,127008022642823),(171,1753254225954763819422961832527388271059811970501207703556),(172,9335052420824188600454),(175,9445881516150521921696),(177,8892402627247341117606),(178,63475525416582216623632403084234965023),(188,1711437685778645052),(192,9408938474111940214952),(194,14020088513050675093573),(195,1843317),(196,9408852910117939150934),(197,1581239),(203,132506252288193),(205,8117468200329144336445),(206,1148550411231920335),(207,1802292),(208,16980254925),(209,140202833797303),(211,7708216907519667890909367100678188),(212,1139543211977195725),(213,1153045213423935648),(217,1393957207460475078328955408599929237469913116),(218,1315106069726666756),(219,51509735019697781544064586912360529941),(222,16376209541),(223,125905424130100),(225,8892371100950639263949),(226,292173496529775498564542390301),(227,134155116716180),(229,1148536116372373601),(231,140204713058509),(232,1324114368627269638),(233,981897982155915292),(238,58035154677003444347346997),(239,940931148534693700615275003949),(240,819750800968704134),(241,9408920465212465315952),(242,1035927981531652230),(243,5111711971772292256281481385705525),(244,1153054010859167904),(245,13423149153),(247,125357748158551),(248,1143983578947231797),(249,314474552821352054828417941533),(250,206716105719909),(252,8117468215722508525716),(253,262473513872351470606270898180),(254,1769972931565568044),(256,105560700166208),(258,7646760605861822893731833157378080),(259,16107044928),(260,77078356160951921304895650),(261,118210990243959),(262,69822882408029478682918998),(263,421969742839352174943318742096617521856516),(264,102266259734690),(268,38388006850631808615440413),(269,927846536733384838),(270,13577312602188096577573),(271,123705595445384),(272,11437373174605322559519),(273,77077913376038260135559344),(274,131956026753228),(275,9445818464106941382829),(278,38387896201687066527186975),(280,125909182161044),(281,626473226597592412882832957588),(282,345767763420896643920314199892274473918470),(284,70622499146272975151635090492348579887),(285,1026940575633997924),(286,933445177628094913627862581301),(287,309520675531379683284700413984),(288,8620969961438410985317472563249199),(290,123708817088660),(292,5172559208745083154613084496306308),(293,631425288912419899384035377314),(294,139103053660256),(295,7084410014100092149918),(296,126035977494082992298827836),(297,76775645059170552631640265),(298,37782916828106974120386613),(299,309519165776192828636427362333),(300,131402243891334),(302,1441187618040832017),(303,8412728730136951906404),(305,1148557009375387855),(307,8043748802220925706402),(311,869296994543485073),(312,77380661402831324217827543),(315,14093884494344469831742),(316,93095183987895063867220021),(319,17614238560735380151424580822902341649),(320,118479379190005248588890142),(321,13909417040410885677094),(322,11364117685742770552885),(325,1693479919030698102),(327,9408942992007232037030),(328,557135585493246925617446846596),(329,1396163717401862163),(330,631423173033954108764801302690),(332,74357940935334443680751763),(333,1035946125218472070),(334,309520676343049933326802747423),(335,124826276857169123924820030),(338,1085487370991116421),(339,756686659403571231),(340,9002857882567748780084),(342,1396149973036613654),(343,14362001472),(345,76774685616775994693877813),(347,4259615217133325877717608864581077478777798686),(352,999920074226901139),(355,8302003217052560851049),(356,1384500),(358,105565331456053),(359,314474553079809162984198832194),(360,130870721258093759498174490),(361,69823768085961886460272695),(362,572025879535616062),(363,1098947035065458740),(365,1044962122311327951),(370,14020088509750529499195),(371,314474553264303625318252920892),(373,1126023616598892701),(377,1711436585125765173),(379,9298154361448183603253),(380,114859316620756203868667949),(382,4237314471934693842528055072423750118110912543),(383,869298643609600157),(385,125908847116494),(386,139100906020916),(387,1720444882952609847),(388,69521536631058229166653495),(389,118211393167519),(390,9445746393866707402911),(392,1139514621251829917),(393,589386673847065438610858665177499052711982),(394,11275509788),(396,287228385649131817761157406740),(399,14352044306644888551455),(408,15385147560757058314260),(414,631423777755140872551546732710),(415,7084369465202650300469),(416,1720444882952806462),(418,1139548160517578940),(419,125909182554260),(420,15385147558008279416877),(421,633902378027486230457500319903),(422,864796144030818462),(423,111225344855152482161532945),(425,131951194325124),(426,8560329705974398378119),(428,1148550411231420573),(431,1144037465621373086),(435,77380587638373577205080233),(437,76169410942136448759291935),(438,8892375602350102446216),(440,93394205601230858849075253),(441,887298196832829572),(442,896305396087570564),(443,124804368744580),(445,756691607340195903),(448,9408947489558740263112),(453,981897979001733253),(455,1026932878649892996),(457,7748766872050815147554488925798470),(458,8264852992934283845665),(460,8707908163813708087502),(461,1153045214363123871),(462,113810326331526),(463,12027664488512367419398),(473,77077913371533560258347208),(474,1035941177416278150),(475,1035945575865442438),(477,139104328884358),(480,990906826919846020),(481,123709890871464),(484,864783497432113213),(488,9445881516150522241214),(490,15053020595190753755202),(492,923326993851793540),(494,932334193106534532),(496,421967749342159459622661977496996930535428),(497,986377388634980484),(500,1080984870338232425),(501,933444573054567718107344601165),(502,37480722203630075017445425),(504,8228229759804418359455),(508,76473561187221734990135458),(509,1139543211977056444),(510,16376242324),(512,140202431144086),(513,1135037413527888044),(514,1153060607929049303),(516,13758963869),(517,626470203729605041796479942816),(518,1085495067304075400),(519,14093884489946423025695),(522,15385147558008749203492),(524,76473561187226685007274180),(533,9445872510601541746907),(535,139103254085660),(543,74357424376957482424254612),(544,328069590711803848537733370759057324113951),(546,77380107905922524633079953),(547,38387231988294922868613149),(549,792349634931641037529576644637),(551,15101173893),(552,572025879132864572),(555,8322375767),(556,1153045214363574432),(557,792332405340292495669318623249),(563,125908846936212),(566,609138438975003871660595593416),(570,2007092),(580,990904081630527620),(582,936859236566360199),(583,77077913330993465621053602),(584,1135033563357347945),(588,16443547700),(590,9445872513900143747292),(593,1035953269224841246),(597,1148550411231764639),(600,38388006990271438637563964),(612,1135033565236396137),(615,7932901679850289528979),(616,4612194982366663966780),(617,1035937877672665142),(622,1605684),(624,792350539227586715109288321053),(627,13489971252),(636,8892371093253386739845),(641,77380587593330983257620649),(642,1135039062928752745),(645,41875144485144063628145144922815725621),(648,11437373174605322534943),(653,15503908999),(657,1040449724912828548),(662,14020390255875379257397),(666,1148550411634614491),(669,16980385844),(670,113263187828869),(672,123708883902597),(673,633901471333153050184327495877),(676,1062977070777794724),(678,123709488152735),(679,51177630844841242047513453179290402822),(684,38388006990267040322199581),(685,72846562295392469364818062),(686,15436791927),(688,8892371098750877769924),(691,1071984270166769830),(693,468407350286786580),(694,4237311749177297981555786200275051154778791982),(696,13134644792563942072388),(699,11275305047),(716,139103657705574),(719,1035937875927834652),(721,38388006954214600514904086),(722,918838238302544004),(723,14093884494344268242975),(724,60755606805102523676000309),(728,139103255052384),(729,314472437570318810425057853502),(730,7932829615108083712054),(734,8302025743298712887456),(739,139104395993281),(740,633898146676441616215547707565),(742,4564086920332895758612042070876214),(743,386275075026117134477728931869),(744,1153045214430617760),(745,1135039063399170220),(746,15101288500),(750,108203030288100962167349295),(755,1008924524165496928),(756,1040457422434017446),(759,74357830281905344559308966),(761,15034024023),(762,140202833797255),(765,112711217422433),(766,633902378359595187678180262094),(767,67102725648525156399825031),(768,1080987620258488521),(771,1013431426019295304),(772,4686035998006323879967),(773,1139543212715417788),(775,628949710585643654533508235424),(776,126035128867268016761905172),(777,15369732229),(779,40047212550011432054119468881708285984),(781,572025879736934462),(782,8302025738897511932049),(784,134155519369363),(787,14093884491595489198127),(788,6715263396914370191391),(791,7932955736241568268423),(793,9335137996365679403184),(794,1153045214564819104),(796,131956228079773),(797,131956832010345),(799,314474552784620701765276704800),(801,1720444882952634419),(806,9445881516150925058238),(807,126035018231867610875183154),(816,14899929271),(819,287221736446443472858439221268),(838,9003038041948422381716),(845,123708548292741),(847,15369142405),(854,933442456770242035414397665302),(863,1387138925356941332),(865,13154099221),(866,631425591586592153365460287678),(870,1148536115969630341),(871,138551887888471),(873,4828255632155160073100154185134072239816581159),(875,57126098930867359701254176),(877,140202162643142),(879,59847953106111429574983815),(882,1720444884026638398),(883,15237582613718174720022),(890,1153061708313116862),(891,15385147566806989807669),(893,6247244621162348395399592877989894),(895,12953387062),(900,77077913376038258994585776),(904,140202162659535),(905,4686036001856560750623),(907,1080990919061856388),(908,77078319244940828349309135),(909,1769950938648330244),(910,1787965337157812228),(911,8855464086055177527368),(913,1823994134176776196),(914,3318039),(915,34714098371530974360876913147404806476809793323014),(916,3514711),(918,12655038443398636167190),(919,3514653),(920,3547445),(921,14020097521897922011165),(923,9408924968812025708745),(924,3219733),(925,9445872501804441862304),(926,14093884496544365289527),(927,16845930644),(928,1008926177124515936),(932,3547423),(934,3252517),(935,9445881507354093355153),(936,48663618193564955478294576),(937,3186983),(940,30830043577577798159613956),(942,114859316620751259287593005),(943,1783483730447679532),(944,1819512527466643500),(945,1842030525603495980),(946,945879886451055134942964211734),(949,140202833797267),(951,9371954918371362455710),(952,309520675531348156986387849238),(954,3456759802610970310560007358970267057571020804),(957,2150187977402386592745276683116550),(958,135254359990407),(960,3547447),(962,14362001462),(963,9408695262138332397718),(966,531484136570658884),(968,3547457),(970,1148557009308385505),(972,3318087),(974,16980385813),(975,92368775725188),(976,1026900988382969956),(977,11806479219254303629329),(978,900800198816596040),(979,864771401797632064),(980,1134987379439861884),(981,1143994578694602878),(983,1387141674270367764),(984,1135012670489198653),(985,1711437685778645084),(986,125908846977172),(989,139104328851662),(990,314471831225602389870454767636),(992,963850593599782998),(993,3514721),(994,70126184003803228830482565),(996,3416421),(997,4612172464368527114300),(999,842257802781163667),(1000,3383655),(1007,35667148894162008299274269),(1008,139102583783488),(1009,1153061709319692495),(1012,125909316911319),(1014,108206203191135883687157858),(1015,1080987619654172777),(1016,3481969),(1017,1008886589873487968),(1020,77077913371531361771659426),(1024,3137845),(1028,38387674885799676314124319),(1029,15369535636),(1031,9335137994714801275044),(1032,35667591791666760671166496),(1036,35062685984358542472372253),(1037,38388006895667805359087654),(1041,134155519369364),(1043,123158255108150),(1044,38387674885799675508817951),(1050,1148557009375502556),(1051,16980385940),(1056,14610298723676822274079),(1068,127008022913159),(1078,77380144848943670346965168),(1079,309520675531379683284700364822),(1084,16980345028),(1085,711649014467035166),(1096,11363649242107862032389),(1098,9408979023553500029150),(1101,1085494518890438791),(1104,74357424408490929240473734),(1105,1134992872366907445),(1112,17047142519),(1114,131956697792617),(1115,74357719601440902302056625),(1116,14362787959),(1122,1108005919286091926),(1123,1008889338518044702),(1124,37781330218939061262123040),(1125,14362935393),(1138,88517128732700),(1152,139103322169537),(1157,16980385988),(1158,13577312602188096593959),(1165,1157565308946088000),(1170,14020088513050473963580),(1182,122105418783589787157012497),(1183,140204713017569),(1184,4686035992508094652447),(1186,77380144857964065217847501),(1188,1148541615004549255),(1195,11437553330685045284895),(1196,11806479192865823432736),(1197,38385793119740276307787798),(1226,76171182117838041390874757),(1227,131956832239721),(1236,633901471333153050184327495884),(1238,1139516821281816738),(1240,9003038048545895153812),(1244,8486484173537817460935),(1245,11806208974138932191261),(1248,14093884498194169839678),(1249,14093884498192558907423),(1252,3383607),(1253,14093884498192760234015),(1254,3416445),(1256,1071984270166614182),(1258,35667591791666760805482528),(1259,544759509646406076895413289100),(1262,16980344980),(1263,11437512784544503603222),(1264,11437373172956055117855),(1266,140202632470678),(1267,17114521759),(1268,3383679),(1270,314474553190408551085539557407),(1271,83021986971678),(1275,9408965510005369061569),(1278,3137913),(1279,9408979022452780179644),(1280,170981977915496),(1282,77078097884006443927306402),(1283,936835043887792261),(1284,9445818456959444811977),(1291,524342),(1296,127008023060630),(1298,135255031472287),(1299,127008492937366),(1300,134155519762633),(1301,14093884498194169970750),(1304,999917328266420359),(1305,14093884496543291547703),(1306,3137857),(1307,1035953273654026336),(1308,88521222651934),(1312,10603724830),(1313,122060220211335),(1314,9445818456959310438560),(1316,1441256895997812768),(1320,262470492037476332793191841836),(1321,7933005284632488460420),(1323,140202430685341),(1327,16979828884),(1328,92369781506076),(1329,442420),(1330,1044947826982305928),(1332,3416373),(1333,876598),(1334,9408911461862038323398),(1335,112713432014995),(1339,88521222914112),(1340,88521222914078),(1341,3449209),(1343,1040455223410417811),(1347,9408884439714182652111),(1355,9224371956933029240979),(1356,118207634505758),(1357,1040445326731427912),(1358,135254359851103),(1359,3121461),(1362,1040455223679312073),(1363,112713432014996),(1364,68008276134952970284662800),(1365,589329584920792348176835461254),(1368,11437553330685045162015),(1370,38385793119740276106379296),(1373,1044961022799282309),(1374,228706338373736),(1378,38387896201690914952200230),(1380,109964048392256),(1383,11363716799950899028004),(1385,11437512784544503603238),(1386,11437553318590417379366),(1388,14020097521899197399100),(1390,8855464076159572877366),(1392,2576128491667288936085707345477676),(1393,287221736446443471758726266900),(1394,77078245444448234050519202),(1400,14905446628856175190060),(1403,14094442994028134785086),(1405,139103656787996),(1406,9408947493956786569375),(1408,16375324693),(1409,1720444884831944766),(1411,135254359400471),(1412,8117414157133750182035),(1414,9408947493956987871391),(1415,11363748355934951743508),(1418,139104327958556),(1419,93696104744499372399837215),(1420,287221736446443471758726299680),(1423,7084252354570109820981),(1426,14093884498192089227295),(1427,9445818464106941358256),(1430,9445746393866908729503),(1434,134155788320973),(1435,314470321470415540720478142508),(1436,9408884439714383716527),(1437,14093884498192089145375),(1439,77379738971042148947386528),(1440,9445872500153832251552),(1441,9445818456958974943392),(1442,9445746396066401747101),(1443,11275509894),(1444,9372081014208897974367),(1453,8855256897381701705751),(1454,14093884496542821785631),(1455,140202833797270),(1458,1724914395572043808),(1459,8892371098750475092104),(1464,8892371098750474584199),(1466,1071983720276877513),(1467,9297978755151536250903),(1470,1144014365272825887),(1471,6288141243361353542473613765419039),(1473,1144046262049292393),(1474,1080989267109158966),(1475,1144039663100477545),(1476,1026930676807311390),(1477,125357748265065),(1478,1026930678417924150),(1479,1135039062794535017),(1480,1153060608063275196),(1482,16913301621),(1483,9445818456959444811983),(1484,1035953270835454006),(1485,7379517371482253041727),(1489,1135032463845720169),(1491,1157565304919687264),(1495,11843381719552337100862),(1497,17047535735),(1498,1153045214430625985),(1500,7261830582517546880698291272990726),(1502,140202162643145),(1503,16980222153),(1505,127008492937417),(1506,11437553318590417379350),(1509,886403455877045606638934573126),(1510,999917325514866823),(1512,262472305979671133941301526556),(1514,8191322755910046236806),(1518,4685909879623765975069),(1519,125357748953229),(1521,14020088509750529458235),(1522,14020088509750529450013),(1523,9408965508355497582782),(1524,127008694264015),(1531,8228216236355917185054),(1536,711647912471830561),(1537,1720444882952659003),(1540,8228216230858358964254),(1542,108312969494662),(1543,292173496529775496914805170198),(1544,14765596805),(1546,118207567093831),(1547,9408947493956987895931),(1549,9298258014618625736852),(1551,1139536065151467720),(1554,981902380337037398),(1560,72846562281873423742845070),(1562,8560329699926614810760),(1564,1099003666826952836),(1568,9003096601389706879145),(1569,633902378211985201893505482950),(1572,8228216240753963761694),(1573,8228216242957416915008),(1574,119860593524904),(1575,9076870068535266394247),(1580,1044949476249747589),(1586,1067478469435760772),(1588,11437445232199360462895),(1590,140202431144134),(1591,77078097884011393944461510),(1592,14020088513050138124341),(1593,1076486768202145926),(1596,14020088505352482988085),(1598,11806479192865823432752),(1601,68010157747890537482051728),(1602,15975452360722967076886),(1603,1035950524204638342),(1604,716158662347915399),(1605,92369648279684),(1609,138003609215111),(1610,7708197100478707247403394881036341),(1612,14362935464),(1613,13423149143),(1617,131956697530473),(1621,14020088513049064284205),(1622,14093884491596093440062),(1624,126457260343401),(1625,11806208975238309601309),(1627,131954818482281),(1633,309519165997544756919495245870),(1637,16376365189),(1643,9076883578784056991945),(1646,15237582609869884022815),(1648,15033172032),(1656,9408884439714182586569),(1657,9445881521099398504670),(1659,3568538478916780642102079643193135147400708102),(1660,8302025738900263403679),(1661,11806488200064943972400),(1665,14905446628856040955950),(1667,1139548160517439645),(1672,135254360318102),(1673,905310946343420049),(1674,671093523109830709),(1676,140203236450511),(1682,11806353092076257116189),(1687,135254830145671),(1689,107598678058758090038738980),(1690,999917328669073543),(1691,1153045214430617793),(1692,11806353092075787255839),(1696,1153060607928950977),(1699,11363757332347545362452),(1701,93091568047714663261249556),(1702,134155116699796),(1703,2072733),(1704,8892375592454497796232),(1708,38387674885799675508809757),(1709,8892344050210917433480),(1710,1013431976714641553),(1714,14093884498193834369118),(1716,572025879132880958),(1718,32040297616812779986280454),(1722,11806208975238779346961),(1723,1008892638194090080),(1724,1085469776657326242),(1725,851262250169065525),(1728,123705863176220),(1730,127008023060627),(1731,127008023060615),(1732,125908846616709),(1733,8892235975917911220360),(1734,2576128490155799620174094575067180),(1735,77380144857960215047700649),(1736,11363649248705133297709),(1741,756683909819277361),(1742,1157557610485874752),(1748,87421308928054),(1753,115457101795695838296924199),(1755,1148557008704381135),(1758,70126184003803232857030790),(1759,77077839584549018143350918),(1767,6247705149970195563058398654267396),(1770,963883583378350223),(1771,1085494517682479270),(1773,1080989269927731296),(1774,126459139391593),(1775,981897982156275784),(1776,125357748715625),(1778,9039904516195933970589),(1780,38386863053417298511839264),(1782,15237582629113283747895),(1783,2150098845719558045365482201071620),(1785,126457259802711),(1787,1144040764491153513),(1791,126459139653737),(1792,1080989265364328476),(1795,11437661439067005837365),(1801,139103053660328),(1802,16979828883),(1804,1157564208629399648),(1808,1026935627428962436),(1809,11363716799951167463444),(1812,96725429056282854917668884),(1815,125908712800453),(1818,7674732831760427630725),(1821,122406174444905658178387972),(1822,123155302629472),(1823,1499188),(1831,139104395993248),(1838,72845197015620544095174792),(1843,15033761879),(1844,1044949476249731217),(1847,14765555869),(1850,166648580784930822),(1855,139101106339868),(1859,8560329695528098078856),(1864,1080973873946370102),(1865,1035953271506542656),(1866,1026930679089012800),(1867,1026906483994468380),(1870,1035937878343753792),(1871,1144040762612105321),(1873,1080989267780247616),(1876,990901881802064029)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2506472 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x59426c84df17a1 0x1fec4e689e90d96 0x1a0c35486a50ffa 0x61c28488d511c6) (w 0x237c3e585b7026a 0x7e417084630cf6 0x1c06684bb031a 0x353c474809906f2)) (q (w 0x1c040af4165820a 0x4140c6816511d6 0x1c3416680d0820b 0x1a741848b3f179a) (w 0x2894276854d11a2 0x414438818301fe 0xd941664105800e 0x2cfc5e6816901a2))) (q (q (w 0x234434e830900ee 0x289427680f10a9a 0x3fe003818301fe 0x23a429d89010599) (w 0xaac07f800700da 0xc166819e80db 0x1b45f482d30786 0x149a036c2ab000e)) (q (w 0x45438783c30782 0x21645a383bb0586 0x1f444f4839311c2 0x1a0c22786a50ff6) (w 0x11f447582250722 0x133427584e909c6 0x234433086a101ee 0x414473818700da)))) (q (q (q (w 0x23440d188ea80db 0x234c132810f1ab2 0x64c0ca884f105a 0x414473806d031a) (w 0x1b607f8871030e 0x12c34e80f700e1 0x1b46588cb7058e 0x21404b404b800e)) (q (w 0x64c06680cf00a6 0x10ec1eb8893073a 0x165c312852480a7 0x184734841b0746) (w 0x38d424188d90092 0x12c46d82910136 0xdaa030c1930876 0x21c4036cb3b0006))) (q (q (w 0x27a40798c8b11a2 0x15dc33486a50ff6 0x27a403640978d0e 0x15dc33486a50ff6) (w 0x1ac64d406d8d0e 0x18602588db00c2 0xacc10182dd15c9 0xb0c05a8a63025e)) (q (w 0x224c1ee8097052e 0x21c403688d107be 0x1b2a04dc8db00aa 0xb0c17782b3182e) (w 0xaec15c8a1714c6 0x234404d805f022a 0x147c43884a100da 0x108c2128089010a))))) (q (q (q (q (w 0x273402a884f00c2 0x15dc33486a50ffa 0x10ec02588db0d0e 0x234a029c19300a6) (w 0x1aa45ae8b3b0dfe 0x1874277887111d6 0x64c02984bb01de 0x19a435287fb13d2)) (q (w 0x12c46d86870aee 0x1c041e840538876 0x12a42528d8c80bf 0xc6c02f88eb08a2) (w 0xb41ae88e704c2 0x234c3d887a302ea 0x213c20388d511c6 0x17e0188c9a805b))) (q (q (w 0x201c3c88055005a 0x1a1c2bb86690d4a 0x14c416804b11b6 0x12c02f88da805b) (w 0x13c40be860e80a7 0x1b743548b5d10e2 0x180464d405f91a6 0x13bc0ce818d0a3e)) (q (w 0x12ec029805f11d6 0x1a943fd89e9005a 0x15dc33480550d0e 0xb61ef804b11b6) (w 0x13bc0ce87ef0a3d 0x2ac41788a6280c3 0xcb40b881c906ba 0x21c42b387910f02)))) (q (q (q (w 0x108420d8113104a 0x23ac307805f09e2 0x1542bb818d00c2 0xb42b7804b11b6) (w 0x2aa202fc8d30976 0x2ac424188d101e6 0x1e040668a070392 0x2c9408988250ace)) (q (w 0x1084211841b11d6 0x187428f806110e2 0x17c416843b031e 0x12c46d857711a6) (w 0x12ec09a802d0ade 0x32dc38685d080bf 0x12ec02f80310322 0x96c30b405f805a))) (q (q (w 0x1863438219065a 0x5ac030818310e1 0x5b4030406d8aee 0x1b428f84f110e2) (w 0x23ac02988d30f62 0x1542bb8439033a 0x17c427804b11b6 0x1b41f48cb680db)) (q (w 0xe0c021406d805a 0xa465b8ca30fde 0x15bc02588db00aa 0x23c00a81e08053) (w 0x14544f6855b10e2 0x1c642a1804111d6 0x2d9c6eb88d30f62 0xc402483a30ac2)))))) (q (q (q (q (q (w 0x236c2bb866900aa 0x128402f856f0096 0x44c2f6843900da 0x236c64d802d0052) (w 0x1ac285402d8096 0x51c0a48101045e 0x47c283849b0baa 0x33404c818d0a3e)) (q (w 0x120c46c84490d36 0xf0c02588db00aa 0x10636e8053005a 0x5b464d844900c1) (w 0x213c02588db0aee 0x10c02b88708087 0x12c46d80550f62 0x17e02988d30082))) (q (q (w 0x17c62680c70165 0x21c401683c30a12 0x236c02a87b10086 0x14c46980410096) (w 0x12c46d8c9b0892 0x10e0258c988083 0x91406680c70881 0x13cc2728871189a)) (q (w 0x57c0b580430e6e 0x234c02088eb0e02 0x236c2bb866900a6 0x10601683c30096) (w 0xf24408874f1b35 0x139428b8225048a 0x236c2bb86690d0e 0x239c01683c30096)))) (q (q (q (w 0xc446980410052 0x116c416404382d6 0x14e0c68d5d109e 0x237c2318c9508e9) (w 0xf0c23087b506f2 0x14a02fc03111a6 0x201c3c883c30086 0x19a4352803111a6)) (q (w 0x10447380290d0e 0x12c46d8577005a 0x123414287868087 0x30445a380d1012e) (w 0xa9c1bf88d10132 0x13cc2728871044a 0x10c293851f0dd6 0x201c39883c300aa))) (q (q (w 0x1f244e6805f0792 0x1a1c33486a50ffa 0xb402088e70052 0x12c46d85770062) (w 0x13346b288e08087 0x1c3c258851d02a6 0xf0c02a804311d6 0x17c1e487fb13d2)) (q (w 0x1a943fe87c9139a 0x239c01486870cd2 0x15dc018802d0082 0xc52021c04b11b6) (w 0x234c02f80430896 0x1e44473802d0062 0x1ff44e687c9100e 0x19a402080290d4a))))) (q (q (q (q (w 0x12c46d86870aee 0xa602588db1936 0x399a016c0371ad9 0x9fc13440418052) (w 0x13342d685b70a26 0x1d343b38661036a 0xca4420831f11a2 0x1f0c69283611376)) (q (w 0x238c40388050f22 0x129c02088db11aa 0x10e01488dd02ee 0x14cc46c804911bd) (w 0x2ec02186a5090a 0x19a419884150692 0xa446e84a705e2 0x236451081128087))) (q (q (w 0x1a94468848501ee 0x10c3c587fd1376 0x18f435589e710e2 0x31e45f286cb0c92) (w 0x236c01488dd094e 0xbc447586690082 0xf8a001c00311a6 0x13d435c8a971a5e)) (q (w 0x17ec3668c4d096a 0x224c24281cb11b2 0x236c34c802911ba 0xc42780438082) (w 0x13dc1f8400391d6 0x14e26a85a68097 0x3c402586610b51 0x234c304887114c2)))) (q (q (q (w 0x236406685fb0062 0xc399884f090a 0x10446d802911ba 0x2f340618c0c8007) (w 0x28cc4e584cd10e2 0xb843fd82a913d2 0x23ac3548ad9004e 0x17e32e869d0d32)) (q (w 0xc946f086d70069 0x21c41c684e702e6 0x3d407580f10f3e 0x236c26e802911ba) (w 0x272a01ac6890082 0x23ac530802713fa 0x344434e869900be 0x313471f88d1006a))) (q (q (w 0x13743348135038e 0xff401488dd05ae 0x11d402088db01a2 0x303a013c8d30006) (w 0x2794468887101b2 0x18f4475866113ce 0x1b2c56c84930c92 0x9c42787b11836)) (q (w 0x67c33486c111a6 0xc23a82d701a2 0x10446d802911ba 0xc01881ea8007) (w 0xa2a001c02911ba 0x19845e188d10d12 0x2364024804111b6 0x9e01488dd090a))))))) (q (q (q (q (q (q (w 0xa2c65184f90a45 0x144c214820b0d4a 0x234c0bb8027099a 0x121446c80310092) (w 0x236c01488dd094e 0x204c53d86690082 0xd600188150f86 0x2704025837b11a5)) (q (w 0x23ac26685fb0062 0x1214021802711b2 0x10446d802911ba 0x204c53d880d13d2) (w 0xe01a884f0006 0xc341804311d5 0x352a001c035109e 0x7ac46e40278cda))) (q (q (w 0xc2c70940358052 0x236c01a800311d2 0xfb428940438082 0x20a44f487c304ee) (w 0xde43c687fb100a 0x1374470828b1bba 0xcb426a84e70a46 0x19ac021887117ba)) (q (w 0x23ac341804911be 0x213c2038bbd02ee 0x235425084c71c26 0x10446d802911ba) (w 0xc4469800311d2 0x2f740cf4043806a 0xc4469802911ba 0x562014c0350086)))) (q (q (q (w 0x6041d4826709ea 0x23a45df86771126 0x10446d80350006 0xa46a7884e8063) (w 0xc4475800311d2 0x12c5188b468053 0x10c4ee802910e2 0xc4748035177e)) (q (w 0x1492001c04111b6 0x3840a240298306 0xcb45b24031864a 0xcac3134035964a) (w 0x10e10a8ace8083 0x12e26c84df07a9 0x17e569803913bd 0x3492030c6490691))) (q (q (w 0x10ac112406b864e 0x12e40248d371c9e 0x19dc38581951682 0x2163858d4080db) (w 0x102a044c2cb0005 0x1c2c33b86d50d6a 0x23e25c85c7032a 0x9bc41b80c10105)) (q (w 0x68422985a5044a 0x26b439d85270c26 0x12e40478301061e 0x2142e3800f032a) (w 0x393a036c06d0e16 0xc8c06e40838306 0x28409489df0eaa 0x2163448287000a))))) (q (q (q (q (w 0x21740c684c11d51 0xb8424187e105de 0x23e03682c90772 0x15fc164879d0ad5) (w 0xc241808f12ea 0x25e1628002811f 0xc634a816d0061 0x26e3c486371bd9)) (q (w 0x2b4a059c32f13c1 0x1a3c4e489e91b66 0x6ec00140c3866e 0x19ec6208002818f) (w 0x164400140dd8a56 0x3ce58086ca81df 0xa07ac1d90005 0x133a07fc4eb0ff2))) (q (q (w 0xc9c11e41018236 0x15946df8568820b 0x24ac27580748227 0x1a6034800280eb) (w 0x47e24e83670a05 0x1b42094c431069d 0x2582097c6b30dfa 0x73c04781890e6e)) (q (w 0xc120a9c4b9106a 0x363c6b68d791b22 0x1b9401c85d70486 0x1b9c5348c030c86) (w 0x1e2c2b988db13d2 0xd744ea8de90f12 0x1c1c457897905c2 0x19ac0368929064e)))) (q (q (q (w 0x57e047896112ea 0x30943c68cd70b31 0x16ac32c86b506f2 0x182c5c886d510f2) (w 0x28240b584cd02be 0x23c4b08a45177e 0x1c1c33b84b912ea 0x24440a989811172)) (q (w 0x54c08f800282a7 0xa08fc7070972 0x165400141538b16 0x236c162811e82bf) (w 0x60615283c682cb 0xa02cc0590005 0x6fc001418783b6 0x236106808c831f))) (q (q (w 0x1be20c8ce9710b5 0x754001419f98e6 0x68e02489628343 0x6ee25f84431769) (w 0x29a44e680f31a8d 0x12448740f38ce2 0x121448741bf922a 0x25ba0eac9130397)) (q (w 0x12144b341d9890a 0x11a46c2808c83b7 0xdcc1ba8d8a811b 0x197c4fb41e186a6) (w 0x1d620f5c4fb150e 0x1b4c569420b846e 0x15fc4b1420d8f02 0x292459342199306)))))) (q (q (q (q (q (w 0x17a44b142298de2 0x15d42c08ddb130a 0x13dc3a0422b9316 0x564133422f89fa) (w 0x4420acc3a9177e 0x27a415b41118042 0x5dc0b98848848f 0x9be600839484d7)) (q (w 0x21720ebc1d70005 0x1c4b8427f80aa 0x1544884285931e 0x13d427d82248517) (w 0x78603781e08523 0xa153c6750831 0x3bc1a941f783ee 0xace24287a48553))) (q (q (w 0x3c0f0c00303c2 0xad63d4806d0fe6 0xddc1a982a70565 0x279c43d42a7807e) (w 0x1e2c03589bb0026 0x1e8433982a314d2 0xa1c05b82ef054e 0x1fcc2da8465003a)) (q (w 0xfc1a9890b1a9e 0x1e9c3d48677001e 0x1543e042a7856a 0xfc26e87a9054e) (w 0x116022821a854f 0x62210dc4490c01 0x13f469a418989d6 0x8be276822e8567)))) (q (q (q (w 0x277a15ac5a10a59 0x1a6413842b78d12 0x34e069838a84e3 0xaa0e1c3d70385) (w 0x1a641c0402b88ea 0xaee27d8bc28573 0x1e32054c6890151 0x1a2402f42bf8d0a)) (q (w 0x28e1b780a280bf 0x1562162c6930d59 0x1a0c25842c78d06 0xb3609a85ce8597) (w 0x1842169c16d088d 0x1a5c08942d785e2 0x4f631e813c8227 0xe4a071c67301c5))) (q (q (w 0x1a5414e42d98d16 0xb763478764853b 0x8e216fc6830b65 0x1a4c12042398d16) (w 0x9ce13980028483 0xa13ac2750005 0x9ec00141b98372 0xc062c3800284f7)) (q (w 0xa182c58d0005 0x9b4001427d84fa 0x1be037800284db 0xa031c0630005) (w 0x704001405d80ba 0x19e03380028383 0xa0f6c1ed0005 0x63c2a540038592))))) (q (q (q (q (w 0x62423b418f8932 0x1eca164c4690d32 0x1eac0d686bf153e 0x152c2d580b70942) (w 0xe64405845f0592 0x12143f985b50cf6 0xf8c1ec8375054e 0xfc154818f07ba)) (q (w 0x1bc1e5418f86ee 0xaa40c787a50593 0xb220c7c375007e 0x1e941a982a982be) (w 0x1e9a184c03f06ea 0x74166830f8112 0xa9c01f84dd0132 0x63c3d083090afe))) (q (q (w 0x16d41ba854d10f6 0x24b40248926831f 0x3bc33d854a8613 0x1fcc0c787c0862b) (w 0x31ba0c7c4850906 0x7843f943178d2e 0x1e940d2818e83c3 0xfc1a98049062a)) (q (w 0xb3443d418f86ee 0xdd415385b50a9a 0x69424187c0834b 0x740c787a10afe) (w 0x1e9424287f30132 0x3c01f83750552 0x137400ec30f06a6 0xce415b418f807e)))) (q (q (q (w 0x3c1ba8562834b 0x1eac1bb83530bd6 0x662153c35302a6 0x112461a419984fa) (w 0x9d413682108553 0x9d61788d4684db 0x1f12187c06f0229 0x57c1e64315801a)) (q (w 0x1a3c158431f80de 0xe242a44329864e 0x19ec59a432f8b82 0x12ec7544331896e) (w 0xd3e4a086ce866f 0x19ec29583010a8d 0xd96241890e86a3 0xd3c1b3c097121d))) (q (q (w 0xd3e241887d00aa 0x36c38b801f0eb1 0x1e0415b8ad300be 0xb5426688070bc2) (w 0x1a0c33687130d4a 0x186c4b3893b0c06 0x2b40c743698672 0xf9c6ef8995015b)) (q (w 0x1de426c89cd0ada 0x7241d68ad3045a 0x18142b28c4f0ac6 0x180c2eb85e10bbe) (w 0x25bc35489691276 0x14ac2b7869d0672 0x8d4174854e845b 0x2b4c02f82f901b6)))))))) (q (q (q (q (q (q (q (w 0x1e0439889cd056e 0x8b45158825103a 0x15bc45a857b0a56 0x186c4b3869d06d2) (w 0x1b7433682870672 0x25a449d86030d06 0x249a116c96f0d52 0x183463e818b8316)) (q (w 0xbc40c5423582f2 0x28d411a436992de 0x62a11ac6831456 0x8d611a818b865a) (w 0x20344f4818b1455 0x15942eb8369046a 0x15bc45a80f50a56 0x1a844b786030d06))) (q (q (w 0x35a207ac22d121e 0x1a8407b818b153a 0x8b4487896f01ea 0x136426f8cc281eb) (w 0xcec19989e91aca 0x176430d87fb059e 0x3d431d89670d4a 0x24ec30186830cda)) (q (w 0x3d64b0896f12d2 0xce415b8b070e25 0x8020c5c913131a 0x8b61a780f50112) (w 0x43c25d84451089 0x8f448f898d10d2 0xd5c169832d0e1e 0x19b435286030dba)))) (q (q (q (w 0x504242822d0d06 0xd3c07a85810aa2 0x8d6196823c845b 0xb3e19682c30401) (w 0x49c1008d911331 0x29440c782970586 0x1c411283e7089e 0x1a9c35785e10bbe)) (q (w 0x1b8c3728643131a 0x13342d382cf1382 0x216407b86611a22 0x1a740a084850c06) (w 0x1fec4f488070e62 0x1a0c33685810d4a 0x3d411682ab14d6 0x29ac17e4071869e))) (q (q (w 0x186c6b283eb0672 0x27a43fe89cd0bb2 0x1aa434186a50ff6 0xbec19b8862824f) (w 0x36c26f872705c2 0xce415b805f0e26 0x6541618917050e 0x26744c282350402)) (q (w 0x50424286a9024e 0x273440387310f02 0x19b42c086a50ffa 0x1fb423c422d8d06) (w 0x1b8406c84cd0c8a 0x1e0419c82b705be 0x1fec4f487d1100e 0x1764341866d0d4a))))) (q (q (q (q (w 0x13341c882d8852f 0x1a8407b866108fa 0x8b44d18297123e 0x1a943fd87d113d2) (w 0x3d42c086830cda 0xaba038c34f00e2 0x25fc3528127046a 0x12142c0814100e2)) (q (w 0xd3c341866d01ea 0x36402c821e80e3 0x1f043c280f5856e 0x6340e389d7005e) (w 0x217470a80cd0132 0x201c169832d0f02 0x12e403686a50402 0x232c4b985810cee))) (q (q (w 0xd3c341866d12c2 0x804493412780e2 0xb4c6a788528403 0x8b630180971d22) (w 0x217c43181550775 0x1e0415b80d91a9e 0xb4c3528297100e 0xcb430186830cda)) (q (w 0x36406b41558402 0x353c42d82ef181e 0x22d42c0869d12c6 0x180c34181550c76) (w 0x49c100822d050e 0x240441340d780e2 0xce406c82b682ab 0x38f4231824d1a22)))) (q (q (q (w 0x201c34e851b0f02 0x55414b86a5130a 0x2404341866d0cee 0x35c48089630b02) (w 0x63a06bc12700e2 0x1eec66584630182 0xadc06c8d1102ab 0x201c34e851b0f02)) (q (w 0xce414b86a512ce 0x19dc30186830cda 0x1214161890e845b 0x14ac16d8154846b) (w 0x15bc09688b50a36 0x2f744938235045a 0x121433b8d4f10b6 0x49c038860301ae))) (q (q (w 0x94c20b8c5880e3 0x2dd40c3808d074e 0x376c115806f130a 0x35e301856f0aea) (w 0x36407b81a51225 0x19b43418a01024f 0x262c06b8a21025b 0xc440a541558dba)) (q (w 0xfe44958cb310be 0x58c2b181a10caa 0x1aa44c686e50bae 0xce43c488251606) (w 0x1e04266876f0936 0x49c23b89131392 0x11f4019802f01ee 0x19421a82a50796)))))) (q (q (q (q (q (w 0x22cc0a786dd09f2 0x5542c483a70d3a 0xcc2f38a208067 0x1962f3847c8067) (w 0x353c42f82d319c1 0xcc51b8713131a 0x1943508913099a 0x2a9c0e3874080cb)) (q (w 0x92206ac47501aa 0x2ef429e8c6d096a 0x49c5de8740824f 0xaf4489414b9166) (w 0xbc44ea829d0636 0x28dc08a816b14ee 0x19ac1d5804d009e 0xbfa026c6871306))) (q (q (w 0x29dc2b281490bf2 0x2a428881c91256 0x2b3a027c2871166 0x24ac1788c710a66) (w 0x11c432386a50112 0x29a44e687290ff6 0x13c3bc877f1392 0x133406c80e91226)) (q (w 0xedc0918a97016a 0xef41df804d03c2 0x260c33588b30722 0x26344b986870092) (w 0x35429e814b0b62 0x220425a8e6f0d72 0x195c32a865114ae 0x3345538741038e)))) (q (q (q (w 0xbc453b8148809b 0x376c268404f85c2 0xf820aac9831316 0x1cc40598acf0362) (w 0x1a942dc88070f02 0x28dc343866b057e 0x13c0aa8317130a 0x2d406c80e91226)) (q (w 0x261c4a1809f0246 0x2c5c489404f9306 0x22404b81c91256 0x6b4136815f03ee) (w 0x26142b88d331316 0x15a2074c9831166 0x58e1828123830e 0x8840d2c0971225))) (q (q (w 0x113403d814714ee 0x80c092898b063e 0x58c4c280e90ae2 0x201c3fe87810f92) (w 0x1a1c4c1866b0d4a 0x13402787f300b6 0x195432b8e6f06f2 0x295c44081c70ca2)) (q (w 0x263406a8741096a 0x2a9c0a589730b62 0x16e29e8049019a 0x16c2b78123146d) (w 0x124026804f0fe6 0x52c2d8898d12e6 0x295c44080d50a7a 0x71c32b86550ca2))))) (q (q (q (q (w 0x1d0425a8e6f06f2 0x29e2026c0cd154e 0x28da027c16b053a 0x1fec352856f1d0e) (w 0x88414e89c904de 0x1a1c4c1866b029e 0x3b4073818e80b7 0x45402d88c680f7)) (q (w 0x338404b8913009e 0x35446ed404f80de 0xe8c6de405b8ade 0x9444c5818102be) (w 0xe1402d86a50ffa 0x3384178804f001a 0x260c33580cd00de 0x26344b986870092))) (q (q (w 0x2a9c0a583df0b62 0x136001804d019a 0x1f3a027c325056d 0x3794127405b8242) (w 0x71c04480f70d8a 0x12d420084f50d72 0x3344f38d4f0572 0x15e416286a481ab)) (q (w 0x3644c289130d0a 0x344468c86610722 0x3543a084fb0db6 0x19a434c89630392) (w 0xa06acd4f131a 0x3de13780e990de 0x1bd45d3892b064a 0x244c30189e71102)))) (q (q (q (w 0x3dc67041218cc2 0x281c34281210636 0x3642f389851226 0x34643308413083e) (w 0x13ec36d8d110be2 0x353c4c689e70d32 0x54c2b240f792e6 0xae40e385eb0caa)) (q (w 0x1a6406a80f70e82 0x69206ac973019a 0x9b431640f78d12 0x146c153815300b6) (w 0x16e34c86dd0bd6 0xbc4090c32513a9 0x25c0b58a771226 0x15fc07b805b087e))) (q (q (w 0x179c4c18c651c42 0x34c33d847508c2 0xf5c1ed83fd098a 0x1a644b188b301aa) (w 0x19a44f38881019a 0x3564b98d4f131a 0xb841788a7703f1 0x11d4230837902aa)) (q (w 0x3341fe84c50cf6 0x338207bcd4f131a 0x19ec1bc815505e2 0x18e4015846308c2) (w 0x353c4c680cd1a32 0x1342f9897301aa 0x20f40878ce08057 0x107c2f38913140e))))))) (q (q (q (q (q (q (w 0x1b6c68886610826 0xac15c874109f6 0x263433489e71102 0x3dc4c585811a9e) (w 0x25cc34c896301aa 0x199a015c04d0be6 0x1740c7404d864a 0x19b440c405d80ce)) (q (w 0x3de2f9897281ab 0x1f8c126410f8d32 0x24ac33b891b13fe 0xb8417d82ef131a) (w 0x2dc58780d08247 0x4964e68251124a 0x7da0a3c56b0349 0x7240d6835b04b6))) (q (q (w 0x38c5678d910122 0x2ec05c81a5050e 0x1e444c38943028e 0x4944c5815f0f02) (w 0x7d43fe88070e62 0x2e5417a89730d22 0x16c44c680491306 0x17cc001806f13ce)) (q (w 0x279c4b9802b10be 0x15e40d141479102 0x51c2a8814b946e 0xeac0c38566828f) (w 0xa9c07380b482ab 0x274460d81bd1a9a 0x55434b86dd051e 0x6f415341638bd6)))) (q (q (q (w 0x2bf460d41a381ce 0x4540b5823f0636 0x1a5c36e80030346 0x7242f5815500de) (w 0x11472e41a382c6 0x5ac0ba830f107a 0x1d0457e831b047e 0x11d466b88b7081a)) (q (w 0x58c0e481a30caa 0x5448981551c7a 0x1bc4f385b1131a 0x376c2bf85eb12c6) (w 0x2204015885f1306 0x2614351856f0d2e 0x12407b4045828e 0x11d20f0c9e701ef))) (q (q (w 0x58c0d181c901c6 0x262c2f581551c7a 0x201c3fe8731024a 0xbd400a81f51226) (w 0x17cc343898d060a 0x16c44c18b95008a 0x26144f381e112e6 0x217c4c38881028e)) (q (w 0xc40d240158056 0x1164b9885f0006 0x25c09180d51225 0x38e0248a370006) (w 0xe9c2f383850591 0x11407183051442 0x15e406a404590be 0x34428d8123130a))))) (q (q (q (q (w 0x5b40a240e39c7a 0xc94344802b10be 0xff433d8982828f 0x344406a87410afe) (w 0x48c0a380d90802 0x25c48980e30006 0x258c08785f312e6 0xac42f8015008a)) (q (w 0x2dc12887fc802b 0x3382015c56b03ea 0x1df40f24015802a 0x14ac0e08aba808b) (w 0x1dbc24440d58602 0x542f38bd506be 0x1dc0b440e39c7a 0x146c071410f88f2))) (q (q (w 0x15e44c280d50162 0x38e024896301ee 0x263425082f715b1 0x3346a789cd08c6) (w 0xb4c352885f0ffa 0x19b4038898b01c6 0x544c78ce10d06 0x1c6440867b0092)) (q (w 0xbbc4ea40e38006 0x48e336816b11ca 0x3340a3c02710bd 0x1cc40918115016e) (w 0x19b414386a5100e 0x244c19386830006 0x338400a898f012e 0x8ba0d1c0e3029e)))) (q (q (q (w 0x35407e88c50386 0x15e44c589850d3a 0x258c07181a30b02 0x38e07b88b30092) (w 0x27a46568c15053d 0x263c096800281fb 0x3dc0788881002a 0x203c074898c825b)) (q (w 0x262c226826f0382 0x1a0c1c380d7079e 0x338400a898f064e 0x3dc07885e701b2) (w 0x244c071812d0ade 0x3544c240d7812e 0x4b406b89630af2 0x35e07b80e30bce))) (q (q (w 0x3c444080330005 0x15fc51b89631442 0x35c4c18015131e 0xbb41218d6c8067) (w 0x1b9418389d500be 0x13340b580030506 0xc9c341847b022a 0x1fec4f488070f02)) (q (w 0x3645e2800281c7 0x154434e8e3d01c6 0x201c3c0866b130e 0x25c489803303ea) (w 0x338406b89830d06 0x38e0068015131e 0x3a605b8d77028d 0x48c4ea80db1bdd)))))) (q (q (q (q (q (w 0x364074811502d6 0xa1c5e2805f0472 0x19ac19389871286 0x201c39887811006) (w 0x244c0fa87fb0fa2 0x35c4c18683012e 0xc00a898f19c2 0x3400f80e3130a)) (q (w 0x194422f400d8066 0xe3c211847d0ede 0x11e4032805106be 0x1e0456a81c91102) (w 0x260c34181f5100e 0x342f3803301ae 0x263c67080971226 0x19440c54065802a))) (q (q (w 0xebc0668d4f0d1a 0xb4c42f80650752 0x7d440387811102 0x260c34180970066) (w 0x544c78ce101ae 0x38e217898c80cb 0x45405b8275004e 0xc9c032814f0246)) (q (w 0xcc0fa88070e62 0x338406b89830d06 0x342f38015131e 0x19604b8913050e) (w 0x48c4ac82d301c5 0x194074811502d6 0x1cc43c88327050e 0x244c01981f5100e)))) (q (q (q (w 0x35c4c18683012e 0x179c00a898f19c2 0x14da006c003001a 0x90c57085b7030a) (w 0xab40ef864b051a 0x1e043e489cd0652 0x201c3fe846f0f22 0x1a0c0fa8d6905aa)) (q (w 0xce354866b064e 0x31c406c8c85102d 0x5ac05b8533022a 0x18fc1788275159e) (w 0xcc2b9800306e2 0x25cc2d8898d0d52 0x35c4c1866b001a 0x250c04b8913064e))) (q (q (w 0x338400a898f130e 0x35d2019c06f001b 0x201c42f879105de 0x15e405a86a50236) (w 0x289c23d89850cba 0xff461c8071045e 0x25c48983270d06 0x179c6708015131e)) (q (w 0xc3368069107a 0x38f400680630fe6 0x35a2032c03312c6 0x260c4c684cd0afe) (w 0x194433d867708f6 0xc9c03185e700ca 0xcc4b180971226 0x346708015131e))))) (q (q (q (q (w 0x19402c800c80cb 0x3403785f280cb 0x33da006c06512e6 0xd6c1498c69041a) (w 0x1a1c191828700be 0x1c639887810f22 0x8e01280230d7d 0x388a012c1fd0501)) (q (w 0x179451540b585d2 0x6bc29c40d78656 0x2612074c6710b72 0x104c43640f78296) (w 0x48e0dc81f68237 0x3a4c13d8067091e 0x48a096c56f1bfe 0x19c0af848f04f6))) (q (q (w 0x57c2f581548247 0x17c43888630828f 0x132402484908297 0x54c0d085ee830b) (w 0x5c00d818e8317 0x12f425780118022 0x6e2748b96802f 0x1a6427585f51141)) (q (w 0x68e2c189448343 0x17ac11182270495 0x1bd420e81a0834b 0x420dcc4eb08ee) (w 0x9ec3848b270872 0x70e2f5853502a6 0x11640f0c1e90021 0x13c400842039686)))) (q (q (q (w 0x6ec008420d8736 0x6ee0ca8b43168a 0x149429084ad0435 0x89e27280108447) (w 0x8ae0d5822309de 0x18e02c8063031d 0x1bd46498c7308ed 0x1f72116c6990de6)) (q (w 0x26aa0dac1b50e9a 0x6d40d34235856a 0x37c0e682c4834f 0x3641f041b5872e) (w 0x224471d8af08473 0x90e1778d25004e 0x9263428689122d 0x15942b483b104b1))) (q (q (w 0x85c3bd4047808e 0x34e411b835d00be 0x85e58b8173064a 0x7ee0fd805f0a9d) (w 0x1bc16483870119 0x17a40c383a7060a 0xaec5328224846f 0xe9c182806f18da)) (q (w 0x2740f580108497 0x310a04ec5eb0e06 0x2c9c04e41eb8d2e 0x9ec38185eb02a6) (w 0x7ac13685c8813b 0x1a5c2798b0d0696 0x1c0429a81530bd6 0x19d42e5812e83d7))))))))) (q (q (q (q (q (q (q (q (w 0x1ae45f48010825f 0x93e1748be2849b 0x1c0429a81a30021 0x34bc0cf41a38bd6) (w 0x20620cfc69908ee 0x19b4445886705de 0x1ebc170834484a7 0xff422f80b707fe)) (q (w 0xada12cc6770986 0x67c137c0d90636 0x1a6412c829108f6 0x9bc23d419f8d66) (w 0x11da137c699045a 0x1a645df829102b2 0xbc4092427b801e 0x247448481bf123e))) (q (q (w 0x74067873e8503 0x11ec69785fd01d6 0x8941bf84dd0d32 0x4200ecbbd04e2) (w 0x98c10482718966 0x2232104c699039e 0x217a027c91f009e 0x1a7c48a4263859a)) (q (w 0x4943b5839d031e 0xa0e00785f5123a 0x2f9c32986a701e5 0xbc414182b70636) (w 0x11dc20e8b5f01b2 0x13a141c66d0d32 0x2d7c06c828313ce 0x1a6423b841d112a)))) (q (q (q (w 0x1dc2ff83b48507 0x67c044871480ef 0x201c3c0873104de 0xa6c342890f0d4a) (w 0x18ec284848512ce 0x67e33686991a5e 0x1ff43c087310505 0xa0e33686a5100e)) (q (w 0xa0a146c2011269 0x11dc69783b50c76 0x3ea141c2490d32 0xa34382822d06c6) (w 0x11dc69783b50506 0x19840cf80150d32 0x1c5400e40fb8006 0x22407d800704f6))) (q (q (w 0x34643dd8cca803b 0x3ee00e86770e2e 0x1c5c01580d512c9 0x25bc48782f10d12) (w 0x194146848512da 0x19600e8bc301f6 0x19445a80d50e2d 0xcf2032c01d1786)) (q (w 0xadc054831b0392 0x17dc1d6847f01b2 0x22403240fb8d32 0x2b7412a891480cb) (w 0x94a0cfc91f1212 0x1854139807503ce 0x43428f842908a6 0x175c2af81f704b6))))) (q (q (q (q (w 0x2a418d81c90df2 0x200c3c087f1056e 0x67c34486a5100e 0x12b42308379005e) (w 0x3542a0824d044a 0x1c5c031844f019e 0x279c044876b0776 0x17d4284866d1786)) (q (w 0x745f4869908ee 0x1d60328b5f01b2 0xcc406a80ad0449 0x17d45f48075116a) (w 0x198400e8bc300ca 0x5cc437401d8006 0x2e6c4b7806581b2 0x11ec487892710fa))) (q (q (w 0x741048699090a 0x544f3800f0492 0x294c537826680eb 0x3c5de853d024e) (w 0x21a44518818815b 0x19b448f8937111a 0xbc41358120821b 0x19b442a88531092)) (q (w 0x245c40c88848243 0x27343e886cb027a 0x27543fe87fb0636 0x924336826b0d4a) (w 0xf82093c4a705f6 0x1e044e6834917ca 0x2ec05c88070ffa 0x24b4143856b03ea)))) (q (q (q (w 0x49c4848931125e 0x32c09082fb094e 0x2202065c2490cda 0x32c489892b04c6) (w 0xe4405689e7021a 0x12423d847701b2 0x74104869900ea 0x1e041374075801e)) (q (w 0x19b40e586a5100e 0x2b600e87030492 0x11409180eb14a5 0x7fc056847b08ee) (w 0x1a6403a8a05001a 0x2aaa03ac00f003a 0x2a418d81c900fe 0x146c23d80d90562))) (q (q (w 0xa1c3448bc30d32 0x1a94403878101f6 0x17ac33681cb0d12 0x545e1801d02a6) (w 0x19203ac00300ea 0x11ec032c87d1736 0x1a642698e9d090a 0x7410481850492)) (q (w 0x1fe007807501ee 0x2e6406c81730ee1 0x12423d8e930946 0x614124869900fe) (w 0x1d407b801d0412 0x1fa42a3407f801e 0x37fc33d85c3018e 0x7434c8a050ade)))))) (q (q (q (q (q (w 0x3ac0c740ad801e 0x11ec6978045025a 0x28140ff80ad0092 0x7434c807f06ae) (w 0x279c001800f00ea 0x7410481d8808b 0x243a03fc00f1786 0x1214351847b00ca)) (q (w 0x11403f8bc30d32 0x1214493406580ea 0x7404e806500eb 0x279c00a80451786) (w 0x27340d340458006 0x116330804480cb 0x3bc20180890699 0x1aec136814b0236))) (q (q (w 0x17c40ce815b0dde 0x1c10481a10372 0x80c34c847716be 0x3fa03fc00f0e02) (w 0x198403f409d801e 0x7600e8045013a 0x1ff41c488b50d49 0x9642618a6908be)) (q (w 0x19b43598677039e 0x33c0c740458d12 0x276717846680ff 0x7427584850029) (w 0x152c0638294815b 0x2ce433d852b1c5e 0x31e007856f116a 0xd546ff85c10731)))) (q (q (q (w 0x7427d84f50022 0x9b459340cb8ade 0x18bc37686eb0686 0x442b780cb0cc6) (w 0x75c00e84fb09ea 0x3441fe40cb801e 0x39fc49b40cf88ea 0x38a068c17302de)) (q (w 0x25ba071c2f105de 0xd9a07bcd4f0812 0x13d4008896f008a 0x116056801d09f6) (w 0x1145df80970219 0x13d400884ff01ee 0x3de056801d09f6 0x259438f837904a9))) (q (q (w 0x102404e8461124e 0x4426280ad019a 0x27600e84fb09ea 0x2b442d82cd06cd) (w 0x1ff4398828081f7 0x48435282cd100e 0x3ec12580970492 0x19b4056801d09fe)) (q (w 0x95c48440fb8d82 0x92c04b84a7125e 0x3ec493893510aa 0x50407b809d015a) (w 0x3ee1258044813b 0x3ec0228bbf0a09 0x7427d84f50022 0xff405b804c808b))))) (q (q (q (q (w 0x31c178867b03aa 0x4449388b50c76 0x1244cb40c78cda 0x11406380fb8496) (w 0x13ec27a84eb013a 0xaa022c0ad003a 0x302412488831146 0x12420480fb01ee)) (q (w 0x222c5df824b012e 0x1b740228bf71892 0x13ec27a801109fe 0x1032022c0ad003a) (w 0x25bc04ec15f00de 0x16c2398a6c818f 0x118432a83f507fe 0x131406980cd07fa))) (q (q (w 0x54c27d84f50022 0x275202dc00f0bd6 0x25c0ea8b9b0d12 0x13fc275892705e2) (w 0x34e33680ad003a 0x1340c780cb03a9 0xff40e080b70182 0x19b4275867b065e)) (q (w 0x15bc056892705e2 0x13d4008809d01a6 0x1bda065c01d09f6 0x232407bc78b0a66) (w 0x6441438959094e 0x25c02d81d51736 0x13fc2758dff12ca 0x27406980ad124e)))) (q (q (q (w 0x7427d84f50022 0x16c0658c4880b7 0x13d400886dd013a 0x31c056801d09f6) (w 0x13d40088045039e 0x224056801d09f6 0x16e1788b1e808b 0x9ac42a816f10ed)) (q (w 0x31240b98926818f 0x11404480c70812 0x13d400884ff0dba 0x33c056801d09f6) (w 0x7427d84f50022 0x5600e84eb002a 0x7638e80a11b9d 0x16842ce873d14d5))) (q (q (w 0x1e443988e28808b 0x1ac04d87bc815b 0x334431409b85de 0x272470380fc818f) (w 0x7040fb40cb864e 0x34e2e58010819f 0x80a07dcbaf06b9 0x20dc06287070286)) (q (w 0x3fe4f48a2a81fb 0x6a4202801b0021 0x13a4181401b8e0e 0x1c34101411b89c6) (w 0x48e38681ba8243 0xe141ef83a10301 0xf3a033c53d00ce 0x3c10841278a32))))))) (q (q (q (q (q (q (w 0x4f60078266825b 0x9b20a1c00f02b1 0x3c0d2414b801e 0x3e00781ea82b3) (w 0x6e25c811b0035 0xa1c05c80bb041d 0x10d41d0831e8177 0x37c06d871c82b7)) (q (w 0x60625b801082df 0x26e208dc4e90236 0x60c2a68b2d061a 0x1ae177806a833f) (w 0x42a0d0c65308c5 0x12ec39b410b8436 0x1c8c08c86e4834b 0x2e401c86b113d2))) (q (q (w 0x3ec3c481b1035e 0x22c04d8de9028a 0xa1c0bb82ef00d6 0x1fa04dc673064e) (w 0x206040807f8182 0xd82060c0ef019d 0x33e1788959127a 0x772077c7050455)) (q (w 0x9f40348d5b0102 0x5d40f940818306 0x466024899881f7 0xa1c1518e75159d) (w 0x6a608c896e834f 0x268a0dcc4850019 0x9fc43441bb8b32 0x2d4361824e8383)))) (q (q (q (w 0x273440387310cda 0x1b449440b58ffa 0xccc0a882d08397 0x201c17482890b4e) (w 0x1aa434187fb13d2 0x155401e855682a3 0x72e0e5897e807b 0x24820e7c055136d)) (q (w 0x25da0ebc911002a 0x25fa0ecc9a5002a 0x223a0f3c9b7002a 0x24a20f5c87f002a) (w 0x263a0fac939002a 0x19320ffc973002a 0x544d742098636 0xa2c48f420f92f2))) (q (q (w 0x19b40218cfa8423 0x2bdc12c404385da 0x896193801b183e 0x9d4567805f0221) (w 0x19b41938bc5026e 0x130c138413785e2 0x92657d89a2845b 0x19b415085310c9d)) (q (w 0x92e40387310ffa 0x21aa0e5c1cb12e5 0x86c61a424d94be 0x25d212acaa5049f) (w 0x26d212bc99b002a 0x252131c97d002a 0x42a04accf10bee 0x115c4bc410b94ae))))) (q (q (q (q (w 0x2ee42f1839e84cf 0x1d543b08799007a 0x3f44b6403d83fa 0x1544b040fd90b6) (w 0x9b600a828484d7 0x86c28e8a290311 0x1f44c0813f0dfa 0x16c413580550cee)) (q (w 0x6ac106421b84da 0x544b841ab8446 0x5442e420d92c2 0x295c008422390d6) (w 0x184655426b812a 0xbac0084061939a 0x12ec1228cf90342 0x249c091885a8343))) (q (q (w 0x16b42bd82c684df 0x5f60be81a084e3 0x218c424800f10cd 0x3c4b641a190d6) (w 0x9ce4b3897110fa 0x9ee445817d10cd 0x223c0d2819d044d 0x67612284bb02fa)) (q (w 0x13cc00884ad0e6d 0x67443588490e32 0x91413d815f0092 0x1c642568180833b) (w 0x6060af80490e6e 0x5f6441817d10c1 0x63a0d2c16f0ebd 0x4f427e82b301f2)))) (q (q (q (w 0x1194259822d070a 0x2aa07cc67713ba 0x57c02e836d16e2 0x94405b82d680bb) (w 0x25d2055c2f10b5a 0x2f209ec9610afe 0x3644f78739181e 0xa8c08a87b90362)) (q (w 0xdc40b584870542 0x14d44c083270c7e 0x2a6c04f82f10022 0xa1c03f8929070a) (w 0x65c1b68b6700ba 0x25d448888b91136 0x25c2b7866d001a 0x2f61dc809d00de))) (q (q (w 0x234117876f1821 0x361c5e182a902b6 0x25fa0adc06f002a 0x56c006811f017a) (w 0x2f604b856f013a 0x47e006816512fd 0x2f44be80071315 0x224412e826e817b)) (q (w 0x1cc402f871b03a2 0x2b1441287910f02 0x2f5441c84cd1382 0x18c034809f01d6) (w 0xce434482870282 0x1edc3a987b90d52 0x59613e8d5a82b7 0x3a520e8c1710c7d)))))) (q (q (q (q (q (w 0x20e40e8822f8112 0x7464b288b502ca 0x11c0e8815b090d 0x259430384630caa) (w 0x2e245f488b50ade 0x545c3869d144a 0x20dc5d18097171a 0x11e09e851b00fe)) (q (w 0xbc40c881231259 0x153a091c8b505f6 0x1cc44e6805f05f2 0x2704412881d0f02) (w 0x27c0758bd5099a 0xa1c0a0866d00c6 0x642075c6a90d12 0x45410f816b03e6))) (q (q (w 0x1de410a806482b7 0x56c06c8bc512b6 0xdc413a82a10042 0x264c35482870cda) (w 0x194044892c80cb 0x11c2bf812301d6 0x2e2441b83391746 0x146c5f48a2500fe)) (q (w 0x2e1c34e8097171a 0x86405e813d002a 0x1c6ff4047817a 0x11e023898512ee) (w 0x2b5402f8085020d 0x1e443c080c30086 0x16ac0bc8817101a 0xa8415181ad06a2)))) (q (q (q (w 0x19b419382f106e2 0x1aa4143852f0282 0x2f60ac8cf280cb 0x1c0419881890872) (w 0x194061c9810766 0x25e42b780891252 0x344be8911023e 0x3ae04b80470092)) (q (w 0x1fc0c783470531 0x35406e812d0a36 0x14ac0c580b10cf6 0x18c08a40b18d3a) (w 0x376078818314fe 0x35438b84e30235 0x34058c0b1020f 0x33da075c0eb008e))) (q (q (w 0x1de4021805f010a 0xdc407982a30f16 0x504336832705e2 0x48208dc6a9050e) (w 0x46c090c92f032a 0x46e4ce852f0cf6 0x245c08d801b1345 0x26140ec89771342)) (q (w 0x6e04b804701d6 0x376c4ba806f04a9 0x15ec301856f1716 0x2a6c21983cc808f) (w 0x554099805081d7 0xc3c05f818f0756 0x2f140e480d90192 0x2582028c06f15aa))))) (q (q (q (q (w 0x6c02385810092 0x180c0838962817f 0x11c05f8581046e 0x12431d40478036) (w 0x6c2bd89910c06 0x274008401b808e 0x1a9408289810a6a 0x24a404b89111172)) (q (w 0xee4037819701d6 0x25dc0a981410cda 0x113c32a8c38808f 0x17ac38c801108da) (w 0x4144c085350d2e 0x22e42b586a5016e 0x19b417880971222 0x1b044bb81530282))) (q (q (w 0x47c157897d008e 0x2fe00d800d12fa 0x3260a9806f0551 0x8f45be8a2510e9) (w 0x1a7400a8141020a 0x66c0d3411b812e 0x36c659818d0976 0x2234086832701be)) (q (w 0x1fc41b891f009e 0xd5c34e851b144a 0x201c39887810f22 0x54458866d0d4a) (w 0xb4c05d8026809f 0x17c14387310282 0x1a944038781064e 0x46c02740278cda)))) (q (q (q (w 0x22c433686a50192 0xd6a064c015012e 0x2df458b805f0416 0x2140d880dd111e) (w 0xbc413a8acf016e 0x5445881410cda 0x1d4206ec2871b22 0x18cc29382e104b6)) (q (w 0x4400b844307f6 0x79c70c840517d2 0x83c12b81d701ba 0x1e443c087310192) (w 0x6c33686a5100e 0x5404b88b102a6 0x270c58382b6802f 0x32651288770672))) (q (q (w 0x201c3fd878113d2 0x19b404489090d4a 0x5404b88b10d3a 0x1fc41b810c81bf) (w 0x146c5128a77032a 0x25c6ce869d0406 0x46e04481f4821b 0x6c00b810d01be)) (q (w 0x37e04b891c802f 0x93a086c141020a 0x2c52091c06f060a 0x26cc04b891d004e) (w 0x1a0c33686a5021a 0x6c00b820704c6 0x9c1244017817e 0x273404b8917026e)))))))) (q (q (q (q (q (w 0x201c3fe87810e62 0x267400d866d0d4a 0x43600a8bb303b2 0x2fc00b89a10242) (w 0x31c41574017801a 0x14205fc6a90b5a 0x1bc182818d01d6 0x23c013896110ba)) (q (w 0x25fc0e580971222 0x1ff43c089cd017e 0x1b7434186a5100e 0x25d400686030cda) (w 0x1a9404b88b880a3 0x2fe33680ab0ffa 0x180c05f879512fd 0x34028898112ea))) (q (q (w 0x5c00d8977055e 0x3ae04b8adc80a3 0x504354810518e2 0x4863fe89cd0c06) (w 0x13c091caa50245 0x4343528121012e 0x14400b801b0cda 0x9c442a404f8d06)) (q (w 0x2241004121925a 0x146c1dd41238246 0x1440278122825b 0x2244974123802e) (w 0x13e02781230267 0x83c06e812d03cd 0x201c39887810f22 0x22c433681d70d4a)))) (q (q (q (w 0x5430181d9012e 0x6c02782570236 0x5e0068051002e 0x13e21c84ef0179) (w 0x1a9415781050185 0x25c02389111172 0x25dc4be811f0602 0x5c00d81410cda)) (q (w 0x1460868132808f 0x5c02380b1008e 0x5040828784808f 0x1884031821e8163) (w 0x9c194885d01b2 0x1e04058897f0cea 0x19b434186a5100e 0x25c48882870036))) (q (q (w 0x2140fd40b1802e 0x841a885d30426 0x2dc1a38acf035a 0x19b436082f10ad6) (w 0x216143852f0282 0x24fc6db813f01a5 0x1e04398808512fe 0x244445c86a5100e)) (q (w 0xabc0588981012e 0x6c336897912ee 0x6e0238603002e 0x5c0238603020e) (w 0x5e006801b00a2 0x24c01a81650c51 0x62c04b805710ea 0x12b423186510caa))))) (q (q (q (w 0x27403f83a30022 0x1bc44d844916ce 0x25c1b2401b85e2 0x5c006801b006b) (w 0x11e04b891e8037 0x37c00b80550036 0x1c4189401b942e 0x1462998c71102e)) (q (w 0x5043368883110e 0x39c187408585e2 0x14202ec18300ba 0x21402e896512d2) (w 0x1ebc5678483016e 0xbc44a083710d4a 0x50433686a9020a 0xc9c00b800d0d0e))) (q (w 0x1e04412834080a3 0x2d245e2872d08e2 0x1fc1c8805d16ee 0x11a4037889b16ce) (w 0x15415586dd0d0e 0x15402886cf064e 0x28c017001a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,52),(3,15101255881),(4,1148557009375518910),(5,1416267478904535608512830372912762623734562845),(6,1835104),(7,1148550411634614431),(8,14631420108),(9,139654150996065),(10,2089175),(11,56081536172085),(12,1553778156534546436),(13,69820152060198796866797621),(14,4427117198303550143053237440810335491789471748),(17,1387146622072692741),(18,311992928795602617047980539934),(19,314472437127475334022391308317),(20,1153045214564843679),(21,309520677302456290834404270133),(22,40805157581136411987640359),(24,3210026233041367851037),(25,15034032224),(26,13422485558),(29,886458763716739102561779728391),(30,267899006101339759055910376160364078238918569412100102),(31,108311694327940),(32,14093884491595489222703),(33,96725429335512629555666989),(34,210015244607553),(35,16912449590),(36,1876169),(37,123315119551120690450546719),(38,287221736372633977464543240212),(39,77380661380308928101621967),(40,4888632711691660068306819052134453),(41,14093884494344469569567),(42,2072663),(43,123709756670111),(44,1122439),(45,864776898751209525),(46,8892371098750474772628),(47,1396149973036736519),(48,1878069770264682541),(49,1196169),(50,4685803633369535508318262487605301),(51,1085485721186443397),(52,1187977),(53,96718751479049957876867101),(54,16980385985),(55,1646729),(56,71946818293842180115027956176467173423),(58,109964048474176),(59,569519521055222926080761659551),(60,9445881516150522241184),(61,10671546500),(62,139103053725792),(63,1220742),(64,596755108097276082250346274869),(65,139104395993247),(66,20828160260997506820941216334674203715934013923358),(68,193),(69,287231407963689860433635999773),(70,8523364146483743998084),(71,9335079445721493610551),(72,3456759802611396243640586916833859183545827332),(74,77077581330128137985966239),(75,183),(76,15101100189),(77,172883050658960078143451754297343754018845),(78,16174915785),(81,32040039488516880866050069),(83,15827698258648691277843),(84,1396146124611698710),(85,126035128889807458127061045),(86,15975173130948329078804),(89,11437373171306787676191),(90,1697964820047290421),(93,421969742839352174943318755607417142288390),(95,64682143544365027510722613),(96,8892362064610836152453),(98,1139543211977138364),(99,126453837250588),(100,520002969230060538164947694130555169202229),(101,8377167518912596803964546518016053),(103,8194885799283260360115628999442449),(104,864759304685887519),(106,15504023685),(107,115457101809206639930646575),(111,16107044918),(113,1008859097451700277),(116,107599010100150317097590829),(117,1080989263283986486),(119,1148541613528064160),(121,126039519268950089381896245),(122,93700052762106293031198773),(123,794795288027348263270214967333),(124,9335020887380593991828),(125,314474552821352054828417916945),(126,76472860093842343162609692),(127,15237582630764162170942),(128,7932901679850490855571),(130,933445177628094913627862523957),(133,1148541613527785629),(135,569519521387264314457717989526),(136,166648580919173126),(137,631419546256495281921452195974),(140,138551954997348),(143,1085485166262747222),(144,564558692109431084431503261749),(146,1032535084664325973825871978556),(147,77682044212921551390539912),(148,111225344855152481691770897),(149,11363757329598631878676),(151,9408979014206778736845),(152,1013423726283423879),(153,15435874368),(155,7708083265303965843199793524301877),(156,3837341632337058996253),(160,67),(161,1139532765945471175),(162,292173496603562474858977927190),(163,1148550411634417799),(165,16174760113),(168,113945944534655914513539103),(169,16175145191),(170,1071984270166794375),(171,1753254225954763819422961832527388271059811970501207703556),(172,633902378396466153429483135184),(175,16175145161),(177,347129889829859646064650687526295116677268),(178,1085491214986363016),(183,14647012062339440762884),(190,68917073658171927929536540),(192,9408974517204221149385),(194,138553901154409),(195,15503515783),(196,1148541615004549206),(197,1108018014988288175),(203,132506252288193),(204,72846045637914875695186076),(205,8117468200329144336445),(206,623989789293442701093075402780),(207,77379738971039950930772127),(208,68007833304989021002514460),(209,9408924972111030395086),(210,2150098843603716468584700600049668),(211,762606125262420089547515904006),(212,138546787418184),(213,1153045213155164319),(217,1393957207460475078328955408599929237469913116),(218,113945095885357028787609607),(219,51509735019697781544064586912360529941),(220,1835081),(221,126458199507046),(222,16376209541),(223,100062269603894),(224,117658214170652),(225,9445881516150925041857),(226,292173496529775498564542390301),(227,134155116716180),(231,139646433460311),(233,981897982155915292),(234,123158725574710),(235,100064014549046),(236,126452293746774),(237,126457259802721),(238,58035154677003444347346997),(239,940931148534693700615275003949),(240,9445818456959176261792),(241,9408920465212465315952),(242,1035927981531652230),(243,138546921832534),(244,1153054010859167904),(245,86869875015710),(246,1368201),(247,125357748158551),(248,1143983578947231797),(250,105561572687936),(251,1044931881714614408),(252,8117468215722508525716),(254,1769972931565568044),(255,123153758814294),(258,7646760605861822893731833157378080),(259,16107044928),(260,9445881516150925058111),(262,109959619199048),(264,117659959001142),(267,53175407670559656503125914546858270751),(269,139096677417032),(270,13577312602188096577573),(271,123705595445384),(272,11437373174605322559519),(273,85770363387932),(274,4259861602837119600770758421345911829028069429),(275,1148541615004565708),(276,435603970127299843849701376510081590894624),(277,1153061707440529568),(278,16980353230),(279,125357748199488),(280,125909182161044),(281,626473226597592412882832957588),(282,1711506409751666741),(284,421975226310574588566271519529744436707332),(285,1026940575633997924),(286,933445177628094913627862581301),(287,309520675531379683284700413984),(288,1052364497245899770231578312751),(289,29233467205675139125519345512777542979269526003718),(291,4605276767710550536411412497807127082120495134),(292,126452159528988),(293,7646770513613598906363464825348146),(294,1144053403506163740),(297,594258977182745921138593292341),(299,125352782102614),(300,11364333897563519770677),(303,8412728730136951906404),(305,131949851967574),(307,14362312811),(309,631419546256396195582153318557),(310,118205956489288),(313,68009456618467507443400734),(314,11363757335096324431892),(315,14093884494344469831742),(316,93095183987895063867220021),(318,16174686353),(320,567642168413724565692248049954435948265525),(326,131954818678848),(331,532352604456918874331065786399),(334,37782141889190203077427231),(343,14362001472),(347,1396149973036736534),(351,59380540940356),(352,999920074226901139),(356,127556839325892),(357,4686036008454570442812),(358,37782769078488709202173981),(361,4685941404821157568541),(362,572025879535616062),(365,1044962122311327951),(366,115463853326531619520241686),(370,14020088509750529499195),(371,314474553264303625318252920892),(377,1711436585125765173),(379,9298154361448183603253),(380,114859316620756203868667949),(384,15638257893),(386,15638257865),(388,105559827742784),(389,118211393167519),(391,110511657238676),(393,589386673847065438610858665177499052711982),(394,8560325195776761331845),(396,287228385649131817761157406740),(415,7084369465202650300469),(420,15385147558008279416877),(425,131951194325124),(428,1148550411231420573),(434,109963377303606),(438,8892375602350102446216),(440,93394205601230858849075253),(461,1153045214363123871),(474,1035941177416278150),(496,421967749342159459622661977496996930535428),(514,1153060607929049303),(516,13758963869),(519,14093884489946423025695),(543,74357424376957482424254612),(552,572025879132864572),(555,8322375767),(566,609138438975003871660595593416),(593,1035953269224841246),(597,1148550411231764639),(617,1035937877672665142),(624,792350539227586715109288321053),(648,11437373174605322534943),(653,15503908999),(666,1148550411634614491),(678,123709488152735),(679,51177630844841242047513453179290402822),(686,15436791927),(693,468407350286786580),(696,13134644792563942072388),(716,139103657705574),(719,1035937875927834652),(721,38388006954214600514904086),(724,60755606805102523676000309),(734,8302025743298712887456),(742,4564086920332895758612042070876214),(750,108203030288100962167349295),(771,1013431426019295304),(772,4686035998006323879967),(784,134155519369363),(794,1153045214564819104),(797,131956832010345),(799,314474552784620701765276704800),(807,126035018231867610875183154),(847,15369142405),(863,1387138925356941332),(871,138551887888471),(879,59847953106111429574983815),(893,6247244621162348395399592877989894),(908,77078319244940828349309135),(913,1823994134176776196),(914,3318039),(919,3514653),(920,3547445),(921,14020097521897922011165),(932,3547423),(934,3252517),(942,114859316620751259287593005),(943,1783483730447679532),(944,1819512527466643500),(945,1842030525603495980),(954,3456759802610970310560007358970267057571020804),(960,3547447),(962,14362001462),(968,3547457),(977,11806479219254303629329),(983,1387141674270367764),(990,314471831225602389870454767636),(993,3514721),(996,3416421),(1000,3383655),(1007,35667148894162008299274269),(1016,3481969),(1024,3137845),(1028,38387674885799676314124319),(1032,35667591791666760671166496),(1036,35062685984358542472372253),(1037,38388006895667805359087654),(1041,134155519369364),(1051,16980385940),(1096,11363649242107862032389),(1101,1085494518890438791),(1105,1134992872366907445),(1114,131956697792617),(1125,14362935393),(1158,13577312602188096593959),(1183,140204713017569),(1184,4686035992508094652447),(1188,1148541615004549255),(1195,11437553330685045284895),(1196,11806479192865823432736),(1227,131956832239721),(1236,633901471333153050184327495884),(1240,9003038048545895153812),(1252,3383607),(1253,14093884498192760234015),(1254,3416445),(1258,35667591791666760805482528),(1264,11437373172956055117855),(1268,3383679),(1271,83021986971678),(1280,170981977915496),(1291,524342),(1299,127008492937366),(1301,14093884498194169970750),(1304,999917328266420359),(1308,88521222651934),(1312,10603724830),(1313,122060220211335),(1323,140202430685341),(1332,3416373),(1356,118207634505758),(1357,1040445326731427912),(1370,38385793119740276106379296),(1374,228706338373736),(1380,109964048392256),(1383,11363716799950899028004),(1386,11437553318590417379366),(1393,287221736446443471758726266900),(1403,14094442994028134785086),(1406,9408947493956786569375),(1412,8117414157133750182035),(1420,287221736446443471758726299680),(1426,14093884498192089227295),(1435,314470321470415540720478142508),(1453,8855256897381701705751),(1459,8892371098750475092104),(1471,6288141243361353542473613765419039),(1473,1144046262049292393),(1474,1080989267109158966),(1475,1144039663100477545),(1476,1026930676807311390),(1478,1026930678417924150),(1479,1135039062794535017),(1484,1035953270835454006),(1489,1135032463845720169),(1497,17047535735),(1503,16980222153),(1506,11437553318590417379350),(1509,886403455877045606638934573126),(1512,262472305979671133941301526556),(1518,4685909879623765975069),(1519,125357748953229),(1543,292173496529775496914805170198),(1544,14765596805),(1554,981902380337037398),(1560,72846562281873423742845070),(1573,8228216242957416915008),(1575,9076870068535266394247),(1592,14020088513050138124341),(1601,68010157747890537482051728),(1603,1035950524204638342),(1604,716158662347915399),(1625,11806208975238309601309),(1646,15237582609869884022815),(1665,14905446628856040955950),(1667,1139548160517439645),(1673,905310946343420049),(1674,671093523109830709),(1682,11806353092076257116189),(1692,11806353092075787255839),(1703,2072733),(1710,1013431976714641553),(1716,572025879132880958),(1725,851262250169065525),(1728,123705863176220),(1731,127008023060615),(1732,125908846616709),(1736,11363649248705133297709),(1748,87421308928054),(1770,963883583378350223),(1775,981897982156275784),(1785,126457259802711),(1787,1144040764491153513),(1791,126459139653737),(1792,1080989265364328476),(1802,16979828883),(1815,125908712800453),(1821,122406174444905658178387972),(1859,8560329695528098078856),(1865,1035953271506542656),(1871,1144040762612105321),(1873,1080989267780247616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2506472 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x65c03f805d10ed 0x2b2400b40b19136 0x22449b89410162 0x15400d800d00a2) (w 0x6ac45a4051802e 0xd5c082870f0d4a 0x60c36e81410cda 0x250444582070163)) (q (w 0x1a1c02a80511366 0x6e00d8017001a 0x14630180971709 0xbc402880eb0595) (w 0x15402386030cda 0x2145674047802e 0xbc405883710d4a 0x19b43548941020a))) (q (q (w 0x15400686870282 0xa2028c327002e 0x1044468429099a 0x33743f88ad5121a) (w 0x200c3c0831313d2 0x115c35288070ff6 0xc9c0288b8f1332 0x19b41ab870f008e)) (q (w 0x180c36e86870282 0xa600b800d00aa 0x6ac25d80cd0335 0x24dc38781210056) (w 0x180c36e8ea3125a 0x15434380890306 0x29040148017001a 0x2e3c50040418052)))) (q (q (q (w 0x285c020894112ae 0x1a1c33680550052 0x6e00d8603002e 0x17ac224809d1351) (w 0x25c4908b8d0e02 0x5ac114402982a6 0x4422181e902b2 0x1c0434b85eb0e32)) (q (w 0x1e4404b89210a6a 0x54c01486a5100e 0x172014c0df0cda 0x3c5c3889b00fe) (w 0x211c04981648083 0x194432a81710316 0x73c4478463053a 0xe8c0088535095a))) (q (q (w 0x226c5b3809d00fe 0x5ac0f0404780de 0xa7429a87010e32 0x11c5d18b89170e) (w 0x1060a980550082 0x2dc02e848304e5 0x1cc400781cf04ea 0xa1c40387810a22)) (q (w 0x19b401480410d4a 0x3400d80550d0e 0x19544d84051802e 0x1c6413a846d016e) (w 0x223429a86970bd6 0x14440288047111e 0x1a9440387810e62 0x11a433681530082))))) (q (q (q (q (w 0x6c02a8029050e 0x10600b8687001a 0x4ec06780730e45 0x210c08b8175014e) (w 0x1b7c397878b02ce 0xeac3b98a690dd2 0x1ebc01b818702aa 0x50405b807f0212)) (q (w 0x1544d982f1134e 0xe14093404780de 0x11c08a40519822 0x6ac0d0805100f6) (w 0x53c0c184f30216 0x1bc4da8017001a 0x210c0f18d5c808f 0x38040b884bb0812))) (q (q (w 0x2d6c4458c0f053a 0xaac2b788b5008e 0x26d43438029050e 0x15402089b305e2) (w 0x17600b800d0036 0x25b2023c305008d 0x2dfc44580470906 0x17435288070f02)) (q (w 0x19b401482ab0082 0x3400d80550d0e 0x2ac55e4029802e 0x19b41088915170a) (w 0x106301868708d2 0x29a436f878b09c1 0x1fc3d781870756 0x14403d8115016e)))) (q (q (q (w 0x60c08581ab1c02 0x1bc178857b0ade 0x89a023c603116a 0x102441f8d5d1d0e) (w 0xa7470081710976 0x1bc02388830062 0x2e3c45a857b1706 0x10430180550ade)) (q (w 0x345408a4047812e 0x144085807b1146 0x1bc18281ab0e1e 0x7ba02ec18306ae) (w 0x5c34382f10056 0x2160f6811280e7 0x2dc06688a30ad5 0x17403986ce8127))) (q (q (w 0x25c02080470c06 0x3400d80550052 0x2ac446405d802e 0x1e04288805d1106) (w 0x11c35288070ffa 0xa404b8041050e 0x6c02a86870cda 0x285c014c017001a)) (q (w 0xe8c29a8010808f 0x65c5b3809d1272 0x22449c405d80de 0x11b410489e080e7) (w 0x17ac007871910ee 0x1cc38081c30d2e 0x8bc35288070f02 0x11a4336815300ba)))))) (q (q (q (q (q (w 0x3ba007c0550d0e 0x22d4751805d832a 0xb408140a79706 0x278405780a9066a) (w 0x87c43b814901b2 0x360408584bb019a 0xbcc17082fb00b6 0x24dc2d6802b0eba)) (q (w 0x154234892d1262 0x1cc43c082ab001a 0x1a943fe89cd100e 0x1bc00b86870cda) (w 0xb6006820700ba 0x2640668bdf0299 0xbec02d8d810976 0x24b449b802b05c2))) (q (q (w 0x1cc01682070112 0xa4023800f014e 0x34343801b00aa 0x120c0df400f802e) (w 0x120c4b4401b8a5e 0x6c367804900ca 0x12400b8055012e 0x2245644029801e)) (q (w 0xa400b800f0092 0x1c0402781a28053 0x3c04b801a805b 0x1ba40b4401b802e) (w 0x181c2b485211baa 0x1fc0988187189e 0x13cc34b8183019a 0x45402c8084808f)))) (q (q (q (w 0x11e0c18971008e 0x11a027c483002d 0x2dc411404780f6 0x21f4018831910b6) (w 0x19b4178804f008e 0x124295830108d2 0x3c01480d50cf6 0x1b3c00d8017001a)) (q (w 0x5c007804900aa 0xc0401680728037 0x3340958854805b 0xb41464047816e) (w 0xa400d80890092 0xc3a007c00f001a 0x60c03d8275016e 0x2504193888506e2))) (q (q (w 0x6e48b84690376 0x26940c08949190d 0x2741e683150036 0x3c2cc844902be) (w 0x1bc00b800d08d2 0x26844cb802a8037 0x1a1c04b89170036 0x5c23481bb05e2)) (q (w 0x3c6f9800f1322 0x1246f9401b802e 0x4cc00b800f0036 0xe14046400f801e) (w 0x1bc1d38d870592 0xa63c2801b860a 0xb6418817f03b9 0xa4284809703a9))))) (q (q (q (q (w 0xc3a014c551001e 0xa2027c17b1b52 0xa62a8800f0902 0x154402cc481001d) (w 0x1a2410b800e80bb 0x174242820c810b 0xa8a046c551001e 0x29e33682a10222)) (q (w 0x51426680d9144d 0x353c42d81770136 0x232c4b7896512d2 0x15440078141090a) (w 0xa404683270d12 0x14cc28782e68137 0x12144b280a98c7e 0x8f41b882a10d4a))) (q (q (w 0x504336809b05e2 0x1a241438551001e 0x26e014808d064e 0x25bc03f822d08c5) (w 0x25a4032851b05b6 0x14ac18084851196 0x1544007809b0cf6 0x20ea032c08d0052)) (q (w 0x15ac13280b71a26 0x30442bd89ef0fbe 0x254004822d04c6 0x1244ba89810d12) (w 0x2ea004c14f05de 0x2b8c3c489c900be 0x53c004831b1a4a 0x1a2414381410cda)))) (q (q (q (w 0xc3a004c2ef02ee 0x6b413181f70332 0x15ec0e480d9016e 0x714607804d0116) (w 0x240f583251032 0x19b409a817705de 0xd5c2a8800f0a12 0x1bc0148689050e)) (q (w 0x6c0248975060a 0x353c111400980ca 0x15ec01540098012 0x25457e80108057) (w 0x58c0e4823f0636 0xc1401486890a12 0x1fc2f5809d0d2e 0x5dc09a8065028e))) (q (q (w 0x22a008c551001e 0xc94659881901ee 0x19b4253801103d6 0x26041438551001e) (w 0xbc4344802b04c6 0x1244ba800912fe 0x4601480650036 0x5740b08a9b1861)) (q (w 0x5ec52b830f184a 0x1362f583b904d6 0x7ac0b983250365 0x1fc0088223009a) (w 0xac1318147013a 0x25d4004897f05e2 0x1544007866d1302 0x1240148689050e))))))) (q (q (q (q (q (q (w 0x120403283050036 0x2ea004c551001e 0x1ef43c480391392 0x2f740358145156a) (w 0x504336817705de 0x461938689050e 0x25fc01ccd4f0381 0xa8405486a4809b)) (q (w 0x134178823d06e2 0x50433689750022 0x1a241438551001e 0xc9c032801b0092) (w 0x3c24080290012 0x6c03a40098aa2 0x242a8800f1252 0x6da004c08900ba))) (q (q (w 0xac10e854f0172 0x1484214870112da 0xa1c0a0866d0a3e 0x13cc0c1827505e2) (w 0x1d8200dc22110fa 0xa6172885b1c76 0xbc0318c8906a5 0x534584846106b2)) (q (w 0x60c17082f71146 0x128425d8028805f 0x25a403887810036 0x1fc43fe89cd0282) (w 0x1cc456780211006 0x15ac33686a5100e 0xa602a896f05e2 0xa4002809100bd)))) (q (q (q (w 0x1e044b482870282 0x201c3988acf0042 0xbc42b5866d0d4a 0x6a002c05512de) (w 0xbe425086450076 0x1fc456780050692 0x1e0439889cd0fa2 0x201c3fe87fb1006)) (q (w 0x25a4143866d0d4a 0x1602a896f05e2 0xe6c0f480791bbd 0x38ba00dc7010306) (w 0x2dc04c81c700f2 0xa7418c885b02d6 0x1c0400d887d0062 0x146ff863b0cf6))) (q (q (w 0x249c4b8896f05e2 0x232c007800d0906 0x154004855d0cda 0x1a7c03d40058112) (w 0x18c05f821f04ae 0x12ec1ac82c104c6 0x6e4c084f31252 0xc940da80a70561)) (q (w 0x1cc43c08287059a 0x19b42bc86a5100e 0x64c41d402985e2 0x16ac0c481290a42) (w 0x23c37e893f025e 0x47c4bf826300fa 0x3092018c9731302 0x98c38080790c6a))))) (q (q (q (q (w 0x20ec03187a31906 0x24a415581dd022a 0x1364c084f30306 0xd2410a813906c1) (w 0x36415b831d07c2 0x6c42e80b9009a 0xa4567887f0042 0xc413c82f104ea)) (q (w 0x50449488cb12e6 0x1e443fe8979050e 0x1fc440387310f02 0x8342bc86a51006) (w 0x1574336800503b2 0x92002c0890012 0x1ec15b8385016a 0x21dc51c830f01b2))) (q (q (w 0x201c39880470f02 0x16c01589348037 0x24c443b801b0956 0x6e1dc83091272) (w 0x6c25585dd1269 0x1fec3e8893910ee 0x1a943fe87c901d2 0xee418485290cda)) (q (w 0xde42b889348037 0x215411580990e02 0x961dc83091b02 0x4ac44880b907c1) (w 0x6c05980e1004a 0x1e0439887c901d2 0x1a9429488070ffa 0x24c449c8e930612)))) (q (q (q (w 0xee414381410cda 0x4940be401b8092 0x96024866d033a 0xc3c03082e50471) (w 0x504336816b0272 0xbc42b580b9139a 0x256410a80908057 0x9405c802b1022)) (q (w 0x88456782350042 0x1e443c08731139a 0x24c2b588070ffa 0xa1c0a0866d0d4a) (w 0x15402c801b05e2 0x139411d401b8012 0x265c0c0809d0e32 0x6c2b78df70ae6))) (q (q (w 0x242ae8481001a 0x15402c80050092 0x2e404882b68037 0x21a42b580d91122) (w 0x60c085802f061e 0x36444468481001a 0x201c3c087310442 0x26dc08c86a50126)) (q (w 0x6c0c28267126e 0x15740a0866d00b2 0x15400282870012 0x65407780728037) (w 0x6c1ab8005001a 0x27bc187401b8902 0xd841ad816b064a 0xc540e481f704b6)))))) (q (q (q (q (q (w 0x6b4010815f0eea 0x2ac13a8acf04c6 0x1bc0a0827905e2 0xec3c887fd12f2) (w 0x1fec3e885290f02 0x1cc414389291b22 0x95c2b986a5100e 0x6c0ec80050092)) (q (w 0x96004855d0cda 0xa1c6c881410485 0x25fc10d80390057 0x25e41dc8929004a) (w 0x1e0401d87310f22 0x1fec3e88529100e 0x12412b85730d4a 0xa1c2ae866d000a))) (q (q (w 0x224004801b03b2 0x285a00dc035000b 0x321c1e64025800a 0x340c084491292) (w 0x24740af809d0902 0x1400489210082 0x6c037804900aa 0x84200dc097004a)) (q (w 0x6c3c24025812e 0x4e45e84005800a 0x166c1f984db09ae 0xb2c2288d6913aa) (w 0xc9c17881410cda 0x18c03d81148037 0x33425d86211b12 0x302017c1830cf6)))) (q (q (q (w 0x1ec076808703ca 0x1a4040816504fa 0xbc42d80fb1072 0x18ec2bc896910fa) (w 0x244a0801b1bfe 0x341b2800f1592 0x14004855d0902 0xc604480550d9e)) (q (w 0x1ec387815f00a1 0x60c023830f0356 0x6c40388770e62 0x15436e866d0d4a) (w 0x6e4a0848100de 0x1ec28f845d061d 0x274224825f0306 0x128c2b9831506da))) (q (q (w 0x250400d856f132e 0x1204006800f00de 0x157400280310092 0x15c2e6400f8012) (w 0x27a459288750306 0x27422487fb0942 0xbc448e86a508a2 0x3c48480411732)) (q (w 0x15743368481001a 0xc402480050012 0x60c187400f8112 0x2f1424080d9001a) (w 0x255c44689370126 0x19b435288070f02 0x61404480550422 0x242ae8031001e))))) (q (q (q (q (w 0x3e04b8055000a 0xfcc245850d048d 0xb2c2288d690ff6 0x15e401489d50d4a) (w 0xbc44bc81410cda 0x1044051401b864e 0x35a416a85b70496 0x15cc35282cb0ad6)) (q (w 0x6c4b0804912ea 0x25e43368287064e 0x15743c282f10d52 0x240078977000a) (w 0x7da00dc00f055e 0x1b54683814b0c3e 0x6b432786a70466 0x1afc08e852f0a52))) (q (q (w 0x2940a48063003a 0x5ec58480010142 0x504336887f01ca 0x19dc00489770aba) (w 0x2f1439887fd050e 0x2b540e4832700be 0x3344038781000a 0x3c00d897f098e)) (q (w 0x3d401f40018e9a 0x232c4b980991c2a 0x1c94000816f003e 0xb841718d030ebe) (w 0x2f1402f81c1014e 0x24a419380270086 0x6c4bf89790282 0x1e0412087310f22)))) (q (q (q (w 0xa1c3fd89e9100e 0x15e43528803000a 0x19b4007897712c2 0x6e2000c0090aba) (w 0x25fc4b0800100da 0xe2000c00f0036 0x142b9855d004e 0x4024897512ee)) (q (w 0x24007801b12fe 0x6c012800f055e 0x5440ef87628003 0x19b419688090096) (w 0x1e4417886a90282 0x163fe89cd100e 0xec0f3802b0499 0x12412b85290156))) (q (q (w 0x1214009897104c6 0x2dc14389af08d2 0x3e00a81f10f5e 0x27c02f80bb034d) (w 0x45408780630636 0x7ac078818309da 0x1c41b81e70052 0x2dc00781ff04da)) (q (w 0x75c0fa81f10f5e 0x1ff42348141134a 0x201c39887810f22 0x19b435287fb0fa2) (w 0x400480151766 0x312c0a18478801f 0x18c32e81008027 0x5ec08a85a9087e)))))))) (q (q (q (q (q (q (w 0x9c049888d10d2 0x1e045e280d908d2 0x2ecc33686a5100e 0x3c0048001002a) (w 0x98405b802c8037 0xdc01e401d815a 0x12ec02d401f80fe 0x11c328846301e6)) (q (w 0x1e043fe80c90d52 0x1fec4f488070e62 0x353c1128866804b 0x3643fd89e90e62) (w 0x1c4038781178a 0xbdc0c681f88053 0x1c014809310d2 0x17c05382e101c6))) (q (q (w 0xc9c0138bc50196 0x1cc43c087fb050e 0x2ecc33686a5100e 0x11a400b8009002a) (w 0x3c42d440298002 0x272c42a88771472 0x201c39880470e66 0x1fec4f487fd139a)) (q (w 0x2a64009402b9212 0x19dc0de8bbf10ee 0x14c0d282dc8027 0x1bec0d7801309aa) (w 0x24dc6a788551122 0x904294803b0056 0x24244938309050e 0x200c0a0892f1262)))) (q (q (q (w 0x1f4440387310f02 0x19b435287fb13d2 0x2400080151766 0x13a009c485001e) (w 0x214c43a8067019a 0x1ccc3048281121e 0x1cc43c086c1026e 0x12143fe89cd100e)) (q (w 0x1fec4f48013008a 0x545d9866d0d4a 0xae000800f0012 0x74c03f84f71461) (w 0x212442d830b01f2 0x1cc400d8d4f04b2 0x11a4013802b090a 0x1e045e280d915ee))) (q (q (w 0x3c0098327100e 0x19b435287fb13d2 0x400480151766 0x94c2df88608037) (w 0x6a433b8d4f0db2 0x144c25083f3057e 0x8c3b48269085a 0x9040ab8b3703fa)) (q (w 0x34e426a840f01b6 0x53c0688085052e 0x2bdc17082e30036 0x17c13b80d9014e) (w 0xc9c0138043178a 0x1e444018141050e 0x201c39887490f02 0x11424288050f86))))) (q (q (q (q (w 0x1a943fd89e90026 0x2400a8bb30cda 0xac0008469001e 0x7400f80f88037) (w 0xd8443a8a990642 0x5dc5ee8d25040a 0x6f42948853067e 0x6fc33b8d4f177e)) (q (w 0x6c48b891f121e 0x121400980450056 0x1f44403879108d2 0x19b435287fb13d2) (w 0x400480151766 0x2f2c48e4013801e 0x21d42a680830722 0xcfc15182d30c96))) (q (q (w 0x20dc6a780b710a6 0x201c3988029123e 0x19b435287fb0fa2 0x3c00480151766) (w 0x340008469002e 0x146b4401b8026 0xbc436583f3065a 0x27343548c710cda)) (q (w 0x2c42940058ffa 0x1dc521831b043e 0x60c27685bd076a 0x1443a854d01e2) (w 0x35c17886cb0942 0x11400d86a9026e 0x201c39887810282 0x1fec4f487fd139a)))) (q (q (q (w 0x545d9866d0d4a 0x11a400b800f0012 0x4009800d000e 0x20dc6bd80c4800b) (w 0x24241468025126e 0x4c0068007000a 0x2ecc33686a5001e 0x160048001002a)) (q (w 0x2182005c405033d 0x240c280491a9e 0x353c4b7400d8ae6 0x15e400680090b3e) (w 0x92400084690022 0x423480090022 0x3400b400f800a 0x3c0008469000a))) (q (q (w 0x25bc07e8962801b 0x5c2ba8579001a 0x140008469001e 0x8400c8486801b) (w 0x2c640e680db0f7a 0xbbc0e28c0f02da 0x2ecc0a0866d001a 0xc9c1438009002a)) (q (w 0x11a400780170af2 0xca006c0050002 0x2a003c001000e 0x18ec4b1887d0e0e) (w 0x15e4006800712de 0x11a4004800f002e 0x2e62005c0050002 0x14006c4d30092)))))) (q (q (q (w 0xc22005c00b0012 0x3e49785790ae6 0x2e002800b0012 0x168c5158801014d) (w 0xa1c17881cd0aa6 0x16a40ed4013864e 0x218c06380f102f6 0x18240088013110a)) (q (w 0x545d984691036 0x2c00280090002 0x258c06682308023 0x240038dff0b3e) (w 0x423480170af2 0x1e242a980fe8027 0x2ecc0098cb3038a 0xc9c1788009002a))) (q (q (w 0x4e0008469002e 0x6643e802f12c5 0x167c07d80811071 0x25a443e80f10032) (w 0x1c6ff863b12c6 0x4400b85790026 0x1400084690012 0x14004800d0016)) (q (w 0x1e0028009001e 0x1c6fb80491d3d 0x400a8009000a 0x180970112) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h44 h60 h64 h76 h92 h105 h106
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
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
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2506472 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1061 85),(R u101 Z1938 101),Z2858⟩,⟨⟨Z331,Z3972,Z331,Z331⟩,Z1230,(R u60 (R u44 Z2229 44) 60),Z2999⟩,⟨⟨Z558,Z4045,Z558,Z558⟩,Z1530,Z2428,Z3298⟩,⟨⟨(R u76 Z809 76),Z4132,(R u76 Z809 76),(R u76 Z809 76)⟩,Z1750,(R u60 Z2664 60),Z3579⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3884,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1103 85),(R u101 Z1998 101),Z2899⟩,⟨⟨(R u1 Z408 1),Z3989,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1310 u28 28),Z2329,(R u121 Z3041 121)⟩,⟨⟨Z650,Z4064,Z650,Z650⟩,Z1557,(R Z2484 u108 108),Z3323⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4150,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1796,(R u37 (R u21 Z2720 21) 37),Z3663⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3913,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1141 21),Z2050,(R u57 Z2921 57)⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4008,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,(R u92 Z1425 92),Z2371,Z3158⟩,⟨⟨Z701,Z4084,Z701,Z701⟩,Z1588,Z2583,Z3445⟩,⟨Z925,Z1857,Z2791,Z3756⟩⟩,⟨⟨⟨Z180,Z3953,Z180,Z180⟩,Z1196,(R (R u106 (R Z2165 u105 105) 106) u108 108),(R u121 Z2941 121)⟩,⟨⟨Z531,(R Z4027 u20 20),Z531,Z531⟩,Z1500,Z2404,(R Z3233 u64 64)⟩,⟨⟨Z769,Z4104,Z769,Z769⟩,(R (R Z1632 u28 28) u64 64),Z2639,Z3524⟩,⟨Z983,(R u101 Z1896 101),Z2815,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1066 85),(R u37 Z1959 37),Z2865⟩,⟨⟨Z335,Z3976,Z335,Z335⟩,(R u57 Z1242 57),Z2276,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4050,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,Z1539,Z2435,Z3305⟩,⟨⟨(R u76 Z814 76),Z4136,(R u76 Z814 76),(R u76 Z814 76)⟩,(R u106 Z1755 106),Z2679,Z3614⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3898,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1107 85),Z2011,Z2906⟩,⟨⟨(R u65 Z434 65),Z3993,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1339,Z2349,(R u57 Z3106 57)⟩,⟨⟨Z657,Z4069,Z657,Z657⟩,Z1561,(R u57 Z2490 57),Z3328⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4155,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1800,(R u101 (R u85 Z2746 85) 101),Z3670⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3940,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1154,Z2054,(R u57 Z2925 57)⟩,⟨⟨(R u76 Z496 76),Z4014,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u92 (R u76 Z1434 76) 92),Z2375,(R Z3180 u64 64)⟩,⟨⟨Z720,Z4088,Z720,Z720⟩,Z1598,Z2590,Z3467⟩,⟨Z936,Z1867,Z2795,Z3776⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3959,(R u76 Z184 76),(R u76 Z184 76)⟩,(R Z1205 u20 20),Z2170,(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨(R u76 Z541 76),(R Z4032 u20 20),(R u76 Z541 76),(R u76 Z541 76)⟩,Z1507,Z2413,Z3246⟩,⟨⟨Z775,Z4108,Z775,Z775⟩,Z1659,Z2644,Z3546⟩,⟨Z1018,(R u37 Z1906 37),Z2830,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1972 37),(R Z2880 u64 64)⟩,⟨⟨(R Z349 u69 69),(R Z3981 u20 20),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1268 121),(R u37 Z2291 37),(R u57 Z3013 57)⟩,⟨⟨(R u76 Z602 76),Z4055,(R u76 Z602 76),(R u76 Z602 76)⟩,Z1546,(R u44 Z2448 44),(R Z3313 u124 124)⟩,⟨⟨Z819,Z4141,Z819,Z819⟩,Z1765,Z2686,Z3619⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3902,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1111 85),Z2030,Z2910⟩,⟨⟨(R u65 Z446 65),Z3999,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1364 u28 28),Z2359,(R u57 Z3118 57)⟩,⟨⟨(R Z669 u69 69),Z4073,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1566,Z2548,Z3339⟩,⟨⟨Z903,Z4161,Z903,Z903⟩,Z1811,Z2766,Z3719⟩⟩,⟨⟨⟨Z139,Z3944,Z139,Z139⟩,(R u85 Z1167 85),Z2058,(R u121 Z2930 121)⟩,⟨⟨(R u106 (R u76 Z501 76) 106),(R Z4018 u20 20),(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,Z1470,Z2388,Z3205⟩,⟨⟨Z728,Z4092,Z728,Z728⟩,Z1602,Z2594,Z3496⟩,⟨(R Z959 u20 20),(R u37 Z1874 37),Z2802,Z3784⟩⟩,⟨⟨⟨Z190,(R Z3963 u20 20),Z190,Z190⟩,Z1217,Z2196,(R u57 Z2953 57)⟩,⟨⟨(R u76 Z545 76),Z4036,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1513,Z2417,Z3259⟩,⟨⟨Z785,Z4113,Z785,Z785⟩,(R u37 (R u1 Z1678 1) 37),Z2648,Z3568⟩,⟨(R u92 Z1029 92),(R u37 Z1911 37),Z2840,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1080 21),(R u101 Z1988 101),Z2887⟩,⟨⟨Z403,Z3985,Z403,Z403⟩,(R u121 Z1280 121),(R u101 Z2316 101),(R u121 Z3037 121)⟩,⟨⟨(R Z643 u5 5),Z4059,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1552,Z2475,Z3318⟩,⟨⟨Z827,Z4146,Z827,Z827⟩,Z1782,Z2700,Z3642⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3906,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1131 21),Z2045,(R u57 Z2916 57)⟩,⟨⟨Z465,Z4003,Z465,Z465⟩,(R u92 Z1373 92),(R u106 Z2367 106),(R u121 Z3143 121)⟩,⟨⟨Z687,Z4078,Z687,Z687⟩,Z1572,Z2563,Z3413⟩,⟨Z921,Z1818,Z2771,Z3726⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3948,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1171 85),(R Z2086 u42 42),(R u121 Z2935 121)⟩,⟨⟨Z512,(R Z4022 u20 20),Z512,Z512⟩,(R u85 Z1487 85),Z2398,Z3209⟩,⟨⟨Z749,Z4099,Z749,Z749⟩,(R Z1627 u28 28),Z2618,Z3505⟩,⟨Z971,(R u101 Z1890 101),Z2811,Z3792⟩⟩,⟨⟨⟨Z286,Z3967,Z286,Z286⟩,Z1223,(R (R Z2218 u105 105) u108 108),(R u121 Z2979 121)⟩,⟨⟨Z551,Z4041,Z551,Z551⟩,Z1518,Z2424,Z3263⟩,⟨⟨Z797,Z4127,Z797,Z797⟩,Z1712,(R u60 Z2655 60),Z3574⟩,⟨(R u21 Z1045 21),(R u101 Z1934 101),Z2850,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3862,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1062 85),(R u101 Z1939 101),Z2859⟩,⟨⟨Z332,Z3973,Z332,Z332⟩,Z1232,(R u60 (R u44 Z2231 44) 60),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z564,Z4046,Z564,Z564⟩,Z1532,Z2430,Z3299⟩,⟨⟨(R u76 Z810 76),Z4133,(R u76 Z810 76),(R u76 Z810 76)⟩,(R u106 Z1752 106),Z2674,Z3596⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1104 85),(R u101 Z1999 101),Z2900⟩,⟨⟨(R u1 Z415 1),Z3990,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1311 u28 28),Z2332,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨Z651,Z4065,Z651,Z651⟩,Z1558,Z2485,Z3325⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4152,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1797,(R u101 (R u85 Z2736 85) 101),Z3665⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3914,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1142 21),Z2051,(R u57 Z2922 57)⟩,⟨⟨Z491,Z4009,Z491,Z491⟩,(R u92 (R u76 Z1426 76) 92),(R u106 Z2372 106),Z3166⟩,⟨⟨Z709,Z4085,Z709,Z709⟩,Z1592,Z2586,Z3447⟩,⟨Z927,Z1860,Z2792,Z3762⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3954,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1197,(R (R u106 (R Z2166 u105 105) 106) u108 108),(R u121 Z2943 121)⟩,⟨⟨Z532,(R Z4028 u20 20),Z532,Z532⟩,Z1501,Z2409,(R Z3234 u64 64)⟩,⟨⟨Z771,Z4105,Z771,Z771⟩,(R u92 Z1638 92),Z2641,Z3525⟩,⟨Z985,(R u101 Z1898 101),Z2823,Z3820⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3868,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1068 85),(R u37 Z1960 37),Z2866⟩,⟨⟨Z343,Z3977,Z343,Z343⟩,(R u57 Z1245 57),(R u37 Z2278 37),(R u57 Z3010 57)⟩,⟨⟨(R u76 Z596 76),Z4051,(R u76 Z596 76),(R u76 Z596 76)⟩,Z1540,(R u44 Z2436 44),Z3306⟩,⟨⟨(R u76 Z815 76),Z4137,(R u76 Z815 76),(R u76 Z815 76)⟩,(R u106 Z1756 106),Z2680,Z3615⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3899,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1108 85),Z2020,Z2907⟩,⟨⟨(R u65 Z437 65),Z3994,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1341,(R Z2351 u42 42),(R u57 Z3111 57)⟩,⟨⟨(R Z665 u69 69),Z4070,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1562,(R u121 Z2516 121),Z3331⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4158,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1801,Z2753,Z3701⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3941,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1156 85),Z2055,(R u57 Z2927 57)⟩,⟨⟨(R u76 Z497 76),Z4015,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u92 (R u76 Z1437 76) 92),Z2379,(R Z3181 u64 64)⟩,⟨⟨Z722,Z4089,Z722,Z722⟩,Z1599,Z2591,Z3488⟩,⟨Z954,(R Z1868 u108 108),Z2796,Z3778⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3960,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1214,(R u44 Z2174 44),(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨(R u76 Z542 76),(R Z4033 u20 20),(R u76 Z542 76),(R u76 Z542 76)⟩,Z1510,Z2414,Z3247⟩,⟨⟨Z777,Z4109,Z777,Z777⟩,(R u37 (R u1 Z1666 1) 37),Z2645,Z3563⟩,⟨(R u92 Z1020 92),(R u37 Z1907 37),Z2837,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,(R u101 Z1985 101),(R Z2881 u64 64)⟩,⟨⟨(R Z352 u69 69),(R Z3982 u20 20),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u121 Z1271 121),(R u101 Z2304 101),(R u57 Z3014 57)⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4056,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,Z1547,(R Z2459 u64 64),(R Z3315 u124 124)⟩,⟨⟨(R u76 Z821 76),Z4142,(R u76 Z821 76),(R u76 Z821 76)⟩,Z1771,Z2689,Z3620⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3903,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1112 85),Z2042,Z2911⟩,⟨⟨(R u65 Z449 65),Z4000,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1365 u28 28),(R u106 Z2361 106),(R u121 Z3132 121)⟩,⟨⟨(R Z670 u69 69),Z4074,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1569,Z2554,Z3341⟩,⟨⟨(R Z904 u20 20),Z4163,(R Z904 u20 20),(R Z904 u20 20)⟩,Z1813,Z2767,Z3722⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3945,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1168 85),Z2060,(R u121 Z2931 121)⟩,⟨⟨(R u106 Z503 106),(R Z4019 u20 20),(R u106 Z503 106),(R u106 Z503 106)⟩,(R u85 Z1475 85),Z2391,Z3206⟩,⟨⟨Z745,Z4094,Z745,Z745⟩,Z1603,Z2601,Z3498⟩,⟨Z968,(R u37 Z1878 37),Z2803,Z3786⟩⟩,⟨⟨⟨Z258,Z3964,Z258,Z258⟩,Z1220,Z2214,(R u57 Z2955 57)⟩,⟨⟨(R u76 Z546 76),Z4037,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1515,Z2418,Z3260⟩,⟨⟨Z787,Z4124,Z787,Z787⟩,(R u101 (R u65 Z1692 65) 101),(R u60 Z2649 60),Z3569⟩,⟨(R u92 Z1030 92),(R u37 Z1913 37),Z2841,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1081 21),(R u101 Z1995 101),Z2888⟩,⟨⟨Z404,Z3986,Z404,Z404⟩,Z1282,(R u101 Z2317 101),(R u121 Z3038 121)⟩,⟨⟨Z645,Z4060,Z645,Z645⟩,Z1553,Z2477,Z3319⟩,⟨⟨Z830,Z4147,Z830,Z830⟩,Z1784,(R u37 (R u21 Z2710 21) 37),Z3644⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3908,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1132 21),Z2046,(R u57 Z2918 57)⟩,⟨⟨Z476,Z4004,Z476,Z476⟩,(R u92 Z1377 92),(R u106 Z2368 106),(R u121 Z3144 121)⟩,⟨⟨Z692,Z4079,Z692,Z692⟩,Z1573,Z2565,Z3418⟩,⟨Z922,Z1845,Z2776,Z3742⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3949,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1182,(R u106 Z2160 106),(R u121 Z2936 121)⟩,⟨⟨Z524,(R Z4024 u20 20),Z524,Z524⟩,(R u85 Z1490 85),Z2399,Z3210⟩,⟨⟨Z756,Z4100,Z756,Z756⟩,(R (R Z1628 u28 28) u64 64),Z2620,Z3517⟩,⟨Z972,(R u101 Z1891 101),Z2812,Z3810⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3968,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1226,(R (R Z2219 u105 105) u108 108),(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨Z554,Z4042,Z554,Z554⟩,Z1519,Z2425,Z3292⟩,⟨⟨(R u76 Z804 76),Z4128,(R u76 Z804 76),(R u76 Z804 76)⟩,Z1724,(R u60 Z2658 60),Z3575⟩,⟨(R u21 Z1046 21),(R u101 Z1935 101),Z2853,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3863,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1064 85),(R u101 Z1941 101),Z2860⟩,⟨⟨Z333,Z3974,Z333,Z333⟩,Z1235,(R u60 (R u44 Z2240 44) 60),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u76 Z592 76),Z4048,(R u76 Z592 76),(R u76 Z592 76)⟩,Z1533,Z2432,Z3300⟩,⟨⟨Z812,Z4134,Z812,Z812⟩,(R u106 Z1753 106),Z2676,Z3608⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1105 85),(R u101 Z2000 101),Z2903⟩,⟨⟨(R u1 Z421 1),Z3991,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1312 u28 28),Z2339,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨Z654,Z4066,Z654,Z654⟩,Z1559,(R Z2486 u108 108),Z3326⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4153,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1798,(R u101 (R u85 Z2742 85) 101),Z3666⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3916,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1143 21),Z2052,(R u57 Z2923 57)⟩,⟨⟨(R u106 Z492 106),Z4010,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u92 (R u76 Z1428 76) 92),(R u106 Z2373 106),Z3175⟩,⟨⟨Z718,Z4086,Z718,Z718⟩,Z1595,Z2588,Z3456⟩,⟨Z930,(R Z1865 u108 108),Z2793,Z3763⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3956,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1202,(R (R u106 (R Z2167 u105 105) 106) u108 108),(R u121 (R Z2945 u105 105) 121)⟩,⟨⟨(R Z534 u12 12),(R Z4029 u20 20),(R Z534 u12 12),(R Z534 u12 12)⟩,Z1504,Z2411,(R Z3235 u64 64)⟩,⟨⟨Z772,Z4106,Z772,Z772⟩,(R u92 Z1639 92),Z2642,Z3540⟩,⟨Z988,(R u101 (R Z1904 u69 69) 101),Z2824,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1069 85),(R u37 Z1961 37),Z2872⟩,⟨⟨Z344,Z3979,Z344,Z344⟩,(R u57 Z1248 57),(R u37 Z2281 37),(R u57 Z3011 57)⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4052,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,Z1541,Z2439,Z3310⟩,⟨⟨(R u76 Z816 76),Z4139,(R u76 Z816 76),(R u76 Z816 76)⟩,(R u106 Z1758 106),Z2683,Z3616⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3900 u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1109 85),Z2026,Z2908⟩,⟨⟨(R u65 Z440 65),Z3997,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1362 u28 28),(R u106 Z2356 106),(R u57 Z3112 57)⟩,⟨⟨(R Z666 u69 69),Z4071,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1563,Z2537,Z3333⟩,⟨⟨Z883,Z4159,Z883,Z883⟩,Z1808,Z2764,Z3703⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3942,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1157 85),Z2056,(R u57 Z2928 57)⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4016,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,(R (R u92 Z1442 92) u124 124),Z2382,(R Z3182 u64 64)⟩,⟨⟨Z723,Z4090,Z723,Z723⟩,Z1600,Z2592,Z3491⟩,⟨Z956,(R Z1869 u108 108),Z2797,Z3780⟩⟩,⟨⟨⟨Z186,Z3961,Z186,Z186⟩,Z1215,(R u44 Z2175 44),(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨(R u76 Z543 76),Z4034,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1511,Z2415,Z3257⟩,⟨⟨Z780,Z4110,Z780,Z780⟩,(R u37 (R u1 Z1672 1) 37),Z2646,Z3564⟩,⟨(R u92 Z1023 92),(R u37 Z1908 37),Z2838,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3878,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1077 21),(R u101 Z1986 101),(R Z2884 u64 64)⟩,⟨⟨Z400,Z3983,Z400,Z400⟩,(R u121 Z1274 121),(R u101 Z2310 101),(R u57 Z3015 57)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4057,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,Z1548,Z2464,(R Z3316 u124 124)⟩,⟨⟨(R u76 Z822 76),Z4143,(R u76 Z822 76),(R u76 Z822 76)⟩,Z1773,Z2692,Z3632⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3904,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1129,Z2043,(R u57 Z2914 57)⟩,⟨⟨(R Z455 u105 105),Z4001,(R Z455 u105 105),(R Z455 u105 105)⟩,(R Z1366 u28 28),(R u106 Z2362 106),(R u121 Z3137 121)⟩,⟨⟨Z671,Z4075,Z671,Z671⟩,Z1570,Z2560,Z3408⟩,⟨⟨(R Z906 u20 20),Z4164,(R Z906 u20 20),(R Z906 u20 20)⟩,Z1814,Z2768,Z3724⟩⟩,⟨⟨⟨Z173,Z3946,Z173,Z173⟩,(R u85 Z1169 85),Z2061,(R u121 Z2932 121)⟩,⟨⟨(R u106 Z504 106),(R Z4020 u20 20),(R u106 Z504 106),(R u106 Z504 106)⟩,(R u85 Z1478 85),Z2392,Z3207⟩,⟨⟨Z747,Z4095,Z747,Z747⟩,Z1604,Z2615,Z3500⟩,⟨Z969,(R u37 (R Z1888 u5 5) 37),Z2804,Z3787⟩⟩,⟨⟨⟨Z262,Z3965,Z262,Z262⟩,Z1221,Z2215,(R u121 Z2977 121)⟩,⟨⟨(R u76 Z547 76),Z4038,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1516,Z2420,Z3261⟩,⟨⟨Z791,Z4125,Z791,Z791⟩,(R u101 (R u65 Z1698 65) 101),(R u60 Z2652 60),Z3570⟩,⟨(R u92 Z1033 92),(R u101 Z1932 101),Z2842,Z3833⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3882,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1083 21),(R u101 Z1996 101),Z2893⟩,⟨⟨Z405,Z3987,Z405,Z405⟩,Z1288,(R u101 Z2322 101),(R u121 Z3039 121)⟩,⟨⟨Z647,Z4061,Z647,Z647⟩,Z1554,(R Z2482 u108 108),Z3321⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4148,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1785,(R u37 (R u21 Z2716 21) 37),Z3649⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3909,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1133 21),Z2048,(R u57 Z2919 57)⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4006,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,Z1393,Z2369,(R u121 Z3150 121)⟩,⟨⟨Z695,Z4080,Z695,Z695⟩,Z1577,Z2577,Z3427⟩,⟨Z923,Z1847,Z2777,Z3745⟩⟩,⟨⟨⟨Z177,Z3951,Z177,Z177⟩,Z1190,(R u106 Z2161 106),(R u121 Z2938 121)⟩,⟨⟨Z528,(R Z4025 u20 20),Z528,Z528⟩,(R u85 Z1493 85),Z2401,Z3211⟩,⟨⟨Z767,Z4101,Z767,Z767⟩,(R (R Z1629 u28 28) u64 64),Z2625,Z3519⟩,⟨Z980,(R u101 Z1894 101),Z2813,Z3813⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3969,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1227,(R (R Z2220 u105 105) u108 108),(R u121 Z2981 121)⟩,⟨⟨Z556,Z4043,Z556,Z556⟩,Z1520,Z2426,Z3293⟩,⟨⟨Z807,Z4129,Z807,Z807⟩,(R Z1734 u42 42),Z2659,Z3577⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1936 101),Z2855,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3864,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1065 85),Z1958,Z2863⟩,⟨⟨Z334,Z3975,Z334,Z334⟩,(R u57 Z1239 57),(R u44 (R (R Z2245 u12 12) u42 42) 44),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u76 Z593 76),Z4049,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1536,Z2434,Z3304⟩,⟨⟨Z813,Z4135,Z813,Z813⟩,Z1754,Z2677,Z3613⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3897,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1106 85),Z2009,Z2904⟩,⟨⟨Z429,Z3992,Z429,Z429⟩,(R Z1314 u28 28),Z2345,Z3105⟩,⟨⟨Z656,Z4067,Z656,Z656⟩,Z1560,(R Z2487 u108 108),Z3327⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4154,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1799,(R u101 (R u85 Z2745 85) 101),Z3668⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3917,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1144 21),Z2053,(R u57 Z2924 57)⟩,⟨⟨(R u106 Z495 106),Z4013,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u92 (R u76 Z1432 76) 92),(R u106 Z2374 106),(R Z3179 u64 64)⟩,⟨⟨Z719,Z4087,Z719,Z719⟩,Z1597,Z2589,Z3458⟩,⟨Z934,(R Z1866 u108 108),Z2794,Z3775⟩⟩,⟨⟨⟨Z183,Z3957,Z183,Z183⟩,(R Z1203 u20 20),(R u106 (R Z2168 u105 105) 106),Z2946⟩,⟨⟨(R u76 Z539 76),(R Z4030 u20 20),(R u76 Z539 76),(R u76 Z539 76)⟩,Z1506,Z2412,(R Z3236 u64 64)⟩,⟨⟨Z773,Z4107,Z773,Z773⟩,(R u92 Z1650 92),Z2643,Z3545⟩,⟨(R u92 Z1017 92),Z1905,Z2829,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1073 85),(R u37 Z1970 37),Z2875⟩,⟨⟨Z346,Z3980,Z346,Z346⟩,(R u57 Z1251 57),(R u37 Z2287 37),(R u57 Z3012 57)⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4053,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,Z1542,(R u44 Z2442 44),(R Z3312 u124 124)⟩,⟨⟨Z818,Z4140,Z818,Z818⟩,Z1761,Z2685,Z3618⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3901,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1110 85),Z2027,Z2909⟩,⟨⟨(R u65 Z443 65),Z3998,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1363 u28 28),Z2358,(R u57 Z3117 57)⟩,⟨⟨(R Z668 u69 69),Z4072,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1565,Z2541,Z3337⟩,⟨⟨Z901,Z4160,Z901,Z901⟩,Z1809,Z2765,Z3716⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3943 u20 20),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1166 85),Z2057,(R u57 Z2929 57)⟩,⟨⟨(R u106 (R u76 Z500 76) 106),(R Z4017 u20 20),(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,(R u21 Z1449 21),Z2385,(R Z3184 u64 64)⟩,⟨⟨Z724,Z4091,Z724,Z724⟩,Z1601,Z2593,Z3495⟩,⟨(R Z957 u20 20),(R Z1870 u108 108),Z2798,Z3783⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3962,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1216,(R u44 Z2177 44),(R u57 Z2951 57)⟩,⟨⟨(R u76 Z544 76),Z4035,(R u76 Z544 76),(R u76 Z544 76)⟩,Z1512,Z2416,Z3258⟩,⟨⟨Z781,Z4112,Z781,Z781⟩,(R u37 (R u1 Z1677 1) 37),Z2647,Z3566⟩,⟨(R u92 Z1026 92),(R u37 Z1910 37),Z2839,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3879,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1078 21),(R u101 Z1987 101),(R Z2885 u64 64)⟩,⟨⟨Z401,Z3984,Z401,Z401⟩,(R u121 Z1277 121),(R u101 Z2311 101),(R u121 Z3036 121)⟩,⟨⟨Z618,Z4058,Z618,Z618⟩,Z1549,Z2471,Z3317⟩,⟨⟨Z823,Z4144,Z823,Z823⟩,Z1775,(R Z2695 u124 124),Z3639⟩⟩,⟨⟨⟨Z88,Z3905,Z88,Z88⟩,(R u21 Z1130 21),Z2044,(R u57 Z2915 57)⟩,⟨⟨Z459,Z4002,Z459,Z459⟩,(R u92 Z1372 92),(R u106 Z2366 106),(R u121 Z3138 121)⟩,⟨⟨Z684,Z4077,Z684,Z684⟩,Z1571,Z2562,Z3412⟩,⟨⟨Z920,Z4167,Z920,Z920⟩,Z1817,Z2770,Z3725⟩⟩,⟨⟨⟨Z174,Z3947,Z174,Z174⟩,(R u85 Z1170 85),(R u57 Z2080 57),(R u121 Z2934 121)⟩,⟨⟨(R u106 Z505 106),(R Z4021 u20 20),(R u106 Z505 106),(R u106 Z505 106)⟩,(R u85 Z1481 85),Z2394,Z3208⟩,⟨⟨Z748,Z4096,Z748,Z748⟩,Z1606,Z2616,Z3501⟩,⟨Z970,(R u101 Z1889 101),Z2806,Z3789⟩⟩,⟨⟨⟨Z284,Z3966,Z284,Z284⟩,Z1222,(R (R Z2217 u105 105) u108 108),(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u76 Z548 76),Z4040,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1517,Z2421,Z3262⟩,⟨⟨Z793,Z4126,Z793,Z793⟩,(R u101 (R u65 Z1704 65) 101),Z2653,Z3572⟩,⟨Z1038,(R u101 Z1933 101),Z2849,Z3835⟩⟩⟩,⟨⟨⟨⟨Z35,Z3883,Z35,Z35⟩,(R u21 Z1085 21),(R u101 Z1997 101),Z2896⟩,⟨⟨Z406,Z3988,Z406,Z406⟩,(R Z1309 u28 28),(R Z2325 u105 105),(R u121 Z3040 121)⟩,⟨⟨Z648,Z4063,Z648,Z648⟩,Z1556,(R Z2483 u108 108),Z3322⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4149,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1787,(R u37 (R u21 Z2719 21) 37),Z3661⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3910,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1140 21),Z2049,(R u57 Z2920 57)⟩,⟨⟨(R u76 Z486 76),Z4007,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u92 (R u76 Z1423 76) 92),Z2370,Z3155⟩,⟨⟨Z698,Z4083,Z698,Z698⟩,Z1583,Z2579,Z3428⟩,⟨Z924,Z1848,Z2790,Z3752⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3952,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1191,(R (R u106 (R Z2164 u105 105) 106) u108 108),(R u121 Z2939 121)⟩,⟨⟨Z529,(R Z4026 u20 20),Z529,Z529⟩,Z1496,Z2402,(R Z3232 u64 64)⟩,⟨⟨Z768,Z4102,Z768,Z768⟩,(R (R Z1631 u28 28) u64 64),Z2626,Z3521⟩,⟨Z982,(R u101 Z1895 101),Z2814,Z3814⟩⟩,⟨⟨⟨Z305,Z3971,Z305,Z305⟩,Z1229,(R Z2222 u105 105),(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨Z557,Z4044,Z557,Z557⟩,Z1529,Z2427,Z3294⟩,⟨⟨(R u76 Z808 76),Z4131,(R u76 Z808 76),(R u76 Z808 76)⟩,(R u106 Z1749 106),(R u60 Z2661 60),Z3578⟩,⟨(R u85 Z1060 85),(R u101 Z1937 101),Z2856,Z3860⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
