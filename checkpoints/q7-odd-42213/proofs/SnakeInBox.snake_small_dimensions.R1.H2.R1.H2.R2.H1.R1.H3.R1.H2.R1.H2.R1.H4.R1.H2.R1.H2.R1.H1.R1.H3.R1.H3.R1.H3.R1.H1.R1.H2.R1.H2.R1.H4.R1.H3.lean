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
private def s2506472 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139653278580836) (lf 155653) (lf 155653)) (lf 3691405331) (lf 1153045214564941984) (lf 3473717)) (node (lf 82209907429036952849072140) (lf 34638307647519) (lf 9150634525732254580904) (lf 3408249)) (node (lf 86441664369572614550765582) (lf 12175328519692063703106) (lf 9445818464107210014928) (lf 136350046027806)) (node (lf 6715398561535624495238) (lf 1810581) (lf 140203706269886) (lf 12214517814))) (node (node (node (lf 1105927) (lf 138555109113976) (lf 1105927) (lf 1105927)) (lf 1499317) (lf 129757943210148) (lf 3178821)) (node (lf 1286293) (lf 9371810785588483047582) (lf 68726792429613) (lf 3408255)) (node (lf 53328528777233) (lf 15906480325) (lf 8121131109) (lf 15033172003)) (node (lf 1925295) (lf 68725987057755) (lf 9482770506746634698944) (lf 12885778496))) (node (node (lf 92918464454791) (lf 1548349) (lf 1908841) (lf 3293529)) (node (lf 100066162565254) (lf 13758963909) (lf 62129856897071) (lf 136349106503696)) (node (lf 15100813457) (lf 16040714439) (lf 1693419988264583272) (lf 12080971828)) (node (lf 15906218125) (lf 1135030266232406172) (lf 3383707) (lf 13422477384))) (node (node (lf 86321394720901) (lf 139100906021021) (lf 128108608659625) (lf 3260777)) (node (lf 51129505521685) (lf 127007486189767) (lf 9372022478413690945710) (lf 138548935098396)) (node (lf 125905424130181) (lf 132505178595529) (lf 140754468831420) (lf 105565196386356)) (node (lf 8781505959783715618958) (lf 140202833862815) (lf 3178789) (lf 16643981398)))) (node (node (node (node (lf 1335429) (lf 138553901154406) (lf 1335429) (lf 1335429)) (lf 11363716799950764785684) (lf 6913040483) (lf 3408183)) (node (lf 7674638247921714299016) (lf 140200686117047) (lf 909419) (lf 3539321)) (node (lf 7010483411371519295630) (lf 1679437) (lf 9445818464106941382832) (lf 1376419)) (node (lf 11879653541) (lf 6376054855) (lf 141304358969585) (lf 12214689846))) (node (node (lf 4764917767) (lf 16711606441) (lf 1892455) (lf 3244363)) (node (lf 12147990677) (lf 1441187619047702560) (lf 132507057823949) (lf 85771570872336)) (node (lf 88521357631633) (lf 15906480269) (lf 7852564533) (lf 15436374118)) (node (lf 1417261) (lf 68725987057693) (lf 3187075) (lf 138551351017536))) (node (node (lf 9731907717) (lf 33539064504349) (lf 66528037642343) (lf 3408225)) (node (lf 87970997764232) (lf 13490495621) (lf 69826438291503) (lf 98966515908636)) (node (lf 1335331) (lf 16040714383) (lf 8389615707) (lf 13423149128)) (node (lf 4228243495) (lf 53332690001999) (lf 3490067) (lf 13422649416))) (node (node (lf 918828891648401540) (lf 9298023808194401697964) (lf 136904835915977) (lf 3211631)) (node (lf 85837127663781805736280076) (lf 113263121064070) (lf 13577312605488510992464) (lf 98966650126366)) (node (lf 6641602578041397330052) (lf 123709085556937) (lf 2089087) (lf 123157382692916)) (node (lf 62126769446957) (lf 139652943691934) (lf 3211559) (lf 126458870415456)))) (node (node (node (node (lf 2483200005) (lf 16643981419) (lf 2483200005) (lf 2483200005)) (lf 1499191) (lf 59930430971941) (lf 3211583)) (node (lf 1543675923) (lf 140200551866527) (lf 1958123) (lf 3391869)) (node (lf 1318945) (lf 7315497029) (lf 1007735) (lf 12215148598)) (node (lf 483373) (lf 6510272585) (lf 141304224751857) (lf 138550679928886))) (node (node (lf 13355786375) (lf 2039989) (lf 108203214755541699262988326) (lf 3359063)) (node (lf 30238650327047) (lf 17248559295) (lf 139104127590573) (lf 98965710602256)) (node (lf 15100813471) (lf 6375989319) (lf 8121147447) (lf 16107044899)) (node (lf 11879686309) (lf 16980386013) (lf 3293443) (lf 15033172035))) (node (node (lf 110512261111941) (lf 35738221977629) (lf 62129454227529) (lf 3391845)) (node (lf 10404369013426366930962) (lf 15369543813) (lf 132507192058063) (lf 109961632350236)) (node (lf 811043) (lf 53331750395977) (lf 2072701) (lf 15436415078)) (node (lf 7449600047) (lf 69825364451415) (lf 3293463) (lf 138551887888456))) (node (node (lf 9961593105863934074886) (lf 35738356211759) (lf 132506789388489) (lf 3408241)) (node (lf 6936696433977169445004) (lf 7047094345) (lf 13577312604388730732592) (lf 109961766567966)) (node (lf 56628540137479) (lf 123709085556881) (lf 14093884496544365527102) (lf 15772057652)) (node (lf 132503030833321) (lf 6510338081) (lf 3195179) (lf 136354475212896)))) (node (node (node (node (lf 13221601413) (lf 17047576702) (lf 13221601413) (lf 13221601413)) (lf 11437512780695877238806) (lf 107598678058756990325784612) (lf 3473729)) (node (lf 29139004465171) (lf 140200551768223) (lf 62129722662957) (lf 3506557)) (node (lf 35736342749201) (lf 14832771277) (lf 1007667) (lf 13422362659)) (node (lf 1532077) (lf 189124053745736) (lf 141304224555201) (lf 12885606464))) (node (node (lf 13356032135) (lf 1116998272919437480) (lf 130857454854310) (lf 3178841)) (node (lf 10256777031044682629126) (lf 811075) (lf 9298226494919463764140) (lf 123154966773776)) (node (lf 12953329821) (lf 14966989007) (lf 7986798679) (lf 16912449571)) (node (lf 12684992677) (lf 139103322218653) (lf 3416479) (lf 16107044931))) (node (node (lf 13490266249) (lf 68723839311901) (lf 13282196226605860028488) (lf 3408231)) (node (lf 12483526811) (lf 56629748359175) (lf 140203773452495) (lf 126454307012636)) (node (lf 55528894341157) (lf 62128917192777) (lf 14020088513050138345532) (lf 16644374648)) (node (lf 16040468655) (lf 69825364418591) (lf 3522845) (lf 15435874390))) (node (node (lf 113810124972175) (lf 69823350956063) (lf 136905372803273) (lf 3359091)) (node (lf 8117414157133615890572) (lf 8560226109437932765320) (lf 141303419363537) (lf 126454441230366)) (node (lf 127005875314855) (lf 132506252353681) (lf 140754603065566) (lf 139650057355316)) (node (lf 3691421747) (lf 141302345490593) (lf 3457327) (lf 15772450916))))) (node (node (node (node (node (lf 155655) (lf 15772467302) (lf 155655) (lf 155655)) (lf 1482805) (lf 9445746397716005126304) (lf 3506485)) (node (lf 82209907429036952849055752) (lf 69823216672815) (lf 9150666052579047833768) (lf 3424633)) (node (lf 88521357582479) (lf 1695949) (lf 9445818464107210014896) (lf 138549069316126)) (node (lf 8486322024707295297670) (lf 1613973) (lf 141304359002361) (lf 123157516910646))) (node (node (node (lf 1006706695) (lf 139654620758136) (lf 1006706695) (lf 1006706695)) (lf 16711606453) (lf 1062977070777794724) (lf 3211591)) (node (lf 1220741) (lf 1581121) (lf 110016382146554406048989228) (lf 3441023)) (node (lf 53330676293661) (lf 13758931085) (lf 8121131061) (lf 15033720928)) (node (lf 1532067) (lf 68725718605853) (lf 9482770504547611443392) (lf 15772155968))) (node (node (lf 110510650499207) (lf 35738222026805) (lf 62129454243941) (lf 3178845)) (node (lf 10805764245) (lf 125907840344261) (lf 69826572574799) (lf 86871887822876)) (node (lf 15101075617) (lf 13893165199) (lf 17249018089) (lf 12215189558)) (node (lf 3288719399) (lf 1826911) (lf 3178761) (lf 123158724870216))) (node (node (lf 112709673787525) (lf 139100905971885) (lf 136905372803303) (lf 3178861)) (node (lf 51131384602653) (lf 113812943986823) (lf 1974385) (lf 139648446742556)) (node (lf 125906229502117) (lf 114912858284177) (lf 140754468700348) (lf 12080144436)) (node (lf 1450033) (lf 140202699514015) (lf 3195173) (lf 16912449622)))) (node (node (node (node (lf 1335431) (lf 139653412798566) (lf 1335431) (lf 1335431)) (lf 11363716796102272647188) (lf 106993846205060452603936802) (lf 3424567)) (node (lf 7674638256168252850316) (lf 140200686117023) (lf 876643) (lf 3187075)) (node (lf 8191075032088930599054) (lf 5436448837) (lf 1007733) (lf 12080021539)) (node (lf 15637815465) (lf 6376054807) (lf 141304358969569) (lf 15772074038))) (node (node (lf 4765048839) (lf 2039991) (lf 61029942616103) (lf 3293515)) (node (lf 1237015) (lf 11806208975238779502624) (lf 139104396091597) (lf 86871082516496)) (node (lf 123705863954589) (lf 8707854109071898083468) (lf 8523817079) (lf 1925155)) (node (lf 3288703013) (lf 68725718491165) (lf 3227907) (lf 139650862661696))) (node (node (lf 110510650499205) (lf 68723570860085) (lf 62129454243913) (lf 3490145)) (node (lf 1269787) (lf 125907571875973) (lf 110620845065368920025317422) (lf 100066027552796)) (node (lf 303139) (lf 8781650092566125265038) (lf 8389615675) (lf 1376342)) (node (lf 3154436111) (lf 69825498701911) (lf 3178773) (lf 15772221512))) (node (node (lf 918828892453707908) (lf 1564735) (lf 136904835915945) (lf 3244399)) (node (lf 85837127663781805736230924) (lf 126457663250566) (lf 13577312605488510992432) (lf 100066161770526)) (node (lf 8412526040113556504708) (lf 132505178579145) (lf 14093884496544902529118) (lf 125356405981236)) (node (lf 62126769446929) (lf 1843297) (lf 3227943) (lf 15033262176)))) (node (node (node (node (lf 11074084997) (lf 16644923512) (lf 11074084997) (lf 11074084997)) (lf 11437260579116744491030) (lf 59930162274341) (lf 3375425)) (node (lf 1812111379) (lf 105015642808479) (lf 1941613) (lf 3416479)) (node (lf 18144022470673) (lf 7315628109) (lf 974947) (lf 12885426211)) (node (lf 10994736881380318609442) (lf 8120967255) (lf 141304224751841) (lf 139650191573046))) (node (node (lf 13355835527) (lf 1581225) (lf 108203214782563847118569510) (lf 3424599)) (node (lf 47830836371463) (lf 17248559265) (lf 130307497500845) (lf 105562780467216)) (node (lf 123705863954577) (lf 7449862223) (lf 8523800679) (lf 16107462768)) (node (lf 12685025453) (lf 15101304989) (lf 3318163) (lf 15301640259))) (node (node (lf 11342585993) (lf 68723839311925) (lf 66527500738633) (lf 3424613)) (node (lf 10404369013426501148690) (lf 1026932878649892996) (lf 140203907735759) (lf 10469687324)) (node (lf 1351843) (lf 44535388905489) (lf 14020088513050675347548) (lf 1376363)) (node (lf 91277957943850287122137102) (lf 52232909938719) (lf 3162395) (lf 139651399532616))) (node (node (lf 87420906365063) (lf 35738356211743) (lf 132506789388457) (lf 3457393)) (node (lf 8117288054694580748428) (lf 110514274869385) (lf 132507192107241) (lf 10603905054)) (node (lf 10846928735012479320070) (lf 132506252353737) (lf 14093884494345342271550) (lf 131953475846196)) (node (lf 132503030800529) (lf 6510321697) (lf 3244331) (lf 138553498501216)))) (node (node (node (node (lf 11074183301) (lf 136355548954736) (lf 11074183301) (lf 11074183301)) (lf 11437512784544503480342) (lf 130307766132933) (lf 3506497)) (node (lf 29139004465157) (lf 7084410014100092207262) (lf 68727060930637) (lf 3539325)) (node (lf 53328528793617) (lf 15906513101) (lf 811059) (lf 13423108168)) (node (lf 1925293) (lf 189124053827656) (lf 141303956250849) (lf 123158187999296))) (node (node (lf 7305658333200028598407) (lf 12819341499) (lf 1071984270166769830) (lf 3211609)) (node (lf 10671546503) (lf 1613893) (lf 1957999) (lf 125353990062096)) (node (lf 15100813469) (lf 16040730831) (lf 7986798647) (lf 16912769148)) (node (lf 11611185293) (lf 16980353229) (lf 3449251) (lf 16643981379))) (node (node (lf 1155085) (lf 68723570810925) (lf 132506789404901) (lf 3424615)) (node (lf 12483543195) (lf 56630687948871) (lf 131407143362735) (lf 15771861020)) (node (lf 55528894275589) (lf 62127843385361) (lf 14020088509751603462204) (lf 16912810108)) (node (lf 16040452263) (lf 105784551419033653416149022) (lf 3359007) (lf 876630))) (node (node (lf 96217938911367) (lf 34638576148511) (lf 132506789159081) (lf 3391859)) (node (lf 1302559) (lf 1044945627757707400) (lf 141303419347177) (lf 10604077086)) (node (lf 127004935774343) (lf 8855446076609906966728) (lf 140754603065534) (lf 105565330604086)) (node (lf 3959857203) (lf 141302345474257) (lf 3375413) (lf 131956697071716))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 131956831289446) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11363464594523139899412) (lf 1153045214564843680) (lf 3522869)) (node (lf 6493974569610265067656) (lf 69823216672799) (lf 1925227) (lf 3449251)) (node (lf 105014032031895) (lf 1925327) (lf 8892402629997261095088) (lf 139648580960286)) (node (lf 11879653543) (lf 14832672917) (lf 141304359002353) (lf 125356540198966))) (node (node (node (lf 1543626759) (lf 139654889193596) (lf 1543626759) (lf 1543626759)) (lf 1581239) (lf 127558718357668) (lf 3162443)) (node (lf 1482901) (lf 11806208975238779502624) (lf 110016824881924623630434348) (lf 3506559)) (node (lf 53330676293649) (lf 15906611405) (lf 8389566565) (lf 15301640227)) (node (lf 1925307) (lf 68725987057741) (lf 9482761497348356702400) (lf 131954281152576))) (node (node (lf 11342520455) (lf 35738222026781) (lf 66527500755045) (lf 3211615)) (node (lf 1237141) (lf 112713432342661) (lf 69826572574767) (lf 10940022812)) (node (lf 123708011454609) (lf 16040845519) (lf 17181909224) (lf 12886278208)) (node (lf 4228259887) (lf 53332690034775) (lf 3293455) (lf 125357748158536))) (node (node (lf 95118293082253) (lf 139100905906333) (lf 132506789404873) (lf 3309933)) (node (lf 51129237020685) (lf 127007083520135) (lf 62129856946225) (lf 10603487262)) (node (lf 125905692565637) (lf 132506252353743) (lf 139104060407996) (lf 109963242962996)) (node (lf 62126769446959) (lf 123160269275294) (lf 3227941) (lf 17046683734)))) (node (node (node (node (lf 10872733828) (lf 16107044971) (lf 10872733828) (lf 10872733828)) (lf 11363716799950764670996) (lf 1876069) (lf 3506487)) (node (lf 7674638256168252850312) (lf 105015911309471) (lf 1007723) (lf 3219847)) (node (lf 8191210140627843104918) (lf 7315529805) (lf 958563) (lf 12080930868)) (node (lf 8560081976655523119240) (lf 5839052823) (lf 141304358904033) (lf 131953610063926))) (node (node (lf 9597689991) (lf 1581237) (lf 108203214782563847118798918) (lf 3342667)) (node (lf 30238650327059) (lf 1441187619047604256) (lf 139104396091565) (lf 10939924496)) (node (lf 10805829777) (lf 1695823) (lf 8121147495) (lf 1335403)) (node (lf 7315267629) (lf 12839366271999406604316) (lf 3252619) (lf 13422362691))) (node (node (lf 11342520453) (lf 68723570860061) (lf 66527500755017) (lf 3514795)) (node (lf 32437673631771) (lf 15369609413) (lf 110621361574202983892762670) (lf 105563585773596)) (node (lf 319523) (lf 1712209) (lf 8523833435) (lf 15033761888)) (node (lf 7449468967) (lf 53332690001951) (lf 3293461) (lf 131954818023496))) (node (node (lf 25840603766799) (lf 35738356244535) (lf 128108608430249) (lf 3285391)) (node (lf 121508719730843) (lf 1646665) (lf 13577312605488510795824) (lf 105563719991326)) (node (lf 1368103) (lf 114912724066449) (lf 14093884496544902529086) (lf 126455917625396)) (node (lf 132503030849705) (lf 53332690051105) (lf 3309863) (lf 15772418144)))) (node (node (node (node (lf 13221568645) (lf 16912449643) (lf 13221568645) (lf 13221568645)) (lf 11437512784544503578662) (lf 107598678076773038304280644) (lf 3408193)) (node (lf 10109040946669330530323) (lf 140200551833775) (lf 68727060930661) (lf 3441021)) (node (lf 35736342749213) (lf 100344827939109294114897932) (lf 974899) (lf 12886237248)) (node (lf 1433773) (lf 8120885321) (lf 141304224686305) (lf 12885450816))) (node (node (lf 11208417415) (lf 2040001) (lf 128108608413863) (lf 3490135)) (node (lf 47832447049751) (lf 565315) (lf 8855504637150434525356) (lf 109960827043856)) (node (lf 123708011454623) (lf 7449731087) (lf 8523800663) (lf 16643981347)) (node (lf 11879686285) (lf 139103322218701) (lf 3326211) (lf 15435874371))) (node (node (lf 13490069641) (lf 35738221912093) (lf 66528037642313) (lf 3457381)) (node (lf 102815008792731) (lf 1630279) (lf 140203907735727) (lf 123155772080156)) (node (lf 1368227) (lf 62128917192781) (lf 14020088513050675347516) (lf 1925288)) (node (lf 12819243183) (lf 69825364418639) (lf 3293467) (lf 15033172054))) (node (node (lf 113809185431687) (lf 69823350956087) (lf 136904835899593) (lf 3482023)) (node (lf 8117414157133615939732) (lf 1044949476249747652) (lf 141303419363565) (lf 123155906297886)) (node (lf 10847144907794593103878) (lf 123709085524113) (lf 141304358887615) (lf 136351522422836)) (node (lf 7084346957107568115856) (lf 12986944728738600452128) (lf 3309867) (lf 139653010145376)))) (node (node (node (node (lf 13221798021) (lf 138554572243056) (lf 13221798021) (lf 13221798021)) (lf 12819292311) (lf 130307497435301) (lf 3522881)) (node (lf 1243008891726479364) (lf 9371810785588751548590) (lf 68727060930605) (lf 3359103)) (node (lf 53330676293663) (lf 14027432077) (lf 13651140118578578866226) (lf 704547)) (node (lf 1433763) (lf 6376104027) (lf 141303419248833) (lf 125357211287616))) (node (node (lf 1188989884648439812) (lf 12685107355) (lf 127558852591782) (lf 3227993)) (node (lf 12282224791) (lf 55530505183301) (lf 69826572574823) (lf 15771762704)) (node (lf 123705863938193) (lf 14027448463) (lf 7986667575) (lf 17046683683)) (node (lf 15906218149) (lf 14832738461) (lf 3514795) (lf 16912449603))) (node (node (lf 15944059559941) (lf 68723570810909) (lf 136904835916005) (lf 3539303)) (node (lf 1286173) (lf 56630687883271) (lf 8855513644349823500462) (lf 131951865233436)) (node (lf 10773348923200854310916) (lf 62128917192721) (lf 139104127525053) (lf 17047027838)) (node (lf 16040583343) (lf 140202833862863) (lf 3490079) (lf 1925206))) (node (node (lf 113810124955783) (lf 69823216705591) (lf 9150666052579048063144) (lf 3252619)) (node (lf 86441664369572614550798358) (lf 1044949476249747592) (lf 132507057856689) (lf 15771877406)) (node (lf 127005338427527) (lf 8855378520966094717072) (lf 140754602934462) (lf 12214362166)) (node (lf 3557187603) (lf 1153045214564942032) (lf 3391797) (lf 136354743648356))))) (node (node (node (node (node (lf 1106053) (lf 136354877866086) (lf 1106053) (lf 1106053)) (lf 11363716799950764785700) (lf 1153045214430625952) (lf 3359031)) (node (lf 7674566190327676371080) (lf 96114251527134608856825886) (lf 893035) (lf 3473785)) (node (lf 122606218043535) (lf 15705161932) (lf 9445818464107209818288) (lf 1376291)) (node (lf 11342766217) (lf 14765555860) (lf 141304359002337) (lf 126456051843126))) (node (node (lf 2617434119) (lf 1499305) (lf 129757741613220) (lf 3195211)) (node (lf 10537312389) (lf 1441187619047702576) (lf 139104396091621) (lf 3539327)) (node (lf 10805829789) (lf 14832738445) (lf 8389566517) (lf 15302156388)) (node (lf 1053944579064430754) (lf 53332555702301) (lf 3162371) (lf 136352327729216))) (node (node (lf 13490004103) (lf 68723839311931) (lf 57731273498697) (lf 3318163)) (node (lf 1319061) (lf 15369576645) (lf 69826438291535) (lf 11275567132)) (node (lf 8265006124671624773776) (lf 14966972559) (lf 8523849851) (lf 1376323)) (node (lf 7449485359) (lf 69825498701915) (lf 3457297) (lf 126457259802696))) (node (node (lf 112710479126669) (lf 7084401006900703232156) (lf 132506789404841) (lf 3162479)) (node (lf 85835946946058649289785356) (lf 127007486173319) (lf 62129856913457) (lf 11275583518)) (node (lf 125906229436549) (lf 123709085573265) (lf 1153060608667254972) (lf 12080300084)) (node (lf 35737416605713) (lf 139653010940062) (lf 3309861) (lf 125359358771296)))) (node (node (node (node (lf 1089541) (lf 16108052592) (lf 1089541) (lf 1089541)) (lf 103366241058964) (lf 59930162520101) (lf 3522871)) (node (lf 7674638256168252833928) (lf 140200551866551) (lf 1941739) (lf 3375485)) (node (lf 8191210140627843072142) (lf 6241755205) (lf 958515) (lf 12214255651)) (node (lf 385069) (lf 12618104422856248573974) (lf 141304358772929) (lf 136351656640566))) (node (node (lf 11208302727) (lf 1482921) (lf 108203214782563847118798886) (lf 3391821)) (node (lf 47832446984211) (lf 1441187618913386528) (lf 139104127590605) (lf 11275468816)) (node (lf 12953329823) (lf 7449747535) (lf 8121147479) (lf 1925283)) (node (lf 7315234853) (lf 15101305037) (lf 3260675) (lf 704579))) (node (node (lf 13490004101) (lf 35738221977645) (lf 66528037642341) (lf 3228003)) (node (lf 50029859676187) (lf 13758931077) (lf 140203907735783) (lf 10469531676)) (node (lf 417827) (lf 62128917192783) (lf 8523833403) (lf 15302197348)) (node (lf 4228243471) (lf 69825498701855) (lf 3277079) (lf 136352864600136))) (node (node (lf 43432789811215) (lf 69823350956091) (lf 136905372803301) (lf 3342703)) (node (lf 103914654638229) (lf 5436416069) (lf 13577312605488242360368) (lf 10603749406)) (node (lf 56628540203047) (lf 132506252353741) (lf 14093884496544902398014) (lf 12080472116)) (node (lf 97318390276241) (lf 6510338129) (lf 3162411) (lf 131956428636256)))) (node (node (node (node (lf 11074117765) (lf 16913358972) (lf 11074117765) (lf 11074117765)) (lf 11437512784544503578646) (lf 107598678076773038304280612) (lf 3440961)) (node (lf 1220629) (lf 140200551833759) (lf 62129722662989) (lf 3473789)) (node (lf 53328528793629) (lf 14027432133) (lf 1007715) (lf 1335363)) (node (lf 1417379) (lf 8120967241) (lf 141304224686273) (lf 109964048269376))) (node (node (lf 13355901063) (lf 2039977) (lf 130857454854342) (lf 3539287)) (node (lf 47832446984199) (lf 581699) (lf 9298240007368015970476) (lf 9664380944)) (node (lf 10805813393) (lf 14027448519) (lf 8523800631) (lf 16644333688)) (node (lf 15906250925) (lf 123709890863261) (lf 3350935) (lf 1925187))) (node (node (lf 110512261177481) (lf 68723839311917) (lf 13282196226605860044872) (lf 3359079)) (node (lf 10604478619) (lf 56630687899719) (lf 132507191861423) (lf 125354795368476)) (node (lf 1351717) (lf 62127843418129) (lf 14020088513050675216444) (lf 16107503728)) (node (lf 11879702671) (lf 52232641437727) (lf 3490077) (lf 15301640278))) (node (node (lf 96217938927759) (lf 69823350956079) (lf 128108474212521) (lf 3539313)) (node (lf 8117414155484147122316) (lf 936859236700815496) (lf 132507192107217) (lf 125354929586206)) (node (lf 96218610196615) (lf 132505178546321) (lf 141304358756543) (lf 138550545711156)) (node (lf 8855301943827497320616) (lf 141302345490653) (lf 3326251) (lf 126459138850916)))) (node (node (node (node (lf 7231862348606289805445) (lf 139654083887216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 104465886920854) (lf 129757943210180) (lf 3547567)) (node (lf 10537312389) (lf 9371810785588751548574) (lf 68726792429645) (lf 3383707)) (node (lf 35736342732817) (lf 14832738501) (lf 8389599349) (lf 1335382)) (node (lf 1532079) (lf 1810525) (lf 9482770506747171700928) (lf 126456722931776))) (node (node (lf 9731907719) (lf 12819325083) (lf 130857387475110) (lf 3277145)) (node (lf 12282159239) (lf 11953832472922519257092) (lf 62129856897103) (lf 131951059927056)) (node (lf 123708011454621) (lf 14966972615) (lf 2039929) (lf 17046986878)) (node (lf 15906349229) (lf 16980353181) (lf 3547567) (lf 17046683715))) (node (node (lf 42333143965709) (lf 139100906021045) (lf 128108608659657) (lf 3178857)) (node (lf 51129237069845) (lf 98530627489893313900199942) (lf 9372026984762365821102) (lf 136349911810076)) (node (lf 125905692598437) (lf 123709085573321) (lf 140754468831452) (lf 100067638165556)) (node (lf 16040452239) (lf 123710025097375) (lf 3522847) (lf 16107044950))) (node (node (lf 113811198828687) (lf 69823216705567) (lf 8855486620552901755048) (lf 3375481)) (node (lf 86441664369572614550798350) (lf 1044949476249731208) (lf 141303419314353) (lf 131951999451166)) (node (lf 127005875298439) (lf 1810629) (lf 1153061708313116862) (lf 109963377180726)) (node (lf 3959873587) (lf 1013431976714698912) (lf 3424565) (lf 138553766936676))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x209e08a82730551 0x20a63c083930f05 0xa14415c5470add 0xdc1a5482d8a6e) (w 0x76406d83df021e 0x320ecc19f03aa 0x20c6023882f809e 0x1942419c58f080d)) (q (w 0xc8c03446518d26 0x18c634f863080d3 0x20d6218851b0431 0x1a4241bc69f0c0d) (w 0x17840ae48398d26 0x20ee00285a70b52 0x36a41ec4bd0ad9 0x36e07980f9047a))) (q (q (w 0x18342b78519042d 0x18d42dd85bd0d46 0x1143ac45bb8c66 0x21061ef8306907f) (w 0x2d4421c1f9042d 0x211e34f869c908b 0x155c2b788498d1e 0x212e2a3853507b2)) (q (w 0x1d12426c0bb0019 0x1d12427c7a7046e 0x10b2116c22f045a 0x1a7c33f48518812) (w 0x8dc3a048538d3a 0x1a4c30a48558eea 0x216611a884e90af 0x189a42dc4a70abd)))) (q (q (q (w 0x8cc3ac485d8d1a 0xff2427c84f10b2 0x19e428e485986e6 0x8c43ac45c18b82) (w 0x160c2a24679845e 0x17fe34285fe90bf 0x107a430c8370bf5 0x89c3bd486388ee)) (q (w 0x8cc3a148658e8a 0x21964328867844a 0x17f2325c64d0c95 0x151c2b5486990ae) (w 0x19e633c885490d7 0x184a436c2750add 0x161c2b1486f8d3e 0x21ce22287e690e3))) (q (q (w 0x184a09cc1390d85 0x8dc3634875906e 0x29436448778dbe 0x1bb411986e690f3) (w 0x73c0e5821490f7 0x73e16083868397 0x101a43ec1270215 0x7e4105487f86e6)) (q (w 0x220e13582ac9103 0x816106850f0409 0x1dd2106c0a50e81 0x16cc2e8450f814a) (w 0x16f62de85d68b67 0x17463b082330e81 0x191c31545d7845a 0x22160c983010bea))))) (q (q (q (q (w 0x17da443c2410ac5 0x1a022fbc1930b6e 0x208a444c5fd0d26 0x49c064488b8a6a) (w 0x21e60508878911b 0x1d7a447c1270dcd 0x1d0a448c741044e 0x2246448822f0442)) (q (w 0x224e17d831705f9 0x3244ac6930bf9 0x89c3c448978e6e 0x8dc3c748998ea6) (w 0x8ac3a1489b844e 0x1d2411b87ce913b 0xa3e14781a6913f 0xab434ec86f0d39))) (q (q (w 0x228643482ae90df 0x228e3b481430ec1 0x229609d81270de9 0x185c453c6850d05) (w 0xab4455c5411153 0x4c41d88400915b 0x22c609d80c8915f 0x1d7232bc69f0cad)) (q (w 0x15342b748b3846e 0x17d62fa8192916b 0x101245bc3b110e1 0x1fc245cc13107c2) (w 0x140245dc74d046e 0xc7c18348bd8642 0xc7e2028407067e 0x22fe38f884d0de5)))) (q (q (q (w 0x1f02075c3a901d5 0x21d415448c185c2 0x23162ff86949187 0x155a463c6850d29) (w 0xea42ab48c5918a 0x232e1de81ce9193 0xb0417f8319070d 0x32466c3071062)) (q (w 0x233646688cf8146 0x322468c8690411 0x8dc3a548d380aa 0x235e424855491ab) (w 0x1a3c15483f30aad 0x854303869f0c26 0x181e2a382750a6e 0x85246cc6130551))) (q (q (w 0x236e29b82751186 0xaa442bc8570d21 0xe3c2df863691bb 0xb8446646378c1e) (w 0x233621a803902aa 0x181e12985270c0d 0x6040d088cd113d 0xe40aa822b046e)) (q (w 0x227e46a83910a7e 0x81a466c2c70849 0x149c12e83a9118a 0xc0442e8668918b) (w 0x1a1431948df8996 0x1a8c342860a8c67 0x23862b782150c17 0x142f9867d0b55)))))) (q (q (q (q (q (w 0x10940de84b691c7 0x98c0d348e5883e 0x1a442ab48e784be 0x7e410348e98b72) (w 0x23b628b841691d7 0x852477c4af083d 0x23ce29b88f183f2 0x9861308265034d)) (q (w 0x43c085823f0539 0xa762db85b484cb 0x23ca2dac64d0c69 0x151c2ab45b784ea) (w 0x23ce34785568c6b 0x23d63c284950f19 0xaa247bc8dd0aad 0x23ee10488f990d2))) (q (q (w 0x6de28481b70a01 0x12e2422c53d1089 0x155225cc501036e 0x12742aa48fd90ae) (w 0x2406272855491ff 0x16ae2d685ab0009 0x183a2d6c3110aa5 0x16fc302460f8b7e)) (q (w 0x238e47181928c0b 0x64a481c4930aa5 0x145c20a45f38be6 0x18a63148300920b) (w 0x19ca483c8570ab5 0x16fc33b46738cea 0x15ba2dfc61d09e2 0x169c00249098a32)))) (q (q (q (w 0x145410945a78b52 0xb4421242138436 0x16a646188f08437 0x230e10485190aad) (w 0x16e62dc85fd0d22 0xe1a2e9c68b0ba5 0xf2c3ae45fd85a2 0x146410446918e96)) (q (w 0x1a6430188c29217 0x14fc33c46998a4e 0x243602480869187 0x1d6a487c0530119) (w 0x9cc4784911846e 0x23e647c82069227 0x15522a9c4950aa5 0x191248ac49d04b6))) (q (q (w 0x2432322c30110ba 0x8f4134485d80c2 0x246607981b3122f 0x243a48dc25d0d99) (w 0x2184104490f83e6 0x10d621a8544923b 0x109448fc3210841 0x248e15d83869243)) (q (w 0x249628b839f082a 0x227c493c53f1175 0x10d621a88b30b16 0x15ba289c5130829) (w 0x140a494c3d904f2 0x15aa281c5090636 0x33c442492b897a 0x117421e40cd819a))))) (q (q (q (q (w 0x24b61f0857c819f 0x20b2497c34109bd 0x145c216482d87b2 0x24ce1b484069263) (w 0x1a143294935876a 0x24de1e184048ca7 0x24e63b888410dd1 0x33249dc3650809)) (q (w 0x12542aa406d80da 0x195633a8654819b 0x1a0a49ec39f070d 0x231e2ab8683918e) (w 0x10f249fc0d501e9 0xc6c20349418062 0xa7614e80049287 0x25163c680b50dfd))) (q (q (w 0x24a24a3c0730119 0x9e442549498a6a 0xa3e14a828e9097 0x15ca14ac44105fd) (w 0x252e25e82ab0d3a 0xbf24a6c409085d 0x1c060494f85ca 0x1a942da838e92a3)) (q (w 0x1a9625e84ea8b6b 0x13c230ec61f0c39 0x1024218495386b6 0xd2a4aac53905ae) (w 0x119417e495780f2 0x1a1432d495986e6 0x177e30f85de8cb7 0x222a342c8d71055)))) (q (q (q (w 0xb944ac488b8a5e 0x24a62a3892891af 0x21be494827910dd 0x256e0d382910af9) (w 0x257637c80b50f0d 0x1a24afc3d91055 0x124427040698032 0x137624884dc89c3)) (q (w 0x60a0c0c1550301 0x124426f418382aa 0x12d624784b489bf 0x5a225bc48f096d) (w 0x54c0b5416982a6 0x24be248892e82d7 0x128a252c4870949 0x5340b944a3890e))) (q (q (w 0x5d60a6817482e7 0xafa16fc2b705bd 0x122426642bf856a 0x132e24484ca899b) (w 0x572205c48b0815 0x148c440415d8296 0x4de09b885c9103 0x20f2223c44712a9)) (q (w 0x14ac2b7485d8a66 0x21b629b886c92ab 0x257a494c5351251 0x14dc2dd495f8a6a) (w 0x238629b88e08b77 0x21ba4a5c5331295 0x75c0ec486f8a6a 0x20ee0a5883a83b3))))))) (q (q (q (q (q (q (w 0x122d8c5b10009 0x172404a40058b5e 0x16be2f78192812b 0x74a0c9c5f10325) (w 0x189418041d38bf2 0x17be31383008b93 0xc022f8c62b0601 0x18bc18a43018c5a)) (q (w 0x102e327840a862b 0x176a28ec67b0a39 0x1a4c18a45db8d3e 0x1476349851c862b) (w 0x74a2e3c6750b8d 0x19342ee41d38cea 0x25632680948bbb 0x199a2ecc61f0bb1))) (q (q (w 0x1a2c2d745f98d16 0x172634585c88b5f 0x64a2f1c68d0bc5 0x1a342f741938d1a) (w 0x179633e85e48bdf 0x18f22f5c67d0bd5 0x19f4205461f8cfa 0x189633686608817)) (q (w 0x1712002c66d0009 0x191c2e645c58c8e 0x175632385d48b9b 0x16c2313c6470c81) (w 0x191c2f845b18c8e 0x18ae39783068be3 0x32316c72f0019 0x1c5c00641498292)))) (q (q (q (w 0x5460a8840a8c5f 0x32205c7090019 0x1c6c006463d8e4e 0x191e38a800c8c83) (w 0x32326c7330019 0x1c44006464f8e3e 0x199e391800c8cc3 0x32336c70d0019)) (q (w 0x134c18346758d5a 0x124c213467b8af2 0x19f61c3839f0ab6 0xa92345c8ab055d) (w 0xa96139884510ea 0x19ec346c3dd060d 0xec42af848f0956 0x1a4e13c88ac8cf7))) (q (q (w 0x3234fc04711ad 0xec41c386ad8592 0x94412986e08e23 0x7f40fd88e28e5f) (w 0x11c416382fe83fb 0x204c183496186e6 0xdcc16582fe92c7 0x2d410b496588e2)) (q (w 0x1494066496784e6 0x25a602c8960819b 0x85a4b5c1790879 0xa1441686a70c1e) (w 0x25b629780b503f2 0x25be254836f0a01 0x12d44b8c1bf0ac5 0x157c1c3832112e7))))) (q (q (q (q (w 0x21124bbc3b112eb 0x22241044979850a 0xaa2444c1f90a82 0x94434548a99152) (w 0x22a6454854092f7 0x28c205497d84f2 0x7ac24a895292ff 0xdcc23d82fc92a7)) (q (w 0x15f40ee829a9303 0xd4c18a49838af2 0x127c1d582bd00be 0x1dcc25e876c862b) (w 0x9e4139879286a7 0x1e340fc8966930b 0x22b60f588ac930f 0x1daa455c8ab104d))) (q (q (w 0x207a4c4c773089e 0x1e324c5c801089e 0x20024c6c785089e 0x1bc24c7c7d308a6) (w 0x1f124c8c6f708a6 0x1dfa4c9c44f08aa 0x20724cac78508a6 0x20124cbc7ff089e)) (q (w 0x1b224ccc445089e 0x157a4cdc25304b2 0x14843ff497392e6 0xd941fe499d8a3e) (w 0x148c3b5499f87ba 0x114c3e849a18a42 0x249406649a38ffe 0x19c432888390ab6)))) (q (q (q (w 0x19c62928953092a 0x1bc07e806d0201 0x944152406d8202 0x7e448e884480df) (w 0x2fc20542a584e6 0x24961288826923b 0x15b2450c8a1040d 0x6f425a49a58976)) (q (w 0xf1e1e388b4934f 0xd3e1a783550601 0x1aa45ac201042d 0xc942b149a98646) (w 0x26b628c82149357 0x26be030804b011d 0x10b24a3c043128d 0x15ba4d8c409097a))) (q (q (w 0x125420a427f84fe 0x12342aa88149367 0x151c06649b5890e 0xc8c00c82d2936f) (w 0x26ee2a585569373 0x71c2b6424d849a 0x198c25249bd838a 0x26f2252c4870b92)) (q (w 0x198e0e281c3135a 0x105a4d6c2970af9 0x91c4dd49bd8916 0xa60148430937f) (w 0x27060e381c31299 0xa24e1c6550d0d 0xc2c15f4029804e 0x27162048414857f)))))) (q (q (q (q (q (w 0x2552038c0710201 0x26f2080c26f0a9e 0x24142aa49bd890e 0x27262a7856c938f) (w 0x15824e5c4d30af1 0x1d404649cd895a 0x27462c28562939f 0x128e2f886650945)) (q (w 0x15c2332c7dd060d 0x1a742b8c5730a22 0x14644364573855a 0x274e41b8847042e) (w 0x2224eac8470add 0x258a081c08f0206 0x18d24ebc36106d6 0x197246ec27511ba))) (q (q (w 0x96447b49d98c1e 0x23f415448f78752 0x276e29b856c91fb 0xc1a4eec5830ac1) (w 0x20dc10b49df901e 0x14dc4e949e18c26 0x278e13983cf13a7 0xb161b682c505fd)) (q (w 0x95c24e8907055d 0x274e13a89d2920f 0x10f421b81db0301 0xb1602582c493cb) (w 0x27724f3c1dd09b9 0x134c25c49ab9356 0x12ac1dd855e93d3 0x27b62c4854493d7)))) (q (q (q (w 0xab24f7c33b09bd 0xac16f49c19382 0x9c40b782148057 0x5c410c42df8a76) (w 0x27ce18b896293e3 0x15a421b84350871 0x27d61298554886b 0x10124fbc0b702e9)) (q (w 0x27ee1ef89f986be 0xa824fec51d0d41 0xbaa14fc29f033e 0x2ec20542a1867e) (w 0x28062ca855e93ff 0xe1a501c3950e95 0x106c4b94a058762 0x282624a89c6940f))) (q (q (w 0x1d224a0c02f1281 0xe543a44a039406 0x28361c887489417 0x1d2a507c3930e95) (w 0x94c5044a118722 0xe443a64a098a52 0x285624984149427 0x285e3a7844f0ead)) (q (w 0x23a62a388e90d41 0x3250cc0310815 0x1242054a1b808e 0x12f42b84a1d8176) (w 0x1d242268750943f 0x284650887489443 0x1d44511c4490ead 0x289e22a8756944b))))) (q (q (q (q (w 0x227e21b889f0871 0x20aa514c45d083d 0x117444f4a2b8a6a 0x24aa517c751145b) (w 0x14944d9492b8a66 0xec42b349b38812 0x28c60d980848acf 0x852519c3730809)) (q (w 0x19fa51ac14d029e 0x8dc3a34a37906e 0xf642dd838e9473 0x2406480856c9477) (w 0x1854350868f054e 0x7e4129851d0b82 0x28f613a85470572 0x2d449483d90b69))) (q (q (w 0x10022dac53d056e 0x13542bf4a3f8262 0x2906051862e89ab 0xe1a521c2330e8d) (w 0x1052522c0a70592 0x148422785411386 0x3e215ac2b9056a 0xad24e1c061013e)) (q (w 0x170446c42b5892a 0x16343df854704ea 0xae41ff83fd0222 0x1d1a46cc25303f2) (w 0xe4c3d74a47845e 0x292e17084369493 0x133c2bc4a4d89b2 0x94c2e088f2949f)))) (q (q (q (w 0x1ec2479c2b903f2 0x4c406b4a519492 0xadc51d4a538276 0x73c3d64a3b816a) (w 0xe543d64a55872a 0xe1c164862e94af 0x29063d78a571482 0x134c52bc3dd0afd)) (q (w 0x296e1b2830694b3 0x35a52ec7b70632 0x297e2c688b90766 0x23cc530ca470ec5) (w 0xec43de851f0a8e 0x297c3df8531073e 0x1e545288a4114ba 0x59c11c48f38efa))) (q (q (w 0x66425b842702c2 0x297631780d905a2 0x1eca52fc3950f5d 0xecc3de82b514ba) (w 0x290429f83b1075e 0x1ee43be853114a2 0x1a042a048f391e6 0x29762a3851d1483)) (q (w 0x19f2531c1bd02d1 0x290c4794a65858e 0x296e1b78a5a91e7 0x299e2ce82b50f71) (w 0x29a626983e30afd 0x1eea535c3bf0ac9 0x23ce4798a6d9472 0x27b2537c12d11a5)))))))) (q (q (q (q (q (q (q (w 0x160c2be49ed88f2 0x29ce234854494e3 0xaa253ac1f3011d 0x1edc52d4a7793c2) (w 0x29e62a3886c94b7 0x2d4422853d0c6d 0xf8437787af04e6 0x29e253dc3c3056e)) (q (w 0x1efc29b854713fa 0x7e415c83c314f6 0x118c2a24a7d8a4e 0x2a0622e854494ff) (w 0x2a0e1a6839f07fd 0xab2542c3af070d 0x1832543c273023a 0xce41834a898bba))) (q (q (w 0x28f62938a3c9517 0x1512546c12b0801 0x2a3e2af8a050836 0x2a4652980bb021d) (w 0x29e2549c2c7083d 0x149c1044a958796 0x9441044a9783f2 0xace15980c89533)) (q (w 0x1d1a54dc36105fd 0x29243dd4a9d808a 0x8f406c4a499472 0x2a7e1d8823d8ac6) (w 0x67c18383df04c9 0x32406c82cd005a 0x1ecc3b180a5140a 0x1eec3db85210a46)))) (q (q (q (w 0x29243d881311472 0xbea550c8f30176 0x1ecc3da82c705ca 0x2224220844f0892) (w 0x25c052876304a2 0xe543d680470192 0x1bbc09880bb1542 0x1efc3dc82751476)) (q (w 0xa8c54f85870b2a 0x28e43dd853111e6 0x29243d886cf0efa 0x1e542cc823c953f) (w 0x29243d883b1153e 0xb940bd843c847b 0x10041908a8a953f 0x322545c55f080e))) (q (q (w 0x28ec37780bb153a 0x161c3ca87bf04ea 0x2845028a8b0b32 0x14c447987b70276) (w 0xee43be8a390f76 0x8f652487b1047a 0x28ee07e8a89042d 0x2a262cc81430801)) (q (w 0x259a11ec23d0f5d 0x1bbc367882710ea 0x224a545c1310276 0x1efc2a0868d0882) (w 0x1bbc31885b50cfe 0x2ac01b80bb071e 0x147c29887b7056e 0x3222dac3c3008e))))) (q (q (q (q (w 0x29f43b185b5014a 0x224c18345b5808e 0x1104548803300fa 0x3644cd8889047e) (w 0x294050876301ae 0x147c29887b7012e 0x294c3d785b5008e 0x78c220818c81af)) (q (w 0x81c153854102ae 0x20dc44a86130cfe 0x94c42282390c12 0x147c298820303f2) (w 0x1bbc53082730546 0x35c06480350176 0x1ef452980470f5e 0x29243d8823d0f76))) (q (q (w 0x35e3be88f31472 0x1eb211ec1f90411 0x1eec06b85b594be 0xda41ff40d79472) (w 0x35c521879491e7 0x290e163838681af 0x1edc1834a49814a 0x297e33f854094a7)) (q (w 0x2592530c0591301 0x70425b4965809e 0x2a461ef83fe94fb 0x15fa54ec275054d) (w 0x19f2550c3390676 0x20e4103815706fe 0x25c34486810c0a 0x148c0fc88890a82)))) (q (q (q (w 0x1ecc1d986cf04ba 0x14c41d887bd056a 0xb1c17082f486ff 0x115422487ad0f6a) (w 0xad43d9837f0882 0x294c1d887bd0a62 0x25a43a34aa3875e 0xb843da84450f66)) (q (w 0xbf402c874692d3 0x11041d78a5312d2 0xae452e49698b6a 0x1bbc455879494bb) (w 0xf7420288b90286 0x25a452e87bf0b1a 0x1b3c12e8aa30f72 0xecc1d787bd14a6))) (q (q (w 0x148c0fc85310762 0x1eb422a837e92d3 0x294c52d835f0f72 0x16d21bfc9690632) (w 0x2a2c3d745b586be 0x50c367879504a2 0x1d8c0fc85310276 0x1d8c1bf85b507fe)) (q (w 0x2d431b89788b6b 0x1bbc3df87af12d3 0x16d41e183df07ba 0x16d63b18531056e) (w 0xade29882b712d1 0x42412882b10f29 0xbdc22080331112 0x18bc02380bb05fe)))))) (q (q (q (q (q (w 0x28c05084070d9e 0x29541b482c1012e 0x14c406b813114a6 0x16d43b1837f0a46) (w 0xe543d6877d148e 0x163c0a1893281af 0x1efc53d879514a6 0x1eb406b86ef056e)) (q (w 0x16d43b1837f072a 0x1ebc1e1877d148e 0x42618d855e81af 0x23641fe8a670f29) (w 0x14c415a87b906de 0xa5444442b18a46 0x1eb412e8369008e 0x2841ca800d0d9e))) (q (q (w 0xe1c04b87af0146 0x294c15887b3059a 0xdfc2da80d70e2e 0x14c452387630a46) (w 0x94454542958efa 0x2a241ff86cf0f2a 0x29543d683690142 0xdfc0fc8531072a)) (q (w 0xa543de8a530f5e 0x291c3b185b501ae 0x4c41f440d78efa 0xac629b8a3c852b) (w 0x23fa06bc0d714d9 0x4ac1ff42b584ae 0x7e413a8216856f 0x16d61b0850886ff)))) (q (q (q (w 0xaa2317c2e105f9 0x35c52846cf8246 0x1d1a06bca390f76 0x107a377c0d7044e) (w 0xbfa3b1c42514c6 0x16142af477d86e6 0x16417f4795894e 0x1ebe2c3855e8f5b)) (q (w 0xf744e547b38762 0x6ee0dd81688f73 0xbda3dec2530551 0xd944f447bf8096) (w 0x238a46cc58d0606 0xb7c10c826d0122 0xc417548e3842a 0x23fe17a82ff0682))) (q (q (w 0x10b421881cd02e5 0x255e1b189568863 0x25a6092811d0d55 0x24b211fc23f01b1) (w 0xda4183492d8b0e 0x115440249cb86be 0xa3c2bd49e9889a 0x6fc11d81a69473)) (q (w 0x82251ec5630abe 0x2ec44641fd83fa 0x8fe11f810a911b 0x23262a3825d1191) (w 0x156a523c25b0aad 0xd2426e4a51835e 0x29441034a5383be 0x294641c889504b6))))) (q (q (q (q (w 0x32252ac2370e0d 0x4541544a5b8222 0x298e1b9850494bb 0x232481c39f1205) (w 0x297a533c3790282 0xf844574a5f906e 0x29ee267857a94db 0x1c1a544c22f0e0d)) (q (w 0x94c3898a8b8466 0x81a551ca890e16 0x52c544870b0a4e 0x2a8e551814f112a) (w 0x16d2552c34105d1 0x8a438345b589a6 0x113c39242298e6a 0x2604392c2c70e62))) (q (q (w 0x28c0a4803305f6 0xf8402c810f0192 0x110439087190262 0x8e42a08393072a) (w 0x16dc39e8a550e6a 0x2a2438585270e26 0x2ac51a826b0d02 0x1c3c10c80b50dca)) (q (w 0x53c0a68aa30c12 0x89c38341499516 0x107a0a4c1490e0f 0x133c21a47318636) (w 0xca40e084b49303 0xe4c5368720946b 0x52439c85b70e7a 0x2a243858a550e6a)))) (q (q (q (w 0x53410c80b50dca 0x4244204a6d829e 0x1cac1d884070802 0x21061c987208e57) (w 0x29b4389812f0e56 0x53410c80b50dca 0x1cd40a48739029e 0x166442046e594aa)) (q (w 0x295439a81490e72 0x29b602c80c88e57 0x16dc39e85871081 0x534372872b0e26) (w 0x295439a81490e72 0x28120a6ca890e16 0x1c8438c85950e4a 0x1ce42a08393072a))) (q (q (w 0x295439a85230292 0x158a372ca890e16 0x1b9442087138762 0x220410380970482) (w 0x182441b88950cfe 0x1ce40a5814f029a 0x295439a85230292 0x101a0a4ca890e16)) (q (w 0x9e4154414b8672 0x524383870e829b 0x14bc114870e8293 0x26020a4c1490a7a) (w 0x52438e414f88c6 0x54615c81508293 0x29ea114c32914f9 0x16344cf46e58b0a))))))) (q (q (q (q (q (q (w 0x42618c81088e0f 0x259a385c4431361 0x454037470f8a7a 0x1c66228895280df) (w 0x232238ec30511b1 0x163433d47218a4e 0x1c9629888888cf7 0x198a395c12311ed)) (q (w 0x148c4bd46638a6e 0x1ce6295897c8e6b 0x1a4a39ec5311155 0x14944e346938a56) (w 0x22260f489069083 0x26aa385c5330e15 0x148c39248ab8b06 0x232651a80f88e4b))) (q (q (w 0x15e246cc15b0415 0xb5c21648f78b0e 0x254e3fc8306920f 0x14f422389d90431) (w 0x2bc1008218888f 0x1fec22987cc92cf 0x14c43c0497b9326 0x14f43f0497d8a5e)) (q (w 0x3324bec97d0f1e 0x2ec333498191da 0x267e1cb87c09327 0x48436149ab8726) (w 0x46c35441218d56 0x181a08bc121022e 0x52c200411b83f2 0x52e2c185788243)))) (q (q (q (w 0x181e0e181cd09dd 0x7e4354c9e1054d 0x2e24d8c2750a6e 0x85610b8215004e) (w 0x2212429c8530a81 0x106420b83110932 0x2d410943118292 0xb243df4419850a)) (q (w 0x15341e8856a8f7f 0x15ae4c285ba8a9b 0x5241e883d51109 0xdc41b38306930b) (w 0x27662c389ac938f 0x122d3c1490b4d 0x52414e40058292 0x16ae0a485aa853b))) (q (q (w 0x17d22d8c1490b61 0x52403645f58292 0x17de0a485f680db 0x16ba2f9c1490be5) (w 0x5240c945af8292 0x22160a488848327 0x7f2471c14911c5 0x145448441498292)) (q (w 0x13c4189888483fb 0x1ff41ac815907ea 0x201c23684610f9e 0x12244a584c50986) (w 0x192c30c86730882 0xfd2261c2ab0c36 0xaf41a884150626 0x131c2648159110a))))) (q (q (q (q (w 0x11cc40387cf0ffa 0x130c40d846708f6 0x185430d86510c96 0xaf622084890556) (w 0x23ea261c2c905f5 0x15bc28581fd023a 0x1f82263c279079e 0x108228ac7cf0722)) (q (w 0x1ff425e881b094e 0x6ac0ac8175057a 0x16ac2d885f30bda 0x16dc04880b1039a) (w 0x1224410889b13a6 0x142c1e3882b0ae2 0xf3c2b7854f0a2e 0x184c41b801102ae))) (q (q (w 0x47413c84c70552 0x17b40ba42bd8dde 0x73421589098b62 0x274c2db80910162) (w 0x20a2215c837079e 0x11143c34829844e 0xfac414494b8f0a 0x1bbc15e85410856)) (q (w 0xf3c2b7850b0ae2 0x185c45386130022 0x47413c84c70552 0x3fc012829c857b) (w 0x26c06f809901fa 0xaf42ff82068857 0xf3c0fe856f0a16 0x185c15442bd84f2)))) (q (q (q (w 0xaf613c811d057a 0xaf42ffca0f0eb1 0x20a62d885f4857b 0xe6422c86250c7d) (w 0xe6430f862893c3 0x1d3a1aac35906aa 0x22721acc237145e 0x24c07e4a2f846e)) (q (w 0x174c2e540938122 0x28ba068c09d01a2 0x116421840fd93c6 0x12242f984cb02b2) (w 0x17840ae44318cd6 0x115e22b841488b3 0x10c40c784c908b2 0xafc1a78629061a))) (q (q (w 0x197c3108489065e 0xcd619a80fe857f 0xfd41d380df0c52 0x16c414e85ed057e) (w 0xe441c680b30b56 0x15c424481fd0e1e 0x153c28b850b078e 0x24c2e5809d0ade)) (q (w 0x4413c83cf023a 0x10ac19a8300857f 0xcd624483a701be 0x63c252841506b1) (w 0x16ac33480290996 0xd4417786290bde 0xfd4197835505e2 0x27415f8399066a)))))) (q (q (q (q (q (w 0x122425d85cb0c72 0x4429f85170a16 0x15c441583c70ade 0x9e41e7811d0126) (w 0x132422b815c857f 0x2784014418f831e 0x63c2f984cb02b2 0x18fc30f85e30c4a)) (q (w 0xd4418583990c76 0xcbc1aa85c9061a 0x3fc06880df07ea 0x17e42d380b3004a) (w 0x142c24480fd057e 0x195c008853f0a2e 0x176c41b811d0126 0x15bc2a78571078e))) (q (q (w 0x192c3778279079e 0x184c30a861b0ca2 0x131c13c811d0552 0x7f408e88f9057a) (w 0x9e41e7856f0a16 0x24e44d8758804b 0x9429585371135 0x14ac29b8093113a)) (q (w 0x18741544025804a 0x47413c80250d4e 0x6f40d88504804b 0x17cc2f581728167) (w 0x37e3f6830681a3 0x3f60e081bf01f1 0x3fe2e486430759 0x81c10480111075)))) (q (q (q (w 0x6540cf826682e7 0xf241e28628831f 0xaf614785808363 0x9cc10b8875104d) (w 0xb240518386857f 0xbc622f8a9285df 0x10da185c45b0871 0x20f2186c4390072)) (q (w 0x123c549432f8a8e 0x151c4638540866b 0xd461ca87ca869f 0x1b6a1aac4770669) (w 0x10821acc81714d6 0x25c392438d82ae 0xe9e11987548733 0x66c232846d03ed))) (q (q (w 0x1f721d6c3a70342 0xeb61d687cb072a 0xeb40c2c1850871 0xeb640987550922) (w 0xeb4248846b0309 0x166c1bc8500830b 0x7dc231889f0fda 0x66c1d6818503ea)) (q (w 0xe9c24781a10922 0x686247855e830b 0x904128825306b1 0x15c17f41f5891e) (w 0xe5402c87ca86b3 0xbac261862c875b 0x25c37e80c90176 0x89c3c5872504e6))))) (q (q (q (q (w 0x1a24088861d054e 0x1fe422285410d16 0xeb43e581f5066a 0x78c18287dd072a) (w 0x148c0c288030a5a 0xe9c3d1822f0ee2 0x61411b8812830b 0xc1643482a6830b)) (q (w 0x1d520c2c1850ea9 0x15020c2c1850316 0x9ac2bd43358a42 0x17dc33743ad8922) (w 0xf3e11b8754878f 0x5ca215c5470aa9 0x82410b84318122 0xad4066817103f2))) (q (q (w 0x151c29382530b6e 0x20e435386050c1e 0xcbe13a832f0d42 0x221222bc0530d79) (w 0x24f2235c499092e 0x14cc19744998576 0x12960ab8426865f 0x130e00880911051)) (q (w 0x1552263c37507fd 0x6822e4c54b0496 0x151c49541a18762 0x14ac429882a8ba7) (w 0x7a415345db8a3e 0x64c2f445e384ae 0x17de26285ed82ea 0x17e613b826f0be9)))) (q (q (q (w 0x187e25e893110b9 0x188635e811f0551 0x682312c22f0ea9 0x89c3aa46398b2a) (w 0x18e631c88168c77 0x1bf435e81eb0d25 0x148c08881310282 0xf3c40986250ee2)) (q (w 0x7ac22b80c88c7f 0x18743928a9d012e 0x183c13a82170156 0x14ac29185410d12) (w 0x7d40fc83cf1026 0x1dc431c880f0c7e 0x1e2c3aa87ed0c4a 0x15c20fac7a30c76))) (q (q (w 0x541c344578bee 0xe7407080fe8bef 0x1c942b682a90666 0x18ec3c5827514f2) (w 0x94c2aa86350626 0x20e442381f50a8e 0x1a24340867f0c3a 0x1edc24287a30a82)) (q (w 0x18943b885230a56 0x17f20fac3cf1026 0xfc44640a7814e 0x64034862d0c73) (w 0xecc050838701f2 0xe9c0fa462d8336 0x6862c381a083eb 0x1bf436d8259104d))))))))) (q (q (q (q (q (q (q (q (w 0x13c231fc1310276 0x6bc52881ab1506 0x17cc2a580cc8c87 0x1edc242864302e6) (w 0x204c29182071072 0x70c01385ab079e 0x1edc15388f1042e 0x1a1c339860f0d02)) (q (w 0x81c008861d0c7e 0x7e42a086890c0a 0x204c12987250a46 0x9ac2c04485879e) (w 0x1bf41f08491090a 0x1504344860f0e1e 0x14bc29181a1102e 0x12160fc83cf1026))) (q (q (w 0x141c1bc83ad0c41 0x264242880f0b1a 0x1c3c37e862d0db6 0x1a2430e860f0c7e) (w 0x9a412985410e4a 0x1e2c0fc81a1102e 0x12440cd87a30c76 0x1fb40c2848f034a)) (q (w 0x148c29781f51032 0xf3c40986250ee2 0x298a0cdc7dd074e 0x1fb40c2848f0922) (w 0x1f2a0c2c19b0882 0x113c22a87f906aa 0x66c3aa83cf1026 0x203c0c283508337)))) (q (q (q (w 0x1f741e788130336 0x66e05b85aa830b 0x10ba0d0c26d0be5 0x204a0d2c1c903a2) (w 0x6160c283cf0726 0x1610a80050b9d 0x27620c2c1850fb9 0x184414341d187c2)) (q (w 0x8562a5855483eb 0x812143c1eb09e1 0xbd21a8c24f02b2 0x8521aac46506e6) (w 0x5043554215848e 0x153c13f43a78262 0xeb6262857084ff 0x10da1e7c0730075))) (q (q (w 0x21fa242c45b099e 0x1c54147448f8276 0xa2610f81850512 0x20607280e10101) (w 0x12462c385850fdd 0x1b0a1dcc3b9091d 0x165c3cd448f8262 0x5c0dd45978b2a)) (q (w 0x17020ddc427002f 0x2bc04a45cf83f6 0xc2e267830a812b 0x107a308c11f0d15) (w 0x2bc45a462188b6 0x18b625881688c4b 0xc7a0d3c185034d 0x614130431f830a))))) (q (q (q (q (w 0x18ee0c288e484c3 0xa3a25cc1850971 0x614473428f830a 0x190e0c2895a8c7f) (w 0x1a32183c185060d 0x61451e465f830a 0x19be0c28a388cd7 0x271a346c1851395)) (q (w 0x61415e4693830a 0xaf613885f4830b 0x1df2355c46d05e9 0x4e235ec05908f6) (w 0xa6426a412f825e 0x135614c81a68273 0x2ec03e823f021d 0x1b6e129855a847f))) (q (q (w 0xa9a37ec519040d 0x1d5610381730356 0x1dc6121824f0be9 0x155a3c5c2590d8d) (w 0xde453a47a38dfa 0x123c36a47b78282 0x223c363448f914a 0x1f76027840a8f97)) (q (w 0x1fb60f681f1034d 0x1bb23fcc47b031a 0x1b32097c12f024e 0x1d22401c1430276) (w 0x69a407c6af098e 0x15e2146c293051a 0xa4e175833f0682 0x15f42bd834507c9)))) (q (q (q (w 0x5dc03d803a87cb 0x204e0f1888280f7 0x142240bc3e301bd 0x81a40cc37308f6) (w 0x234a41dc24f02b2 0x1b1c3a486af0276 0x98449f81a6907b 0x220e0f5873490d3)) (q (w 0x1bd2447c1c902e9 0x1ce4373489b9326 0x1316262856c916b 0x81a42ec51710b9) (w 0x24bc21c48c7835e 0x23962c1856291a7 0x258a473c0bb112d 0x258a495c36706e2))) (q (q (w 0xc6c201493187be 0x161c1f089730abe 0x24fe02288968807 0x43a4adc59510b5) (w 0x18c41c741d583aa 0x154e48285528c63 0xc6c203829507f9 0x24164b9855f0606)) (q (w 0x16aa4c9c61d0ced 0x5bc21749c782e2 0x12844c244c18982 0x27660e6856c9397) (w 0x15124f0c1e50559 0x136447b49e38b16 0x12a4161842291ef 0x28f61ee89629473)))))) (q (q (q (q (q (w 0x1fb252ac3e312c5 0xcdc1754a638522 0x1c2a53ac2fb05fe 0x13641744a7b85ae) (w 0x2a0e529858094fb 0x18143aa4a89821e 0x5b410c4a8b8c3a 0xd0e1a182f69527)) (q (w 0xdcc530831f0d79 0x2a8e1b28962863f 0x2a9e31a88491529 0x2a32554c36f080d) (w 0x5c44144aab87c2 0x24be497896a955b 0xab2277c35d09dd 0x2a7a4b5c12503d6))) (q (q (w 0x1e40464aaf88ee 0x82c127815c9563 0x19cc2784ab38412 0xed61da8962956b) (w 0x2ade3f889350f9d 0x287a15ec26d0579 0x12c42b04ab984f2 0x2aee05d86468ac3)) (q (w 0xba255ec2e10879 0xd142be4abf8066 0x2a944f24ac18af6 0x2b0e23a8544954b) (w 0xa6431f85610c85 0x14e448345618afa 0x241e268843a8c87 0x1092562c1350dcd)))) (q (q (q (w 0x206a316c41f0c5a 0x1f9a228c7fd08a2 0xbda563c7ef089e 0x234c21e4ac98682) (w 0x2b2e222875091a7 0x1fee3fd84490fed 0x23ba483c2e1120d 0xa440d348ef8586)) (q (w 0x292e2688a4a959b 0xaa4567c69d03f9 0x1352568c27511b6 0x211c43644d58522) (w 0x137626e857a90db 0x250e2af894312e5 0x23c04381d703ed 0x7de40b89ac83af))) (q (q (w 0x296a40bc5f10bf1 0xc6c4b949ad8156 0x137656084dc94b7 0x157a133c23b04cd) (w 0x2b3c47d4a5b94b6 0x9d41828208959f 0xb9c21e430583f2 0x26a600c89a895a7)) (q (w 0x28e2097c0dd025d 0x11944834a3988e2 0x1ee62c387b8920f 0x259a29ac5350a99) (w 0x14ac435454d8a7a 0xee62ca83b892cf 0x131a312c53d0c49 0x14c3db4ad58282))))) (q (q (q (q (w 0xdfe29b837e8f6f 0x292a11ec5230479 0x149c5234a4b88ca 0x236629488d8948f) (w 0x2452352c4490d49 0x80404a49158a4e 0x806294883a812b 0x1b6a41dc52713e9)) (q (w 0x14ec26046db8a4e 0x7460e881f68983 0x11aa0fbc52714a1 0x8442b5446b890e) (w 0x1b6089806c8ad7 0x238a089c9bd0621 0x15a42b543118a76 0x15862b089828ad7))) (q (q (w 0x10da471c13113f5 0xd9c1834983866e 0x9861308562937b 0x135e1b084d70a11) (w 0x2ae2284c9e30eb9 0x23fc28049f587b2 0x211430589f491ff 0x298c2bf460b84ea)) (q (w 0x9824fdc4d30b6a 0xcf426f42618272 0xec03d82fd0876 0xbf203dc2e502f6) (w 0x13644ab4a51808e 0xf1c266495787c6 0x133608c86c0878f 0x27e2531c12112c5)))) (q (q (q (w 0x298c1da89f987ba 0x1fc42c387cf156e 0x298e56782a8876b 0x3222b0c5830ac1) (w 0x8ec14d4ab78092 0x99211dc18f09ba 0x164453f41d583aa 0x122c4fe856c84cb)) (q (w 0xdfa245c48d0912 0x2b2c3a74ab98c1e 0x289e51387489597 0x1d0a548c35f1521) (w 0xb940064acf84ea 0x2004222880a95af 0x1dac222876c95b3 0x21ce43987e895b7))) (q (q (w 0x158a56ec131063d 0x11143944adf8c7e 0x11143e34ae18e4e 0x11343fb4ae388a6) (w 0x10e2571cae30f8a 0x55439f8ae5899e 0x1fee4cc87fa95cf 0x266636b844f0db9)) (q (w 0x1c9e399844f0e4d 0x2ba63b984490ed9 0x6460c8824302e5 0x1f32575c0ab06fd) (w 0x11243e34aed80b2 0x56c0a44aef8f9a 0x5262948351040a 0x2334316801b1409))))))) (q (q (q (q (q (q (w 0xffa1a8c45f058e 0xeec183462d86ce 0x2bce02183ce95e3 0xb4410d801b070d) (w 0x25c64b8855e8037 0x2bce0bf82e515e5 0x2bd62ca85850fe9 0x43a57bc2770989)) (q (w 0x117c4664af980f2 0x6bc0d584f095f7 0x2bf61dd896289e3 0x10e257fc1610435) (w 0x5e60bc819d125e 0x67612282550be9 0xf3a497c4ab1401 0x7ec10440418082))) (q (q (w 0xb1c1ba82fe9603 0x2c161c987689607 0x2c1e12781e90609 0x2dc1c5810108ad) (w 0x115e13a837f0b6e 0x27de1bf89f70b6d 0xc1a584c3bf12e9 0x18ac0064b0b859a)) (q (w 0xb8417282c90582 0x2c3623482fd05fe 0x10f44a081550019 0x2c341c3801505e6) (w 0x290c58442f388d2 0x540434b09877e 0x79448440158032 0xdfc54e85b7016e)))) (q (q (q (w 0x27da586c60f0c3a 0x2722f5c5f30bd6 0x172e37785a70b96 0xffa4fbc51915ed) (w 0x1a4c183890d068e 0x24361c382cf0032 0x1d5c57bc1eb0d5d 0x4440a08735161f)) (q (w 0x2c4e04c85b09623 0xb9c21f83490075 0x2c5e1088890962b 0x21a58cc2510479) (w 0x11b403d4b1b80e6 0x1b7458c878c963b 0xe9c441848e9633 0xe9e09881110dfe))) (q (q (w 0x324441c04d127d 0x2c7e119840a927f 0x28411e82510da9 0x26c5864b21812e) (w 0x2bc3028251047a 0x2c32591c60f06fe 0x148c11e82070022 0xdfc057860503f2)) (q (w 0xefc4438b0d8c1e 0xa8c2d18b230daa 0x1fc43f786ef0852 0xdbc1834b258fea) (w 0x16541d884070242 0x236604d88d8964f 0x12b625681b30a0d 0x141e3bd82510d95))))) (q (q (q (q (w 0xa6a256c3390959 0x19aa0ccc1950332 0x11e42a242998532 0x1b2e0a18b268537) (w 0xf92594c3950f85 0x27ac39181d1051e 0x19bc256857883a3 0xf8c09c44ad89a6)) (q (w 0x19be33d875c8273 0x2cae33d82210f25 0x135e3e1847b09ad 0x67c3fc81770019) (w 0x3ec1f2417780b2 0x1bd453480de833f 0x5ac0bb866b033e 0x1c8c1ca87c305de))) (q (q (w 0x37a0b5c97113d6 0x2b7c0f6839509ae 0x5ae4f5872302d6 0x1c8c0e884ad1399) (w 0x1641b082fc82ef 0x114c43987c305c2 0x1bd20cfc7e70882 0x78c19f806f13f6)) (q (w 0x1641b085b505fa 0x1e0c1ca87c308f6 0x1e6c391876902ee 0x1b5406f822f0fea) (w 0x1fd44f5816b077e 0x5de1dd80de82d7 0x7462af84ab060d 0x1e4a1f2c9eb060d)))) (q (q (q (w 0xe543e944ad844e 0x16d61ca879689af 0x1fe61d8870709ad 0x1fe442c833f14c1) (w 0x18dc1bf47f98762 0x8cc3cd4637816a 0x20ca4e6c74d0f37 0x2944ba49fb8286)) (q (w 0x12bc1834b2d8762 0x24161d88904965f 0x15e2598c1430241 0x2cce1ee83fd0676) (w 0x136c0be82e7087d 0xb9e4f48aee82fb 0x101a21fc3b11661 0x296c4ba84db818e))) (q (q (w 0x1b2c3cf49e98762 0x1d7431b86e695df 0x1d2416b87410a7a 0x1ee41fe83c30ea2) (w 0x2c9c09881d106ca 0x296a132c2650762 0xec454746378762 0x1d2422587508f73)) (q (w 0x63c26e4a8f8eae 0x21c44b880ef04ce 0xf7c2024b358762 0xf7447b4b3786ca) (w 0x29a409c8acc91ef 0x2b361c98b288273 0x322594c3e3060d 0x213450dc2ef1436)))))) (q (q (q (q (q (w 0x2841df884d85de 0x2cee1c9874c9673 0xc1a59ec05505fd 0x9ac5604b3f82fa) (w 0xaa40f482bc9583 0x251c2054b41855e 0x29aa094c129135e 0x2142464c3bf1192)) (q (w 0xbfa25fc4bf05b6 0x2841c3485188be 0xdb41b18306928f 0x2d0e0bf803a935f) (w 0x1b745a2c1271671 0x1c925a3c6ff0e66 0x1ba2071c0e301c2 0x7342f54b49845e))) (q (q (w 0x2d1c3e64b4b8ae2 0x67413889e0968f 0x1dca0cec5f11682 0x89c3c649e1845e) (w 0x1bb459c86cc969b 0x1c9259cc7150f2e 0xbfa5a7c2510136 0x2d46163805908ee)) (q (w 0x64a0cdc0af0335 0xd8c3174b5384da 0x2d5e117876496ab 0x982558c3631561) (w 0x11dc46642618b0a 0xb1c56b82fa96b3 0x1e5c5adcaff00b2 0x110422784550f3a)))) (q (q (q (w 0x2b5c17e47158e2a 0x25ec393805905de 0xc5c20f4ad78882 0xdee1bd8b5d8636) (w 0x2d6e57d815316b5 0x1e7238ac7150f49 0xc1a5afc79f088a 0x2d8617d833711de)) (q (w 0x2d8e163805916a2 0x2d9622087fb05ce 0x2d9e3b6844d0ec9 0x2da63d2844f0f39) (w 0x2cec5b5c6cb0e89 0x1b1c49286e696db 0x4c4344861d0e82 0xec42ca887f0772))) (q (q (w 0x26842a0874d0e86 0xee656583930a5e 0x19ec52882e307d1 0xdcc05281310e22) (w 0x16541d8885910fe 0x282c5b683b91676 0x2b4433749258e12 0x1bac290873896df)) (q (w 0x5b45b78b2b0f0a 0x13f41f4834703c2 0x19ec14f824109e6 0x44409887130abe) (w 0x165456f82a30786 0x216443f8acb0762 0x12045b683b90762 0x2cec2ca853f124a))))) (q (q (q (q (w 0xe543b241e18e12 0x2cec1d88a00853f 0x1d120f0c1e1094e 0x11c447f43b9958a) (w 0x22d2240c4a7058e 0x19bc0888131110e 0x26841d8859510fe 0x13ce1d8892e894f)) (q (w 0x129a27ec8870299 0x12045658b6d0442 0x2cec2ca8a0b06e6 0xe543e341e183c2) (w 0x1d3c385875c8903 0x28c3b1466f8eae 0x2cc449a8306916b 0x23fe1d885990286))) (q (q (w 0x2cb452d8b35080d 0x24961d8858712ea 0x24be0a489f70411 0x25c10689f784a2) (w 0x4c45a2884d0d8e 0x19bc4fa82dd0dce 0x195c42389250eba 0x1504344867f0c0a)) (q (w 0x288c297874f0a42 0x1d5c3a987090e8e 0x1d3447f87450762 0x19be0f08a0b0726) (w 0x87c3ae826b143d 0x1d0c1e18587108e 0x101c33f80370072 0x150417b872507fe)))) (q (q (q (w 0x148c02382511622 0x3404b868d0d8e 0x292452189470e82 0x23fc3a2866f058e) (w 0x1c24511852f05de 0x1d341d881e10eae 0x24b20f0ca0b0726 0x1c1214cc5870532)) (q (w 0xbd2337c73f109a 0x1d42018c2ff0062 0x56408941e183c2 0x9fc16e81c901a2) (w 0x1c2c4a68535143e 0x14bc25e83d912f2 0x1a2430784090a42 0x211c32b86810ca2))) (q (q (w 0xe4c3cd427f8cfe 0x1b2c2da479b83c2 0x24b633d829491ff 0x23fc42c8a61067e) (w 0xe4c2cb83b1164e 0x23fe3cd81e10b2f 0x50c48286371065 0x16d431bc3b10b32)) (q (w 0x13a2500c79b11fe 0x221423586b306ae 0x191c0ac82490082 0x130404b820b0412) (w 0x1dec5368b3903f2 0x1bb411381311576 0x14d413f82d502da 0x19cc25f870b129a)))))))) (q (q (q (q (q (q (q (w 0x1a1c3028657108e 0x14bc2a086890cfe 0x1e841d882ef05da 0x1e9425e84090a42) (w 0x175c31b87ab0f3a 0x7845008637124a 0x23fc3fd879b0dde 0x236408088288083)) (q (w 0xe2c064848f0402 0x5bc0b886250156 0xdfc590897903f2 0x82e3f582750b6e) (w 0x82c124c2270f05 0x19fc3078605108e 0x1643b485410d12 0x14bc0b58acd045e))) (q (q (w 0xe4c3f385210546 0xd5e117876884ff 0x183c30288470416 0x14bc2a086890cfe) (w 0x1641c98af50a42 0x1f9c13f8249159a 0x26b410b420b8726 0x2642d882bd1682)) (q (w 0x1b541288b4f0e4a 0x2c840fc8b090402 0x183c30e87ef0fd6 0x94452e427f8c0a) (w 0x16c40cd89f0891f 0x1ace13682bd0be6 0x1acc10b89ad0551 0x9445a787250132)))) (q (q (q (w 0x1c3c37a8b450daa 0x1fac59081f90402 0x183c30e83930e46 0x14bc2a086890c0a) (w 0x195c26083570a42 0x148429785410cfe 0x82c3f787e70812 0x92456680590726)) (q (w 0x1040f0839310e6 0x944392420b8dde 0x19bc5a280970dc6 0x1de21abc7050e7e) (w 0x1cfe13a866f845e 0x16541f2c7f907c9 0x165413a83e48f37 0x16541f281e08ff3))) (q (q (w 0x187444382a887cb 0x14bc29185410d12 0x184c27e48298222 0x2d241ec80b513a6) (w 0x4c43fc83e51052 0x7842ca8b270222 0xe9c1ab43e58762 0xec4139873f06af)) (q (w 0x19bc422835689fb 0x1504344860f09fa 0x14bc40087d30a42 0x2c621abc3b10726) (w 0x2d1c06480dd012e 0x2ac1c58a1f15da 0x211c422837f074e 0x1a2433f860f0c0a))))) (q (q (q (q (w 0xe4c29785230a82 0x13f613a83950422 0x19be1ec80b513a5 0xe263858389143d) (w 0x19fc32b884713c2 0x9d429785210a82 0x1cfc117876a8e7f 0xf94492835709fa)) (q (w 0x82c02082a303c2 0xa8453043e5872a 0x89c3bf42a190b2 0xa8417182948e7f) (w 0x16541d8885914c2 0xe5439f8295964e 0x7843cd856903c2 0x12b2150c3e50416))) (q (q (w 0x10415181e1124a 0x1fe615083e50416 0x44c06881ab0d49 0x253429a82dd08d6) (w 0x1e2425e870b097e 0x1024290852f0f1a 0x211c32b86810ca2 0x89c34386730cfe)) (q (w 0x14bc2a0826f04ee 0xe245a640d18a42 0x150433f8657108e 0x34606885210a5e) (w 0x1fe406882270f09 0x1040f083e50542 0x197c14a40418dde 0x2b8c2ca84f310b2)))) (q (q (q (w 0x82c1d880410ff6 0xdac183404183c2 0x4f426340d186c2 0x82e1d8895a8227) (w 0x2d8a150c3931399 0x104566838988ee 0x2ccc18343e583c2 0x1ecc25783b10b0e)) (q (w 0x11ac1c484d688d7 0x12fe1f281e10082 0xe241ca82330f2d 0x1cfa263c1e10082) (w 0x12fc1c4839509fa 0x1041f2820b098e 0x2d8c3e143e583c2 0x11045b2844d0416))) (q (q (w 0x211c42e8642897f 0x2d5a263c4bd0cae 0x12fc1f28389072a 0x1060f080410726) (w 0x6421f2c3dd13bd 0xe24240419183f6 0x1e7c577863703f7 0x1041c987e903c2)) (q (w 0x12fe2c389e88713 0x78440584d78f36 0x13ce02083930fd2 0xdfc36c8b4512b9) (w 0x1ca43da82111646 0xe2630783890082 0x1a241c482270f0d 0x1fdc290852f0a82)))))) (q (q (q (q (q (w 0xe543e38295100a 0xe4c3f484f30ad2 0x1db21c4c04103c2 0x1040f08389045e) (w 0x7ee02081e103f6 0x1e6c57185690529 0x1fa40f08b650416 0x1060fd80410726)) (q (w 0x10dc21c803905d1 0x1541bb862e83c3 0x47c42686b902ee 0x7ee23287230222) (w 0x2dc0bb8ac1042d 0x1ec40b5827f12ea 0x7e43fa860f0546 0x150434486051642))) (q (q (w 0x1da43f385210a5e 0xe4c3e180590542 0x2d540bb416b9676 0x44408f884d0d72) (w 0x2dc549427f8e46 0x2d040f185b1031a 0x5ac248827f0e6a 0x1ec43e1846d00b2)) (q (w 0x1fd43078b3b0fd6 0x2645a780411642 0x187441386f50e4a 0x18140fc820702ae) (w 0x94429785410d12 0x1da43f385210542 0x2cec12483950726 0x2d14566416b8726)))) (q (q (q (w 0x1c8c0fc870f0dea 0x1504344860f0542 0x1da43f385210a5e 0x9241c9816b0daa) (w 0x1bd20b5c3931676 0x19bc59082a903f6 0xe4c29f8b2504ea 0x15a4302861d0082)) (q (w 0x2d1436a41fb84a2 0x1e0c33781fb0dea 0x1da40b58acd044e 0x1a2459d82a10e46) (w 0x148429785410cfe 0x2cec11783930fce 0xb9444980de82d7 0x1640bb82ef0cce))) (q (q (w 0x2b1c3a68441033e 0x5ac3f384530f86 0x1d120b5c0410726 0x5de0b58b6b0c6e) (w 0xa8c29f82110471 0x129c505419f82ee 0x1d720fdc17702d6 0x2fc58a4249897e)) (q (w 0x102c3a1817f008e 0xbbc50282c1060e 0x844fb40bf8762 0x1d3c3ab897f0d8e) (w 0x28404b86ef0ea6 0x7ec1248847017e 0x19fc1ca8749033e 0x1504344860502ee))))) (q (q (q (q (w 0x1040b589a10a5e 0x1ec32340bf8e82 0x1eac4bc86ed1576 0x1e5c177805908da) (w 0x1041d88761072a 0x89c3bd8541146e 0x14bc2cb8637097e 0x1ee05f816b1342)) (q (w 0x5de0b5856909ad 0x8041c581011695 0x7e41bf85b704ea 0x1f143e487650fa6) (w 0x1042148177072a 0x298419f83e8833f 0xec42ca885915ba 0x9260bb816b03f7))) (q (q (w 0x734392824f0bd5 0x122c0808571012e 0xe9c055838b0192 0x183c0fc837f0b6e) (w 0x19bc13a88470d12 0x9fe29785410cfe 0x1ba433680bb1639 0x9241ab866f04fe)) (q (w 0xbb402c82ef02ee 0x183c3028847033e 0x14bc2a086890cfe 0x26841d884290726) (w 0x1ec05f816b0082 0x2fc1ca873e833f 0x11b454f4249833e 0x1c440bc866084ff)))) (q (q (q (w 0x24ba0bcc46d04fe 0x1e1433085070042 0x211c151878d0f12 0x1504344867f0c0a) (w 0x25c05082270ebe 0x5dc0fd84ad02f2 0x1ec0cf824905de 0x14bc4d086ef017e)) (q (w 0x1ee0b583b10082 0x2c9c42c8a4b1259 0x83a05fc3b10b2a 0x18fa0bcc565134e) (w 0x5e43848711167e 0x281450582c1017e 0x1ec1d88041014a 0x2af431540bf82d6))) (q (q (w 0x9fc160871102aa 0x2fa0bcc46d140a 0xff203dc07b045e 0x13441b28437067e) (w 0x1042ca83b103a2 0x1ec4bd844102d6 0x285c34f800c817f 0x67e1d882ef0e12)) (q (w 0x2fc0cf817703f5 0x5de020816b00f6 0x47c35f844f0d75 0x7e44cc825111f6) (w 0x262c113898d04ea 0x18dc25f83750e2a 0x2840bb8ad71312 0x26840cf8179012e))))))) (q (q (q (q (q (q (w 0x2fc03d83b10082 0x8bc0cf417782d6 0x5ac05f807b02ee 0x2442e5407b8082) (w 0x5ae20e820e817f 0x5de0b382d1084d 0x34585817b15a5 0x5e62308aff140a)) (q (w 0x8f4353886108ad 0x1cfc2918b0d160e 0x25c05086d104a2 0x1e5c23587d302f2) (w 0x1c6c5ab87cd0466 0x10a437783950f92 0x10403d8acd0416 0xd4459d41799416))) (q (q (w 0x1ec020845f16b6 0x2d6c59d419f82f2 0x1ec020817908be 0x1a3417282f483a3) (w 0x67c0b381d1001a 0x2bec163845f02a6 0x106020807b02f2 0xe443e7407b8eb2)) (q (w 0x48c47c41798fe2 0x284c3a4419f84a2 0x1d14132889c83a3 0x1b2c2ca80410eb2) (w 0x24142c9875883f7 0x7ec0208637124a 0x8c403d41fb83a2 0x2b3c3ae407b83f6)))) (q (q (q (w 0x82e53f89e883f7 0x1d640e8807b0b26 0x9f42b7407b8082 0x90c10341d18a9e) (w 0x24242f4815b0326 0x2dc100852902ea 0x18144788625042e 0x15020bac1f90c1e)) (q (w 0x20ec3d042498d06 0x1a742b642658ede 0xdac27080b284fb 0x172a059c1950606) (w 0x1bbc2d586290746 0x15b4272883a832b 0x17ec30288470d36 0x149c0fc8209060a))) (q (q (w 0x23e213fc5370a8e 0x384249874f071a 0x149c31a883b019a 0x9c48442958a8e) (w 0x211c1bf85b7098a 0xa5434d868f0c1e 0x14dc13f80990136 0x1d743ab8547065e)) (q (w 0x1b1c3a6858b0b36 0x150c11b86ef0eb6 0xa5646181f90e5e 0xa860fd89e30e99) (w 0x18b21a8c8b5070d 0xa8414a435787be 0x1d0c1158543046e 0x13b214ac22b046e))))) (q (q (q (q (w 0x89c3a542a19326 0x23543f043898f02 0xe9e1288738871b 0xc1a20ec0410f31) (w 0x142c2ad443786e2 0x12540b944578ab2 0xaf43544465893a 0x121401c830a88d7)) (q (w 0x122e11b840a8617 0x229c32985130a81 0x144452044918a42 0x148442085550ca2) (w 0x184a248c4910d2a 0x944012449d93aa 0x109622e8424804b 0x290c04b84a50409))) (q (q (w 0x155c2aa839f0926 0x1043b34205858e 0x2c004848a894b 0x24400889088917) (w 0x122c39b44a7804e 0x12b612982a68917 0x15b225fc58309b9 0x147c2a3852b10a6)) (q (w 0x13861ca871e89af 0x9643868879041d 0x13b60a9824104a6 0x102a1edc64507b5) (w 0x138432044f3845e 0x102a270c00b0012 0x2c00484fd88da 0xd343d687088a0f)))) (q (q (q (w 0x125424884e90576 0x155418989ca89d3 0x18d44b3826f04ee 0x193457384d70a8e) (w 0x20e4423867309d2 0x18f4340867f0d0e 0x14bc2768afb0a82 0x2c00485070e3e)) (q (w 0x147c396871702a6 0x9d413e8a9c84df 0x63411381e30cc2 0x2b9c384854700b2) (w 0x242768afb0e4e 0x14bc0aa81530016 0x191c13784410e3e 0x1384394800b0012))) (q (q (w 0x1cec020864e84df 0x2c00484bb04de 0xe1c1cf845684df 0x9bc27e843884fb) (w 0x240aa872909c2 0x11ec326426f8016 0x81431e80cd0e12 0x29433682090a32)) (q (w 0x8160058009012e 0x1386004800b09e5 0x1254504849908ad 0x18f4384847b0e66) (w 0x814270866d14ca 0x1a0430286511072 0x11042a084ed0d12 0x147c137852d02a6)))))) (q (q (q (q (q (w 0x2432380410e76 0x16420542058016 0x2c137842914ea 0xecc07c44998012) (w 0x47c09286c50e46 0x1a2c33a80690222 0x1640c681e303e6 0x65c27082690e12)) (q (w 0x193427681a302aa 0x126415d89c5092a 0x191c2a086810ca2 0x10a4570851f0a5a) (w 0x18f4020873b04de 0x2c0048153119a 0x1c24113866082ab 0x65e005800903f2))) (q (q (w 0x8220aac20502a9 0x15043448605032e 0x294466866d15c2 0x8140aa809709da) (w 0x9bc296842902a6 0x191c020873b0a3e 0x19020aac00b0012 0x2c0048155072a)) (q (w 0x104c13e41558916 0x2432741978576 0x24ca0aac1550016 0x2458f41a3875e) (w 0x2482004c1550016 0x125455a400b82a6 0x10bc015842c82a7 0x8161d983868057)))) (q (q (q (w 0x151c13a89011539 0x94c53b42698a3e 0x11a44f2426f83f2 0x104e04b893c84fb) (w 0x1bf2217c3c91109 0x14a448a825b02b2 0x1266004800c8917 0x190a270c4f30cd9)) (q (w 0x4c411f44e9897a 0x1cc431d423f87be 0x4c17c44ed85ea 0x107c0de831b02d2) (w 0xeb42fa42f98c76 0xecc55544f38bf2 0x6944e044fd8b1a 0x162c55541a58812))) (q (q (w 0x101c1b483068a0f 0x1e8a289c58b0242 0x25da29ac8951072 0x281c2a245438f72) (w 0xc861c3855f0642 0x1d8a2acc0730111 0xcf4042455f858e 0x94c47c433d811e)) (q (w 0x79c15e456f8a4e 0x172e34d86da8b2f 0xc1a2f5c4410a81 0x77c26f45f9877a) (w 0x137e1d78aa883bf 0x3ce079891701f1 0x18ae12c811f055d 0xffa102c0a10409))))) (q (q (q (q (w 0x2144175462d8766 0x15b2317c007009e 0x211c0ca8a790666 0x184c0088099004e) (w 0x15bc47d8a770756 0x7e446d88dd0552 0x149c13a85370a8e 0x9cc422419584b2)) (q (w 0x26a419484228c6f 0xc0c1e0442380d6 0x18f61668a848783 0x18fe4cd88e914f1) (w 0x1d02320c09f0191 0x2bdc315464580b2 0xd8c1a181368c8f 0x164414d4343809e))) (q (q (w 0x19364e9861286c7 0x197a327c373053d 0x12a43104653875e 0x1d9422a87728c43) (w 0x121418582e88cc3 0x2624163863a85d3 0xd7c582430b8882 0x12163b38319060e)) (q (w 0x1d9433ac3950ecd 0x266c39e4485890a 0xe4c3b346838a3e 0x121624288548d3b) (w 0xd3a352c27513b5 0x27c21a7c51f0a56 0xfc58d40298052 0x101424284008d53)))) (q (q (q (w 0x17de05185f68d8b 0x1b22322c6450ec9 0x163c36246cb8d06 0x1c2e05088b08dfb) (w 0x17d2386c3af060d 0x167426f4711839a 0x10ae28f842a8e2b 0x15e238bc58513d5)) (q (w 0x7762be866b03ba 0x7722bec13d07fd 0x20e4420466b8b0a 0xb945a1471b8ca2) (w 0xa42324723808e 0x195c2ab855b0a2e 0x26430786051072 0x1c9434486810cfe))) (q (q (w 0x14c428f84490a82 0xcaa224c25d03f2 0x98c10741bb8376 0x1043a5426382c6) (w 0x11961ec85728657 0x1bd22adc4d9060d 0x107a2b9c6b90232 0x289c3ac46b99616)) (q (w 0xc8c18e81ba8deb 0x173a18ec3270652 0x19a42f781930572 0x139c18981ad0996) (w 0x26d4199839d038e 0xa9c2a086351076 0x1a0434d89550ada 0x225430288470c2a)))))))))) (q (q (q (q (w 0x147c2a8852b0bf6 0x237a15cc2530a8e 0x71c2728333073a 0x14ac15389550ada) (w 0x19fc42386890c3a 0x20ec1898551136a 0x147c12986350a8e 0x18aa0e3c6811072)) (q (w 0xf043578355161e 0xb843ad838714de 0x20bc064432981ba 0xbd2265c8cf0f96) (w 0x185c1af88a70bd6 0x132c06e83290782 0x1b9c17088cf070e 0x1043ad851f0a5e))) (q (q (w 0xca611587590e96 0xf061c3870d1675 0x25fc3e587dd0191 0x25fc35683c08997) (w 0x2bdc50b86108783 0x29bc12c82c70d5e 0x1b9c4bf84cb0652 0x1043ad851f0a5e)) (q (w 0x1d5c11587590e96 0xca403e87228653 0x124203ec6e7120e 0x88424a874104a6) (w 0xaec163874f142e 0x54c34342218eae 0x110422f85410e9e 0x88417b82fb069a)))) (q (w 0x1d6428f875715ee 0x1a7c59d41538456 0xb94579804702a6 0x1d2c020875b0a5e) (w 0x1f41e0822b0eb2 0x1b9c115874b0eb2 0x3ec2a302aa 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,421969742839352174943318742096617521856516),(4,163),(5,127558718431395),(10,7674732831760427630725),(11,98967322140813),(13,127558718554245),(18,4685909879623765975069),(20,7261870196598804012867087038300167),(21,59489565169092874325779411905010057288),(24,1044949476249731207),(32,16979533911),(52,108313439240333),(54,389300641935232441916208542080267184160785),(55,26296534901074886576562205),(56,389327891109150983242244042177918649106438),(61,1139536063473451095),(62,571989053424546349104050479134),(64,673467491848248150193405566990),(73,16643981366),(74,15827698258648691277843),(83,125908846616709),(89,628946386297930151885490462885),(95,126113435359428612),(102,14020088513050473963580),(103,1121523316177813670),(104,16174948553),(107,1491011),(109,8117288055244537888908),(111,123159128408160),(113,36573843384974869593858077),(117,703187724824897537175839735820),(121,5111711971772587458231506138464396),(126,8744747577974843482260),(127,262472305979671133941301526556),(128,14093884495993535733819),(129,62870636590030026458628232),(132,140754468610253),(137,8302034753246343700625),(139,711654512695975969),(141,38388006895667805359087654),(144,1153045214430617760),(148,62871559003804252390006929),(151,88521222651934),(155,936835043887792261),(156,77380661380295180246335647),(164,51177428023221085793878941840464576518),(165,1148557009912447198),(166,11806488200064943783967),(167,140204444623079),(168,218259904036963),(170,1573027),(174,1315106069726666756),(180,810742502202318980),(181,8744788123567508594836),(185,51177630844841242047513453179290402822),(186,4828271966373406593117130012688183737151037486),(187,129757741490309),(188,1117015866312949847),(190,127007485976711),(192,819750800968704134),(193,1035927981531652230),(194,9408911456361258516642),(199,864795044384989340),(200,6247269390239409452149403950399494),(201,1769972931565568044),(202,314474552821352054828417941533),(203,114853413662641073013882917),(204,864796144030818462),(205,14647106643980540108804),(206,435580207154399965940830382033066233430045),(207,287231407963689860433635999773),(208,119687567144360528807575596),(209,1153045213423935648),(210,7261894955399589720474234959290400),(211,102266259734690),(216,119687567288493311217205314),(219,9445818464106941382829),(221,584376917663376681140430995624),(227,7646782895130054670844387771531317),(229,11437512780695877312527),(231,120960038019220),(232,14093884494344268242999),(233,128452426897000134244352014),(234,5152281742740121750094793346826382),(235,4868293345967529398097962876371080),(236,557135889458790364289495687303),(238,9445881522747390787746),(239,1144046262788145295),(240,1071984270166835400),(250,118479379190005248588890142),(251,15385147558008279416877),(253,1144014372185055295),(254,1720444882952634419),(256,11363649248705133297709),(258,15101100189),(261,9445872513349716836577),(262,11275509812),(265,1396149973036613654),(266,14020088509751603241019),(269,127558718095493),(276,138554573168781),(278,1482816),(285,42540468473846978284891310308854055068),(286,11363739317949035880468),(287,1013423726283423879),(292,1715937986401435752),(294,14020088509750529450013),(304,631425893485965129096285642909),(305,1139536611954237588),(306,114855037223830736656498795),(307,7084410015749225414812),(308,520014601475679303397908859753932152864823),(311,309520675531379683284700364822),(318,75264155572105108906115206),(319,2576175538828136249009048058765332),(323,111225344855152482161532945),(324,9408663730892821413952),(326,860288145685758111),(327,1148522920622260386),(329,1153061707776057478),(330,9482761497892474323009),(332,9408979012007419461791),(333,140754200436937),(334,1842008532686258180),(335,900818889641484340),(336,11843318662559812943920),(338,287228385649131817761157406740),(344,38388006967726499579748405),(345,1157531217173840008),(346,114852565098911132782436397),(347,8302034753246813479069),(348,765085332285368784425711026229),(350,14905446628856175190060),(351,292173496529775496914805170198),(354,1044947826981871749),(367,11437445232199360462895),(371,1080990367828877417),(372,9408924972111030239432),(375,14765596805),(376,129757876101321),(377,9187519001181518635156),(380,41875550220003123045443992934264668325),(384,15053020595190753755202),(386,314471831225602389870454898708),(387,1687756),(389,623994322876185440862407041076),(390,130857454854279),(392,3456759802610970310560007358970267057571020804),(394,126035128835749417312296977),(398,1031437026690662541),(399,9445818456958035108000),(400,9445872513350320750740),(404,326709457901435709536913304234616693465118),(405,16979918969),(407,314474553079777614694311190581),(410,1693419988264484965),(414,7637744768020833730696),(417,7637857377803532640389),(423,4686036011203080978492),(424,8560320695475333660840),(425,8855473082259450224692),(426,8892371098750475092164),(427,8302025738897511932049),(428,8560226109437798326417),(433,139104932995273),(445,72544109497575425711915208),(447,11437553318590417379350),(452,704566),(454,983126),(460,5497674726698989838389),(467,2576165636215955190222519139557405),(470,14093884491595489198127),(474,77078356169914583492591688),(476,1013402285940146206),(480,62267096057964840570789975),(483,311994441502579288907440308268),(487,59847953106111429574983815),(493,2150173131189928875084353894891550),(498,9408920465212465315952),(513,631425893449098665299302154399),(517,11275387012),(521,13154099221),(524,11437553330685045162015),(526,139101106806848),(529,70126146921143557438939268),(530,1121523316177797284),(533,14020097521899533074492),(535,17614238573117501033245926504272347180),(536,419247151880939454853230208444747315585030),(538,1148554810150944999),(539,123709085565073),(543,1153060607928950977),(547,255046176679795867854066466838),(548,2535600816101920712779843645120541),(552,9150666049822886010953),(555,1711436585126035516),(556,1747451633954234372),(562,314470018648552229016004984863),(565,67128407373934418065678652638176313366),(576,1035937873578999895),(578,121510062096436),(581,114859316620751259287593005),(583,11806208975238309601309),(588,1097860),(590,11843381719552337100862),(593,2271899778577775274351287710793772),(594,139100301500468),(595,30830043577577799434821653),(598,11806479192865823432752),(602,1080994217999302828),(603,1135039063399170220),(604,633901471333153050184327495884),(607,77078356174462170967818414),(608,108203030288100962167349295),(609,2150098843603384418180325745795078),(610,115457101795695841719599151),(611,1022576860013929463193266626622),(614,9150233644881338966047),(618,1148522919883980959),(619,4686036011203483729982),(621,1153045214430625941),(622,9445881515601101832366),(623,1153054010859167904),(624,8993669172),(628,886403455692537632955101274185),(630,76171182117838039713104068),(631,111225344864159682556985361),(632,13577312602188096577573),(633,8195039304452853096163089016373292),(638,1148550411231420573),(641,9445818464106941358256),(643,9408960997608909955229),(644,1121523865664946302),(647,136349442048052),(649,9408960997608910299296),(650,136352864600161),(654,15385134061507276718130),(666,126035128903311657187844132),(673,9445872513350320791700),(678,1396163716931960851),(681,63145550647122476797166260155119796292),(684,62870636590026727588167815),(685,140203773452492),(687,8560320685028899356804),(688,42374274431837276079937585243319869602),(691,1153060608667295932),(693,103670074928323276749135894),(695,37781330218939061262123040),(696,1720444884026638398),(697,8264852992934283845665),(702,8302034753246813462673),(715,122105418783589787157012497),(723,1751936540138848260),(724,292173496603584993958035767328),(725,1787965337157812228),(726,114852565098911131373248581),(727,1751958533056086060),(728,1823994134176776196),(729,3318039),(730,900825486711251008),(731,11437553318590417379366),(732,126035128903311657187844116),(733,12655038443398636167190),(734,3514653),(735,11843318661460032880688),(736,15237560108917600305202),(738,3318031),(739,3481873),(740,14020088509751603191861),(741,15938549889018276356149),(742,3318037),(744,12080119860),(745,14093884498193834369118),(746,3318043),(747,524340),(748,3547421),(749,4686036011203080994878),(750,3514655),(751,3547423),(753,11806479219254303899693),(754,3252517),(758,32040297616812779986280454),(760,14942340130748496445506),(761,1783483730447679532),(762,1819512527466643500),(763,14765072517),(764,14832746653),(766,125908846542981),(767,16644374625),(770,3547445),(771,13577312602188096593959),(773,314470925933311831188131192863),(775,3547447),(782,3547457),(783,7748766872050815147554488925601854),(784,1085494519158907076),(786,1396163717401862163),(787,3318105),(788,14610298737421724516418),(789,11806479192864883712017),(790,1013431975908999325),(791,69218677946324220938584197),(792,15237542081323004903446),(793,3449175),(794,14020097521899197399100),(795,11437373174605322559519),(796,716158662347989127),(797,9298240004618901356740),(798,125909182554260),(799,3651220004337564696208417439096887),(800,720662262109503621),(801,108202919607636519910301769),(802,98965241004084),(803,792332405340292495669318623249),(805,3514721),(806,11843381704155617222678),(807,72846082607965863362093108),(808,3416421),(809,140202833862877),(810,3481957),(811,3383655),(813,3449191),(815,140202833862860),(816,8855337974270226407476),(817,14094708658021262041135),(818,13826097238),(819,123154295980128),(821,9408979020803647176866),(822,98965040169012),(823,15237582609869884022815),(824,3002106140506260349597222644973585),(825,3481969),(826,98964167270452),(828,983092),(829,140204713058529),(830,940903648091924295048869347388),(833,3651220003732954158389372244975645),(834,2576175541550174941234547688718396),(837,299617157098853693286259228704),(838,15101206729),(840,139649251811423),(841,15101206673),(844,15790975927630359339028),(846,98964167467060),(850,14093884496544365289527),(852,7674566198024459092103),(853,8523332621290513662121),(857,231980319633815932900298316118758548457986450704711684),(860,129757943210190),(862,1085491218744901801),(866,9445746397713320378420),(869,3651220003732954158389372245147679),(871,11806353092076257116189),(877,14020088505352482988085),(882,1148557009375518910),(887,67),(890,1117024662406365289),(894,77077323035171011414982708),(899,1148550411231920335),(901,123705595445384),(902,15101305038),(903,11437373174605322534943),(904,14905469169393964777511),(905,140754468741308),(906,1085491219013312672),(907,140204713058509),(908,111225787599526599590420497),(909,126035128867289459990233148),(910,77078319244940828349309135),(912,14020097521897922011165),(914,4464580473187998277652),(917,37783433390982034291671069),(919,1134992872366907445),(922,299617156655956188533887336477),(924,314473344264642967556929617951),(926,299616552193046385068060434461),(938,3568538478916780642102079643193135147400708102),(952,14905446628856040955950),(958,8892375602350102446216),(965,756690507694350397),(970,1148557009375502556),(983,1148557009039925468),(985,140204713017569),(987,1085491216597000332),(990,11806479192865823432736),(991,936859236700397701),(1014,1085469776657326242),(1021,1080990369707925609),(1025,123705863176220),(1031,68010268698575905854390288),(1033,1441256895997812768),(1035,2576128490155799620174094575067180),(1036,77380144857960215047700649),(1043,11806208974138932191261),(1045,14093884498194169839678),(1046,14093884498192089145375),(1048,13490208905),(1049,9408852908468268966048),(1050,7261870196598804012851693875413014),(1051,3383607),(1052,3416445),(1053,14020088513050138124341),(1054,68008276134952970284662800),(1055,136348636864632),(1057,11437512784544503603222),(1058,11437373172956055117855),(1059,3383679),(1060,3137917),(1061,314474553190408551085539557407),(1062,8117472705028484751508),(1063,983104),(1067,3121473),(1068,9445818456959444811977),(1069,1153060609002873052),(1071,140204713124072),(1073,1062975419631304873),(1074,524342),(1075,1581110),(1076,5131994375935777747448446611333268),(1077,14093884498194169970782),(1078,15237582629113283747895),(1079,38388006850631808615448607),(1080,1148557008301686972),(1081,8486529217774857560160),(1082,2629943),(1083,10469965852),(1084,9999646748),(1085,10603724830),(1086,8191070527389791600782),(1087,9445818456959310438560),(1088,11363739315200122454036),(1089,136350784364664),(1090,262470492037476332793191841836),(1092,37783212016539602115731488),(1093,139654620700759),(1094,716158662347915399),(1095,1324114369768120326),(1096,442420),(1097,1044947826982305928),(1098,3416373),(1099,136348435513464),(1100,876598),(1101,1008889338518044702),(1102,16711483446),(1103,1121527164670107745),(1104,287221736372624968617094840352),(1105,810736450055700532),(1106,88521222914078),(1107,3449209),(1108,299617157098853693286393544736),(1109,1148557009912176828),(1110,2454463750954141672437497559515153),(1111,1153060607929073823),(1113,17047691390),(1115,140204712927420),(1116,1153061707440586911),(1117,15033368672),(1118,77380144857964063808397509),(1119,83021986971678),(1120,1040445326731427912),(1121,2039860),(1122,37783433305389451108974621),(1123,93091568245876895357747245),(1124,76473413554704755757129876),(1125,112713432014996),(1127,10872856710),(1128,11843332145867213127700),(1129,9372026980913873535142),(1130,2039894),(1131,8892371098750474584199),(1132,11363649242107862032389),(1133,38385793119740276106379296),(1134,314474553190408538990576066592),(1136,38387896201690914952200230),(1137,1153045213558153375),(1138,1148557009912299708),(1139,1116980128896811128),(1141,11363716799950899028004),(1142,107598936367221066481573924),(1143,1139538264443166921),(1144,11437512784544503603238),(1145,8302034753246612496544),(1146,8855464076159572877366),(1147,1148557008704381135),(1149,287221736446443471758726266900),(1150,309521886338974364513270726688),(1153,14020592970635370512500),(1155,1085494517682479270),(1157,11363748355934951743508),(1158,8302025713058183258245),(1159,8892267485169968095374),(1160,16913473660),(1161,93696104744499372399837215),(1164,41875144472763756836151099224833032332),(1165,7084252354570109820981),(1166,100616589467780),(1167,1044961021390266532),(1169,14765162565),(1171,16711942240),(1172,14093884498192089227295),(1173,1117016416672948344),(1176,9150598493085333971064),(1178,9445872500153832251552),(1179,1153045213624926303),(1180,8302039248048467902494),(1181,9445818456959444705440),(1183,9150346256867960979576),(1184,127558852092039),(1185,77380587588826834210095264),(1186,8855256897381701705751),(1187,14765555869),(1188,14093884496542821785631),(1189,8486529194685113376822),(1191,8560329696077853819015),(1192,100066162565253),(1193,125358151663716),(1195,77077544328550300773507217),(1196,8892371098750475092104),(1199,14093884498192089202719),(1200,1085493419378811016),(1201,136353267941496),(1202,1085493419378811013),(1204,711647912471830561),(1205,11806425167262682431505),(1206,38388007003766291043885087),(1207,77380144857964065217847501),(1208,140754468700333),(1209,9445872508401713119436),(1211,9445872508401713160340),(1212,11437553330685045284895),(1213,1080989268317249641),(1214,16644489335),(1215,11275509894),(1216,63145550647122476797166260155119534116),(1217,1071984270166859983),(1218,2576128491667288936085707345477676),(1219,6288141243361353542473613765419039),(1220,8855464075059792781364),(1221,9372026978707803414633),(1222,8855464076159304409142),(1223,9371972920119112179817),(1224,8412616104406569263134),(1225,3023169),(1226,8412616117600708796470),(1227,9298240002412830990441),(1228,8855464061865653248028),(1229,810733703222796349),(1230,138553766912117),(1231,109959283744854),(1233,9298185943824139755625),(1234,14094388902452215595070),(1237,13422764129),(1239,14027399313),(1240,38385793119740276307787798),(1241,107599010140684363347304516),(1243,14020097521898996146236),(1244,125357748953229),(1245,14020088509750529458235),(1246,123709085548689),(1247,14020088509750529499195),(1249,8117414157133615865989),(1250,107598678076773038438522948),(1251,119989687923298944350830596),(1252,14093884494345342009403),(1254,15033172032),(1255,62871780364728737918419079),(1256,1148557009375428796),(1257,15237582613718174720022),(1259,1117025212766429304),(1260,115457101795695838296924199),(1262,1148557009912430780),(1265,140204444549345),(1266,8560329690579020873862),(1267,1080995317645164735),(1270,140204444623049),(1271,1144046262788169902),(1273,1117007620379025528),(1274,115457101755155196991250463),(1276,9445881507353221210272),(1277,1148541614803255489),(1278,14130755464495027208242),(1279,92369648279684),(1281,13423149177),(1282,139103322013844),(1285,109962438058071),(1286,109962437861463),(1287,11275280481),(1288,13423149153),(1289,123156577312841),(1290,107603142224867673034735684),(1291,1080989266169765993),(1292,109412682375300),(1293,8117472705028484677780),(1294,756692158707277961),(1295,14093884491596093440062),(1296,1035937876733272169),(1298,1080990365681393769),(1299,1080973873006977129),(1300,1121526065091354820),(1301,14093884498192559169598),(1302,1121527164602982497),(1303,2039862),(1304,57128128270896396512624776),(1305,9445818456959444656288),(1306,131957302001805),(1308,1085493418036633764),(1309,2393557084698662332589892580884502),(1310,9408956494009484279928),(1311,1153045214564941983),(1312,1873563973359403112),(1313,125908846977172),(1314,120959769223301),(1315,14020088513049064284205),(1317,132506654990537),(1318,1148545463832142025),(1319,1153061708514517214),(1320,1044949476249747591),(1321,131957436235919),(1322,9408956492908697215096),(1323,9445881514501254799550),(1324,9445881516150522241214),(1327,1400686012485501032),(1328,1085491218744918185),(1329,2576153250165031468994611160285204),(1331,8892344050210917433480),(1332,9445881516149314142367),(1333,139104060145821),(1334,905316444572663956),(1335,905310946343420049),(1336,1148557009912316094),(1337,140754200355017),(1338,8560325188629600206982),(1339,292173496603584993957834391574),(1340,14093884498192558989367),(1341,108203546837467422882717769),(1342,9408915964909829283974),(1344,140754200355045),(1345,9408920467961177161871),(1347,11806353092075787255839),(1348,631421964071222995437049077910),(1349,589388335341408688096406873113190549569542),(1350,9445746397716004724893),(1351,1080990367829262441),(1352,8302025738900263403679),(1354,115457101809195093984813111),(1355,11363757332347545362452),(1356,93091568047714663261249556),(1357,8892375592454497796232),(1358,11806488200064943972400),(1360,1153061706366836926),(1361,9150670551779219439736),(1362,72241878051665771721195654),(1363,2576175539736011340463570250334263),(1365,9445881507354093281437),(1366,17614360195764928077432756408097587204),(1367,1040457421494231175),(1368,62569327548896197049720968),(1369,6247705149970195563058398654267396),(1371,720658413684662405),(1372,15975452360722967076886),(1375,113263121064079),(1377,140754200338633),(1379,8855464099249048592480),(1380,8818480529768602697864),(1381,1035953269896061033),(1382,123158725075031),(1384,38386863053417298511839264),(1386,1013431976714641553),(1388,9371981942711529709673),(1389,8486529193585601749044),(1393,1035953272043544681),(1394,1148550411701772454),(1396,8855473082259047522356),(1397,11437661439067005837365),(1400,16980353230),(1403,756683909819277361),(1404,67103020796430335752716433),(1405,127008962584740),(1406,1139547059999326328),(1407,127558718136453),(1408,11363716799951167463444),(1409,8560320698224447987848),(1413,15369617605),(1415,1080956279209861169),(1417,122406174444905658178387972),(1419,1499188),(1427,139104395993248),(1428,140202699489439),(1431,139104127590606),(1432,1153045214430617793),(1435,9445818456958437687455),(1437,123156577591383),(1438,1044949476249731217),(1440,1000352269977598010409483690016),(1442,1139521217516265629),(1448,125908041670825),(1449,118780872779649556926545964),(1450,8560329695528098078856),(1452,125907571646628),(1454,127558718464205),(1455,8486529200182671515712),(1456,76473118411314723655549064),(1459,8486403092796035375156),(1460,8855464081656862548032)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506472,get4 s2506472 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506472 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbfa0a9c62f02d1 0xca2110c2c106d6 0x1d640bf83c11496 0x8ac113807d0e96) (w 0xa8c0aa80bd01f6 0x85c447821880fb 0xa9c0d68554817b 0xebc4b1417f84ae)) (q (w 0x95e08a886e835b 0x5e2194c46115fd 0x164c3894179959a 0xf0629385c886d7) (w 0x150a0e8c53703a1 0xac419744918b26 0xcbe22584e88563 0x14d2225c44b098d))) (q (q (w 0x14ec01444c78a4e 0x9a629582688053 0x1aca0bac53d02e9 0x2a743cc44cb8a72) (w 0x2022272c7e50f02 0x1bda273c7d1089a 0x1ffa274c6f9088a 0x3e229ac809088a)) (q (w 0x5e00b80f30372 0x3f611480fd01e5 0x28ca0dcc06901e5 0x9922a1c59d0286) (w 0xb0c3104265890e 0x173e45e84b88b93 0x23aa1a5c3650695 0x147c12d842b035e)))) (q (q (q (w 0x1a0441c86890c0a 0x17ae2c688b8835f 0x141a0a6c64d0299 0x16542b345078766) (w 0xffc1b2859e8acf 0x269428245ef8242 0x184c2208493108e 0x151c15488a911fa)) (q (w 0x9e423245058a3e 0x1846020875a88cb 0x185e20083190809 0x2a32310c1f911f5) (w 0x13c320464d8766 0x19a61d98a448c83 0x19fc30786571069 0xb7c265469f8d12))) (q (q (w 0x1ab6267889e8997 0xbe2359c3950fa1 0xbf217ccafb058e 0xdcc2f5472385c6) (w 0xbb45b386788e4f 0x197c36247298852 0x1dd2396c58d09be 0x1d0233ac8c30cea)) (q (w 0x19d43b282c10d7a 0x19d63b483dd060e 0x2582398c58d149d 0x2d9c56d87290c8a) (w 0x230c3ba87310eda 0x1d8445186fc8c8b 0x2d443a046fd8ed2 0x1d9422b84950ed6))))) (q (q (q (q (w 0xe7c24283950492 0x1dcc3b3852f0a3e 0x230c3ba86c50b1a 0x163442c47298ed2) (w 0x1cce0f5862a8e63 0x18743998ad50d61 0x14bc28f85410d12 0x7fc53b473b8eca)) (q (w 0xb3c1c34247848e 0xb2c02882fe859f 0x6f418d815280a3 0x1094514863b09da) (w 0x6f634e876882a7 0x259405986bd02d1 0x2ce2388a390586 0x6f646181bd0ee9))) (q (q (w 0x1b1204fc09f156d 0xa7c3ba42c38256 0xffa276c7671186 0x584241463b8c9e) (w 0x23ca241c41f084e 0x16ba327c3070e1a 0x117c17c469d84e2 0x1af639681bc85f3)) (q (w 0x1b2c396c4a50eed 0x19d409d86e90c8a 0x230c3ba86bd0262 0x6f41f58b170ebe) (w 0x1ddc4cd814c8c8b 0x1d9c25280b507b2 0x444098813b0dd2 0x1dd458b81bd0ebe)))) (q (q (q (w 0x1d8432287791186 0x20ac1e1863a829b 0xe7c30988470ece 0x6f429888dd0552) (w 0x1de458b875f04ea 0x230c3ba851f0c8a 0x18c336463b9336 0x243c03c8073060e)) (q (w 0x1ba435883790f6e 0x6f431d8115023e 0x12943ba40638d92 0x15ac1c7463b9186) (w 0xb541e189390156 0x298431688cb14da 0x2c5c3af853106e6 0x1d9c43c86450ef2))) (q (q (w 0x3740de88c30eea 0xa7c31d877700c6 0x53446187750ece 0x1d02031c7410ec2) (w 0x1d9c1ca8765063e 0x228c46187750b3a 0x6f41f580630546 0x163c598830680c7)) (q (w 0x197c0de414d837a 0xc1c1af829e863f 0x6f43b38387062e 0x15ae24288c30eea) (w 0x8fc33086cb0dd1 0x1d7c461877506be 0xc1c03181bd162e 0x12943bb814d0ec2)))))) (q (q (q (q (q (w 0x28c33680a1090a 0x53646187750ad6 0x1d9c0a68369053d 0x5364618775037a) (w 0x20ca242c3b30af9 0x163c0a286c50ca6 0x8143654145837a 0x1ddc0de8b170ebe)) (q (w 0x15ae4618775094a 0x15ac22083590e81 0xf8418f86e90582 0x5340a2876109da) (w 0x15c581431f837a 0x1dd422087411312 0x15e03181bd1186 0x1cec37481330e51))) (q (q (w 0x1b244cd80570d96 0x13b4176831f090a 0x2c5c3af81450ec2 0x1ddc0de876707d6) (w 0x1dd40318773094a 0x18b202bc14d1186 0x22b2099c3e10256 0x51629882730232)) (q (w 0x51437483e1056d 0x187439986c90766 0x1d7c29885410d12 0x1ddc28f81bd162e) (w 0x1dd40318773094a 0x15c358814d1186 0x2abc028866c80af 0x1d043308ae91312)))) (q (q (q (w 0x230c3ba80630882 0x5344fd4051829a 0x6f402880570ec2 0x1c341ee86fc828b) (w 0xfac0288057028a 0x1dd2028c779037a 0x1d0202bc8c30e5a 0x6f41b482c10d56)) (q (w 0x198402b85510616 0x51603188c30eea 0x1dd41a98ae909ad 0x9d402b80631186) (w 0x14458b875f0ba2 0x266c16186e8829b 0x211c3b38269105a 0x19fc1e1861d1072))) (q (q (w 0x15042ed86890d02 0x9d42cf814d028a 0x154428f85d10546 0x2c5c3af853100ae) (w 0x1dd40288569037a 0x15e03187731186 0x9a42cf864d1335 0x15442b481bd0546)) (q (w 0x1a0441c86890c3a 0x14c42a0867f108e 0x1dcc0288b170ebe 0x230c3ba851f00c6) (w 0x15c170864e828b 0x1d8409a829f037a 0x1d9c4af86e9028a 0x150433f8847037a))))) (q (q (q (q (w 0x147c58b875f0a62 0x230c3ba85db0786 0x9d42e8413580a2 0x14458b875f026a) (w 0xb94194866c80a3 0x1dd43a086611312 0x14402b80631186 0x53446187750e5a)) (q (w 0x15e1ee893a80a3 0x10b2031c25d0479 0xc3c2d641358662 0x5361ee8664828b) (w 0x4841a289030a01 0x14c11c41bd86ca 0xe543e242698192 0x189413881a0853f))) (q (q (w 0x179c2f285cd013a 0x254a04ec01102ba 0x76404641a187be 0x79425141d986ce) (w 0xebc16742b7910a 0xc2e1ca87988587 0x74a187c5470d09 0x72c264816f0cc6)) (q (w 0x8cc3ab416f8506 0x8640e48aac8397 0x7260fc85311086 0x2940e7c3af039d) (w 0xe401782f683a7 0x926124842a8073 0x1f6218fc52304ba 0xd52194c52f0a5a)))) (q (q (q (w 0x1043ec433185c2 0xd5602087d486a7 0x20ea1acca91060d 0xaba1b4c4ad10ae) (w 0x146441d42a18542 0x128e0108148885b 0x142216c42d0411 0x20e44c042238446)) (q (w 0x129624a85250ca2 0x1326231859b0a89 0xbc17e84f913dd 0x844067827d03b6) (w 0xfc00640cf945e 0x28c204fc0c9013e 0x154a079c0f300f2 0x125429286511072))) (q (q (w 0xc1c2fc82ce83b7 0x91e136824684fb 0x26fc24a849b056d 0x66a15bc1e908ae) (w 0x15bc53b88fb0022 0x7e429e821101ae 0x5d2167c2530a4e 0x13b615381c38386)) (q (w 0xaf405b80110b61 0x153410382090402 0x183c30288f10432 0x14f40fc821101ae) (w 0x2d41398a7689f3 0x14b629f884e8a03 0xf1e13a8271078d 0x28bc45982750e89))))))) (q (q (q (q (q (q (w 0x136626c8a568a9b 0x154e39989930e31 0xc1a2b5c3e10dcd 0x15ac37381310c2e) (w 0x162c26c874504e6 0x15343a6826b145e 0x82a26cc235046e 0x1d5a105c5931502)) (q (w 0x132611b89270992 0x108414a813b002d 0xe7c3a7845d1502 0x20ec2ab89b70926) (w 0x14429382530a8e 0x129a00bc9110462 0xdfc2db8207098a 0x1a3c3078605108e))) (q (q (w 0x9fc04b80170d36 0x1440fc82530a4e 0x10a429b85470462 0x1324517821101ae) (w 0x1364493820b1222 0x1d2a00bc237046a 0xda434d81e502ea 0x94c10880d7019a)) (q (w 0x130a14ac4950ea6 0x81c10481e5004e 0xa9c2f188f1042e 0x35c30e860f0c0a) (w 0x149c12981f90422 0x101c090843686d3 0x29cc3a444a78282 0xe7c25386af0e32)))) (q (q (q (w 0xda433b869b0db6 0x125414a85110a96 0x2a0421487530e9e 0x28bc2c5823100a2) (w 0x244426480171166 0x249c11b84d90416 0x5e11b82350e8a 0x54e234823102a5)) (q (w 0x1292105c2e112ad 0x20e424a871b032e 0x8d60db84d4832f 0x1aa214ac5271185) (w 0x8dc3a74369825a 0x13d42ad85a0894b 0xa8c1f584210a8a 0x5c516845d0a5a))) (q (q (w 0x17ec4238a948987 0x7e412982071166 0x28bc0b180510ab6 0x55c00b8a2d0a5a) (w 0x5a6118816882c7 0x154411b84c302c6 0x5a611b816882c7 0x11740b484b30d71)) (q (w 0x247c21241698606 0x58e22e816302d2 0x18ba0b4c941129d 0x279455282e10596) (w 0x11745168163000e 0x5c11b8a2f0422 0xb2e14a82370e9e 0x58a212c69b08ad))))) (q (q (q (q (w 0x13dc5148421003a 0x7600b8a2d08ba 0x741bd82c702a5 0x129422e8a2d0676) (w 0x5c1f582370596 0x8dc3a582950aa2 0x9d435688b2803b 0x118c2968017145e)) (q (w 0x58e05086c682a7 0x1abc1de820b060d 0x48c092884d10ee 0x12ec21a42958222) (w 0x5c0f5835d0542 0xc1a165c52d04a6 0x29bc05d840b058a 0xa5416586af0416))) (q (q (w 0x55400b82370a7e 0x8c4028852d0546 0xea42e5420b88d2 0x28410486c70c0a) (w 0x168214ac253012e 0x5c1f58a730416 0x28342a8852d0546 0x5c11b8495052a)) (q (w 0x7e446a801d0a4a 0x14b41188051145e 0x1494476883a8417 0x8dc1058756858b) (w 0x47405a8a768417 0x7e412986e704e6 0x82c46182cb8a7a 0x8dc00b852d11aa)))) (q (q (q (w 0x10d6271837b945e 0x2a540a7c14f1165 0x94c1548613108e 0xdec0a9823100a2) (w 0x28bc46a852d002e 0x1d4c30e84ec86f7 0x35c54a811b0d4e 0x10a40a782530422)) (q (w 0x14b400b8237145e 0x230c0a988d5003a 0x7410586fe803b 0x5c21a837b023a) (w 0x217c488401d8a5a 0x46e00e84a508ba 0x53e00b82371421 0xc1c47785c90b41))) (q (q (w 0x28b454080cf0682 0xa8c00b83eb046e 0x53c3a784690a5a 0x2c3a067c2370236) (w 0xcec44f411b8112 0x28416082f3060e 0x11a400b83bf128e 0x7442794153829e)) (q (w 0x184c01388470b62 0x29dc0ad81590132 0x67c53182a911b6 0x1b1c105c12304a2) (w 0x84406b875302a6 0x9d429b8237002e 0x14b453985831166 0x1442948a2f03f2)))))) (q (q (q (q (q (w 0x1d5c067814f0462 0xd8c11b80170796 0x53c53985831166 0x8dc3ad82370e96) (w 0x1e2c3ad4017803a 0x33e1c1816a803b 0x1aa00ec01d0e89 0x1ae0468087036a)) (q (w 0xb12043c3b7060d 0x180430286550d36 0x35e1298527040e 0x15520a7c27304dd) (w 0x54e293825b118e 0x162c28989f9010d 0x174c42489b6810f 0x6d6117805082d7))) (q (q (w 0x8be0fc827511f5 0x96e163868d05fd 0xb16183868d0e45 0x21a179c5090e99) (w 0x27e438640878276 0x1b9a1bdc58b0a26 0x5040988af700de 0x1d3404386c706f6)) (q (w 0x9b434e40878e96 0x5c404881908707 0xb7c47882170b5e 0xe0c2568613106e) (w 0x824008815d0bc2 0x7e42938253040e 0x1c2af43b78a76 0x5c418823114ea)))) (q (q (q (w 0xc1a118c2c708ea 0x1c241184337866e 0xfd42a4842e886b 0x9342ab849f0942) (w 0x1d1c14a81230752 0x192c05086c70ea6 0x824302869b0c06 0x93604b82530a4a)) (q (w 0x93414ac68d0e99 0x25fc02382ff069a 0x8242fd883705be 0x1d4404b82530a4a) (w 0x8ac3a181f9002e 0x1abc3998756849b 0x29d21bac37506e6 0xefc522442f8592))) (q (q (w 0x1974299861e88bb 0xa8c42744638d4e 0x2cdc18344698a7e 0xa8c37383b90e2a) (w 0x129622189b28773 0x232a116c2a30459 0x2a0c04644c38142 0x132623485fe898b)) (q (w 0x2be226cc2250e85 0x194c20344ed87c6 0x1d342c784f5880a 0x1bd227bc75d0992) (w 0x132414a45098d1a 0x11a43ac84f71406 0xa56264874d0286 0x137c27a8365060d))))) (q (q (q (q (w 0x150c0de83e889ef 0x176c41c84410286 0xf6441682850d42 0x147c2a383b901f6) (w 0xa542b4874b0c22 0x1d6411287430b3a 0x283c3a641bd88d2 0x11a43ac81bd050b)) (q (w 0x2844ff8a1a837b 0x1d2a1dcc70905de 0x84443345118c22 0x14b60e783068a27) (w 0x150e264874d12fe 0xb8417c8a170a81 0x112434a8751114e 0x1b9c548839f0aae))) (q (q (w 0x1d1c028896d04ba 0x15440de87570a56 0x151c23487590a3e 0x1d0c264874d052a) (w 0x2a4217cc74b0a26 0x25b436386e70766 0x150c116805105f2 0x1d0c14a84690eb2)) (q (w 0x1d340a1874b0a26 0x2a44373422d8992 0x76c423839f105a 0x15043a786810cfe) (w 0xbdc22082bb058e 0xc0c1af82e3058a 0xa540de87570a56 0x1d0c23487590a3e)))) (q (q (q (w 0x1d340a1874b0a26 0x76e11680470992 0x96e220825b142d 0x3242eb809700c5) (w 0x1b9c1dc80bb0d8e 0x19fc3028847105a 0x1c3412d85410d12 0x50c116804703b6)) (q (w 0xa540de852b0546 0x1d3423487590a3e 0x1d2c28987430992 0xbfc009840a837b) (w 0x289428482c715f6 0x4e3ac8441142e 0x11a43ac81bd0a21 0x76e4e1840a837b))) (q (q (w 0xbd417f801b1431 0x26f41ff422d858e 0x1b1c10283b3059a 0x44408c81150d5e) (w 0x4c37a425b8e9a 0xffc1b98a0a8027 0xb163a681310e1a 0x25c4bf84a30e9d)) (q (w 0x1f400e80510166 0x1d241dc81d3039e 0x7ec13b8605072a 0x1c542a087450d12) (w 0xf843ae83070bb6 0x1d4c3a382c50786 0x1d6c28f852f0e1a 0x2ce3a68131164e)))))))) (q (q (q (q (q (q (q (w 0xd4444982e51595 0xe1c4bf80a5008e 0x1d3a023c4410582 0xb16249849505e2) (w 0x147c3a2801d0e79 0x1d2a178c6c70eb6 0x11a43ac820d12da 0x149c129822e85eb)) (q (w 0x58a17cc097041a 0x1d1217cc2f9022a 0x1d2a17ac2f905ea 0x8342938253054a) (w 0xbd414a8745012e 0x94c054805085eb 0x2a63a28551003a 0x167c25e80170ea1))) (q (q (w 0xc0217cc75d0eae 0x1b414e83d307ae 0x79c18a85dd02e2 0x264304860d088e) (w 0x9cc05a806f0136 0x1abc36382a50c6e 0x50409d874f0dce 0x13dc23787490262)) (q (w 0x1d4c3a385450536 0x94c29380170ea2 0x19e40fc84690e8a 0x1b611587430a7e) (w 0x2272037c2df0be5 0x149c2dc429b85ea 0x4a64d78128853b 0xbac01984790235)))) (q (q (q (w 0x20c418c82f705fe 0x1d1400b8709070e 0x78c160830308d2 0x181424a84248067) (w 0x8423c81490eae 0x16c019897f049a 0xaa415780eb038a 0xa7434c86150b7a)) (q (w 0xb0412987530e8e 0x11a43a284350e9e 0x1d2426186c70752 0x1d5a02dc74b0722) (w 0x110423c8615032e 0xc6401982ff055e 0x25c1c38831064e 0x10d4160874f00b6))) (q (q (w 0x94c38483910e92 0xce3a584690e8a 0x28413e89ff013d 0x49437386c70d5e) (w 0xcc088811d0246 0x1d143ad87091186 0x1d5a019c30308d2 0x18d424a875d13da)) (q (w 0x524302869b0db6 0x185415482af038a 0x1d3c1d48123053a 0x149c21a80210d8e) (w 0x1d24054897f0142 0x1d4c3a38391041a 0x25c23487450eb6 0x4b455b405b8e96))))) (q (q (q (q (w 0x46e534830681d7 0xac416583e30eb9 0x11e411587570e86 0x1d44384883105fa) (w 0xcfc2348745002e 0x230c1838a0d0672 0x5263a580330eb6 0x1d1446182cb1139)) (q (w 0x854442420d88d2 0xabc0d2869703d2 0x271430a86590caa 0x14942218495032e) (w 0xd8423c8a50834b 0x1d3c19681a50eae 0xaec163830705c6 0x284452283870816))) (q (q (w 0x11a43a287530e8e 0x5c3a885390066 0xe841cf805b0e96 0x1d6c1d486c7074a) (w 0x69412988c2834b 0x6963ad84690e8a 0x3ca0f4c9190109 0x76c18385f70032)) (q (w 0x80c31c83870816 0x44409288c30d5e 0xe7c1d486c7034a 0x83401984690e8a) (w 0x3ce3ad805b0e96 0x102c2fb801903d1 0x230c1c381db0406 0x1d2c10686390222)))) (q (q (q (w 0x1abc09186c70eb6 0x16c2348745024a 0x21f450e8084834b 0x21603280ed0366) (w 0x4dc082833b0b01 0x214078840b01d6 0x48c363863900ca 0x5241068079034a)) (q (w 0x94c2938aa70eba 0x8ac3a1875b01e6 0x494357811100b6 0x1963a584690e8a) (w 0x27fc09b89af1419 0x1d7403284d509da 0x1c241298527154e 0x8343a1807901e6))) (q (q (w 0x48c363875b0e96 0x49435781110456 0x14fc33c84690e8a 0x29a2032c033060e) (w 0x16241b08479046a 0x4a457b408589a6 0x65c30a82af03c6 0x2143a787570886)) (q (w 0xe443ae8749086a 0x19e4129852711ba 0x14fc384822b0e86 0x11a43a280170ea2) (w 0x83401983070e96 0x3cc3ad805b0e96 0x20dc037405b80ca 0x184c28c854b059e)))))) (q (q (q (q (q (w 0x1b3c39587430352 0x46c135829709aa 0x1d4438487530b12 0x149c2348745002e) (w 0x1a4431f889c80df 0x80c293806f0eba 0x11a43a287571186 0x1be363874b041a)) (q (w 0x1a442e988490e41 0x10d43a440858eba 0x1b6c24a874f0722 0x3ae23487451072) (w 0x1d2409680550989 0x78c57b8391069a 0xaa415783f504d6 0x1d1407586150c92))) (q (q (w 0x214271874b041a 0x194234801d00de 0x1b1c019814901e6 0x1d6c00b875100b6) (w 0x26c04c89c681d7 0x2a5c05582190be6 0x1d0c54481f904da 0x222427185390456)) (q (w 0x5c3a886c7010a 0xaa40e2826b0c12 0xf1415b869b0c0a 0x1d4c07583c90a4e) (w 0x1d2c106812d0e8e 0x1bc30a82af15ee 0x3cc032805b003a 0x1d143ad80330292)))) (q (q (q (w 0x17940d8408588d2 0x26c24a849b02ba 0x20e414e84c70db6 0x149c44480eb010a) (w 0x1d2c3a287530e8e 0x11a400e806f0d8e 0xcc079806500b6 0x159a019c8c30eb6)) (q (w 0x16e120801d0956 0x282a032c0a30585 0x13d43a580c7039e 0x1ce43ae858d06de) (w 0x205202dc2a300b6 0x294028406f8082 0x2961078050810b 0x142075c25f00a1))) (q (q (w 0x80c11c40ed82ce 0x3ce101818e81e3 0x8ea082c56100a1 0x80c133411b8406) (w 0x5260bb80508253 0x9920aec2030c7d 0x80c18e41678406 0x63e10181b882ef)) (q (w 0x1420d2c2030375 0x80c07e41b384c6 0x6e6101868281fb 0x1420ddc20304d1) (w 0x33c02841c583a6 0x33e05a814e80a3 0x15b4415833307b5 0x148c1d3414f8a8e))))) (q (q (q (q (w 0x76e39986ba83a7 0x17f20f4c6150c55 0x20e421642038146 0x15ba106c527112a) (w 0x9d40fc88fd0822 0x83e12985470a4a 0x1e9210ac2c90931 0x7e410c41cb8396)) (q (w 0x2a2c12785ec8433 0x29da0c8c6050322 0xbfa11ac1f904a2 0x21d4489423981a2) (w 0xe0c22c423b904e 0x97e11b87e0849b 0x1b4a131c2530b51 0xe3404b80a100c6))) (q (q (w 0x99e2ae84b684cb 0x9a6181836700d5 0x9f63a582330f31 0x3c2159c2b301e1) (w 0xa2e15989510516 0x59421381c1003d 0x16040c2828a8383 0x2d440de41858526)) (q (w 0xa4e19587588517 0xbfc23a828b01e1 0x244188b51058e 0x1844129834e8517) (w 0xace3a587450eba 0x94c39783b30fe5 0x1d641cf82b2856f 0x7040c28a430882)))) (q (q (q (w 0xb8c19f88cf001a 0xbfc23a845f0682 0x20c45a882c705ee 0x61614582250012) (w 0x3b40a482670149 0x3452181c1030a 0xbdc18182e3119e 0x2441882ff08e2)) (q (w 0xa143ac40a5858e 0xc1c23a8b51038a 0x20c416382ff014a 0x6f407840ed8012) (w 0x52410888648293 0x20841c987f2830b 0xaa430a84c70fc6 0x1cbc078821f04d6))) (q (q (w 0x4440ab81850546 0xebc19280c9084e 0xe7c1c083bd0776 0xbac01b803908ea) (w 0xb1c17b82ff08be 0xc1c07680091062 0x1fca0c2cb51014a 0x150408b8681041a)) (q (w 0x1cbc29183291152 0xfa42cf86170eb2 0x9ac146828f03ae 0xbac01b821f018e) (w 0x1d0a063c2a3012e 0x1cbc06387590e4a 0x257c37640c7812e 0xa343d587990f52))))))) (q (q (q (q (q (q (w 0x87c144822504d6 0x150433f88470292 0x31c3ac83290a46 0x251c24984b3095e) (w 0x5dc0c28a43034a 0xbac01c803701da 0x11c422f80a5060e 0xbfc17b844108ea)) (q (w 0x2441882c716a2 0x275c18d84b6806f 0x2d6411b886302be 0x1d62052c037058e) (w 0x29605280090462 0x29401b868d0509 0xbec18d8336814b 0x20c4163847710c6))) (q (q (w 0xa4a063c0370012 0xb1c0528b6108ea 0xde00480371062 0xec41aa40a5818e) (w 0x10e0218558818f 0x10c044804b09c1 0x27740828a3500f6 0x1abc120825103c6)) (q (w 0x25ac15482ad0676 0x294c13589e70522 0x5c384814b14e2 0x1d6423487450246) (w 0x19e2021c4e30082 0x10c0fd82a904a2 0x1d6423487450246 0x123c11140438082)))) (q (q (q (w 0x88a025ca7104d6 0x1d14025875d004a 0x12e020875908d2 0x177c16d82dd00e1) (w 0x27d42dd86a7071e 0x1c613980b50a72 0x22ac0cc8ac30969 0x1d74538858313ba)) (q (w 0x1d242fa85c500e2 0x91412a81eb03ca 0x209c54383910482 0x1b9c1e6804b0e86) (w 0x48c00b87510ea6 0x1043ac84690e8a 0x294510404b89c6 0x1d403540719596))) (q (q (w 0x50405080a3007e 0xd9c1818709119e 0x11f427f840480d7 0x1efc59e833f05c2) (w 0x541ca8749014a 0x1d2c29f8269011a 0xbc200ac14106ce 0x1b9c044c82d052a)) (q (w 0x211c48e89ff0e86 0x184428f85410cfe 0x211c04440ed8a5e 0x184428f85410cfe) (w 0x15450540898a5e 0xaca00ac74b002a 0x87444882250b02 0x1d0c20580490192))))) (q (q (q (q (w 0xffc373839f0112 0xd1c1a4807900ea 0xd9c3a58041002a 0x1d1200ac14100d6) (w 0x151c4a4882d09b2 0xd5c1ee86e70eba 0x50400a83b3090a 0x147c2a0867f108e)) (q (w 0xd9c3a5852f0c22 0x1262c68a58802b 0xd3c1d583a3102d 0x79c13580490eba) (w 0x47c31582a90eae 0x1d4c3a2801d0e66 0x126363832d0e8e 0x12402ac1bd1415))) (q (q (w 0x1504344861d0082 0x1d2c29786110a3e 0x1d2a00ac0150d5e 0x4ac2f7404980aa) (w 0x151c4a486e707be 0x282a02ac7450ad2 0xf7409d83ff0d1a 0xecc02480550eba)) (q (w 0x150433f8847002a 0x147c020852f0a7e 0xffa00ac74b0c22 0x1ae1ee87070a12) (w 0xaa420c82531121 0x183c13c811902da 0x1a9c373843b0c3a 0xf7c1a2833f00e2)))) (q (q (q (w 0x1ac3ae85ef00aa 0x104308853f0276 0xecc00a84410e96 0x247441e40558e8a) (w 0x5b420c83950e86 0x10ec30780a1026e 0x1d7449480710d4e 0x1b9c1a28347067e)) (q (w 0x4f41ab83ff00d6 0x1d1402a86af06ce 0x11043a586110a7e 0x1561d980dd002a) (w 0x4fc513859d0241 0x541d98055037a 0x9e40f1850480ab 0x1b9a035c52f04ae))) (q (q (w 0x1844088806b0262 0x1b9c08a806a8113 0x7404483ff07be 0x1c1c3ae80490e8a) (w 0x1d2c020861106ca 0x8b2044c0550d8e 0x2245138a170a12 0x22600a84410a7e)) (q (w 0x285c28482c70061 0x110429f8013144e 0x1fc03e81808027 0xfdc425834b0dce) (w 0x1c742e7802f0eba 0x25644838745003a 0x6f405282e10662 0x1d2c308851f0082)))))) (q (q (q (q (q (w 0x2241cf80550882 0x4c03884d106ca 0x563a58a0b002a 0x4ec1ff83b907d1) (w 0x1d2c1ca874906e6 0xbe2b480150e1a 0x454505837300d5 0x156363874b0c22)) (q (w 0xfac18380470165 0x15437380150e1a 0xbc3a58041003a 0x1d2c50580490e8a) (w 0x284023805a803b 0xf843738307039e 0x13dc0888a030e62 0x1d1400e875d0b1a))) (q (q (w 0x1d2c308851f0092 0x2bda00ec0150e1a 0x73c054868b094e 0x147c29783f9060e) (w 0x54386874b0c22 0x1d1400e80130eae 0x1aba017c111037a 0x4ec56a86c70c8e)) (q (w 0x1a2430e870d005e 0x147c2a081bd0e8a 0x743ab80130a5e 0xbe3a58611002a) (w 0x25fc0768039043d 0xb043a1820505de 0xf84373830705ea 0xbc20383ff0aee)))) (q (q (q (w 0x4c296870d0082 0x1d2c3088015003a 0xf0c2e98750805f 0x167c12483fd058a) (w 0x10429f802f0eba 0x2a433f88470e1a 0x14bc28f85410a5a 0x5400e87570026)) (q (w 0xbe3a58611037a 0x14b4017837502c5 0x187400a81bd0e8a 0x7400985410d12) (w 0x1d2c29786110a3e 0x17b2009c74b1416 0x4c59d40158042 0x762918a988027))) (q (q (w 0x19e2009c0130e95 0x1d4411587430562 0x1d642348745002e 0x8ac3ac402f8026) (w 0x166c51f40398026 0x1012023c0130eb2 0x1c341b280498262 0xbc3ab859b008e)) (q (w 0x28fa017c0130eb2 0x1d64017875d0b16 0x22541db40478026 0x1d0c0d486151186) (w 0xa5c26a86af0c56 0x2a841b38af7081a 0xdec202875708fe 0x11c386813109ee))))) (q (q (q (q (w 0xbcc2c585070d8e 0x1c243a9802f0eba 0x1d1400b87510e8e 0x4c3ac83eb08d2) (w 0x24442c988ae805f 0xbe0098759005e 0x11e13980b50469 0x230c09d86c7113a)) (q (w 0x14e423487450222 0x1d6400b87510e96 0x15601786e70026 0x1d2c232869315ed) (w 0x4c3ac84690e8a 0x1d3c53d880e80b7 0x196c02d825b0232 0x1d743ab89290d46))) (q (q (w 0x162c2cd82f90eb6 0x1541ff84010b26 0x11a43a280170ea2 0x4c3ac83eb0e96) (w 0x1d0a02ac02f0dce 0x1d14461822b019e 0x1d443a5853908d2 0x4540098759002e)) (q (w 0xec41d9875b0d8e 0x1d1401786e700aa 0xbe009875908d2 0x2bc41a480d90215) (w 0x52c2c1870903ba 0x1d340198a710522 0x1560098759005e 0x4b43578af709dd)))) (q (q (q (w 0x1b9c30c867300aa 0x8d402386cf0156 0x8ac33c874304a2 0x1d2c29c885f0882) (w 0x48c06e80170ea2 0x29c413584690e8a 0x2bc426987570976 0x52c2c1870903ba)) (q (w 0x1d64017874d0066 0x11bc03d40558026 0x16e2c883630a8a 0x1a9c30e80430095) (w 0x1d2c00b8751143e 0x1d34348875d0066 0x15401c81fb005e 0x4c3ac84690e8a))) (q (q (w 0x12e02d87568087 0x1d34019874b0086 0x10e0098759005e 0x164442d836300f5) (w 0x2d143734055877e 0x1d741c8860b0e92 0x28446183210b06 0x1d1400b87510e12)) (q (w 0x1543ab8743077e 0x1d3401980430d8e 0x1d64234874b005e 0x4c3ac822b0026) (w 0x124434684da805f 0x1d6427185930762 0x94446140438026 0x2d1430e86c70d9e))))))))) (q (q (q (q (q (q (q (q (w 0x9d41f38a1f0d4e 0x5c3a887090ad2 0xbc1e184690e8a 0x1d343a180130eb2) (w 0x230c3ac40558086 0x11c373405b8026 0xeec3638b290246 0x14e42348745077e)) (q (w 0x1d6400b87510e96 0x12fa035c02f0026 0xc8405080f30252 0x16c03588e512e2) (w 0x1d3402a875d0b06 0x11a400b87430086 0xe4009875909c6 0x7e428682088087))) (q (q (w 0x230c04b8241065e 0x1a8c248836b0cb6 0x118c50f874d0c0a 0x1d143ae81fb0722) (w 0x2a3c01783c308d2 0x10c3a482d709c6 0x1d6400b87510e96 0x15601c87430026)) (q (w 0xdac1f080a10235 0x284c2c180170922 0x1d6423480551186 0x1d24271802f0026) (w 0x12c01c874b0086 0xe600987590e96 0x7ec2a389fd1455 0xf0c3a585390eba)))) (q (q (q (w 0x1d442048525005e 0x1d642348745002e 0x7e401c875b0026 0x21c23f40438e86) (w 0x10c03689e30eae 0x5c11588c30e86 0x1d6c3a584690e8a 0x1d6401c80330e9a)) (q (w 0x2a2a021c74f0026 0x1a9c0b8860f0c4a 0x94c0fc8a7911c2 0x230c3a181fb0a4e) (w 0x1d1c3ae85470456 0x11a43a280170ea2 0xf0c3a580130eb2 0x103401c875b005e))) (q (q (w 0xa6c1c3404b8086 0xf74373870d1616 0xbc021804b07c2 0xe4019874d0eb6) (w 0x248a021c0130eb2 0xfdc0b584a50152 0x21ac35086510eae 0x1d742cd846905f2)) (q (w 0xcc3a680430b16 0xe43ad802f0786 0x5c3a8874b0a72 0x822025c0130eb2) (w 0x230c01382530862 0x146c28682b5071e 0x2a3c16b86430866 0x12c3a780370e92))))) (q (q (q (q (w 0x181441c86330cb6 0x151c35386a10d46 0xbe43ae875710d6 0x1d34021858b0b36) (w 0xf0c01c875b0066 0x1d143a58539005e 0x1d6400b84690ea2 0xeb2009c7470026)) (q (w 0x6ac475402f84ee 0x145c311802a8067 0x14cc4e4856d0326 0x23c401388428057) (w 0xe628c81f6806f 0x1592021c2750d9d 0x10fa025c517142a 0x8cc00940558b32))) (q (q (w 0x101c084830680b7 0x166402a81430762 0x1ae19d898280ab 0x2d4a036c131164d) (w 0x2f442185e904e2 0x14c40fc80030122 0x28459388c880e3 0x94436f807b8276)) (q (w 0x1b4a03ec2410f4e 0xe5420e825100f6 0x904389859300fa 0x1f9203dc055036a) (w 0x19ec08886f30e72 0x6ea03ecb2700da 0xdfc35b80ab0282 0x161c27287e503d6)))) (q (q (q (w 0x25c03e89770fbe 0x187429f82110e4a 0x14842a086890c1e 0x1543cc85310fae) (w 0x1f5c12f8453036a 0x2bac411407d80f6 0x220c09882990192 0x82404b82370e02)) (q (w 0x185441b88950e1e 0x1fe0fc83b10c26 0x4c40dd890d11cd 0x1cc21b808c810f) (w 0xd5c04380a3112e 0x78c0f586c100a6 0x206c4118275054e 0x1c04098806d0806))) (q (q (w 0x2261d880550422 0x6d4044852900fd 0x36a03fc2370ffa 0x1b7c0888a051372) (w 0xa9415f8a77012e 0xec429e81f90a52 0x2d413980fb0ffa 0x1ec176807f036a)) (q (w 0xe5411b805502aa 0x15411b87a700fa 0x1ee009807d072a 0x1ecc2578a3d03b9) (w 0x1ea03ec3b10b0e 0x5e42ca83b110b6 0x89c009407f85da 0x1fe03f80928113)))))) (q (q (q (q (q (w 0xaac380866f0c25 0x2a613a81110262 0x201c11f817d10d1 0x184c337844b0e02) (w 0x2a413a81b3054e 0x80c006863d12c6 0x1cdc03e88230762 0x24c03d80550f4e)) (q (w 0xbb40bc807f1036 0x3c4055893e8167 0x84405480b31362 0x15403e88230f4e) (w 0x5e4049807b0e6e 0x182c40340a985da 0x764380803511a6 0x220c043809f00ea))) (q (q (w 0x3e407a80f100d2 0x14412886df0276 0x9042b284b10836 0x208c3d382111036) (w 0x341c3805500fa 0x258c1d882030e6e 0x273a01ac1790c7a 0x20fc36081411256)) (q (w 0xd405481e303d6 0x1cdc31e800d12c6 0x1543d3807f1036 0xec4049807b0406) (w 0x23201ac2ed02f2 0x45402340519256 0x142c43640478a7a 0x8bc1c580698c26)))) (q (q (q (w 0x9d429e8a770552 0xdc41b4407f83f2 0x7bc0ea84231262 0x3c4028818b0312) (w 0x47c360803f00e6 0x1c0409888e700fe 0x1b7c44b8251008e 0xd404b850f0142)) (q (w 0x1e9c101807d1046 0x24c108805500f6 0x1cdc17681790762 0x13740798562806b) (w 0x1f613d8844807f 0x20dc42389d911e1 0x4a03fc2830a6e 0x9d40e3408788e6))) (q (q (w 0x10e453e843c813f 0x14e02980128153 0x1f02059c35b050d 0x1c5c03d814d0e62) (w 0x3aa05ec3b10f2a 0x20642f687ed0402 0x15c401384bb039a 0x274c44a810103fa)) (q (w 0x1854222874b108e 0xaa44548ad10c26 0x165438f87db0482 0x148402a879904ea) (w 0x158c03d87c10fae 0x21fc42c81110786 0x16541d8807b0f82 0x2f43f2853f12fa))))) (q (q (q (q (w 0x16541d8885b0f02 0x3662338012817b 0xcd206dc47b0025 0x3ae1a98329088a) (w 0xe343a582270179 0x34606882f6817b 0x4a022c0450025 0x1cc44b40ed82f6)) (q (w 0x3ce11b801281e3 0x1dfa080c0a50f85 0x115a082c785014a 0x23c2085c25d0752) (w 0x140a08bc60f0386 0x2fa08dc57b1026 0x211c0a740bf8022 0x4fe4b48572826f))) (q (q (w 0x1e020a4c0410da5 0x634009414b8082 0xd61ca8034829f 0x210a0aac48d02cd) (w 0xecc089415f8a62 0x58e29882188227 0x1a7a01bc531006d 0x14ac18f41678a76)) (q (w 0x5de295824882d7 0x5720bdc0dd0371 0x12241e3415d8a4e 0x45608a81d282fb) (w 0x9fa0c0c2530419 0x14a427c418584a6 0x33e29e80ce8313 0x5ba025c50b0095)))) (q (q (q (w 0x7e4235416f8a76 0x6660f88012831b 0x4a0d2c4610025 0x7cc00941b388da) (w 0x6f60f680128373 0x4a0c5c18b0025 0x134009405980b2 0x5860b08012809b)) (q (w 0x4a0c3c1870025 0x2943cb4013836a 0x36c17f41b58f3a 0x51e0dc81468383) (w 0x6660cc81bd034d 0x3220d3c253152d 0x23445a041bd80b2 0x716003842e8387))) (q (q (w 0x74e02c80db05f9 0x75613a8537042d 0xc43ef84550f81 0x6c5ae800d0952) (w 0x110400582cd083e 0x22a005c3af071a 0x542006c08f005a 0x6416985c1081a)) (q (w 0x92c07c85f30646 0x694210401b8482 0xc61ca877e805b 0x1c2a045c0890efd) (w 0x5460af80ab008a 0x1e0a0ebc30b0f2d 0x232c06f41d98112 0x33c45240df8142))))))) (q (q (q (q (q (q (w 0x2d5443941dd8222 0x4fc33f85410882 0x3ec31b80cf106e 0x4fe29787e70a42) (w 0x226a0f2c0bb0931 0x1e0c0ee80c9027e 0x4fe02c89cd0112 0x7762208a9b158d)) (q (w 0x34406d82e114e9 0x150434081970fde 0x4fc00382c903ba 0x28402c89cd04a6) (w 0x14bc05287e70a42 0x37c1aa87f30faa 0x2b343ea40078026 0x1882003c00701a3))) (q (q (w 0x1c45d40df84e6 0x17c40cd818c800f 0x115c2a4849b0c52 0x4fe12985270aae) (w 0x19f207ec0fd0841 0x2120b2c2d102ca 0x65c06680971216 0x1c940ec40859072)) (q (w 0xa9c0f1814e819b 0x804265816d02ae 0x7640fc818911d6 0x1ec4066809b0132) (w 0x36c307861d0fd6 0x1a2430280850fde 0x1f5429c83350d02 0x2943f3899d04b2)))) (q (q (q (w 0x4c02c83550fe6 0x1c36a87f102f2 0x402066c0f30faa 0x22ec2148873089a) (w 0x3b421d40cd819a 0xb2411c410185ca 0x133c08080590932 0x2b1c22987c3031b)) (q (w 0x5c3f884410fce 0x3420ecc0cd0fd2 0x6343f740d1814a 0x1a243408605010a) (w 0x1fcc0d98259066a 0x26740ec81790a5e 0x3443ea83550fce 0x3343f480170fe2))) (q (q (w 0x1a02003c0070daa 0x1c9419a8097032e 0x1e00389cc802f 0x3360d281610435) (w 0x261424f81450829 0x5fc28d81ff039a 0x194441c81d50426 0x1a041c5861d0c1e)) (q (w 0xcd42ed84d70d12 0x151c29082750a56 0x2ac55c869a828b 0x25c20880c91076) (w 0x94c0d388eb0222 0x111400982b9041e 0xd543f98547028a 0x3443f385210faa))))) (q (q (q (q (w 0x1ec4044878304ea 0x273400387f50fd6 0x13433340079176 0x1d52003c007008a) (w 0xa9c31282df022e 0x14bc13881f9006e 0x346302860f0c3a 0x2c0208bc19303e9)) (q (w 0x56420b41458496 0x139a0bcc5270942 0x25ba0bfc535014a 0x137c183418d88b6) (w 0x7361ef83068327 0x197c0ecc68d0809 0x13424c41dd8346 0x55440a404d808a))) (q (q (w 0x19c03a830682ab 0x36349800d011a 0xb64058817102cd 0x59e05581c880eb) (w 0x7446c8b130579 0x5ca0b8c2510d9e 0x15e20f6c24d006e 0x7be2c684cf07c2)) (q (w 0x10120f8c4af0f5d 0x161c49a868d029a 0x7d612589ba83e7 0x133c2c6818d060d) (w 0x7ee0518498831b 0x7f606d80590441 0x2aca0ffc2531235 0x2262106c5ab0122)))) (q (q (q (w 0x84e24684890d4a 0x9440218069045d 0x8660b0814e80d3 0x126210dc49d0551) (w 0x4f419e800d00c2 0x19c183400d80a6 0x4f4495800d011e 0xfec17f400d80a6)) (q (w 0x19e0048b4480c3 0x19aa047c0091099 0x24130413d8012 0x4e60048138843b) (w 0x12004c0090331 0x160fc80990136 0x2b605880ad0b55 0x4ca021c2510085))) (q (q (w 0x3436040b18d1a 0x3640d81e303d6 0x872099c5bf055d 0x28c078419994aa) (w 0x82a051ca6f021e 0x3c6294827503f2 0x1b7c1df84c312e5 0x145405287fd01e2)) (q (w 0x20443dd881b0b46 0x213c151888b07d6 0x1f8441088230796 0x16c4388857081e3) (w 0x264013854f108e 0x86c309815b02b2 0x67c0348ad1046a 0x7e409182510086)))))) (q (q (q (q (q (w 0x2942034c52904ea 0x36c0fe830705c6 0x117444b89d70417 0x2943fe80690dbe) (w 0x1eec41080f10a2a 0xf2c427888b1022 0x86a034c7e11046 0x94c2a38aa707e6)) (q (w 0x222c13a80690a4e 0x1f8441183cb109e 0x3c603981fa80d3 0xaf2034c0690125) (w 0x66c44a82350402 0x6740d885f10c2a 0xf241e281f90246 0x21e04382188127))) (q (q (w 0x9040cc85010e01 0x1f841df871713a2 0x1ef42cb82ae8333 0x26c0e1419d84a6) (w 0x14a40fc80930be2 0x24e1e483c504a2 0x53c26581b3100d 0x5f20d8c1570132)) (q (w 0x4cc15081590886 0x9b429481f91142 0x4b455883068267 0x4cc0f181eb0d82) (w 0xfbc1848497046a 0x1eec1e480930716 0x25f43c787e11022 0x206c28a80a50ffa)))) (q (q (q (w 0xf2049c84f04a2 0x20c01185a70b86 0xfd404c808101ca 0x22542e3864b0412) (w 0x185430c861b02b6 0x7ac1ae82af1142 0x8e128852903f2 0x234087836d14a9)) (q (w 0x7ec47d807304d6 0xbbc04788e7012e 0x7e40348ab115fa 0x2943fe8529109e) (w 0x71201ec12d0a2a 0x239c0c58afd16aa 0x82404b8a6f011e 0x78c1578615112a))) (q (q (w 0x14a442781f9007a 0x145402c80a50ffa 0x6c201ec6c1025a 0x82446c816d03c6) (w 0x62436782af11d6 0x1a6c30e860f0c0a 0xea424a88890216 0x24c011803d1042)) (q (w 0x1f8440887bb04a2 0x213c3c781f905da 0x206c05287fd0a52 0x2b22011c51500b2) (w 0xb24135857f1542 0x258c05588e704de 0x6f441085a514aa 0x28403384c3024e))))) (q (q (q (q (w 0xfac02c80230dbe 0x1e3c42780690546 0x3da011c51512fa 0x32c1df8565146a) (w 0x28ec41080a10482 0x2d406786df14ee 0x1c041e6804704e6 0x7e44be87e10046)) (q (w 0x1454052884f0f1e 0xd840db81388047 0x161409e8afd09a6 0xaf42a5872a807b) (w 0x34a040c5f1110a 0x176410480e90132 0x1754085869b0c0a 0x20415e849f00be))) (q (q (w 0xea4128852903f2 0x79c0f4405f84e2 0x7e402f808183ee 0x64473405f8752) (w 0xddc0518103167a 0x20e360812d0372 0x8d4123826b00be 0x1eec1e283c90716)) (q (w 0x1e3c4be87e11022 0x3ec05287fd109e 0x295401e882100b2 0x145401180db03fa) (w 0xb7c403409380d2 0x16c441b8ae50bea 0x5b40ac815b0a96 0x1cac05780b70c26)))) (q (q (q (w 0x8d436782630ade 0x25f43f088110f76 0x1ff4294878f03f2 0x213c36f8251014a) (w 0x7f452a803d1042 0x1a428a802301b6 0xb540cd86308147 0x155c0e9815b0d1e)) (q (w 0x1eec2a489d7118a 0x1e3c0fc897d0fc2 0x145405287fd0a52 0x2be1d4884f04a2) (w 0x2bc02f832d12c5 0x1ff440887bb0be6 0x145401181fd014a 0x1e3c13682711042))) (q (q (w 0x1e3c0fc8081109e 0x20c41083a9109e 0xf404980a304d6 0x1640fe80db14aa) (w 0x3ec011851500d2 0xb240e0403d8dbe 0x6f44eb88e7009e 0x145401e80a1024e)) (q (w 0x664410403d8046 0x1c0402380cf0dbe 0x1f840348023007a 0x213c3c781f912fa) (w 0x239c16483428047 0x28426181bd12c6 0x47436086df0e02 0x8c08881250246)))))))) (q (q (q (q (q (w 0x4fa011c515109e 0xf612982af10ae 0x772011c0890045 0x24ac1be404f8b1e) (w 0xec420381210212 0x574349893680bf 0x61408f80e10d82 0x204402f8821032a)) (q (w 0x11c38081311036 0x1fc413a87e10dbe 0xd42cf40698046 0xa8c3f087cf00d2) (w 0x68c4b140699046 0x142040c13111c6 0x78c0f586c100e6 0x23c04b81fb060a))) (q (q (w 0x14a4040859f0762 0x94440d80a50ffa 0x1b7c02387010262 0x8c3f882a30fc2) (w 0x213c03480591046 0x26c01e40518f1e 0x7ac13588fb1112 0xcb45508527023e)) (q (w 0x258c1cf88210d82 0x100445c805f1256 0x7e440887bb0c2e 0xf8409882511036) (w 0x1fc43f080470e02 0x1a4c360405f8046 0x69c44a86150e66 0x1e3c42780c9012e)))) (q (q (q (w 0xf841ff85871042 0x1fc410188e70262 0x120a034c04d0046 0xb440b0801f0452) (w 0x7e06488e7019a 0x185401e809b0539 0x47c0f587331112 0x7ec00f80530d82)) (q (w 0xe7c0d6832d047e 0x206c40887bb00d2 0x11c380813104a2 0x161c41085270fc2) (w 0x25f442786df00be 0x8c3f880510f1e 0x4c434983fe807b 0x132c0be406987c2))) (q (q (w 0xa9c275809904da 0x181433981e3034e 0x1a5c046861d0c1e 0x1b6c19680790d36) (w 0x1a41cf81ad07f6 0x1b040ac815b00a6 0x114424a855301ae 0x7e440887bb0ffa)) (q (w 0x1c0409882511036 0x20843f087cf008e 0x213c36f805f0b0e 0x1fc4028878f12fa) (w 0x185201ec03d0046 0x6f439980970302 0xbbc56a88e70d82 0x1e3c02387010262))))) (q (q (q (q (w 0x2943fe84950fc2 0x17e40d80230fe2 0xb24558818b05fd 0x6f439988e70d82) (w 0x8fc34d81fb0c3a 0xe7c0d683fb0db6 0x2943fe849500be 0x1641f0881b03ba)) (q (w 0xf417683b51042 0x1b7c02387010262 0x1fc442787e10f1e 0x27ca01ec02300a2) (w 0x1c2a028c4070242 0x29c02fc04d11ce 0x1e3c028859f00f6 0xecc09d884f0546))) (q (q (w 0x8c3f8803d040a 0x1a9c53c882080a3 0x18dc1ec860f006a 0x1f8441180510e02) (w 0x19c201ac84f0f1e 0x7c36087fd08a2 0x2084026892b04a6 0x2aac1f0858707fe)) (q (w 0xecc3e7813b1036 0x7e05080230fe2 0x100420383171479 0x208400684ac80a3) (w 0x20dc30980510b0e 0x7c380863704e6 0x1f841d98205006a 0xf409d884f0f1e)))) (w 0x363e780230fe2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,421969742839352174943318755607417142288390),(3,1835104),(4,16174760113),(5,1031448023484145750),(6,9150666034433884094517),(9,52),(10,40805157581136411987640359),(11,2535600817613446976242041622028341),(13,1391897759486874948577451485119261234371816486927870887473846344335404),(14,93091752515155400356765716),(17,136347495702581),(18,4685909879623765975069),(20,886458763716739102561779728391),(21,34897343597547565584627032955580259486736526458924),(22,129757876101284),(23,14093884491595489222703),(24,900819989153112118),(25,93091568025197764837515309),(27,11437526295343385714695),(28,15385147575053326917677),(30,9150666024536534614069),(31,42540468506036443022952400717771669557),(32,16979533911),(33,96718751479049957876867101),(34,1122439),(35,3210026233041367851037),(36,1153045214564843679),(37,881489780646695517812570234948),(38,137),(39,1148541613528064160),(40,633902378285713624793835896952),(41,1187977),(42,16980385985),(43,9445881516150522241184),(44,1646729),(45,193),(47,9150598457897807544440),(48,77682044212921551390539912),(49,93091900341310668878880788),(50,15101173893),(51,139101711098013),(53,127558852681935),(54,139104395993247),(55,68177841971287),(56,51510039270701650262369069227596488723),(58,113945095885357028787609607),(61,1139536065150394423),(62,11437373171306787676191),(63,15237582629110666403887),(66,1032535084664325973825871978556),(67,8892362064610836152453),(68,183),(69,13422362678),(74,15827698258648691277843),(78,51509735019697781544064586912360529941),(79,7646782895130054670844387771473973),(82,1876169),(83,125908846616709),(84,9408884439712437420166),(86,14647012062339440762884),(88,1148541613527785629),(89,111225344855152481691770897),(94,139104395993174),(95,166648580919173126),(99,139103052963936),(102,15504023685),(103,37782141889190203077427231),(104,589389166433523649179636599552648075976751),(108,16175145191),(109,16175145161),(111,287221736372633977464543240212),(113,36573843384974869593858077),(117,1693492563548250213),(118,15503515783),(120,87421174816911),(121,249),(126,343044507402265589730453328231916297682997),(127,262472305979671133941301526556),(128,1071984270166794375),(130,100062269603894),(137,1013431975439212689),(138,38387859353240412939870237),(139,311992928795602617047980539934),(141,6491004975546562053424275075375136),(148,7084410015748688412725),(151,88521222651934),(154,886400735498763035597200941135),(155,4605276767710550536411412497807127082120495134),(162,11363757363134139375636),(163,72846045637914875695186076),(164,139098690887708),(165,139100435718198),(166,1148541615004549206),(167,1044931881714614408),(168,767590832227174784947643146293),(169,114859316620756203868667949),(170,1711506409751666741),(175,11437526295343385714710),(177,11437526291494960676886),(178,940903647243302001817854836796),(179,3456821056428590460470405374140422697229893636),(180,1044962121103253639),(181,38388007003777839204311069),(183,1052364497245899770231578312751),(184,239480563516153135017815325840534391778520714608615430),(185,51177630844841242047513453179290402822),(186,589386673847065438610858665177499052711982),(187,38388007003782237519675452),(188,107599010100150317097590829),(189,309521583664603942804808523805),(191,1135033558257049705),(192,15385147566805177770004),(193,1035927981531652230),(195,1368201),(198,9408924972111030395086),(199,41875144485144063628145144922815725621),(200,324019664058660849744756606079627233096837794954887174),(201,1153054010859176096),(202,314474552821352054828417941533),(203,126035977494082992298827836),(206,8194885799283260360115628999442449),(207,287231407963689860433635999773),(208,8412728730136951906404),(209,1153045213423935648),(210,15638257893),(211,11363757335096324431892),(214,1117016417478754424),(215,113945944534689999508381741),(217,15638257865),(218,105559827742784),(220,16174686353),(221,614076294640225619794312962101),(222,110511657238676),(226,1044961570877145221),(227,7646782895130054670844387771531317),(228,3456780220052196516919280683034774613589639172),(229,16107044928),(230,123710025072799),(231,123708817088660),(232,1720444882952609847),(234,11437553318590417354774),(235,109964048670784),(236,1153045214564786336),(237,792350539227586715109288321053),(238,1153061707440529568),(239,1144046262788145295),(240,1071984270166835400),(242,10671546500),(246,15569100428818861574256621324144993670325546647196985318326276),(247,1148550411634614431),(248,9408979014206778736845),(249,9408979012006144376918),(250,14020088509750529450037),(251,15385147558008279416877),(253,1220742),(254,16174915785),(255,864776898751209525),(256,11363649248705133297709),(258,15101100189),(261,132505111437447),(262,4427117198303550143053237440810335491789471748),(263,314474552784620701765276704800),(265,210015244607553),(266,13490495622),(279,314471831225602389870454767636),(282,292173496603562474858977927190),(285,292173496529775498564542390301),(286,11363739317949035880468),(287,1013423726283423879),(306,11363865454474810548277),(318,704576),(335,1026930674324242519),(338,287228385649131817761157406740),(347,9298154361448183603253),(348,765085332285368784425711026229),(351,292173496529775496914805170198),(371,1080990367828877417),(372,9408924972111030239432),(375,14765596805),(387,1687756),(390,130857454854279),(391,314474553264303625318252920892),(392,3456759802610970310560007358970267057571020804),(404,15436030071),(423,4686036011203080978492),(425,139103656943718),(426,139103254290528),(428,8302025737250995962015),(447,11437553318590417379350),(452,704566),(460,5497674726698989838389),(474,77078356169914583492591688),(480,1711436585125765173),(487,59847953106111429574983815),(498,9408920465212465315952),(521,13154099221),(533,14020097521899533074492),(558,139101711081605),(576,1035937873578999895),(581,114859316620751259287593005),(588,1097860),(594,13134644792563942072388),(603,1135039063399170220),(604,633901471333153050184327495884),(608,108203030288100962167349295),(609,13758963869),(613,3456759802611396243640586916833859183545827332),(614,9150233644881338966047),(623,1153054010859167904),(628,8486529181490973843486),(632,13577312602188096577573),(633,8195039304452853096163089016373292),(635,1153061708514468000),(638,1148550411231420573),(654,15385134061507276718130),(696,1720444884026638398),(728,1823994134176776196),(729,3318039),(730,900825486711251008),(731,11437553318590417379366),(734,3514653),(736,15237560108917600305202),(749,4686036011203080994878),(754,3252517),(757,1148550411231821983),(761,1783483730447679532),(762,1819512527466643500),(770,3547445),(771,13577312602188096593959),(775,3547447),(782,3547457),(787,3318105),(795,11437373174605322559519),(798,125909182554260),(800,905311496569012357),(808,3416421),(811,3383655),(815,140202833862860),(818,13826097238),(820,123708548292741),(823,15237582609869884022815),(825,3481969),(837,299617157098853693286259228704),(838,15101206729),(841,15101206673),(850,14093884496544365289527),(857,1135017065582633047),(871,11806353092076257116189),(882,1148557009375518910),(887,67),(899,1148550411231920335),(901,123705595445384),(902,15101305038),(903,11437373174605322534943),(907,140204713058509),(910,77078319244940828349309135),(914,4464580473187998277652),(915,1148550411231764639),(919,1134992872366907445),(920,9408924968812025708745),(922,299617156655956188533887336477),(926,299616552193046385068060434461),(952,14905446628856040955950),(958,8892375602350102446216),(983,1148557009039925468),(985,140204713017569),(990,11806479192865823432736),(1021,1080990369707925609),(1025,123705863176220),(1051,3383607),(1052,3416445),(1053,14020088513050138124341),(1058,11437373172956055117855),(1059,3383679),(1063,983104),(1074,524342),(1080,1148557008301686972),(1085,10603724830),(1088,11363739315200122454036),(1094,716158662347915399),(1098,3416373),(1108,299617157098853693286393544736),(1115,140204712927420),(1119,83021986971678),(1120,1040445326731427912),(1124,76473413554704755757129876),(1125,112713432014996),(1131,8892371098750474584199),(1132,11363649242107862032389),(1133,38385793119740276106379296),(1139,1116980128896811128),(1141,11363716799950899028004),(1146,8855464076159572877366),(1147,1148557008704381135),(1149,287221736446443471758726266900),(1172,14093884498192089227295),(1176,9150598493085333971064),(1185,77380587588826834210095264),(1186,8855256897381701705751),(1187,14765555869),(1189,8486529194685113376822),(1193,125358151663716),(1206,38388007003766291043885087),(1211,9445872508401713160340),(1212,11437553330685045284895),(1213,1080989268317249641),(1214,16644489335),(1219,6288141243361353542473613765419039),(1221,9372026978707803414633),(1222,8855464076159304409142),(1223,9371972920119112179817),(1224,8412616104406569263134),(1226,8412616117600708796470),(1227,9298240002412830990441),(1228,8855464061865653248028),(1231,109959283744854),(1233,9298185943824139755625),(1237,13422764129),(1244,125357748953229),(1247,14020088509750529499195),(1310,9408956494009484279928),(1312,1873563973359403112),(1315,14020088513049064284205),(1318,1148545463832142025),(1319,1153061708514517214),(1327,1400686012485501032),(1331,8892344050210917433480),(1333,139104060145821),(1335,905310946343420049),(1358,11806488200064943972400),(1361,9150670551779219439736),(1375,113263121064079),(1386,1013431976714641553),(1388,9371981942711529709673),(1393,1035953272043544681),(1400,16980353230),(1413,15369617605),(1417,122406174444905658178387972),(1427,139104395993248),(1431,139104127590606),(1450,8560329695528098078856),(1455,8486529200182671515712),(1460,8855464081656862548032)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506472 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x208408984cd019d 0x4ec3f083b5147a 0x8c3f884c305da 0x74431384f2803f) (w 0x7c41183d90736 0x183c44a86a70402 0x239c38086370c12 0x294334870b0ffa)) (q (w 0x8c3f887e11022 0x164176881b03f2 0x1e3c427803d001a 0x299c07881ba801b) (w 0x7e09881b900a6 0x16342f584df1545 0x6b41ff40358262 0x299c00f810700f2))) (q (q (w 0x1b041bc81b900a6 0xd44118195023e 0x2044098806d1042 0x3442782a30f1e) (w 0x1c0201ac0230fe2 0x213c3f08035008e 0x2a8c1ff40358f1e 0xecc09d80651262)) (q (w 0x196026870a807b 0x8c3f8803d00bd 0x208c2c68050807b 0x18dc30786a71252) (w 0x2c9c410803d0e02 0x1b7c09d83b3040a 0x8c3f887e1006a 0x224006884f0f1e)))) (q (q (q (w 0x8e08f8194801b 0x1ffa006c0f30019 0x2944004035814a 0xe5c003403d8fa6) (w 0x17e1a9880880a3 0x7d2034c1490dc1 0x3429181450826 0x1a0441c86890c0a)) (q (w 0x1f8c02a879880db 0x1e60a5879080e7 0x3429180331539 0xe540064033849e) (w 0x148c0d785408103 0x103c28e4083801a 0x1a040068523040e 0x1f52046c6890c0a))) (q (q (w 0x1bc3ed407380e6 0x15c428b8134811f 0x9d410986a50056 0x24e02087c08057) (w 0x73c0778129007d 0x1a341fe814d0e2e 0x21c42c381f3037e 0x10406387e50f5e)) (q (w 0xfe00683550126 0x24e0ec81a30399 0x291a04dca4d060d 0xd6201cc8390072) (w 0x5aa051c3b3039e 0x2be0068495089e 0x1b72051c12b0145 0x1b8c36c86c303de))))) (q (q (q (q (w 0x1bc40f787cc816f 0x1b72069c7c70fa6 0xc1a06bc6ff0146 0xecc05187050e0e) (w 0x1c7418340e1839e 0x36c05280e10dc6 0x1c3206bc1cf01ae 0x36c05287310e3a)) (q (w 0x1bdc05186d681c3 0x1df446b82148147 0x602072c0db00b2 0x94c24a8197012e) (w 0x1f0422987d681d3 0x3c6072800681df 0x2f600380bd0fc5 0x299a078c0f10fbd))) (q (q (w 0x3c407740f38372 0x642077c7d9001a 0xcc2db803700e2 0x1a3c30e860f00fe) (w 0xb4249842b0d36 0xae4103820902ae 0x34291827504a6 0x151c0fc840d0dde)) (q (w 0x2c0a68a4e81e3 0x1e6407887e50b1a 0x1e0405e87db00b6 0x22407780070fbe) (w 0x113c3eb400b8fb2 0xd7c17e40ef801a 0x77c01d40f79182 0x190424c82e50202)))) (q (q (q (w 0x16dc1bf816d0156 0x2943e0403b80b2 0x2c077800d08aa 0x3dc0fe83068017) (w 0x1f6406c82ed00b2 0x133c38e81e081df 0x150404f87e50207 0x14fc044878112fa)) (q (w 0x364377800d0a46 0x1f7c07785510fb2 0x1c3ef80bd04fa 0x1400e41078016) (w 0x7e430286ef022a 0x1a243078275006e 0x7600685230a82 0x9f2084c0890f19))) (q (q (w 0x42e2a384951076 0x6cc09d80f70075 0x743e086d300b2 0x1cc044878100f6) (w 0x183c41c810b0fc6 0x14ac2a086890d02 0x1c27185230ad2 0x25f201dc7d7001a)) (q (w 0x3a434085410112 0x1ce00685230a7e 0x3b4061821f0f01 0x7ec4a187250252) (w 0x9040df80970142 0x161c45b8977018e 0xa8c03987e30f66 0xec3f287d709c6)))))) (q (q (q (q (q (w 0x1f6413e8007001a 0x23d201dc1070016 0x2bc36640c38112 0x16c3cf40af8f3a) (w 0x41e1ee8a4e81ef 0x27c3f282e90b1a 0x1e044be854104fa 0x1f7c05e808901de)) (q (w 0x34291853f0fb2 0x3be01d800b0dde 0x75436980ab00c9 0x1504344860f003a) (w 0x2c00685230a56 0x196044878103f2 0x12dc0d4807103d9 0x23ac0ab8011005a))) (q (q (w 0x94c39280970c7a 0x1bbc00685230aa2 0x2cba016c1f9081a 0xb43f187b311ee) (w 0x1504344860f0c0a 0x1f94044878112fa 0x1f6c3ec827d00ca 0x2c00685230a7e)) (q (w 0x1c07784e30076 0x39404480308017 0xb6006800b000e 0x422018c0890f21) (w 0x3440ba402d805a 0xee208883b0d36 0x3429186f70df6 0xea032c2530dde)))) (q (q (q (w 0xe5407287c50f92 0x94c15c854111d6 0x1bbc2918547013e 0x3400580070a5e) (w 0x394359403b84ea 0x1c00680410076 0x2043cb403b8016 0x16c072800b00e3)) (q (w 0xee01680070076 0x167c2a0809312f5 0x148c29f82a3013e 0x4c400685690dde) (w 0x25b437f81cb01df 0x14bc020803b103a 0x34016800b000e 0x138c044898c805b))) (q (q (w 0x30c0bb403b801a 0x138c29182530076 0x2c0208031001a 0x1944754031801a) (w 0x94c07782b90a82 0x148c2a3896d013e 0x104003852f0dde 0xee13a800d0016)) (q (w 0x1c0c1a683c30091 0x19cc2db8607005e 0x183c0ba88470cde 0x1504344867f0d0e) (w 0xec4cb87ff00de 0xa8c2cf803104ea 0x14bc37785230a7e 0x3402084e30ad2))))) (q (q (q (q (w 0x6a017c00b000e 0x814050867f00fe 0x5c2a380930766 0x167c05780830a82) (w 0x2da43ce87a10f52 0x138c2b485230a7e 0x16c098800d03f2 0x1c00680410a5e)) (q (w 0xbc43d802f0016 0x25e44cb8a5e8037 0xbc432801b12da 0x2c29785230082) (w 0x6e01684e3001a 0x133c1b981fd0971 0x2243c989950b1a 0x46a016c0d9001a))) (q (q (w 0x1c7418384df0222 0x2243c9858d099e 0xb42a086890c3a 0x424006852301b2) (w 0x7bc072898e805b 0x4440c9402f801a 0x263c067858d0e3a 0xbc07289a31322)) (q (w 0xbe06c800d0082 0x1c3c072839501a5 0x15040fc86890c1e 0x14bc291802d005e) (w 0x2c003801b0082 0x1742d8402f801a 0x47c04a80e7033a 0x185408686bf0196)))) (q (q (q (w 0x22542ba83cf0b7a 0x3b408082e50c06 0x7ec062823d0042 0x94c40686ef012e) (w 0x1640068041103a 0xbbc16480608043 0x79401080c88063 0x2c404980b70062)) (q (w 0x1c07d813107c2 0x8602c881f0016 0x130c35f83e515a9 0x33c4cc81190766) (w 0x844a286ff057e 0x7e4108844112f6 0x94c40f852f005a 0x6c020802f103a))) (q (q (w 0xee006800b000e 0x1f32010c1b30041 0x261c37f8021072a 0xec2a086890c1e) (w 0x148c0168211005e 0x1c00d80410a5e 0x2902010c00d0016 0x1e43c2898d01d2)) (q (w 0x138c006852f0a46 0xf3c30a81da805b 0x8f407682e5112a 0x794064809703f6) (w 0x2c404989990062 0x94c22784410262 0x34271897b00b2 0x1aec5aa8306805f))))))) (q (q (q (q (q (q (w 0x33c4cc81190986 0x16401786f7008e 0x265c4bd844f1316 0xb427180410882) (w 0x322017c00d0112 0x2c40f2872f0732 0x6cc049859f0062 0xa8c006853f00b2)) (q (w 0x5c14f403b8262 0x2c006852f04a6 0x1760c380a88093 0x25c050872f0e49) (w 0x1243594061801a 0xb401784e30076 0x6c02080210112 0xee006800b000e))) (q (q (w 0xec37b80e90e05 0x1a24340860f0e1e 0xb40fc802f0a82 0x14bc29180210112) (w 0x1c006801b0082 0xbe43280218016 0x40c01dc05b0f55 0x3402080d901ca)) (q (w 0x1960a1804e8093 0x344c5897b16d2 0xa0400a80c080df 0x1bb4055884502c6) (w 0xf040ff80b10e16 0x1ea424a80170916 0x1c020879d0f42 0x1a24302860f0422)))) (q (q (q (w 0x148c2a086811072 0x164006800b0a5e 0x5600381cb00ca 0x81405089b901f1) (w 0x9740ff88030766 0x1e743d480170482 0x540e5805b001a 0xbc024806f0076)) (q (w 0x14bc00d80410042 0x56006800b000e 0x3420683950209 0x3c41ca87c88037) (w 0x6c359800d014a 0x29400580410112 0x16d2010c00d002a 0x54052800d00b6))) (q (q (w 0x632010c0210016 0xf2017c58d020e 0x34206802f072a 0x54044801a805f) (w 0x15d4087401b8016 0x1c3421e8401157e 0x7ec11f80ed061a 0xf61f081310142)) (q (w 0xf4064804500b9 0x2a01ec1310fa6 0x79401e40458102 0x23ac0ab80fc807b) (w 0x44404b88950766 0x33c15286090da2 0xf43788637008e 0x6942918253008a))))) (q (q (q (q (w 0xa8c06680a50082 0x54010802f001a 0x1acc00d800b000e 0x54052800d0082) (w 0x18c366401b8016 0x8600680970142 0x16c00680a503ad 0x6f200ac0150036)) (q (w 0x4c40f281a7012e 0x25b413a86f90572 0x6e3c3800d00be 0x202c017c65f01c1) (w 0x36c0fe81c50036 0x1c006801506a6 0x5a00dc0590016 0x1e1c00d88050ff6))) (q (q (w 0x17c129852f0112 0x543fb800d0016 0x3400580150902 0x6c05284808037) (w 0x3dc005800d002a 0x26ac006400b802a 0x2c1c98388802b 0x2a00dc00d0852)) (q (w 0x116006803d8726 0xf600684290079 0x34214800b133e 0x81c05f82088093) (w 0xc3a02ec00d0a46 0x17e107841107e2 0x7ac04b8a6f0d6d 0x113c45f87350e4a)))) (q (q (q (w 0x1b9457887df05de 0x1f940068531149a 0x3ec12880a50fae 0x20dc01b800480cb) (w 0x9ac36788fb0c26 0x1bbc29180fb00ca 0x48c006853103f2 0x51c0de406584a2)) (q (w 0x25c0ab87df029e 0x67c227816d0156 0x1cf411d82bf01be 0x94403286f304e6) (w 0xfac29180dd0246 0x7e415184290016 0x164006801b0a62 0x12405287d70366))) (q (q (w 0x1b4c261809a80cb 0x1243f281b300ca 0x5e227801680cb 0x1240fe81b30135) (w 0x14c400b87df0fca 0x1f5c03287e304a6 0x3400d8049014a 0x34214800b0726)) (q (w 0x9c41b800480cb 0x8d446d822f0c26 0x48c12880250086 0x14c40fc86ef0a46) (w 0x5a2002c275001a 0x1174183849900d6 0x343f180690986 0x81c02f8540804b)))))) (q (q (q (q (q (w 0x9412981c70572 0x1bbc29187d7000a 0x14c40fc84290016 0x1240d980a5001a) (w 0xe4c00d806504ea 0x16214800b001a 0x1e6200dc3930019 0x1602d803d000a)) (q (w 0x13c40b980990139 0xd342c687cd002e 0x1bbc29183ff0802 0x69c12981f9001a) (w 0x18dc37883e10262 0x1b4458985f4804b 0x223424c4027937e 0x3e41c38019009a))) (q (q (w 0x4c412082b70e5e 0xe7c1d980268033 0x1f24068860f004a 0x19cc34088390dde) (w 0x181447580110d0e 0x1c9429185410d12 0x3402087d104a6 0xc2658036804f)) (q (w 0x1f240fc86ef004e 0x181447580110c1e 0x1c9429185410d12 0x3402087d104a6) (w 0x145c01480248007 0xc0fb8153073e 0x20e432b867311d6 0x19fc343860f0c0a)))) (q (q (q (w 0x148c2a086890d02 0x1f4412987c903f2 0x13da001c00d0082 0x2c2a012c58d0262) (w 0x1b44088820500ae 0x943788047019e 0xc57182e70b1a 0xe543cb87d30fa2)) (q (w 0xca400a800b000e 0x16c0068041000a 0x1f5c0b281e48007 0x134039818f0e16) (w 0x13f41ff87df0d26 0x1a0441c82050766 0x1419485230a82 0x1e641298551001a))) (q (q (w 0x963f283e10262 0x9cc03a805d042d 0x181430781f902f6 0x148c22685410d12) (w 0x1ada013c253001a 0x53405984010282 0x161c3d981f10926 0x1f8c3ef80c700f6)) (q (w 0x1f543f2800d017a 0x4c402680c8807b 0x6ac07182ae8087 0x57c13681c903ee) (w 0x1b4c04c80430156 0x23ac3798011004a 0x99412981a7004e 0x1e6400a87d5007a))))) (q (q (q (q (w 0x1a043ed81f90dde 0x1a24302860f0c3a 0x11342a086870ce6 0x148c00187d90f82) (w 0x16c00680050652 0xb2403681168007 0x6f405581e502be 0x183c00686ed025e)) (q (w 0x9634486050042 0x1c9c0ff80170f49 0x1e8400686ed004a 0x5e17681b50f56) (w 0x5c39384c10f49 0x19fc32b87ab0dda 0x1504340865102f2 0x6d4204800d0a46))) (q (q (w 0x12943d2401785da 0x774102858d0576 0xbb40da88030d9a 0x236404c81c8804b) (w 0x1f405a802500c6 0x18143288179002e 0x102434486810c1e 0x1eac5af81b50a82)) (q (w 0x3437785230f42 0x5e05282ed03f2 0x148c06b80850145 0x59a012c0a5001a) (w 0x38c0de8039137e 0x20e437785230222 0x94c00687250132 0x1ef40d584ca8073)))) (q (q (q (w 0x9404c80390d16 0x18dc47581550022 0x187430786051072 0x18439286890d02) (w 0x7e437785230a82 0x104022801704a6 0x254a00bc005001a 0x11143fd81fd0e3a)) (q (w 0x1c00b844115b2 0x29400283290036 0x3402080450006 0x264265815e802f) (w 0x1b8439280ab11b2 0x4c40588019037a 0x804381801b000e 0x1a2430786050c6e))) (q (q (w 0x209401a854100c2 0x5c0bf808f0f52 0xca43778523008a 0x10400181f9000a) (w 0x13c01d4017801a 0xa8c00180070286 0x5e0068393002e 0x44413988bf0379)) (q (w 0x53c0f182af054e 0x36c18881c502da 0x23ac3ef81570022 0x99412980e9034e) (w 0x1a043ed80590dde 0x102430780290c3a 0x1e64100867f0cae 0x1504344860503f2)))))))) (q (q (q (q (q (w 0xc05287d7088a 0xca429180170fb2 0x5c2008c00d000a 0x340fc82010dde) (w 0x22a4120804a8033 0xaec08e82730b82 0xefc03389470de6 0x1f8c01f801900d2)) (q (w 0x1f6c17687990022 0x1a0432886050c3a 0x1024344860f0052 0x11142a0867f0cae) (w 0x148c00180a50fae 0x5c3ec81f90652 0xe02d800d000a 0x4600180810115))) (q (q (w 0x1a00bc00310c9 0x1e340fe801b005e 0x1040018793005a 0x5c00880a5001a) (w 0x22403c40118112 0xc0088388802f 0xf4407180fe8007 0x22a4243831307aa)) (q (w 0x148c0bb834f0bb6 0x9d412986ef001a 0x1340f280c88023 0x4c405083b3014e) (w 0x1dc0c180868033 0x3cc0dc81e50176 0x8c35a8053003e 0x1f2437880190da2)))) (q (q (q (w 0x4457182e7089a 0x34002853f12da 0x1dfa00cc00b00e2 0x6c00380190102) (w 0x3400180050652 0x16c00680410d66 0x167c06d80308033 0x840de809303ca)) (q (w 0x1a2437686050262 0x148c29f85410022 0x6c02c80410ad2 0x6f2008c00d12da) (w 0x4c40f283ff070a 0x1df40fe83730342 0x1fec2748445038a 0x1644b680110882))) (q (q (w 0x29400d80070016 0x1419480030032 0x4c41ac400b801a 0xe7c42389290dd6) (w 0x15041a781fd0cfe 0xb44a582530f1a 0x6c003800b0ef6 0x3400283290a46)) (q (w 0x16c00c80a50006 0x1c09881bc8017 0x1841bf801b0156 0x183c4bc87030f52) (w 0x1e429185410d12 0x5fc02d800d0082 0x1419480190016 0x22400680410006))))) (q (q (q (q (w 0xe741f68136800f 0xd3c2ed867f0626 0x9c454854102ee 0x1f6c3778523089a) (w 0x2e13a8253001a 0x11142a0808d02ed 0x2c3e080a50fae 0x342a3852303f2)) (q (w 0x34194838904a6 0x1400387d90006 0x53a005c00704fa 0x158c535800909f6) (w 0x35420681571192 0x3d4026820d1102 0x2e409380010122 0x7e437785230de6))) (q (q (w 0x9d401b837f0c0a 0xc2db816d001a 0xefc05086890c1e 0x1794003800b0fc6) (w 0x1f540a884988003 0x4056800f002a 0x90c3b885f30b66 0xdc034805d0482)) (q (w 0x9d400e803306fe 0x2c3ed86ef0f32 0x183c0b786050c3a 0x7e433f88470d12) (w 0x11342a086870006 0x148c00387d90f82 0x600680050652 0x1f04000805500a1)))) (q (q (w 0x34003800b0fc6 0x19941b0820a8003 0x117446587df0932 0xac03484bd0142) (w 0xbb4194801d0066 0x195c302861d088a 0x211c344860f02de 0x1f6400181f90cfe)) (q (w 0x2943eb80eb0d0e 0x1c00587e30002 0x1c13e8005001a 0x4c006800b002e) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h20 h44 h64 h76 h92 h105 h106
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u107 := (R u121 (R u106 (R u105 Z2093 105) 106) 121)
  have u109 := (R u121 (R u106 (R u105 Z2096 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2100 105) 106) 121)
  have good : Claims4 f s2506472 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4147,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u57 Z1251 57),(R Z2484 u108 108),Z3568⟩,⟨Z377,Z1570,Z2697,Z3859⟩,⟨Z749,(R u37 (R Z1888 u5 5) 37),Z2906,Z3978⟩,⟨Z983,(R u106 (R u105 Z2150 105) 106),(R (R Z3263 u123 123) u125 125),(R Z4055 u107 107)⟩⟩,⟨⟨⟨Z88,Z4165,Z88,Z88⟩,(R u92 (R u76 Z1423 76) 92),(R (R Z2589 u113 113) u122 122),Z3632⟩,⟨(R u106 (R u76 Z498 76) 106),Z1604,Z2771,Z3882⟩,⟨Z792,(R u101 Z1937 101),(R u57 Z2948 57),Z3999⟩,⟨(R u85 Z1068 85),Z2332,Z3314,Z4073⟩⟩,⟨⟨Z173,Z1500,Z2647,Z3730⟩,⟨(R (R Z564 u73 73) u107 107),(R u106 Z1749 106),Z2813,Z3915⟩,⟨(R u76 Z821 76),(R u101 Z1996 101),(R (R Z3074 u28 28) u64 64),(R Z4017 u20 20)⟩,⟨(R u85 Z1112 85),(R Z2379 u109 109),Z3341,(R Z4104 u107 107)⟩⟩,⟨⟨Z284,Z1536,Z2677,Z3797⟩,⟨Z684,Z1797,Z2858,Z3959⟩,⟨Z925,Z2043,(R (R Z3206 u122 122) u125 125),Z4035⟩,⟨Z1180,Z2418,Z3488,(R Z4130 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4152,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1311 u28 28),(R u57 Z2490 57),Z3574⟩,⟨Z402,Z1586,(R u37 (R u21 Z2716 21) 37),Z3864⟩,⟨Z771,Z1905,Z2910,(R Z3982 u20 20)⟩,⟨(R u92 Z1026 92),(R u44 Z2175 44),Z3295,Z4059⟩⟩,⟨⟨(R u1 Z103 1),(R u92 Z1429 92),Z2594,Z3665⟩,⟨(R u106 Z504 106),(R (R Z1629 u28 28) u64 64),Z2791,Z3896⟩,⟨Z805,(R u101 Z1941 101),(R u57 Z2955 57),Z4004⟩,⟨Z1076,Z2345,Z3318,Z4077⟩⟩,⟨⟨(R u76 Z178 76),Z1506,Z2652,Z3759⟩,⟨(R (R u76 Z613 76) u108 108),(R u106 Z1753 106),Z2824,Z3944⟩,⟨Z830,(R u101 Z2000 101),(R u57 Z3111 57),(R Z4022 u20 20)⟩,⟨(R u21 Z1140 21),Z2387,Z3408,Z4108⟩⟩,⟨⟨(R Z296 u69 69),Z1548,Z2681,Z3820⟩,⟨Z695,(R (R Z1813 u97 97) u107 107),(R Z2880 u64 64),Z3964⟩,⟨Z930,Z2048,Z3211,Z4041⟩,⟨Z1197,(R (R Z2434 u107 107) u109 109),Z3500,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4156,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1341,Z2554,Z3608⟩,⟨(R u1 Z408 1),Z1595,(R u101 (R u85 Z2742 85) 101),Z3874⟩,⟨Z777,(R u37 Z1911 37),(R u57 Z2919 57),Z3986⟩,⟨(R u21 Z1046 21),(R u44 Z2228 44),Z3301,Z4063⟩⟩,⟨⟨(R u65 Z118 65),(R u92 (R u76 Z1436 76) 92),Z2618,Z3716⟩,⟨Z529,(R u92 Z1639 92),Z2797,Z3901⟩,⟨(R u76 Z810 76),(R u37 Z1969 37),(R u57 Z3003 57),Z4009⟩,⟨(R u85 Z1103 85),(R u106 Z2367 106),Z3325,Z4085⟩⟩,⟨⟨Z183,Z1512,Z2659,Z3776⟩,⟨(R Z643 u5 5),(R u106 Z1758 106),Z2838,Z3949⟩,⟨(R u21 (R u1 Z849 1) 21),Z2022,Z3158,(R Z4027 u20 20)⟩,⟨(R u21 Z1144 21),Z2394,Z3428,Z4112⟩⟩,⟨⟨(R Z323 u5 5),Z1558,Z2685,Z3827⟩,⟨Z718,(R u44 Z1835 44),(R Z2885 u64 64),Z3969⟩,⟨Z956,Z2052,(R Z3235 u64 64),Z4045⟩,⟨Z1221,(R u44 Z2442 44),Z3519,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4161,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1365 u28 28),Z2565,Z3617⟩,⟨Z465,Z1599,Z2766,Z3878⟩,⟨Z785,(R u101 Z1933 101),(R u57 Z2925 57),Z3993⟩,⟨(R u85 Z1062 85),(R u44 (R (R Z2247 u12 12) u42 42) 44),Z3306,(R Z4069 u107 107)⟩⟩,⟨⟨(R u65 Z130 65),(R u92 Z1442 92),(R (R Z2642 u113 113) u123 123),Z3725⟩,⟨(R Z534 u12 12),(R u37 (R u1 Z1678 1) 37),Z2804,Z3909⟩,⟨(R u76 Z815 76),(R u101 Z1986 101),(R u57 Z3013 57),Z4013⟩,⟨(R u85 Z1107 85),Z2371,Z3331,Z4095⟩⟩,⟨⟨(R u76 Z187 76),Z1516,(R Z2673 u20 20),Z3786⟩,⟨(R (R (R Z669 u69 69) u73 73) u109 109),Z1775,Z2849,Z3954⟩,⟨Z901,Z2028,(R Z3182 u64 64),(R Z4031 u20 20)⟩,⟨(R u85 Z1159 85),Z2401,Z3458,(R Z4126 u107 107)⟩⟩,⟨⟨Z335,Z1563,Z2690,Z3833⟩,⟨Z723,Z1867,Z2893,Z3974⟩,⟨Z971,Z2057,(R (R Z3258 u123 123) u125 125),Z4049⟩,⟨(R u57 Z1239 57),Z2471,Z3540,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4149,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1288,Z2485,Z3569⟩,⟨Z379,Z1571,Z2698,Z3860⟩,⟨Z755,(R u101 Z1889 101),Z2907,Z3979⟩,⟨Z988,(R u106 (R u105 Z2152 105) 106),Z3291,Z4056⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4166,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u92 Z1424 92),(R Z2590 u113 113),Z3644⟩,⟨(R u106 (R u76 Z500 76) 106),Z1606,Z2776,Z3883⟩,⟨Z793,(R u101 Z1938 101),(R u57 Z2950 57),Z4000⟩,⟨(R u85 Z1069 85),Z2339,Z3315,Z4074⟩⟩,⟨⟨Z174,Z1501,Z2648,Z3742⟩,⟨(R u76 Z592 76),Z1750,Z2814,Z3940⟩,⟨(R u76 Z822 76),(R u101 Z1997 101),(R u92 Z3096 92),(R Z4018 u20 20)⟩,⟨(R u21 Z1130 21),Z2382,Z3351,Z4105⟩⟩,⟨⟨Z286,Z1544,Z2678,Z3810⟩,⟨Z687,Z1798,Z2859,Z3960⟩,⟨Z927,Z2044,(R (R Z3207 u122 122) u125 125),Z4036⟩,⟨Z1182,Z2428,Z3489,(R Z4131 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4153,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1312 u28 28),Z2511,Z3575⟩,⟨Z403,Z1589,(R u37 (R u21 Z2719 21) 37),Z3866⟩,⟨Z772,(R u37 Z1906 37),(R u57 Z2915 57),Z3983⟩,⟨(R u92 Z1033 92),(R u44 Z2177 44),Z3296,Z4060⟩⟩,⟨⟨(R u1 Z104 1),(R u92 (R u76 Z1430 76) 92),Z2601,Z3668⟩,⟨Z512,(R Z1630 u64 64),Z2793,Z3897⟩,⟨Z807,Z1957,(R u57 Z3000 57),Z4006⟩,⟨(R u21 Z1077 21),Z2349,Z3321,Z4078⟩⟩,⟨⟨Z180,Z1507,Z2653,Z3762⟩,⟨Z618,Z1754,Z2829,Z3945⟩,⟨(R u21 (R u1 Z836 1) 21),Z2009,(R u57 Z3112 57),(R (R Z4024 u20 20) u107 107)⟩,⟨(R u21 Z1141 21),Z2388,Z3412,Z4109⟩⟩,⟨⟨(R Z298 u69 69),Z1553,Z2682,Z3821⟩,⟨Z697,(R (R Z1817 u97 97) u107 107),(R Z2881 u64 64),Z3965⟩,⟨Z934,Z2049,(R Z3232 u64 64),Z4042⟩,⟨Z1202,Z2435,Z3501,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4157,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1362 u28 28),Z2560,Z3614⟩,⟨(R u1 Z411 1),Z1596,Z2753,Z3875⟩,⟨Z779,(R u37 Z1913 37),(R u57 Z2920 57),Z3987⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u44 Z2229 44),Z3302,Z4064⟩⟩,⟨⟨(R u65 Z127 65),(R u92 (R u76 Z1437 76) 92),Z2619,Z3719⟩,⟨Z530,(R u92 Z1651 92),Z2798,Z3903⟩,⟨Z812,(R u37 Z1972 37),(R u57 Z3010 57),Z4010⟩,⟨(R u85 Z1104 85),(R u106 Z2368 106),Z3326,Z4087⟩⟩,⟨⟨(R u76 Z184 76),Z1513,Z2661,Z3778⟩,⟨(R Z644 u5 5),(R Z1761 u97 97),Z2840,(R Z3951 u107 107)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2024,(R Z3179 u64 64),(R Z4028 u20 20)⟩,⟨Z1154,Z2395,Z3441,Z4113⟩⟩,⟨⟨Z331,Z1559,Z2686,Z3829⟩,⟨Z719,Z1848,Z2886,(R Z3971 u107 107)⟩,⟨(R Z957 u20 20),Z2054,(R Z3236 u64 64),Z4046⟩,⟨Z1227,(R u44 Z2448 44),Z3521,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4162,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1366 u28 28),Z2579,Z3618⟩,⟨Z476,Z1600,Z2767,Z3879⟩,⟨Z786,(R u101 Z1934 101),(R u57 Z2927 57),Z3994⟩,⟨(R u85 Z1064 85),(R u44 (R (R Z2249 u12 12) u42 42) 44),Z3307,Z4070⟩⟩,⟨⟨Z139,(R u85 Z1475 85),(R Z2643 u113 113),Z3726⟩,⟨(R u76 Z543 76),Z1712,Z2806,Z3910⟩,⟨(R u76 Z816 76),(R u101 Z1987 101),(R u57 Z3014 57),Z4014⟩,⟨(R u85 Z1108 85),(R u106 Z2372 106),Z3333,Z4097⟩⟩,⟨⟨Z247,Z1518,Z2674,Z3787⟩,⟨(R (R (R Z670 u69 69) u73 73) u109 109),Z1782,Z2851,Z3956⟩,⟨Z903,Z2030,(R Z3184 u64 64),(R Z4032 u20 20)⟩,⟨(R u85 Z1168 85),Z2404,Z3460,(R Z4127 u107 107)⟩⟩,⟨⟨Z343,Z1565,Z2692,Z3835⟩,⟨Z724,(R Z1868 u108 108),Z2896,Z3975⟩,⟨Z972,Z2058,(R (R Z3259 u123 123) u125 125),Z4050⟩,⟨(R u57 Z1242 57),Z2475,Z3563,Z4144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4150,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1309 u28 28),(R Z2486 u108 108),Z3570⟩,⟨Z400,Z1572,Z2700,Z3861⟩,⟨Z762,(R u101 Z1896 101),Z2908,Z3980⟩,⟨(R u92 Z1020 92),(R u106 Z2161 106),Z3292,Z4057⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4167,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u92 (R u76 Z1426 76) 92),(R (R Z2591 u113 113) u122 122),Z3661⟩,⟨(R u106 (R u76 Z501 76) 106),(R Z1627 u28 28),Z2777,Z3885⟩,⟨Z797,(R u101 Z1939 101),(R u57 Z2951 57),Z4001⟩,⟨(R u85 Z1073 85),Z2343,Z3316,Z4075⟩⟩,⟨⟨(R u76 Z175 76),Z1503,Z2649,Z3752⟩,⟨(R u92 (R u76 Z594 76) 92),Z1751,Z2815,Z3942⟩,⟨Z823,(R u101 Z1998 101),(R (R (R Z3099 u108 108) u122 122) u123 123),(R Z4019 u20 20)⟩,⟨(R u21 Z1131 21),Z2383,Z3388,Z4106⟩⟩,⟨⟨Z287,Z1546,Z2679,Z3816⟩,⟨Z689,Z1801,Z2863,Z3961⟩,⟨Z928,Z2045,(R (R Z3209 u122 122) u125 125),Z4038⟩,⟨Z1191,(R (R Z2430 u107 107) u109 109),Z3491,(R Z4132 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z4154,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,(R Z1314 u28 28),Z2541,Z3578⟩,⟨Z404,Z1591,(R u37 (R u21 Z2720 21) 37),Z3868⟩,⟨Z773,(R u37 Z1908 37),(R u57 Z2916 57),Z3984⟩,⟨Z1038,(R u44 Z2179 44),Z3298,Z4061⟩⟩,⟨⟨(R u65 Z115 65),(R u92 (R u76 Z1432 76) 92),Z2615,Z3670⟩,⟨Z524,(R (R Z1631 u28 28) u64 64),Z2794,Z3899⟩,⟨(R u76 Z808 76),Z1958,(R u57 Z3001 57),Z4007⟩,⟨(R u21 Z1080 21),(R Z2351 u42 42),Z3322,Z4079⟩⟩,⟨⟨(R u76 Z181 76),Z1510,Z2655,Z3763⟩,⟨Z621,(R u106 Z1755 106),Z2832,Z3946⟩,⟨(R u21 (R u1 Z842 1) 21),Z2011,(R u57 Z3117 57),(R Z4025 u20 20)⟩,⟨(R u21 Z1142 21),Z2389,Z3418,Z4110⟩⟩,⟨⟨Z308,Z1554,Z2683,Z3823⟩,⟨Z707,Z1818,(R Z2883 u64 64),Z3966⟩,⟨Z936,Z2050,(R Z3233 u64 64),Z4043⟩,⟨Z1215,Z2439,Z3505,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4158,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1363 u28 28),Z2562,Z3615⟩,⟨(R Z429 u41 41),Z1597,Z2764,Z3876⟩,⟨Z780,Z1931,(R u57 Z2922 57),Z3988⟩,⟨(R u85 Z1060 85),(R u44 Z2231 44),Z3304,Z4065⟩⟩,⟨⟨(R u65 Z128 65),(R u92 (R u76 Z1439 76) 92),Z2630,Z3722⟩,⟨Z531,(R u37 (R u1 Z1666 1) 37),Z2802,Z3906⟩,⟨Z813,(R u37 Z1974 37),(R u57 Z3011 57),Z4011⟩,⟨(R u85 Z1105 85),Z2369,Z3327,Z4089⟩⟩,⟨⟨(R u76 Z185 76),Z1514,Z2664,Z3780⟩,⟨Z647,Z1765,Z2841,Z3952⟩,⟨(R u85 (R u65 Z868 65) 85),Z2025,(R Z3180 u64 64),(R Z4029 u20 20)⟩,⟨(R u85 Z1157 85),Z2399,Z3447,(R Z4124 u107 107)⟩⟩,⟨⟨Z333,Z1560,Z2687,Z3830⟩,⟨Z720,(R Z1865 u108 108),Z2887,Z3972⟩,⟨(R Z959 u20 20),Z2055,Z3246,Z4047⟩,⟨Z1229,(R Z2459 u64 64),Z3524,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4163,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u92 Z1373 92),Z2586,Z3619⟩,⟨(R (R Z481 u12 12) u42 42),Z1601,Z2768,Z3880⟩,⟨Z787,(R u101 Z1935 101),(R u57 (R Z2929 u41 41) 57),(R Z3997 u107 107)⟩,⟨(R u85 Z1065 85),(R u37 Z2278 37),Z3310,Z4071⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R u85 Z1481 85),(R (R Z2644 u113 113) u123 123),Z3727⟩,⟨(R u76 Z544 76),Z1724,Z2811,Z3913⟩,⟨Z818,(R u101 Z1988 101),(R u57 Z3015 57),Z4015⟩,⟨(R u85 Z1109 85),(R u106 Z2373 106),Z3337,Z4099⟩⟩,⟨⟨Z258,Z1519,Z2675,Z3792⟩,⟨Z671,Z1785,Z2855,Z3957⟩,⟨(R Z906 u20 20),Z2031,Z3204,(R Z4033 u20 20)⟩,⟨(R u85 Z1170 85),Z2416,Z3465,(R Z4128 u107 107)⟩⟩,⟨⟨Z344,Z1566,Z2695,Z3854⟩,⟨Z747,(R Z1869 u108 108),Z2898,Z3976⟩,⟨Z981,Z2060,(R (R Z3260 u123 123) u125 125),Z4051⟩,⟨(R u57 Z1245 57),(R Z2482 u108 108),Z3564,Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4151,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1310 u28 28),(R Z2487 u108 108),Z3572⟩,⟨Z401,Z1577,(R u37 (R u21 Z2710 21) 37),Z3862⟩,⟨Z768,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z2909,(R Z3981 u20 20)⟩,⟨(R u92 Z1023 92),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3293,Z4058⟩⟩,⟨⟨(R u1 Z102 1),(R u92 (R u76 Z1428 76) 92),(R (R Z2592 u113 113) u122 122),Z3663⟩,⟨(R u106 Z503 106),(R (R Z1628 u28 28) u64 64),Z2790,Z3886⟩,⟨(R u76 Z804 76),(R u101 Z1940 101),(R u57 Z2953 57),Z4002⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2344,Z3317,Z4076⟩⟩,⟨⟨(R u76 Z176 76),Z1504,Z2650,Z3756⟩,⟨(R u92 (R u76 Z603 76) 92),(R u106 Z1752 106),Z2823,(R Z3943 u20 20)⟩,⟨Z827,(R u101 Z1999 101),(R u57 Z3106 57),(R Z4020 u20 20)⟩,⟨(R u21 Z1133 21),Z2385,Z3395,Z4107⟩⟩,⟨⟨Z288,Z1547,Z2680,Z3818⟩,⟨Z692,Z1810,Z2866,(R Z3963 u20 20)⟩,⟨Z929,Z2046,(R Z3210 u122 122),(R Z4040 u107 107)⟩,⟨Z1196,(R (R Z2431 u107 107) u109 109),Z3495,Z4133⟩⟩⟩,⟨⟨⟨⟨Z35,Z4155,Z35,Z35⟩,(R (R Z1339 u89 89) u122 122),Z2548,Z3579⟩,⟨Z405,Z1592,(R u101 (R u85 Z2736 85) 101),Z3873⟩,⟨Z775,(R u37 Z1910 37),(R u57 Z2918 57),Z3985⟩,⟨(R u21 Z1044 21),(R Z2196 u41 41),Z3300,Z4062⟩⟩,⟨⟨(R u65 Z117 65),(R u92 (R u76 Z1434 76) 92),Z2616,Z3672⟩,⟨Z528,(R (R Z1632 u28 28) u64 64),Z2796,(R Z3900 u20 20)⟩,⟨(R u76 Z809 76),(R u37 Z1961 37),(R u57 Z3002 57),Z4008⟩,⟨(R u21 Z1083 21),(R u106 Z2366 106),Z3323,(R Z4083 u107 107)⟩⟩,⟨⟨(R u76 Z182 76),Z1511,Z2658,Z3769⟩,⟨Z622,(R u106 Z1756 106),Z2837,Z3947⟩,⟨(R u21 (R u1 Z847 1) 21),Z2019,(R u57 Z3118 57),(R Z4026 u20 20)⟩,⟨(R u21 Z1143 21),Z2392,Z3427,Z4111⟩⟩,⟨⟨Z309,Z1557,Z2684,Z3825⟩,⟨Z709,(R u44 Z1829 44),(R Z2884 u64 64),Z3967⟩,⟨Z954,Z2051,(R Z3234 u64 64),Z4044⟩,⟨Z1220,(R u44 Z2440 44),Z3517,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4159,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1364 u28 28),Z2563,Z3616⟩,⟨Z459,Z1598,Z2765,Z3877⟩,⟨Z781,(R u101 Z1932 101),(R u57 Z2923 57),Z3991⟩,⟨(R u85 Z1061 85),(R u44 Z2240 44),Z3305,Z4067⟩⟩,⟨⟨(R u65 Z129 65),(R u92 (R u76 Z1440 76) 92),(R (R Z2641 u113 113) u123 123),Z3724⟩,⟨Z532,(R u37 (R u1 Z1672 1) 37),Z2803,(R Z3908 u107 107)⟩,⟨(R u76 Z814 76),(R u101 Z1985 101),(R u57 Z3012 57),Z4012⟩,⟨(R u85 Z1106 85),Z2370,Z3328,Z4092⟩⟩,⟨⟨Z186,Z1515,(R Z2672 u20 20),Z3784⟩,⟨(R (R (R Z666 u69 69) u73 73) u109 109),Z1773,Z2842,Z3953⟩,⟨Z883,Z2027,(R Z3181 u64 64),(R Z4030 u20 20)⟩,⟨(R u85 Z1158 85),Z2400,Z3456,(R Z4125 u107 107)⟩⟩,⟨⟨Z334,Z1562,Z2689,Z3832⟩,⟨Z722,(R Z1866 u108 108),Z2888,Z3973⟩,⟨Z968,Z2056,Z3247,Z4048⟩,⟨Z1230,Z2464,Z3525,Z4141⟩⟩⟩,⟨⟨⟨⟨Z87,Z4164,Z87,Z87⟩,(R (R Z1393 u89 89) u123 123),(R (R Z2588 u113 113) u122 122),Z3620⟩,⟨(R u76 Z496 76),Z1602,Z2770,Z3881⟩,⟨Z791,(R u101 Z1936 101),(R u57 Z2947 57),(R Z3998 u107 107)⟩,⟨(R u85 Z1066 85),Z2329,Z3312,Z4072⟩⟩,⟨⟨(R u76 Z172 76),(R u85 Z1487 85),(R (R Z2646 u113 113) u123 123),Z3729⟩,⟨(R u76 Z546 76),(R Z1734 u42 42),Z2812,Z3914⟩,⟨Z819,(R u101 Z1995 101),Z3052,Z4016⟩,⟨(R u85 Z1111 85),(R u106 Z2374 106),Z3339,Z4101⟩⟩,⟨⟨Z262,Z1533,Z2676,Z3793⟩,⟨Z678,Z1787,Z2856,Z3958⟩,⟨Z922,Z2042,(R (R Z3205 u122 122) u125 125),Z4034⟩,⟨(R u85 Z1171 85),Z2417,Z3467,(R Z4129 u107 107)⟩⟩,⟨⟨Z346,Z1569,Z2696,Z3858⟩,⟨Z748,(R Z1870 u108 108),Z2903,Z3977⟩,⟨Z982,(R u106 (R u105 Z2148 105) 106),(R Z3261 u125 125),Z4053⟩,⟨(R u57 Z1248 57),(R Z2483 u108 108),Z3566,Z4146⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
