import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2718336 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1572928) (lf 57349) (lf 57349)) (lf 11363716799950764785684) (lf 1549304248956272712) (lf 8389566517)) (node (node (lf 1543675923) (lf 139652339056726) (lf 1543675923) (lf 1543675923)) (lf 35738356211759) (lf 140202699612375) (lf 9335178535360133824700)) (node (lf 8117414157133615939732) (lf 127007486189767) (lf 66528037642341) (lf 3309861)) (node (lf 163831125229612) (lf 8781650092566125265038) (lf 132507191861423) (lf 3514795))) (node (node (node (lf 13221666949) (lf 125354795368476) (lf 13221666949) (lf 13221666949)) (lf 1499317) (lf 68725987057741) (lf 8523800679)) (node (node (lf 99516339626131) (lf 138554572243056) (lf 99516339626131) (lf 99516339626131)) (lf 140200686117047) (lf 1013431976714698912) (lf 141304359002361)) (node (lf 18144022470673) (lf 114912455598217) (lf 136905372803301) (lf 3473717)) (node (lf 15906218149) (lf 114912858284177) (lf 13577312604388730732592) (lf 3342701))) (node (node (node (lf 13355901063) (lf 105565330604086) (lf 13355901063) (lf 13355901063)) (lf 16845856923) (lf 139103322218701) (lf 2039929)) (node (lf 118208171532435) (lf 1441187619047702576) (lf 107598678058756990325784612) (lf 141303419248833)) (node (lf 864779649745649808) (lf 5436448837) (lf 68726792429645) (lf 3506497)) (node (lf 16040583343) (lf 1761491) (lf 1007735) (lf 3375481))) (node (node (node (lf 95118293082253) (lf 136352327729216) (lf 95118293082253) (lf 95118293082253)) (lf 68723570810925) (lf 69825364451415) (lf 16846119099)) (node (lf 837756402579759250) (lf 15369576645) (lf 128108608413863) (lf 3514795)) (node (lf 1324114368627269638) (lf 1695823) (lf 1135037413527748780) (lf 3211601)) (node (lf 16174686353) (lf 5839052823) (lf 2056439) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 1867876) (lf 1204359) (lf 1204359)) (lf 12148056213) (lf 6376087635) (lf 2040053)) (node (node (lf 10134659219) (lf 138553498501216) (lf 10134659219) (lf 10134659219)) (lf 69823350956079) (lf 122609976598687) (lf 14093884496544902529118)) (node (lf 52229017165847) (lf 127007083520135) (lf 13282196226605860044872) (lf 3162411)) (node (lf 12483674284) (lf 53331750395977) (lf 1144046262788341934) (lf 3424613))) (node (node (node (lf 4764852231) (lf 139648446742556) (lf 4764852231) (lf 4764852231)) (lf 1581237) (lf 12839366271999406604316) (lf 7986798647)) (node (node (lf 12147990677) (lf 139654889193596) (lf 12147990677) (lf 12147990677)) (lf 105015911309471) (lf 1153045214430625952) (lf 141304358969585)) (node (lf 53328528793617) (lf 1044945627757707400) (lf 16712016101) (lf 3408183)) (node (lf 3288719399) (lf 132505178579145) (lf 132507057660081) (lf 3285391))) (node (node (node (lf 110510650499207) (lf 125356540198966) (lf 110510650499207) (lf 110510650499207)) (lf 35738222026781) (lf 16980353181) (lf 1153058410315284712)) (node (lf 118209782210711) (lf 12953575601) (lf 130307497435301) (lf 9482761497348356702400)) (node (lf 1315079681447600132) (lf 7315497029) (lf 139104396091621) (lf 3293509)) (node (lf 62126769446959) (lf 14430134419) (lf 1007715) (lf 3473785))) (node (node (node (lf 113809185431687) (lf 123158724870216) (lf 113809185431687) (lf 113809185431687)) (lf 139100906021045) (lf 69825364353055) (lf 68727329366109)) (node (lf 51129237069845) (lf 13758931077) (lf 9076870068535266394278) (lf 3522835)) (node (lf 15503646887) (lf 6375989319) (lf 62129856897071) (lf 3178841)) (node (lf 3557187603) (lf 122609976533143) (lf 2056419) (lf 3473791)))) (node (node (node (node (lf 2483200005) (lf 2064508) (lf 2483200005) (lf 2483200005)) (lf 11437512784544503578662) (lf 16846151899) (lf 2007269)) (node (node (lf 10403111059) (lf 136354743648356) (lf 10403111059) (lf 10403111059)) (lf 69823216705567) (lf 9371950412022486253726) (lf 14093884494345342271550)) (node (lf 86441664369572614550798350) (lf 963883583378350214) (lf 128108608659657) (lf 3309867)) (node (lf 3288702989) (lf 62128917192777) (lf 1974385) (lf 3408231))) (node (node (node (lf 9597689991) (lf 123155906297886) (lf 9597689991) (lf 9597689991)) (lf 1531963) (lf 139103322218715) (lf 16712130775)) (node (lf 30238650327059) (lf 140200551833775) (lf 15504023779) (lf 141304358772929)) (node (lf 53330676293649) (lf 745549) (lf 16175145161) (lf 3391803)) (node (lf 3154436111) (lf 132506252353737) (lf 8892402629997261095088) (lf 3457393))) (node (node (node (lf 13490004101) (lf 138550679928886) (lf 13490004101) (lf 13490004101)) (lf 68723570860061) (lf 53332690034775) (lf 8389615675)) (node (lf 1269787) (lf 17248559265) (lf 9003056068993060733092) (lf 3227907)) (node (lf 15369281669) (lf 14832771277) (lf 139104396091565) (lf 3162443)) (node (lf 11216124826914795126800) (lf 120960373522580) (lf 811059) (lf 3219847))) (node (node (node (lf 82209907429036952849072140) (lf 138551887888456) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 139101174472861) (lf 140202833862875) (lf 14020088513050675216444)) (node (lf 51131384569877) (lf 56630151028807) (lf 9076870067985174806694) (lf 3277079)) (node (lf 1368229) (lf 14966989007) (lf 69826438291503) (lf 3178845)) (node (lf 12148170899) (lf 1108007568553951382) (lf 1859763) (lf 100065222246416)))) (node (node (node (node (lf 13221568645) (lf 100066027552796) (lf 13221568645) (lf 13221568645)) (lf 12819292327) (lf 1810525) (lf 8523817079)) (node (node (lf 1220629) (lf 136354877866086) (lf 1220629) (lf 1220629)) (lf 96114251527134608856825886) (lf 6510338081) (lf 9445881521099733975230)) (node (lf 8191210140627843104918) (lf 1646665) (lf 16175145191) (lf 3326257)) (node (lf 7315365933) (lf 101553901350691461298487368) (lf 62129722695729) (lf 3178857))) (node (node (node (lf 10134610055) (lf 136350046027806) (lf 10134610055) (lf 10134610055)) (lf 94905178124558541550665754) (lf 139103053766813) (lf 16577781975)) (node (lf 47832447049751) (lf 9371810785588751483038) (lf 59930430971941) (lf 141304224686305)) (node (lf 123705863954577) (lf 1794253) (lf 62129722662989) (lf 3375425)) (node (lf 7449468943) (lf 8855378520966094717072) (lf 974965) (lf 3391859))) (node (node (node (lf 42333143965709) (lf 123158187999296) (lf 42333143965709) (lf 42333143965709)) (lf 35738221912093) (lf 53332690001951) (lf 16980599003)) (node (lf 87421711769747) (lf 1459208065542299652) (lf 108203214782563847118798886) (lf 3326211)) (node (lf 1368103) (lf 13758931085) (lf 139104127393965) (lf 3293515)) (node (lf 11879686289) (lf 134155184144532) (lf 2056437) (lf 3441021))) (node (node (node (lf 7674638256168252850316) (lf 126458199326806) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 9298023808194401697964) (lf 123710025162911) (lf 9445872513900345131228)) (node (lf 88521223348365) (lf 47834057990151) (lf 57731273498697) (lf 3522847)) (node (lf 1908913) (lf 16040714439) (lf 132507192058063) (lf 3277151)) (node (lf 1482805) (lf 6510272585) (lf 8389599349) (lf 1277980))))) (node (node (node (node (node (lf 141838207991812) (lf 1638472) (lf 141838207991812) (lf 141838207991812)) (lf 11363716796102272647188) (lf 189124053745736) (lf 7852564533)) (node (node (lf 1812111379) (lf 125359358771296) (lf 1812111379) (lf 1812111379)) (lf 35738356211743) (lf 122610245099679) (lf 9445872510601273245884)) (node (lf 8117414157133615939724) (lf 113812943986823) (lf 62129454227529) (lf 3211559)) (node (lf 1433773) (lf 1712209) (lf 140203773452495) (lf 3228003))) (node (node (node (lf 13221798021) (lf 126454307012636) (lf 13221798021) (lf 13221798021)) (lf 16711606453) (lf 53332555702301) (lf 8523800663)) (node (node (lf 10537312403) (lf 139654083887216) (lf 10537312403) (lf 10537312403)) (lf 106115691307167) (lf 1153045214564941984) (lf 141304359002353)) (node (lf 35736342749213) (lf 1044949476249747652) (lf 132506789388489) (lf 3506485)) (node (lf 15906349229) (lf 132506252353743) (lf 141303419363537) (lf 3162479))) (node (node (node (lf 13356032135) (lf 109963377180726) (lf 13356032135) (lf 13356032135)) (lf 9224227824150620029082) (lf 139103322218653) (lf 8121147497)) (node (lf 118209782145171) (lf 1441187619047702560) (lf 107598678076771388835266596) (lf 9482770506747171700928)) (node (lf 1351717) (lf 6241787981) (lf 68726792429613) (lf 3522881)) (node (lf 16040452239) (lf 1794259) (lf 974947) (lf 3408249))) (node (node (node (lf 112710479126669) (lf 138551351017536) (lf 112710479126669) (lf 112710479126669)) (lf 68723570810909) (lf 69825364451359) (lf 1144052860663316666)) (node (lf 1286173) (lf 13490495621) (lf 127008828350631) (lf 3547567)) (node (lf 12282355879) (lf 5436465223) (lf 1957999) (lf 3277139)) (node (lf 1466419) (lf 52232641470487) (lf 2023651) (lf 3383707)))) (node (node (node (node (lf 9798992004) (lf 1884262) (lf 9798992004) (lf 9798992004)) (lf 9002857884217955877012) (lf 14967087323) (lf 16980549861)) (node (node (lf 10403094675) (lf 139653010145376) (lf 10403094675) (lf 10403094675)) (lf 69823350956063) (lf 140202699579551) (lf 14093884496544902529086)) (node (lf 52231030431771) (lf 127008023109831) (lf 13282196226605860028488) (lf 3195179)) (node (lf 1417261) (lf 62127843418185) (lf 1080995317645164718) (lf 3457381))) (node (node (node (lf 2617434119) (lf 100066161770526) (lf 2617434119) (lf 2617434119)) (lf 2039989) (lf 12839492374438441861148) (lf 7986667575)) (node (lf 12147925125) (lf 140200551866551) (lf 1859683) (lf 141304358969569)) (node (lf 53330676293663) (lf 1044949476249747592) (lf 15638241481) (lf 3424567)) (node (lf 4228259887) (lf 114912724066449) (lf 141303419314353) (lf 3342703))) (node (node (node (lf 13490004103) (lf 126456051843126) (lf 13490004103) (lf 13490004103)) (lf 68723839311931) (lf 139103053652125) (lf 2056315)) (node (lf 118209782145159) (lf 12953575585) (lf 9003074085041039229124) (lf 3162371)) (node (lf 1315106069726666756) (lf 7315628109) (lf 132507057823949) (lf 3162439)) (node (lf 62126769446957) (lf 14698569875) (lf 1007699) (lf 3506553))) (node (node (node (lf 96217938911367) (lf 125357748158536) (lf 96217938911367) (lf 96217938911367)) (lf 139100906021021) (lf 105784551419033653416149022) (lf 68726792364093)) (node (lf 51129505521685) (lf 15369543813) (lf 8781695141208057757862) (lf 3178773)) (node (lf 15503515783) (lf 7449862223) (lf 69826572574799) (lf 3211609)) (node (lf 3959873587) (lf 135804653068439) (lf 2056403) (lf 3506559)))) (node (node (node (node (lf 4630683653) (lf 2080894) (lf 4630683653) (lf 4630683653)) (lf 11437512784544503578646) (lf 14967070875) (lf 16443547829)) (node (node (lf 12013723795) (lf 138553766936676) (lf 12013723795) (lf 12013723795)) (lf 69823216672815) (lf 1843297) (lf 140203773386943)) (node (lf 88521357615255) (lf 1035941177416278150) (lf 15638257893) (lf 3326251)) (node (lf 7315267629) (lf 53331750363153) (lf 62129856946225) (lf 3424615))) (node (node (node (lf 10134560903) (lf 125354929586206) (lf 10134560903) (lf 10134560903)) (lf 4228358203) (lf 123709890977949) (lf 17114783975)) (node (lf 47832446984211) (lf 140200551833759) (lf 15436906723) (lf 141304224751857)) (node (lf 88521357631633) (lf 745551) (lf 16712016073) (lf 3522875)) (node (lf 7449468967) (lf 123709085524113) (lf 9445818464107209818288) (lf 3482023))) (node (node (node (lf 13490069641) (lf 139650191573046) (lf 13490069641) (lf 13490069641)) (lf 35738221977645) (lf 69825498701915) (lf 8523833435)) (node (lf 32437673631771) (lf 9445602264933595480224) (lf 9003074085041038983332) (lf 3252619)) (node (lf 125906229502117) (lf 15906513101) (lf 132507057627309) (lf 3195211)) (node (lf 11879702673) (lf 134155184259220) (lf 679987) (lf 3375485))) (node (node (node (lf 6493974569610265067656) (lf 139651399532616) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 139100905971885) (lf 123710025195679) (lf 14020088513050138345532)) (node (lf 85837127663781805736280084) (lf 56630687899719) (lf 1908841) (lf 3162395)) (node (lf 1368201) (lf 16040730831) (lf 69826438094895) (lf 3293533)) (node (lf 12550856883) (lf 1108003719927611542) (lf 1728691) (lf 109960827043856)))) (node (node (node (node (lf 10000375941) (lf 105563585773596) (lf 10000375941) (lf 10000375941)) (lf 12819292311) (lf 68725987057755) (lf 8121147495)) (node (node (lf 29139004465171) (lf 138553901154406) (lf 29139004465171) (lf 29139004465171)) (lf 96114251522628260181950494) (lf 6510321697) (lf 9445881521099197104318)) (node (lf 8191210140627843072142) (lf 114912455614661) (lf 136904835915977) (lf 3375413)) (node (lf 12685025453) (lf 101553310987325458780586000) (lf 13577312605488510992464) (lf 3260777))) (node (node (node (lf 11208351879) (lf 138549069316126) (lf 11208351879) (lf 11208351879)) (lf 12819341499) (lf 15101305037) (lf 16577781943)) (node (lf 47832446984199) (lf 1581121) (lf 59930162274341) (lf 141304224686273)) (node (lf 123708011454623) (lf 1794255) (lf 62129722662957) (lf 3408193)) (node (lf 91277957943850287122137102) (lf 1728595) (lf 1007733) (lf 3424627))) (node (node (node (lf 86321394720901) (lf 125357211287616) (lf 86321394720901) (lf 86321394720901)) (lf 68723839311917) (lf 69825498701903) (lf 16980598971)) (node (lf 102815008792731) (lf 11953940561512800755716) (lf 108203214755541699262988326) (lf 3350935)) (node (lf 56628540203047) (lf 15906611405) (lf 1135039063399366828) (lf 3342667)) (node (lf 16174686381) (lf 1761367) (lf 2007267) (lf 3473789))) (node (node (node (lf 7674638256168252850312) (lf 131955757547606) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1564735) (lf 140202833862863) (lf 9445872513900345131196)) (node (lf 103914654638229) (lf 56630687883271) (lf 66528037642343) (lf 3178789)) (node (lf 1908873) (lf 13893165199) (lf 132507192058031) (lf 3318163)) (node (lf 33538661720085) (lf 8120967255) (lf 8121131109) (lf 1294366))))) (node (node (node (node (node (lf 1106053) (lf 1753174) (lf 1106053) (lf 1106053)) (lf 11363716799950764670996) (lf 1794139) (lf 16980582645)) (node (node (lf 5570207763) (lf 126458870415456) (lf 5570207763) (lf 5570207763)) (lf 69823350956087) (lf 140202699612319) (lf 2089087)) (node (lf 8117414157133615890572) (lf 127008023060679) (lf 66527500738633) (lf 3227943)) (node (lf 1532077) (lf 62127843434569) (lf 140203773452463) (lf 3375461))) (node (node (node (lf 1105927) (lf 131951865233436) (lf 1105927) (lf 1105927)) (lf 1581239) (lf 68725987057693) (lf 8523800631)) (node (node (lf 12147925139) (lf 138555109113976) (lf 12147925139) (lf 12147925139)) (lf 140200686117039) (lf 9445746397716005126304) (lf 141304359002337)) (node (lf 53328528793629) (lf 936859236700815496) (lf 16175145189) (lf 3522869)) (node (lf 15906218125) (lf 123709085573265) (lf 141303419347177) (lf 3211631))) (node (node (node (lf 7305658333200028598407) (lf 117659958689846) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1548349) (lf 16980353229) (lf 1693419988264583272)) (node (lf 100615985488007) (lf 1441187619047604256) (lf 107598678076773038304034852) (lf 9482770506747171569856)) (node (lf 55528894341157) (lf 7315529805) (lf 13429734148748914294828) (lf 3547567)) (node (lf 1450033) (lf 1728659) (lf 974931) (lf 3424633))) (node (node (node (lf 918828892453707908) (lf 139650862661696) (lf 918828892453707908) (lf 918828892453707908)) (lf 68723570745373) (lf 69825364418639) (lf 2072701)) (node (lf 18143888236565) (lf 125907571875973) (lf 131407143297191) (lf 3383707)) (node (lf 11745419399) (lf 6376005711) (lf 69826572574823) (lf 3359063)) (node (lf 3691421747) (lf 52232641372183) (lf 2023635) (lf 3408255)))) (node (node (node (node (lf 1089541) (lf 1966192) (lf 1089541) (lf 1089541)) (lf 1499191) (lf 16846135515) (lf 2072821)) (node (node (lf 12013707411) (lf 126459138850916) (lf 12013707411) (lf 12013707411)) (lf 34638576148511) (lf 140202699514015) (lf 14093884496544902398014)) (node (lf 86441664234464075638292494) (lf 118211393151111) (lf 132506789404901) (lf 3244331)) (node (lf 3288703013) (lf 62128917192781) (lf 1144046262788145326) (lf 3539301))) (node (node (node (lf 4764917767) (lf 105563719991326) (lf 4764917767) (lf 4764917767)) (lf 2040001) (lf 12839492374438441746460) (lf 17114800375)) (node (lf 810733704834072708) (lf 140200551866527) (lf 6913040483) (lf 141304358904033)) (node (lf 35736342732817) (lf 1044949476249731208) (lf 136905372803273) (lf 3506487)) (node (lf 7449485359) (lf 132506252353741) (lf 9445818464107210014928) (lf 3375473))) (node (node (node (lf 9731907717) (lf 131953610063926) (lf 9731907717) (lf 9731907717)) (lf 33539064504349) (lf 9298167940976811278492) (lf 8523849851)) (node (lf 819742003734659206) (lf 17248559295) (lf 9003074085041039229092) (lf 3187075)) (node (lf 15369347237) (lf 100344827939109294114897932) (lf 132507057823917) (lf 3211591)) (node (lf 62126769446929) (lf 14832672917) (lf 1007667) (lf 3539321))) (node (node (node (lf 927837191354310790) (lf 126457259802696) (lf 927837191354310790) (lf 927837191354310790)) (lf 139101174472885) (lf 105785658228184424664121374) (lf 14020088513050675347548)) (node (lf 51131384602653) (lf 1026932878649892996) (lf 9076843046387410583718) (lf 3293461)) (node (lf 127005875364007) (lf 7449731087) (lf 69826572574767) (lf 3227993)) (node (lf 3691405331) (lf 1108007568553951430) (lf 2056371) (lf 3539327)))) (node (node (node (node (lf 4630814725) (lf 86871887822876) (lf 4630814725) (lf 4630814725)) (lf 11437512780695877238806) (lf 16846119067) (lf 2007221)) (node (node (lf 12013756563) (lf 139653278580836) (lf 12013756563) (lf 12013756563)) (lf 69823216672799) (lf 6510338141) (lf 9445881521099734106334)) (node (lf 105014166282391) (lf 1035945575462789254) (lf 136905372803303) (lf 3457327)) (node (lf 4094009381) (lf 62127843385361) (lf 62129856913489) (lf 3457383))) (node (node (node (lf 11208302727) (lf 126454441230366) (lf 11208302727) (lf 11208302727)) (lf 4094124083) (lf 16980353243) (lf 17114783959)) (node (lf 30238650327047) (lf 140200551768223) (lf 1876069) (lf 141304224751841)) (node (lf 106113677910173) (lf 181425459019852) (lf 1941613) (lf 3277119)) (node (lf 4228243471) (lf 132506252353681) (lf 9445818464106941382832) (lf 3539313))) (node (node (node (lf 15944059559941) (lf 109964048269376) (lf 15944059559941) (lf 15944059559941)) (lf 35738221977629) (lf 53332690001999) (lf 8523833403)) (node (lf 50029859676187) (lf 1613893) (lf 1892455) (lf 3260675)) (node (lf 125906229436549) (lf 14832738501) (lf 139104127590605) (lf 3244363)) (node (lf 16174686383) (lf 134154513055892) (lf 111830139851395718072385586) (lf 3391869))) (node (node (node (lf 7674566190327676371080) (lf 123159664394326) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 139100905906333) (lf 123710025162959) (lf 14020088509751603462204)) (node (lf 85837127663781805736230924) (lf 56629748359175) (lf 62129454243941) (lf 3490077)) (node (lf 1351817) (lf 14027448463) (lf 13503521126143398363182) (lf 3342685)) (node (lf 12282388627) (lf 1108007568553853078) (lf 9224480056518695862450) (lf 131951059927056)))) (node (node (node (node (lf 13221601413) (lf 109961632350236) (lf 13221601413) (lf 13221601413)) (lf 9076653868811560468630) (lf 53332555816989) (lf 8121147479)) (node (node (lf 29139004465157) (lf 139653412798566) (lf 29139004465157) (lf 29139004465157)) (lf 106115691405471) (lf 12986944728738600452128) (lf 9445881518900173848766)) (node (lf 8191210140077751713934) (lf 114912455614601) (lf 16712016103) (lf 3391797)) (node (lf 15906250925) (lf 123709085573321) (lf 13577312605488510992432) (lf 3178861))) (node (node (node (lf 13355835527) (lf 139648580960286) (lf 13355835527) (lf 13355835527)) (lf 12685107355) (lf 16980386013) (lf 16577650871)) (node (lf 10256777031044682629126) (lf 35738356260913) (lf 107598678076773038304280644) (lf 141304224555201)) (node (lf 123705863938193) (lf 14631420108) (lf 68727060930637) (lf 3440961)) (node (lf 16040468655) (lf 5839151123) (lf 958563) (lf 3539315))) (node (node (node (lf 95117487743109) (lf 126456722931776) (lf 95117487743109) (lf 95117487743109)) (lf 68723839311901) (lf 53332689936415) (lf 17114816731)) (node (lf 120407194837147) (lf 13758963909) (lf 108203214782563847118569510) (lf 3416479)) (node (lf 56628540137479) (lf 15906480269) (lf 1080994217999302828) (lf 3391821)) (node (lf 132504104607917) (lf 6376054855) (lf 2007251) (lf 3506557))) (node (node (node (lf 7674638256168252833928) (lf 136353804124246) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35738356244535) (lf 123710025097375) (lf 9445872513900345000124)) (node (lf 121506840682637) (lf 12027664488512367419398) (lf 62129454243913) (lf 3195173)) (node (lf 1044931881714614408) (lf 16040845519) (lf 140203907735759) (lf 3408225)) (node (lf 11363464594523139899412) (lf 8120885321) (lf 8121131061) (lf 1474612))))) (node (node (node (node (node (lf 1204357) (lf 1835104) (lf 1204357) (lf 1204357)) (lf 12148170901) (lf 6376104027) (lf 16712114405)) (node (node (lf 82814444134824463330082835) (lf 131956428636256) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35738356146207) (lf 140202699579599) (lf 69826438225983)) (node (lf 1302559) (lf 118210990497927) (lf 66528037642313) (lf 3309863)) (node (lf 1532079) (lf 62128917192783) (lf 140203773255855) (lf 3391845))) (node (node (node (lf 1543626759) (lf 138548935098396) (lf 1543626759) (lf 1543626759)) (lf 2039991) (lf 68725718491165) (lf 7986798679)) (node (node (lf 10537312389) (lf 139654620758136) (lf 10537312389) (lf 10537312389)) (lf 140200686117023) (lf 1153045214564843680) (lf 141304359002305)) (node (lf 35736342749201) (lf 8560226109437932765320) (lf 136904835899593) (lf 3359031)) (node (lf 1433647) (lf 123709085556937) (lf 141303419347153) (lf 3244399))) (node (node (node (lf 9731907719) (lf 123157516910646) (lf 9731907719) (lf 9731907719)) (lf 35738222026805) (lf 14832738461) (lf 17249018103)) (node (lf 118208171532423) (lf 1441187618913386528) (lf 130307766132933) (lf 9482770506746634698944)) (node (lf 55528894275589) (lf 6241755205) (lf 13429788191944442740780) (lf 3178821)) (node (lf 35737416622097) (lf 14698602707) (lf 974899) (lf 3449251))) (node (node (node (lf 87420906365063) (lf 117661166649416) (lf 87420906365063) (lf 87420906365063)) (lf 139101174472891) (lf 69825364418591) (lf 68727732019293)) (node (lf 51129505521691) (lf 15369609413) (lf 9076870068535266394310) (lf 3457297)) (node (lf 15503581351) (lf 7449747535) (lf 62129856897103) (lf 3490135)) (node (lf 3959857203) (lf 103367511432038389123694614) (lf 2023603) (lf 3441023)))) (node (node (node (node (lf 2483134469) (lf 2031736) (lf 2483134469) (lf 2483134469)) (lf 11437260579116744491030) (lf 14967070931) (lf 16980549813)) (node (node (lf 14161191059) (lf 131956697071716) (lf 14161191059) (lf 14161191059)) (lf 69823216705591) (lf 9371954918371161129118) (lf 14093884496544365527102)) (node (lf 86441664369572614550798358) (lf 127008023044231) (lf 136904835916005) (lf 3260715)) (node (lf 4094042157) (lf 53331750395921) (lf 1144045712428351662) (lf 3359079))) (node (node (node (lf 4765048839) (lf 109961766567966) (lf 4765048839) (lf 4765048839)) (lf 136352328237236) (lf 15101305051) (lf 16712130791)) (node (lf 1237015) (lf 105015642808479) (lf 194620404039779) (lf 141304358904001)) (node (lf 53330676293661) (lf 647245) (lf 16712081641) (lf 3522871)) (node (lf 4228243495) (lf 123709085556881) (lf 9445818464107210014896) (lf 3408241))) (node (node (node (lf 110510650499205) (lf 136351656640566) (lf 110510650499205) (lf 110510650499205)) (lf 68723570860085) (lf 1826911) (lf 8389615707)) (node (lf 963857191810515078) (lf 12953559201) (lf 8707908163813707907236) (lf 3195139)) (node (lf 15369412773) (lf 14027432133) (lf 139104396091597) (lf 3227975)) (node (lf 11215908654132681342992) (lf 134155184259268) (lf 811091) (lf 3187075))) (node (node (node (lf 44533509398541) (lf 131954818023496) (lf 44533509398541) (lf 44533509398541)) (lf 139101174472877) (lf 123710025195735) (lf 14020088513050675347516)) (node (lf 51129237020685) (lf 1630279) (lf 9076870068535266164902) (lf 3211543)) (node (lf 127005875298439) (lf 14027448519) (lf 69826438291535) (lf 3277145)) (node (lf 12550840499) (lf 999917328870719638) (lf 1859795) (lf 1179664)))) (node (node (node (node (lf 10000343173) (lf 98966515908636) (lf 10000343173) (lf 10000343173)) (lf 11437512784544503480342) (lf 9224371956933029675162) (lf 2023543)) (node (node (lf 7748434236364146507923) (lf 131956831289446) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 69823216607263) (lf 53332690051105) (lf 9445881521099734106302)) (node (lf 122606352326807) (lf 1035945575865442438) (lf 132506789404873) (lf 3211569)) (node (lf 7315234853) (lf 62128917192721) (lf 62129856913457) (lf 3539303))) (node (node (node (lf 13355786375) (lf 131951999451166) (lf 13355786375) (lf 13355786375)) (lf 4228341787) (lf 14832853149) (lf 17114783927)) (node (lf 47830836371463) (lf 9371810785588751548590) (lf 59930162520101) (lf 141304224751809)) (node (lf 123705863954589) (lf 1695949) (lf 68727060930661) (lf 3350935)) (node (lf 7449600047) (lf 8855446076609906966728) (lf 9445818463007429755056) (lf 3359091))) (node (node (node (lf 24740957921293) (lf 117660629778496) (lf 24740957921293) (lf 24740957921293)) (lf 68723839311925) (lf 69825498701911) (lf 17114833147)) (node (lf 10404369013426366930962) (lf 55530505183301) (lf 108203214782563847118798918) (lf 3293443)) (node (lf 1026919682631049348) (lf 15906480325) (lf 139104127590573) (lf 3260747)) (node (lf 132504104607919) (lf 1098999269451923604) (lf 2023669) (lf 3416479))) (node (node (node (lf 7674638247921714299016) (lf 125358687682646) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7084401006900703232156) (lf 140202833862871) (lf 141304224653533)) (node (lf 88521223397525) (lf 56630687948871) (lf 66527500755045) (lf 3359007)) (node (lf 1450121) (lf 14966972615) (lf 140203907735783) (lf 3211615)) (node (lf 837769598330101906) (lf 9076798001593970114710) (lf 2007157) (lf 139647641436176)))) (node (node (node (node (lf 11074183301) (lf 117658213859356) (lf 11074183301) (lf 11074183301)) (lf 12953510069) (lf 68725718605853) (lf 8121147447)) (node (node (lf 1243008891726479364) (lf 136355548954736) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 140200686117051) (lf 1153045214564942032) (lf 9408965512754617893054)) (node (lf 1318945) (lf 128107132035269) (lf 15638257865) (lf 3424565)) (node (lf 11611185293) (lf 132505178595529) (lf 13577312605488242360368) (lf 3309933))) (node (node (node (lf 11208417415) (lf 105565196386356) (lf 11208417415) (lf 11208417415)) (lf 12550824091) (lf 15101304989) (lf 9372063017957162926262)) (node (lf 100615985488019) (lf 35738356162593) (lf 107598678076773038304280612) (lf 141303956250849)) (node (lf 123708011454621) (lf 1679437) (lf 68727060930605) (lf 3473729)) (node (lf 12819226791) (lf 1522266157846519826) (lf 958515) (lf 3252619))) (node (node (node (lf 112709673787525) (lf 131954281152576) (lf 112709673787525) (lf 112709673787525)) (lf 33538661785629) (lf 69825498701855) (lf 17114816699)) (node (lf 120407060603027) (lf 125907840344261) (lf 131407277777095) (lf 3449251)) (node (lf 1324087980348203014) (lf 8707854109071898083468) (lf 1135039063399170220) (lf 3178833)) (node (lf 16174817457) (lf 6376054807) (lf 2007219) (lf 3539325))) (node (node (node (lf 1204243) (lf 138552827412566) (lf 1204243) (lf 1204243)) (lf 69823350956091) (lf 140202833862815) (lf 9445872513899808129212)) (node (lf 8117288054694580748428) (lf 118211393167559) (lf 66527500755017) (lf 3227941)) (node (lf 385069) (lf 16040714383) (lf 140203907735727) (lf 3490145)) (node (lf 11363716799950764785700) (lf 8120967241) (lf 8389566565) (lf 1490998))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22ae09182830585 0xa54456c64d0d19 0xa940c448af8c4a 0x172c346429f853e) (w 0x1ac425445cb8b8a 0x1e1e3eb87869163 0x176433f48b38f5e 0x121c1f6467f8d06)) (q (w 0x1f8c3b246838c6a 0x136c2e882148ecb 0x22de3f18726916b 0x1f5245cc45f115d) (w 0x176c26948bb8fae 0x1bec0a544cf899e 0xc36586cd09a7 0x179c2f884e8917b))) (q (q (w 0x23062b2868a917f 0xcf4032806900ed 0x17942f5869480cb 0x152401082ec80d3) (w 0x196433c83cf07a6 0x382461c3c30c1a 0x84a07bc0f70116 0x28c00548c58b9a)) (q (w 0xf3c1e98021118f 0xf642ee83d09193 0xf662f583d287a3 0x84a465c60d0cf2) (w 0x233e05c88cd83ca 0x1834468c6570cf1 0x235631a83f091a7 0x1f4c46bc7e30fc1)))) (q (q (q (w 0x82e0ba820a91b3 0xfbe1f785e507e9 0xf521fac47505fe 0x237605588db85c6) (w 0x166c33688bb0f5d 0x181435088d091bf 0x23862f0867891a3 0xa7614e82a30311)) (q (w 0x1f02151c4ad09ad 0x19f2471c7e10fc6 0x1cea472c6570d4e 0x1f443a948e78fae) (w 0x23ae1d8849e91d3 0x2392476c6570cf9 0x1752477c26d0c1e 0x19223dbc6e50f6e))) (q (q (w 0x182432448f18c0a 0x23d615a818891e7 0x1c7a47bc6a10c91 0x13ec2cf48f98f8e) (w 0x23f645b871a91f7 0x200247fc52b0995 0x240e3ff8901844a 0xc1431c816909d9)) (q (w 0x241e18284ec920b 0x202c40289051005 0x1e043bf49058ffe 0x1e06473871c8eff) (w 0x1fac484c77f0939 0x200c28f89048fd7 0xc141f949059016 0x2436116880e9217))))) (q (q (q (q (w 0x1934344490f9002 0x244e11488009223 0x1a2a48ac2dd079d 0xc1c1f749178c9a) (w 0x246e142868c9233 0x23b248ec7e30e71 0x13dc44148ed8d4a 0x248645b8738923f)) (q (w 0x842377c6ef0179 0xf420d8c1b50362 0xec425441b585ba 0x24960f282029247) (w 0x7f610285bf03f9 0x1bd2102c7e30f59 0x1dec3ac46f58dc2 0x249e0c083350e22))) (q (q (w 0x19f2494c3070015 0x1c4a136c60f04da 0x1f0a389c1810db6 0xf4a495c71d0fae) (w 0x196c0c4492d8782 0x112430683d2925f 0x24ce223833c9263 0xd3c1954935886e)) (q (w 0x1f5c38e49378652 0x112c2a7867e9273 0x24f618383f29277 0xb7422380a307a1) (w 0x20342808808927f 0x5a431d84ee9283 0x251615581889287 0x202248ec91d0fc1)))) (q (q (q (w 0x1f1c3e244c38986 0x19144a4c73d128f 0x1e3a4a6c2c51297 0x194c346478f8fc6) (w 0x2546220849e929f 0x1f82388c7110301 0x1a4447d8205840a 0xd5c2d648fb8aca)) (q (w 0x102c1aa833c92a7 0x129c254837712ab 0x25662ef867892af 0x256e1e580df082d) (w 0x15444aec1db0b6d 0x258621280f492bf 0x258e185830110cd 0x1f624b2c9210585))) (q (q (w 0x24d446448f991f2 0x259e3e387d89193 0x19c24b4c8f90ce1 0x10342fa496b884a) (w 0x25be05383d092db 0x8024b8c4470369 0xc1440249738f02 0x25de20c867092eb)) (q (w 0x2324174840d0899 0xf4a4bcc3d507a6 0x1f4a4aac3d512aa 0x126c338497b916e) (w 0x1f8c39c87d30586 0xa1431282110e4e 0x25ec108497d8c9a 0x193414286250ce2)))))) (q (q (q (q (q (w 0x2606142821092ff 0x189414289650421 0x14dc266880892cb 0x25e400549838a6a) (w 0x2641f8869f0182 0x80413d87fb089e 0x1c7c16188ab093a 0x1b7436f873b0efa)) (q (w 0x260c33a87d50fb2 0x203430084250722 0x204c35086a91022 0x4bc12a81e512ca) (w 0x5c43fc87ff0ffa 0x200c46481690456 0x243c1e081590926 0x10c320862f0c12))) (q (q (w 0x138c4ba88050616 0x1f5238fc4e109ca 0x25d616188e791ce 0x1384317871f11e5) (w 0x95c300897c8e3f 0x1bac3e7870892f3 0x72c008809f0302 0xb0410081ff025e)) (q (w 0x25f614281e512ca 0x232406d85f30485 0x25f412282550ff2 0x15b405980b90ff6) (w 0x172c34885bb07ce 0x1ce43f387670d1a 0x1b9436f86e10e36 0x844393872b0e5a)))) (q (q (q (w 0x1b1c14284570cb6 0x56424982ef1026 0x79431582bb0086 0x19d2121c5910462) (w 0x1ce43e982c30936 0x1b7e10887270dca 0x4c404c8973058d 0x1fbc1e886e1839a)) (q (w 0xb7419683ab06a2 0xa0c3fd8485067a 0x95c30089830dbe 0x1a8432f88110d3e) (w 0x182432481590486 0x79431583f91006 0x204c4bc88108487 0x90c40686a90d66))) (q (q (w 0x5cc0b381710312 0x13940ac87ff03ca 0x18bc304864909c6 0xfe4401830109c2) (w 0xb8426842438e3e 0x2c1ab896e8dbf 0xf0c1e28681067a 0x1fe432d88c90892)) (q (w 0x91412b82551022 0x1d9e33085f48e5b 0x2032121c2270485 0xea43f783d10dc2) (w 0xb7419683ab06a2 0x7dc04689548dc3 0x204c32e85f50d3e 0x23243fc812f12ca))))) (q (q (q (q (w 0x180c370833d0786 0x1ffc36f81e51012 0x5640b9816902e2 0x6140fc862f0c12) (w 0x1a042ac833c92ab 0x232422485eb0786 0x95c12a88110ff2 0x10c1218955048a)) (q (w 0x182427184e509c2 0x1c7c1fc88030602 0x204435082b68487 0xaec30482570e5a) (w 0x1fe41e188c8856f 0xb0c370812f067a 0x202439c8603056e 0x5c439386df0dca))) (q (q (w 0x18ac0f2821102e6 0x9ec10c81bf0ffe 0x138c02181590486 0x138431786090c92) (w 0x1c7c1fc88030602 0x86611587fc837f 0x25a40ff41bf837e 0x180413184250487)) (q (w 0x19040df890e856f 0x138e11387fe837f 0x1fea08ec11d0ff5 0x23a43d244e58256) (w 0x1b962ba86e1866a 0x1c7e095828b0589 0x1caa393c6570d29 0x844395c7e70f8e)))) (q (q (q (w 0x1efc368472d8d1a 0x157a464c0030e1a 0x68626584d10342 0x157e13482730311) (w 0x255636e87d50ce1 0x12fa4b4c1e503fd 0x10e420b496f8b92 0x1554265497381ba)) (q (w 0x260e0f2821092fb 0x9d40c449858c4a 0x1b6c36c426b84d6 0x1b660f985f484eb) (w 0x261236dc64d0cd9 0x19642fa4985850a 0x26263268670930f 0x189422f82950e59))) (q (q (w 0x181c324472d8c9a 0x212429b884c9317 0x263e4ba8670931b 0x8044c8c7810585) (w 0xdbc2a9833c9327 0x16b24cac5b50b5e 0x233a4cbc5b5033a 0x265c2b048cf8c56)) (q (w 0x197c0c449978b5a 0x266e473866e9333 0xb1a4cec53f0cdd 0x164c337499f838a) (w 0x1b4c36880029343 0x1b4e30384ca8da3 0x1d9a08cc0db0231 0xd243364767878e))))))) (q (q (q (q (q (q (w 0x1cbe371872e9347 0x1c924d2c1670311 0x23240c047258dc6 0x269e29a866c9193) (w 0x842386c70d0301 0x172425e49a98ba2 0x1d563aa83349357 0x1ec2473c8e70ce9)) (q (w 0x37420b47b18f66 0x1ed2242c65d090a 0x1b8e3a185a10dc6 0x7da4c0c6251301) (w 0xe5c3f94095812a 0x155c26647f38722 0x26be2e6868c935b 0x1b2e36686cb0005))) (q (q (w 0x83a366c6570d2d 0x9da107c2170b8e 0x10641e942178346 0xbac26849b18132) (w 0x1e603080789367 0x26d610085cd0ce1 0x1b7636e871d0faa 0xf42379c7cf0de5)) (q (w 0x7d42fa471d85d6 0x36404b47d5878a 0xf140fa89b78146 0xab6156869e9373) (w 0x18043ee87231369 0x1f7606e81008e47 0x19b24c8c99103fd 0xf041f849b58a6e)))) (q (q (q (w 0x90411f85f49377 0x14fc130866e8483 0xcd44748776937b 0x9e611e827891d3) (w 0x1672156c65f0559 0x8024dfc689040a 0x138447948fd91fa 0x11e425044e18c5e)) (q (w 0x270e16a83d09383 0x201a4e2c3c107a9 0x138440986ab037e 0x170e2e184bc89c3) (w 0x1a323c2c7e30f09 0x16ba4e3c4670516 0x1a224e4c5b506a6 0x35449349cb8aca))) (q (q (w 0x1e143f040d381a6 0x1f86102859e8f0b 0xae24e6c7c70fcd 0x13b24e7c183030a) (w 0x2746317850f0962 0x19bc4e9c9670f11 0x275e23a83ec93ab 0x27661e3846f07d9)) (q (w 0x30c4edc3c907e5 0x30c00549dd8c7a 0x278623f869893bf 0x249a4f1c3790b19) (w 0x13a24f2c56f0ae2 0x119c45749e78962 0x27ae2e983e693d3 0x135a4f6c8b30b39))))) (q (q (q (q (w 0xe9c25449ef8b92 0x1e224f9c44113e3 0x27343c947898f8e 0x1e563d98794939b) (w 0x129a4fac479094d 0x19ba4fbc3a308ea 0xe0c25449f98a6e 0x1e2e3d9878a93f7)) (q (w 0x19c43e2c9670f89 0x27f62a4867a92cf 0x1a2a4ffc03709d9 0x9d40014a018fca) (w 0x3d402b80d284eb 0xfba02bc12101e6 0x188c4e34a0388de 0x25161588944940b))) (q (q (w 0x2352503c4ad09b1 0x15942ce48d588ee 0x1d0e3a287429413 0x136a505c3950b41) (w 0x266434b4a0d895a 0xec428b832a941f 0x1e4e3e387929423 0x622509c43d07a5)) (q (w 0x139a133c26f04ce 0x158c2784a158962 0x285e0ce84cc89e3 0x284237cc7450df1) (w 0x19344e34a198612 0x214412e8818938f 0x1a642bf89989437 0xab447a857f8d3a)))) (q (q (q (w 0x1a7247ac6330aee 0x23ca34dc69b0bc2 0x8fc04a469d8c62 0x8fe2fe8924812b) (w 0x26b236fc6110dbd 0x18444d949258c16 0x26ce31088c0935b 0x246a50ec6190d19)) (q (w 0x188c4e3491b8c4a 0x23ee30d88fa938f 0xa36bc6d70005 0x1b5400146cf8d9e) (w 0x21e37480868007 0x60236ac7090301 0x1c3c0c046e98e16 0x6ee38a81ba8303))) (q (q (w 0x8e2384c7310471 0x1d4419a42398e66 0x1c3e3a983348e17 0xcd238ac7570669) (w 0x1d6c19a47318eb2 0xd363ae834c866b 0x12ba1dfc763077d 0x1ee42ea44af8f06)) (q (w 0x1d463dd85d48e67 0x1bda2eac7bd0ba9 0x1f5c38446f78fc6 0xd363eb834c8e13) (w 0x1b9a399c7d70e65 0x1ecc0dd46e78f66 0x1d463e387508377 0x8e2043c745010d)))))) (q (q (q (q (q (w 0x1f3c3a542398e8a 0x1d2e3e787a28e8b 0x1c2a36ac7cf0da9 0x1f4437e470b8f9e) (w 0x1b3e3e886ce8dfb 0x1c3a374c7d10dd1 0x1efc37f470f8fa2 0x1c163df87048dff)) (q (w 0x1db23a7c7bf0e9d 0x1efc25747538f7e 0x1d5e3d4879a895f 0x602001c7a90005) (w 0x1ea438a41818f52 0x1bb63bd86ec8e2b 0x1dca3a4c77b0e91 0x1dec36b47598ef6))) (q (q (w 0x1cc63bd87308daf 0x230a38cc7370e31 0x1403247378672 0x1a42be833c80cb) (w 0x1d764a582c68eb7 0x1d6c3b1c47b0679 0xf4c46583c30a9e 0x25323adc60d087a)) (q (w 0xb8c005476d8516 0xf443bdc3c50ee7 0x1e0e306843d07a6 0x1e6e12a8257104d) (w 0x1e8e0f481e71191 0x148c3d4c2e10659 0x2e410947b38762 0x17fc4fc47b98506)))) (q (q (q (w 0x1ef631d84ec8f77 0x1cbc10947bf82d2 0x79414a89e90fda 0x1d8a3e3c61d0172) (w 0x68c33e476388e2 0x17ac3e8c55d0f9f 0xf4c1e887d786ae 0x1f8e21e88cb0c1a)) (q (w 0x802461c295119d 0x24ae0f286451256 0x252632289490585 0x14dc50549f98516) (w 0x14c41954a0b839a 0x7344a64a1f8762 0x252e4a588aa929b 0x288642485011099))) (q (q (w 0x21ae280850710d5 0x288e27b8501112d 0x205e12b825d102d 0x224a3e8c7d10cf1) (w 0x127a512c5f90bf6 0x28a623d8a278746 0x28ae41782831085 0x28b61e783570fa1)) (q (w 0x10f430688d30cae 0x79447e88ce945f 0x15dc0b484e891fb 0x28c631b85250962) (w 0x24ba519c74705b1 0x24be33f867d033a 0x253a51ac6570d31 0xe3419a494f88a6))))) (q (q (q (q (w 0x192c33e4a37870e 0x120c1e389729473 0x30404b49738cb2 0x3640f880978792) (w 0x7b410940a18142 0x28ee240833c83db 0x1a4251ec65b0cf9 0xc9251fc29508be)) (q (w 0x2a41e94a418606 0x291617f86829487 0xf4a523c4451229 0x120c19e4a498156) (w 0x16c027807c9497 0x12b42b284d6809f 0x2936148868c80b7 0x207640e83051045))) (q (q (w 0x12f248cc0c71231 0x19343dd4a4f8a6e 0xa640c0873494a3 0x7417642998466) (w 0x31c49e4a5386b2 0x29563288670927b 0x18d434f4a5784a2 0x237630a88dc94b3)) (q (w 0x296e06080c70015 0x1a2a4efc0cb13bd 0xfb252ec1ab035a 0x1c9a52fc639060a) (w 0xacc51a4a618d46 0xb601684da94c7 0xb2532c78b0f91 0xd0416c402d8056)))) (q (q (q (w 0x29a62bb85b494cf 0x1312535c4ad0979 0x2872536c3470696 0x139a537c27f0caa) (w 0xf041eb4a71860a 0x283630d8a0c94e7 0x290a53ac27f0585 0x1eda53bc6150782)) (q (w 0x19ba25bc667096e 0xf0448546679356 0x29e630d8a069357 0x87253dc0ab0015) (w 0x113c1f74a7d8192 0x19543454a7f85de 0xf541aa844c9503 0x1cc43cf85449507))) (q (q (w 0x1eae3d585748f3f 0x13a253ac24b14e9 0x1da542c57b02da 0x18842ba4a8780da) (w 0xa6a544c68d0d1e 0x17a434f429b8e6a 0xc1c06583f28e6b 0x19545444a8b8c7a)) (q (w 0x1c3c49387a504fe 0x1a442e0868e8f4b 0xb14348c91d0d1f 0x2a3632d86809513) (w 0x246a547c9cd0d1d 0x22dc46b82130b9a 0x1abc14f857e9523 0x75c14f8a0e8aff)))))))) (q (q (q (q (q (q (q (w 0x1a32507c6af03ba 0x274c25e4a9391ae 0x297e1e08a5e952b 0x2a5e05782ef07dd) (w 0x145c54cc3050655 0xf541aa82ec9537 0x25d44c44a9d87a6 0x19ea54fc28512eb)) (q (w 0x17a4273467b8cb6 0x1cbc3cb4aa18d2a 0x109412e898e9547 0x266e4cd82c2931f) (w 0x114e22d84530e61 0x258e2bc896309dd 0x1a72552c6250d15 0xdbc1db4aa78d52))) (q (q (w 0x7740eb8188876f 0x2aae17f833c9553 0x2ab639c88b70425 0x2a42557c3410979) (w 0xa0c22f8a918c4a 0x2ace1e088dc9563 0x96c29f88e7058d 0xbfc24483ec91cf)) (q (w 0x2ade0528a7a956b 0xc8a548c2851521 0xf5255cc32b0032 0x7042c54abb814a) (w 0x2afe0198324957b 0x265a560c3c90015 0x18c0824ac38afa 0x153c22288d2958b)))) (q (q (q (w 0x117c1458a88958f 0x18b435486489513 0xb5c2a084bc9593 0xd5c17642d78bfe) (w 0x2b3601782fc9597 0x18a4140815b0421 0x2b460ae8214959f 0x13a2569c48107d9)) (q (w 0x18b434284e709c2 0x2b5e12b866e95ab 0xcf256cc3790625 0x2b7621d8adb885e) (w 0x2ec0b04adf879e 0xe3e1c7849c95c3 0x2b8e23e839d094d 0x237e2b2864d11bd))) (q (q (w 0x18842b2864d137d 0x2b961bb8316937f 0x1b32573c60907a9 0x113c50e4ae98c6e) (w 0x2bb635c867895d7 0x19e2577c43d07a1 0x14dc3334af18a92 0x18cc2bb8a0e95e7)) (q (w 0xd601a89fe941f 0x1a3a4ffc54b0b6d 0x95c57944f189e2 0x2a5433a4af38c06) (w 0x2a5630182570a6e 0x1f9257ac5350979 0x1b324aac64d12aa 0xddc1894af78d4e))))) (q (q (q (q (w 0xf2457cc3f307e2 0xbc426b4afb8c62 0x15943474afd8ace 0x15340a984cc95ff) (w 0x139c0df84e882a7 0x2c0625884cc837f 0x2c0e28784b10da5 0x272a582c3c107e5)) (q (w 0x17fc52749cb8c42 0x8142cd4a4f895a 0xf3a102c5651396 0xb841e74b078782) (w 0x2c2e21e867e9613 0x1a2a586c3b10b6d 0x32c5824b0f939a 0x12b427a84be8197))) (q (q (w 0x127c16884a09623 0x2c4e23a839d05a3 0x17d258ac3b1094d 0x841e94b178962) (w 0x2c6e3048b19879e 0xf424d0c9a10d15 0x12f258ec0a705c6 0x1292532c64514ca)) (q (w 0x139a58fc6b9076a 0x18cc2c18b218602 0x18cc2bb86949647 0x11d41ce84a0964b) (w 0x2ca623d869a964f 0xfca595c25d1311 0x1f0c3224b2d8c72 0x242e31c890a965f)))) (q (q (q (w 0xf52598c2710cf9 0x11243404b3385c2 0x18345094b358c1a 0xfc41bb83f2966f) (w 0x2cee31883f09673 0x284a564c52d1591 0x11244964a138c0a 0x18bc3244b3d8c0a)) (q (w 0xf525a0c51b167f 0xf4a5a1c3d306aa 0xc2c3414a839506 0x2ab655682c2968b) (w 0x246a5a3c56309ad 0x14543244b498c9a 0x143c59f4b4b8c5e 0x1aac31688f28a1f))) (q (q (w 0x2d3e09c84a6969b 0x2d461f6804107e1 0xfba5a9c3570ab9 0x2d42186c0c7061a) (w 0xfda5aac6310782 0x1afc32443f7818e 0xfc1f94b578c62 0x12f4459859a96b3)) (q (w 0x2d6e09b84a29167 0x19225aec5e915a9 0x232c57785e5098e 0x15242a782ec96bf) (w 0x1a5455e869896c3 0x2d8e22b8b48957b 0x2d960f286010401 0x8025b3c0990401)))))) (q (q (q (q (q (w 0x18445994b6984aa 0x291e3068a469667 0xe7c1964b6b8782 0x2bc63058af096db) (w 0x2dbe2f085eb16a1 0xa144d985bb0c89 0x11e448c4b718c3e 0x2dd60f2820096e7)) (q (w 0xf425bbc3c11611 0xf141e94b7985c2 0x19ee2a4867a96f7 0x2cca5bec7c10c89) (w 0x12c42684b7f878a 0x2e0e23e84a09703 0xb024fec60b13f9 0x17ac33c4b85850a))) (q (q (w 0xd3c1a983cf170f 0x18c0814b898c1a 0x267612d899c8207 0x2e2e0f282850425) (w 0x2d425a7c47f169d 0x2bc1094b8d878e 0x2e461cf85b4971f 0x148c5c9c2e10645)) (q (w 0x16ba5cac2ff073e 0xc041954b978b02 0x2e6e09782c29733 0xfb25cec57d0b69) (w 0x18344964b9f8626 0x2e8e1e383f09743 0xcb25d2c5ef0995 0x18f410e4ba78762)))) (q (q (q (w 0x152435186789753 0xf3a5d5c60b0cae 0x234a5d6c43d0c1a 0x123a5d7c43d0d4a) (w 0xe8c5614bb18672 0x2b02561c6ad066e 0x18e41f783f1061e 0x2ece0de858c9583)) (q (w 0xcb41bc8037062d 0x18cc2734bb58646 0xd2c2038334976f 0x26ae31c89aa9773) (w 0x13ba36cc63b0db1 0x249a5ddc5770c66 0x57a5dec28f0526 0x136e26b84db0366))) (q (q (w 0x2bf25dfc4b10f7d 0x16e41094afd89fa 0x9ac54645b98b7e 0xe9c19e45bf8312) (w 0x141c44b4a8d873a 0x25145744bc189fe 0x68c11d818895d3 0x7da5e1c67d0cf2)) (q (w 0x802103c08d040e 0x18445bb47a38f46 0x18d41e38ad296ef 0x1934131896a95a7) (w 0x2efe2898bbe92d7 0x176c5e2c43b1229 0x3e403b4bc78bde 0x48c4a440f980f6))))) (q (q (q (q (w 0x48c1614bc984ba 0x279e0b689e69797 0x2cca5e6c8b716f9 0x18cc3664bcf8782) (w 0x12c45384bd18aee 0x1c5638a83be94e3 0x1a2a547ca8f09b1 0x15f45c84bd38e56)) (q (w 0x5ac18484ec9723 0x2f5e1a984ca97ab 0x157256ac57715a9 0xf5a0d2c35d034a) (w 0x2644e1435d8bd6 0x2f66224867c9387 0x279a5edc3710951 0x145456a49e78c76))) (q (q (w 0x2b5612a8b9a8a2b 0x2f762a783ad0b6d 0x24ea5efc3c1166d 0x1844529493b84e2) (w 0x294e1e9810507a2 0x2cea496c6091259 0x1a8c5e84b3b8782 0x24ee35d893a97a3)) (q (w 0x2832514c6ad1451 0x13dc53c4a0d89ee 0x6fe31781be94f3 0x2e22584c6111611) (w 0x182c33d4b8986a2 0x32e31e80ca8cf7 0x1cda524c6151491 0x189451f4737886a)))) (q (q (q (w 0x16e27a805a947f 0x282a3dcc62b0f71 0x2457d4a0b8a06 0x25ae300896a95f7) (w 0x24aa3adc6ad0eb5 0x1a94517492b8c3e 0x263e097898e945f 0x2dc2544c12b1511)) (q (w 0x18644fc4b7189f6 0x252e30f894a93f3 0x199a3b6c6190ed9 0x19a425b46678bfe) (w 0x19a60e588e6896f 0x13ae27585e309dd 0x24aa02dc62100b5 0x12c00544ef8bfa))) (q (q (w 0x24ae04489da91cf 0x4124edc621151d 0x51c10141a5834a 0x2f863528726951f) (w 0x12a25f1c3570cfd 0x18dc5314be58766 0x6ac4d484d894c7 0x189c44c49a9835a)) (q (w 0xbcc26b4be78c3a 0x9cc33f4be9895a 0x4fc25442738aa2 0x2fae36083b1087e) (w 0x11b6387877708d9 0x21ba3bbcab707a5 0x21ae435888f0a0a 0x2fb630e861f1089))))))) (q (q (q (q (q (q (w 0x21f25f7c5850d3d 0x2fb65f6884f0c56 0x21ba5f8c96f0f75 0x25e21c9c3970726) (w 0x2f6c251497983ca 0x6a40d9859e97b7 0xa9e15389e08353 0x2f21dfc409077d)) (q (w 0x2f610982110056 0x2786019803707dd 0x22bc471c8e30c89 0x1f843474bf38c32) (w 0xd2429d89268fc3 0x27621a4c4c1097e 0x1a22260c639060a 0x249a5fac65308c2))) (q (q (w 0xcf25fbc46108ca 0x298a5fcc3af074a 0x1acc4784a638d4a 0x171c4d748f18c62) (w 0x171c09589928b8f 0xa2c22f868d0b76 0x1b5c3838160935f 0x2ff65d0880497f7)) (q (w 0x291c21a8aab0655 0xe0c40288030782 0xffc5fe8419093a 0x19dc2da4bff89e6) (w 0xe0c2ca880d0b62 0x2ffc20c8177093a 0x13cc2b1881117fa 0x1a3c407864507f6)))) (q (q (q (w 0x117c34685bb115a 0x1dfc39e89470132 0xa2c4d782c30e82 0x9c13a45958256) (w 0x3a404d810f0222 0x1444538473d813a 0x142c3ab876e94e3 0x1d4c3aa4bfd8806)) (q (w 0x2ffe1c8838d0806 0x20e0408083021d 0x27c06b86f30dd5 0x43e55884e281af) (w 0x15d40a2850b09b5 0x12f226dc7a70e1a 0x15c426985098a12 0x1d541a284db02fe))) (q (q (w 0x1d1c1b38a67146e 0xdb408844d38f32 0x108c074875506db 0x9d438384d3093a) (w 0xf8405b86d10dae 0x1a3c2e387b907f2 0x19542e485bb129e 0x20c375809f0d1a)) (q (w 0x44145845f0256 0x1cf41b6833489a7 0x138a1b6c42301d2 0xe243aa86d1016a) (w 0x100c1b6849d06ce 0x1bac3b4809f09a6 0x1a3c4a780110c82 0xa2c22f812b0106))))) (q (q (q (q (w 0x15c4284814a86db 0x2ff401644d382fe 0x134c3868575028a 0x1dbc3a986fd0eae) (w 0xe241a084030ed6 0xd9c5ff870b068a 0x44406b80e9093a 0x1d2c36580b7004e)) (q (w 0x17242dd810f06da 0x20c3c780110c82 0x253c37b88b70256 0x117c34686550d1e) (w 0x1d043c3877f0516 0x4ac16187390e76 0x26442ca89af0516 0x1a342dd85c70256))) (q (q (w 0x13a2013c28b08be 0x20e25881690a26 0x203a05bc2271095 0x9c30c862509c6) (w 0x35e02987ee804f 0x9c3f687430585 0x276a013c12b0516 0x3a6256856509ea)) (q (w 0x57a087c6d70e01 0x1a3a088c70d0e0a 0x2f4c4c1415f88ae 0xd060ad85710526) (w 0xf2431e80c307e1 0xd561aa8be2868b 0x22721b3c5ed12b1 0x10a21b6c6190c36)))) (q (q (q (w 0x22f21c4c70b0ee2 0x100e0ff82010022 0x15ac34483650b35 0x1f243d887c111ae) (w 0x134e0fd84c486cb 0x136e0c1818704ed 0x142622a84510ea9 0x1a7a285c1ad0ae9)) (q (w 0x24844554575928a 0xc922cac2830426 0x1bce17183d1002e 0xc4237bc63b0105) (w 0x26411f4311806e 0x1c1e28684e88dfb 0x84a1fbc30f07ed 0x230239ec1e5179a))) (q (q (w 0x118c4f247418c9a 0x19123a5c68b115a 0x2e7a3a9c64d12ce 0x14fc49347578782) (w 0x1dbe20389268ed7 0x2bda1dec3bd0e65 0x48c3b647338c66 0x84045800a8f33)) (q (w 0x235c2e382108043 0x8463e687c10e5e 0x2c623d3c3c11759 0x22ae21e860d0782) (w 0x23da45ec43f14ed 0x23de31688c18c0a 0x1bba3c0c7810581 0x17ec32246cf8d9e)))))) (q (q (q (q (q (w 0x24860218b588ddf 0x19ba2b4c569124d 0x20420149598c9a 0x5740f282010426) (w 0x95c4c2899d0f76 0x1c94397864d0c02 0x1d043f288bb0fda 0xaf44d94967850a)) (q (w 0x1eb43f487bb0b3a 0x1e443c787951176 0xaf632685650a6e 0x267629d8539124d) (w 0xc4a4b3c62112cd 0x79c0ff403d807a 0x116c2b78688935f 0x276e21f89c088b7))) (q (q (w 0x26da3cec6d50f39 0x26de1e281f5017e 0x28de23084650ea9 0x19b253bc27f1501) (w 0x19ba558c64f080e 0x249a57bc651049e 0x19344e54b59831e 0x186447188ac979b)) (q (w 0x29c52948ad8bf2 0x2f8e374870297a7 0x14f433683430b35 0x1f243d887c31176) (w 0x2f8e5f1816097fb 0x2ffe144827f0e21 0x1c724d9c9ef1365 0x172426c471d814e)))) (q (q (q (w 0x300e05d86d09803 0x1362602c27d0e19 0x1bc2603c1af036e 0x1bba001c0bd0006) (w 0x11fc53140bd8c3e 0x298e2a1866e8de3 0x3026340864b0d11 0x7f2328c6510cdd)) (q (w 0x298a605c253028a 0x1bc43fd4a6384b6 0xec419146f18ffe 0x11c419e4c0d8a2e) (w 0x19461258650981f 0x2932608c16f09d9 0x19c0224a4d8caa 0x305631b821c9827))) (q (q (w 0x23924d7c24f135d 0x305e40882670c16 0x1c607780eb00e1 0x3be35c86bb10b1) (w 0x216260cc6bd1115 0x2192353c6a70d4a 0x1372353c6a71832 0x15dc38344dd93ca)) (q (w 0x132a383c6330962 0x16145f04c198bd2 0x2cc0f64c1b8c66 0x3c407582c283db) (w 0x201c09d87fa81e3 0x307e1408710983b 0x2ef4493828d08d9 0x11b63788812851b))))) (q (q (q (q (w 0x2eea378c1810ef1 0x153426647798a32 0x133a266c525029a 0x2eee292814d0a9a) (w 0x7fa5dec2570ce9 0x144c5c04c218b9a 0x100c0c682c09703 0x94c3884c2383fe)) (q (w 0x30843384c25848e 0x1106220833c984f 0x28d42c285831786 0x1a9432b863317c2) (w 0xa0c46787fc9853 0x18cc15a8bee9857 0x30b62988b0c97df 0x622617c5370989))) (q (q (w 0x2042618c1d503b6 0xaa40c4446d88da 0x35419a42a9855e 0xa601482f9021a) (w 0x11206ac3790d29 0x16d2035c16500d6 0x7fa086c3b10a62 0x16ba17cc253028a)) (q (w 0x76e28c857703b6 0x77c2988bb50219 0x30ce2b6868a976b 0x13c03e819f02ad) (w 0x278c041404f82fa 0x7fa041c63b177e 0x142c160419f832e 0xecc027450b8d16)))) (q (q (q (w 0xe8c252404f80a6 0xaa408c8188986b 0x30de52e82c08233 0x306261cc56d0b39) (w 0x2bc429285490c16 0x30ee1cf858e9833 0x13a261ec28f0e19 0x5344924c3f93c6)) (q (w 0x31062bd84e8924b 0x1f4433c83530949 0x310e32b86a508fe 0x27ba622c6b915e1) (w 0x155c0c449ef8aca 0xf9e17783e68aaf 0x30e2623c7430f69 0x15b45fd4c3994ba))) (q (q (w 0x312e0c6859c9893 0x1a2a3b5c53d0ed5 0x1cbc2dc4c4d8366 0x18b43558648989f) (w 0x152c16f84ce98a3 0x6244d28c4098a7 0x30da62ac5e90cb6 0xdbc18b4c378512)) (q (w 0x13aa62bc329065a 0x285c0be4c598ac6 0x1c946114a17829a 0x178c2684c238e86) (w 0x2c3c5034c5b8bae 0xa660d78298961f 0x2d8a3cec79d0a89 0x87262ec98911b2))))))))) (q (q (q (q (q (q (q (q (w 0xeb425442af855e 0x31861d485b698bf 0x318e313862b1095 0x23225adc47f16b5) (w 0x273457f4c6582ba 0x4c40e682c498cf 0x7640e9818898d3 0x1106218844098d7)) (q (w 0x23b260fc27d183d 0x2bfa636c44304d6 0x160c37b4c6f8516 0x7cc620818898e3) (w 0x18ec154821d0be2 0x31d6135867c98e7 0x30a460d84311785 0x28d260dc657146a))) (q (q (w 0x1a5e32b869706fa 0x20fa51ac57909d5 0x15e42da483f8456 0xb940aa84d09853) (w 0xcf41cf85b698ef 0x132c32c8aa905be 0x182c4fe867b0bd2 0x1614399467b8a92)) (q (w 0x27f62c284e88e67 0xb9617281511701 0x15e07a805900ad 0x1cca07ac30109d5) (w 0xa7e133826f053e 0x223233dc5230cf5 0x28d2399c88f09f6 0x15440ed4a358602)))) (q (q (q (w 0x6244d289fc83b7 0xb7c4be49a58c66 0x27f61cf8c2892fb 0x622554c4390cf9) (w 0x2a1433f8b818aa2 0x2a1633e85e90cb6 0x171a590c5791641 0x2594161891d923a)) (q (w 0x10e43404c29850a 0x235c48d44398cb2 0x2c062868b0098f3 0x1b32574c58515d1) (w 0x27b458846cd8b16 0x31ee23e849e93db 0x196c2ab4c7d873a 0x155422586788aaf))) (q (q (w 0x31fe1a987d08897 0x19fa640c13d00f5 0x155e135867d0aae 0x9da366c6970d99) (w 0x1a5c6074c838476 0x31fe63f86788d2f 0x30920b6c16d055d 0x110c2ab42af8392)) (q (w 0x16162c289e6990b 0x264a2b4c5670ad1 0x18ec0b6491d923a 0xa143c0820082db) (w 0x18e4538478183ca 0x29c62918c5293cf 0x143a51ac5171469 0x188c5fa450f8c0e))))) (q (q (q (q (w 0xa9e35882a697eb 0x24425eec6b917b9 0x17e436d4c538c32 0x7b631581ec8db7) (w 0x2e2a4edc13713b5 0x1afc58a4b8b8c4a 0x31de3098c76962b 0x2c825bac5fd16e9)) (q (w 0x182c2254b218a2e 0x2a3e3018a8e8897 0x28225f4c62717d1 0x13d415e4a0989f6) (w 0x1d063108740857b 0x26f22bac6370ae9 0x188422d49bd8c02 0xbe630182f888b7))) (q (q (w 0x2b5a617c5ff185d 0x18045de4ad78c02 0x26d62ff89b4977b 0x32122abc60b0aad) (w 0x18543bb460b8c16 0xd0631283408eef 0x2fca108c6250421 0x56c4d44bf38bfa)) (q (w 0x306e3198c1a9353 0x13a4f6c4f513d9 0x13e45f4404f827a 0x26a631489a897d3) (w 0x127a60dc6a51835 0x522642c4730862 0x196c5c0410f821e 0x16d25c0c67d0cfe)))) (q (q (q (w 0x31ba2c0c39f0b02 0x233c3958c8788ce 0x17b410e48cf850a 0xdd42c645ed8bc2) (w 0x114035832b09d6 0xb0a022c30902d6 0xf8402d406b923a 0x1f9c39787931716)) (q (w 0x2a8c5c543758fda 0x2bfc1ee83df09ae 0x12b42b284f506ea 0x4bc3fc4375850a) (w 0xe961d284a487c3 0x16fa252c6b31695 0x11cc251491d8aba 0xe745c14aa38862))) (q (q (w 0x3226184800a9707 0x1a8c5e881db1289 0x30c44ca89a483b7 0x225427b889c934b) (w 0x247e48f888497a3 0x322e40484f71015 0x183c2af8a3d0311 0x1cce51187328abf)) (q (w 0x288e2f485db0cf9 0x2e2a041c1c10105 0x13ec4364a3d815e 0x51c3d14c8d90de) (w 0x302e3018c0b03fa 0x24c2647c6b511e5 0x2392648c0a3078a 0x15ec2da429f853e)))))) (q (q (q (q (q (w 0x324e00f83d091cb 0x234a64ac2eb135a 0x1f3e30686570f9e 0x222a5eccbd90ff1) (w 0xb1264bc6b90d46 0xabe5ff82c3055e 0x326625885110dbd 0xcf214dc1810535)) (q (w 0x257a64dc435088a 0x257e0b48c730762 0x45e491811711d5 0x7d43df8b191911) (w 0xd722f8c5f10be6 0x6940828681003a 0x69621e8137014e 0x26b23dfc1cb17fd))) (q (q (w 0x1bda0a8c4b102a2 0x1f3c57440838106 0x2ba621e86a518da 0x1efe16187bf058d) (w 0x31b6126825f0e21 0x2bb264ec34f05d9 0x327e2a78a470bd6 0xabc3df817f1849)) (q (w 0x2ba409187f8855f 0x1ffc332881308da 0x12c02247bf8c1a 0x26e2062c51f018a) (w 0x95400587f90112 0x174c1dd82011632 0x26e6648800a8ba7 0x91412a87f9034a)))) (q (q (q (w 0xf1400541a58c1a 0x309628f81511612 0xf9a4dcc0a71371 0x14c250832b089e) (w 0x1fe409687ef0766 0x19143e087651372 0x1e0c2e98c251282 0x17f430e860d018a)) (q (w 0xf9e28f811f087a 0xcb419582e31911 0x1fe41d980531922 0x147c09381230fde) (w 0x24e44a08b2e8ba7 0x1fec06283e7184a 0x1ffc1fe88030ba6 0x1a1421e85fd0c3a))) (q (q (w 0xff440143e78f7e 0xf9c35c89230f7f 0x5f21f3c43d023e 0x7140e6814301ae) (w 0x6944a0875d03fa 0x17f40b480c5184a 0x69628f880d087a 0x25340e2804f0fdd)) (q (w 0x1ff42fe89410eda 0x3092644c28b101a 0x1fe2612cbbf0612 0x1fec64489f904aa) (w 0x19143e68725034a 0x200c28f8c251282 0x18743ff816907fa 0x1ff41f3843d0bfa))))) (q (q (q (q (w 0x45c3fd41a58d0a 0x1ac13d828b043a 0x200c47585f1089e 0x1464542824507fa) (w 0x5a431d81a50d72 0x10f42fe860d0ffe 0x27aa08bc7fd07ce 0x1c4c1008c0b0052)) (q (w 0x72437c87250eca 0x1d743e687c10396 0x155440489410c8a 0x9dc19e8231067e) (w 0x11ec23882450ff2 0x2ba43e7880d089e 0x1a9460d8baf11da 0x45c409846d03b6))) (q (q (w 0x18343ff866507ce 0x20043fe85fd0c3a 0x11cc20b4029887a 0x2f1c5d6833d0042) (w 0x1e0c27485e90bde 0x5b45c180c50b1a 0x147c2e985f10ff6 0x18ec08f83fd1006)) (q (w 0x2bc21e860d02d2 0x13c3fc40c58d0a 0xb0c1628255038a 0x1f344a687430fde) (w 0x250410e864504f6 0x200c28f8c250be2 0x18ec40680c507fa 0x187430687ff02d2)))) (q (q (q (w 0x2bc21e87fd0bfa 0x1fec145806a809f 0x200c491895f023e 0x2a1412283fd07be) (w 0x18ec02786b90a32 0x1ff42fe860d0ffe 0x872027c0af087a 0x1f3c13b894503e6)) (q (w 0x204c35288ed15d2 0x10f401480af009e 0x18343ff81690c76 0x79c10040299002) (w 0x1ae1fd8806809f 0xa63ff82250052 0xa4062c227101d 0xecc19640298ffe))) (q (q (w 0x36c081855c822f 0x7640e981890b7e 0x12c461f89d081b7 0x18bc0be81d301b6) (w 0x83411740db8a3a 0x28e434641038052 0x1cbc47e87ed048a 0x94c0e5878082db)) (q (w 0x2a8c4f9833c834b 0x124c3fd8c1d15c6 0xa540b641d98d7a 0x200c0ec88c308ce) (w 0x10f414f881307fa 0xa4306862b0d7a 0x40c3fe880f0bfa 0xcf2081c80f00d6))))))) (q (q (q (q (q (q (w 0x2a8c5ed84a91712 0x10f424987fb183a 0x18bc28e8c8e82db 0x91412a8bd883b7) (w 0xa7e1fc88028463 0x201c30682c59682 0x36a1f3c10303b6 0x50c15787f9023e)) (q (w 0x80c36b824504aa 0x1a143018a8f0402 0xf141e740db901a 0x202417282e10016) (w 0x36e029860d01b6 0xabe5c58ae11309 0xb960b5830909d5 0x11246488b190016))) (q (q (w 0x24e410082550ff2 0x1c142f782af0e52 0x15b40d2870d037e 0x1a3c2dd86550ac6) (w 0x18340f284d51236 0x69628e828508ae 0x36c2248ad50ff1 0x2ec0ac8053008a)) (q (w 0x7b43f787fb015e 0x31a43dc8b8b130a 0x1fb43a1872f0e4a 0x14741fc8803034a) (w 0xa14342880703ca 0xf9c359880d1002 0xa408181db0ffa 0x8c2014c103045a)))) (q (q (q (w 0x112463a40458c1a 0x1a8416240db8c1a 0x201c01488130c1a 0x232a014c10303b6) (w 0x183449883d10fae 0x4f458f41038892 0x6fe173833c834b 0x76e35a850f0fc5)) (q (w 0xcb41e983090ef5 0x2a118c51b0656 0x642f783c5006a 0x146c11883d307a2) (w 0x12940ed40198c5e 0x2de408140358c0a 0x1bac04f41038892 0x147c27641db8d96))) (q (q (w 0x13c20b7c30902de 0xa144c283df02b2 0x235c0b787ff1716 0x19143e687c10e5e) (w 0x1f8c4a086bd1002 0xf0c16e833d1642 0xc245bc85e50bde 0x1e0c21e8b3715de)) (q (w 0xff41fd8803100e 0xa404c880f0bfa 0x5be40986230ffa 0x139c118c3730679) (w 0x17bc1e1834f0636 0x1124498801907a2 0x6628d862f0c1a 0x2a4434780bb1891))))) (q (q (q (q (w 0x2594161873911ae 0x27404d8255025e 0x79414280190ff2 0x1adc40082270ffe) (w 0x1294401880d1682 0xd4403845707f2 0x26426a881302de 0x6630687fd0052)) (q (w 0x6fa01ac423124d 0x2bbc3f1847b08e2 0x18343528c1b0eb6 0x200c28d88f682df) (w 0x201c1fd83f9101e 0xa404c801902de 0x19e40f982168033 0xa62f6821d0cfa))) (q (q (w 0x8c2033c06700e9 0x1c4c3d54075869e 0x26c04e86d682df 0x85e1768bac83e7) (w 0x2cca0f9c1f318d9 0x15241708523174a 0x27454742318c1a 0xb161e183ce855f)) (q (w 0x52a18dc60d086a 0x1c565400f801e 0x81e10381f707ae 0xf9e42082551031) (w 0x2f0a236c5550679 0xf3a15ac657056a 0x183433c8b1b1596 0x13c60a288c889db)))) (q (q (q (w 0x143e30684491661 0x13b62f085e509d9 0x2bc460c8659037d 0x1f441ab83d08a37) (w 0x16fe32b860d11a6 0x2f6c39b83ad0679 0x10f416789230952 0x17b62f583ce8ba7)) (q (w 0x2e022f8c4711649 0x2e5c0c4468d84ce 0x17a432d89251862 0x2ca235bc5250a92) (w 0x1e0c10342a5854a 0x17d40fb8009011a 0x183432c83c315da 0x2fa44014207887a))) (q (q (w 0x18fc10346cb9016 0x434248857b0966 0x5b4401810711d6 0x77c1ed820d07fa) (w 0x183421e868d030e 0x81e11287ff0d0a 0x204c2bdcac7181d 0xcf456388728c7f)) (q (w 0x18fc47546eb8e6e 0x18fe21e83fd0dd6 0x10f451483fd10e5 0x24bc13581408dd7) (w 0xdf408681d503c2 0x1bac49188eb18fa 0x85a375c43d0c1a 0x85e21e860d1632)))))) (q (q (q (q (q (w 0xa9228dc6b70a35 0xb3c45842a58b0e 0x195c21e8c7f11da 0x2f0464645878c1a) (w 0xf0c58487be8d6f 0x10f45d7858708da 0xa9460b85868df3 0x127a152c43d0cca)) (q (w 0x162c34d4705873a 0x2b23adc4db1906 0x3ec081475d8112 0xe9c24f410393e6) (w 0xf4c1228b668ecb 0x85a3bdc60d0cfa 0x19f42a787ab8bd6 0x10f430685d31616))) (q (q (w 0x174e16784a88a9f 0xd523ebc67d18fe 0x85c1e78b890ba6 0x18342a787d70bd6) (w 0x17ac5d6454f887a 0x1f5e1d18c7a8ba7 0x183463f8b890f55 0x178464748b1887a)) (q (w 0x10f42908af11193 0x18345af8a129197 0x131c2e948d3887a 0x10f43068b0b0cfa) (w 0x11b45c38bac898f 0x11b621e860d037e 0x183433e84c71191 0x47c4fd44c7887a)))) (q (q (q (w 0x9ce139855e8ba7 0x7142afc51713f9 0x18342f6867c9193 0x3b407581fc8bdb) (w 0x159c17b82a281db 0x159e2b28bf485ef 0x300a47ec01103b5 0xad434d40b38166)) (q (w 0x24960ac817c856b 0x2e62497c09b09dd 0xb84193495f8742 0x14ac36f43278a56) (w 0x274600c880a930b 0x27ae1a9834f0995 0x27ce40584fb1019 0x9ce13981d511c9))) (q (q (w 0x239642f850110b5 0x27ee64c814f0031 0x4ec32c85810921 0x75e13688ef03ae) (w 0x9b621e860d193d 0x1f5c477cc850679 0xf0c24247d78ff6 0xcb401b8322890b)) (q (w 0x4440a2834893fb 0x2bfc52682fb035e 0x230c02d8a0717ea 0x17ec30e856508ce) (w 0x1e1c3e6872f095a 0x1f0446b878f0f86 0x15ec10388128693 0x248c47581d70b02))))) (q (q (q (q (w 0x1a340ef87bf0a62 0x18341ed80ef1002 0x1ac21e83fb0c82 0xd243c782f683af) (w 0x1874322861d0f82 0x76440688090bf6 0x76635e85871026 0x764103c2290ff9)) (q (w 0x75c39988010f7e 0x9545e541d780d6 0x1b5c0598ad083b3 0x8a613e8c1f0e1a) (w 0xd2602d83e515fd 0xf9635c86eb0c7d 0x9b41d88c7d11dd 0x4dc19b875a8af7))) (q (q (w 0x1f3c621847f0fa2 0x183432b86a511da 0xd245c54587887a 0x1fec2c38813050a) (w 0xaec0fc81e50f72 0x1b2a1a4c80d1012 0x1f4415a87650ac6 0x1fec32b86a508fe)) (q (w 0x183414282831026 0x43a15ac809087a 0x29ac160818d002a 0x23b429a82451622) (w 0x43e21e860d175e 0x2a422c3cc4f0fd9 0x2bfa31fc4670172 0x1f5a1eec05b07ba)))) (q (q (q (w 0xf9413683b10c7e 0x18fe21e82bb0d72 0x16fc01283c514f5 0x204c352810f145e) (w 0xad43fe81ed07ba 0x235c31f880d0692 0x1d0c39787870f1e 0x19143e687c30f82)) (q (w 0x187440487bf0bf6 0x43e035843d03ae 0xad635c843d0af5 0x7540f080db0281) (w 0x28142b1864b021a 0x113c49182bb0d1e 0xa2c35c843d11d6 0x1efc15a87fb11c6))) (q (q (w 0x18741f288090bf6 0xad603581d70576 0x88426d81030f7d 0x1f3c4a287d10d9a) (w 0x195c352863711da 0xaec30687ff1026 0x43c035843d03ae 0x72c5044103856a)) (q (w 0x2fd417d8111133a 0x1ec402d82f7140e 0x1f043e4878f11ae 0xa2413f85650c3a) (w 0x17ec406861d0c8a 0x1e3c46b83dc85f7 0x20342fd82fb16fa 0x43c15a81031012)))))))) (q (q (q (q (q (q (q (w 0x40e64581d70c3a 0x43e1cf83a90679 0x75e21e851b1889 0x1be215acc97100e) (w 0x1ac4098801054a 0xa961fd86a7056a 0x15542f287630d31 0x195c5d786a50ef6)) (q (w 0x1c940f28813087a 0x17f430e86450f9a 0x1a5c34c42fb84f6 0x1a942aa87ff0c6e) (w 0xbec4098657175e 0xbee035810304f6 0x7343f78be50f7d 0xb0c08f880d0582))) (q (q (w 0x1d0c30688ed048a 0x17f430e86450f9a 0xbec40986a5087a 0x40c15a82a500d6) (w 0xfec15a89f307f6 0x3bc0eb42a58206 0x200435e816c81df 0x240c03582a5052a)) (q (w 0x2bfc233816c856b 0x20345be86bd11ae 0x1ac07782b51002 0x17f408183fb0c3a) (w 0x1ae40eb40ef854a 0xcf409b8b8282db 0xf144be8c95015a 0x2c245bc831b0bde)))) (q (q (q (w 0x10f430682e10a56 0x203464387fb0f7e 0x1f0446b806b02da 0x40c30e80ef0c8a) (w 0x3be15285fd03f2 0x75e4f9816d100d 0xa9658485ef1309 0x1ff40a782b58f7e)) (q (w 0x75c077806b087a 0xcb2077c10307f6 0x3bc405410382ea 0x2f520ebc01901df) (w 0xbee2f785e50a3e 0x147c35c83b104e5 0xf1417d877284e7 0x5f21a4cb3715de))) (q (q (w 0x28bc5d983dd8412 0xbec19584eb073a 0x9cc184816b0096 0xd2405280ab0016) (w 0x75c3df851f087a 0x76a055c06b01de 0x27ec3df41d78102 0x2642055c0ef0156)) (q (w 0x1922077c255025e 0x91c0ff427389da 0x2fec38181470dd2 0x2ec17c860302c2) (w 0x1c944c181ed0426 0x297a05dc1e50e5e 0xf0446a416188ee 0xd263e2864485f7))))) (q (q (q (q (w 0x28521f2c3c107d9 0x17741f645558af2 0x117622e849c8af7 0x76a2dfc53515ad) (w 0x18fe3688755083e 0x1f7c345859315ad 0x1e0438d872511ae 0x193430081e50402)) (q (w 0x10bc25046978c4a 0x56c58746a788e6 0xee2365c6250526 0x1bae19c833b0e6e) (w 0x1bac1d88b0918fd 0x18341e184310cb2 0x10c42518139093e 0x1be65a883128dd7))) (q (q (w 0x215a381c25513f1 0x8f407b475b8156 0x19641e18b37082e 0x1964306867d0862) (w 0x3de37584310946 0x3da137c26f0cfd 0xbfc1f6443188de 0x22ac0568b368dd7)) (q (w 0x11d4382477b8782 0x1bae23a86ea8f03 0x23823dcc36f0679 0x175c2bd47c58bae) (w 0xcf421e87808af7 0x1e065b586bd0862 0x19d23e7c0050199 0x123a339c6730b76)))) (q (q (q (w 0x103e1f783f3081e 0x133a247c4370909 0x2eda3ebc2e10a56 0x100a461c5830616) (w 0x1632201c53f0a6e 0x10ec1e7453f8d26 0x1636308833d037e 0x17ac3258aeb07e1)) (q (w 0x146462a46938bc2 0x177c2f98b4291c3 0x23be20d833491db 0x17ce2f385f307d9) (w 0x251c3c485c30c89 0x170459745c38bf6 0x17ec333866f0f0e 0x151a2e1c5c30fb2))) (q (q (w 0x1ce22a3c7130f42 0x954013497d9526 0x281612b802693f7 0x295c338864f0ed5) (w 0x15a42cd4a07884a 0x33e04480ce942b 0x50c2e685bf099d 0x16fe12b81fd0402)) (q (w 0x1c32517c6bf1695 0x95c1604a398e9e 0x1864471868a94af 0xbb253dc5f90c9a) (w 0xd2c1c44a85837e 0x23a6474846a951f 0x2a4e1e884190ce5 0x2a4a551c12d03a1)))))) (q (q (q (q (q (w 0x23a225dc2d50976 0xda44934a938ade 0x2b861b7831295ab 0x2a024f8c43b13e1) (w 0x15945444ae3851e 0x136456684d69513 0x2b8409d89f4959b 0x2ba61f883ed019a)) (q (w 0x17b2575c3510945 0x12a407d8b0b1596 0x10f43f188b1015a 0x2c3e21784a295df) (w 0x11bc3ab4b1f88de 0x14dc2e147578676 0x22be22788ae8b87 0x193414289a11709))) (q (q (w 0x7ec61749a18bf2 0xde4150869a83f7 0x11dc31a831315d2 0x159453d4ae98d62) (w 0x1a8434e4b3189f6 0x79412b8aac9683 0x2bf657e892696bf 0xf3a5bec61107a9)) (q (w 0x181c0d04b818c2a 0x10fc1e74b878a4e 0x5146104b898c12 0x2e5e30189bd04c2) (w 0x9441328c39124d 0x2d42128c427083e 0x11bc5a84b9988ea 0x197c4d28bb6974b)))) (q (q (q (w 0x15dc28c85e90cba 0x6824d2c6ad164a 0x2ece1918baf97ae 0x1c4c3b582650cdd) (w 0xd9412887ba84cb 0x22ec29b864d0db6 0x1ec43e088d70f86 0x1aac5ad42518f92)) (q (w 0x19e024806696b7 0x2ede49c88bb184d 0x15523f1c8d30fc5 0x8c64945558616) (w 0x14842a584ca91a7 0x2f1e2418ba29783 0x264630082571321 0x1f6c0ff85cd0f75))) (q (q (w 0x2c443c6878b0e4a 0x2b9a3c6c6010a6e 0x7c5734bcb8782 0x6fa011c3c10046) (w 0x2b041f9840b06ee 0x275a5eac6390782 0x234a4ebc6390616 0x185455d48d395ba)) (q (w 0x2f5e21d8c5e9577 0x2aea3dec4b10f79 0x10fc5bc4abb878a 0x3fc13c810497b3) (w 0x97409682c6820b 0x147457d8aee84f3 0x8bc35a869d0a5e 0x1af42a74afb9156))))) (q (q (q (q (w 0x1dc0b9821c8a9f 0x66c4e7800900da 0x9dc3bd84db0282 0xd9c4ab865b01f6) (w 0x10f430686790cfe 0xcdc4558acb166e 0x1e9c10b8359069e 0x18f41f8847907e6)) (q (w 0x66e1e0854f15f6 0x16fa13bc46f1745 0x1f343e187251176 0xd9e24181be86b3) (w 0x13422dfc43707a5 0xb842938b330bde 0x255e21f84a08cff 0x18541e280a507a5))) (q (q (w 0x2f9629688f095f7 0x18fc5a4836b0d15 0x4404d802b11ae 0x264c55684270e72) (w 0x259454f82c31322 0xa14312864d03ca 0x29a231fc25d0c02 0x154c6304a698d5a)) (q (w 0xcdc19d844c8aa7 0x2e4e2938b92953f 0x255640b89551691 0x1b25f4c3470711) (w 0xa2c4ba41c38386 0x1e163c2874092eb 0xfca162c6090589 0x26ec2418bf59556)))) (q (q (q (w 0x2fee06483c116d6 0x2b02601c0c10015 0x140564a5b94b6 0x2a763ae8a9c800b) (w 0x1f8c57780a30eb9 0x66e35a88ab0336 0x1452560c44f1521 0x2af228acb4b0bb6)) (q (w 0x15ec2ec82ff060a 0x18c4355847718a2 0x18f406489ba95df 0x28240c68b10982f) (w 0x29aa504c5fb0a76 0x10543314c1989ea 0x27fa20ac2410bea 0x10442fa49ff8752))) (q (q (w 0x236044808d07e2 0x10345ea80930be9 0xf0404683d307aa 0x24e25886390c22) (w 0x24a206c6390aa9 0x2e341894093800e 0xd2436d441195a6 0x70e1bf81c28aab)) (q (w 0xd3c190861105d9 0x2c92190c3d107a6 0x205c4a5437f8d5e 0xa5453d4b258bf2) (w 0xdbc0348682971b 0xa14552406986e6 0x2a9631883e486e7 0x2ccc17085ef170d))))))) (q (q (q (q (q (q (w 0x1e3c46b89b2970f 0x18643a949b38aca 0x238c57f47538bf2 0xb60168ad097ab) (w 0x2b4622f828b0d1d 0x2dac1708aab0645 0x308617784d69837 0x173e1dd85cf07da)) (q (w 0x442462c8c506e5 0xcdc5d84111805e 0x121c31a8a609763 0x14342064a618afa) (w 0x10240428714881b 0x1c561878b2c8813 0xc9a596c2851291 0xf5a193c04b0606))) (q (q (w 0x184417083c50146 0x309614a88ac87af 0x188415e84f50545 0x2cec044800a984f) (w 0x6542624c2f96aa 0x30e60d98710898b 0x2f5a61fc1591419 0x240024c438d82)) (q (w 0xf3c0108416800b 0x31162ec84168043 0x2af24acc5f912b1 0x18241e74c498cba) (w 0x2b1e3518ac6989f 0x1a645e181c10e4d 0x30bc4964bc38cae 0x1282628c3c11636)))) (q (q (q (w 0x1a8c5e14c55827a 0x22ec33346a38c1a 0x273402d46678f0e 0x1d143af49cd98de) (w 0xd8c0e6839b05fa 0x309c10289bf005e 0x159427a82bd09b2 0x14dc32684ad0c42)) (q (w 0x17240168402805f 0x22ec3c786710cea 0x1f0404d872f0e4a 0x191427787cd0f86) (w 0x79430f85f909f6 0xeac03342bd84c6 0xba402f835e80cf 0x10b4198842a80bf))) (q (q (w 0x18ec1848c108663 0xe6e1e5896c86c7 0x2a0a9c61302a5 0x55400543cb935a) (w 0xf1c4c341558796 0x100e22286808797 0x132a215c8bb12ed 0x12216c611037e)) (q (w 0xf0c1ea83cf086e 0x278c0c3866289b3 0x165c1a586e48cc7 0x2b5c1b58407035a) (w 0x1a2c16086451312 0x1cec3e187df143a 0x1c6c49c872511ae 0x95c32685f90c32))))) (q (q (q (q (w 0xdac20386e48b2f 0x287434581ad0b26 0x1f343a186190582 0x2b5c1a587c111ae) (w 0x17e412b89890c9a 0xcb22c9c7c31176 0x9ba33ac2dd0752 0xd2c370426f8ab2)) (q (w 0x17e43a9866f0a16 0x19c4203864d0c32 0x22ec3e687430c9a 0x19143e088d70f86) (w 0x22b41b585f90c32 0x184458b450b94f6 0x17245a3869e8ab3 0x64c33746e18c96))) (q (q (w 0x129238dc25b0582 0x144c0a844a58c0a 0x14fe0e0853e82a3 0x305a28ac6a90a29) (w 0x10ec3b2475f88f2 0x69622181a48ecb 0x2bda263c6b5098d 0xf1c5d2496d8c02)) (q (w 0x261e3038bc0878f 0x1f8a4d6c52313fd 0xf045be47e38d6a 0x19fe304867e937f) (w 0x1a24f1c62515c5 0x18f453e4069890e 0x100e306840293ff 0x1a3233dc6bb0cf5)))) (q (q (q (w 0x189c17b468d8d76 0x23862f088e085ef 0x2eda276c64709d9 0x18844d946478c02) (w 0xb6314802c9367 0xdd22e2c5c50b9d 0x140412843758c4e 0x173e30c89a084a3)) (q (w 0xc5202bc12100ad 0x18ac05d412195d2 0x8a631382288177 0xc5641a84f71065) (w 0x268644d84f71125 0x17c253ec3b114d1 0xcf22f8c6ad0cba 0x265a571c8131722))) (q (q (w 0x283c534495392a6 0x25640cb8968941f 0x1f3439285f904c2 0x1b6a534c7c31176) (w 0x17e43b582650852 0x1c2c3b883350c9a 0x1b6e0ef886a84cb 0x1dae32784070ce1)) (q (w 0x6140c3858b0ae9 0x162e32689b48aeb 0x8d611a82330425 0x18e42588511120d) (w 0x19e03180668a23 0x2d423b8c43f16b5 0x2c2a483c63508ee 0x28c5bd49b58d72)))))) (q (q (q (q (q (w 0x14862908b5695d3 0x27d623c8aeb13e9 0x2c3a135c26b1669 0x60c2c74aeb88e6) (w 0x265c616837d0ac2 0x2d2c50f8b9302ee 0x17943048bc50762 0x129a57bc52f11e6)) (q (w 0x1be42bd4b0b80d2 0x1cbc3f488c48df3 0x1e5614287970f2a 0x2c723cbc1e51325) (w 0xbac4df47e9887e 0x1cbc3c788b4937f 0x105a45ac7cd0f82 0x2c2206ec0dd0866))) (q (q (w 0x8a2219c3c3085e 0x9144a44229959e 0x2c3e181832a959f 0x17ec27b84ad14c9) (w 0x2c5e35688ea94cb 0x28ca59ac1cd04f1 0x1d24533470b8e16 0xba41e84a338e22)) (q (w 0x1486303852085d3 0x2c0237cc5dd0df1 0x266436c4a678c22 0x10fc62a46d98312) (w 0xa0c093894c9333 0xcec624494d8c3e 0xf61bd803c9603 0x1ee215bc64d056d)))) (q (q (q (w 0x11ec61a435386a6 0x2d2e1318b74968f 0xd76306835d0a1d 0x283a1b4c36909ad) (w 0x2ed2287c3b10a2e 0xd1c4d14a0f8762 0xf1c5cc833c9347 0x12c42868152878f)) (q (w 0x18cc32e869882a7 0x7ac14787088a1b 0x1ae44a8428f8caa 0x2c405a81da8e13) (w 0x264c0edcaad0022 0x254614181e51322 0x27c0f682811809 0x52c38086ff0dda))) (q (q (w 0x10dc3ee409f8022 0x1bb62438a3a83db 0x272a380c7150015 0x2c6400547dd93de) (w 0x28ee05388c693df 0x30ea5adc0a711b5 0xb242d785b70382 0x16be0a186fc8593)) (q (w 0x25a06ec47301b9 0x28c06c89bb0bce 0x2ad449a40978182 0x2c5ad8b1d0bae) (w 0x25e1e08919012e 0x15c40ad89a90375 0x24a206cc2930362 0x6c632e848112b6))))) (q (q (q (q (w 0x6ee09f843f0945 0x233410a81af18c9 0x2e8a239c1e50c3e 0x6d22f3c6350902) (w 0x12c45d941b58876 0x7a60f483bc8dfb 0x15821a4c34912b1 0x11d41f243bd86b6)) (q (w 0xbfc23a838092b7 0x17f413183488703 0x256e17f895a9353 0x30320eec1dd0aa5) (w 0x87c3fe4b5b8602 0x129c20584a8843f 0x2df620c855496f7 0x30c4ee82771555))) (q (q (w 0x18445394b918c7a 0x25640cb81fc94e7 0xa5c493419784c2 0x5c0054b938522) (w 0x2e9605588789733 0x2fea5dac0ab10e9 0x2ac43b4bb78c7a 0x2fee2e68ad69783)) (q (w 0x2a286c4710a19 0x12a2602cb1d15d2 0x31c38a43af875e 0x304612d8712981b) (w 0x1c025fdcbfb0401 0x22ec5f8470193be 0x2fc629b85ff0f0e 0x2c6260bc04d02f9)))) (q (q (q (w 0xc2c2754c27926a 0x68c2b0430b8af2 0x15e63048b068347 0xba25aecb5d0d3d) (w 0x2d72174c33d126a 0x12363178583091a 0x27a5aec5151019 0x72c15f81c90176)) (q (w 0x9ec246409f8e5e 0x123c4b88a57067a 0x135409783e1013e 0x30ac3fd81ff0a3a) (w 0x7e43978b5d0e86 0x180439282010132 0x8b4400825703ca 0x2ee1fc880309c6))) (q (q (w 0x2cc02989250429 0x7140e6870d0fde 0xb0c163828104fa 0x326440482f90176) (w 0x18ac28e83f91006 0x50c397874316ba 0x1c9410081ff0022 0x200412b81e50c02)) (q (w 0x2ee40984e3045a 0x202458182e1053d 0x204c5ae85350a6e 0x1ff4300895084fb) (w 0x18ac3fd84e50456 0x1d419542bf89c6 0x5ac03ac32909d6 0x200c60283090096)))))))))) (q (q (q (q (q (q (w 0x106421287f907f2 0xafa184c51d0c12 0x109418487f9090a 0x1f7c13e8bbd0832) (w 0x8ac3fe82570176 0x2ee342822d1002 0x22ec161849b1311 0x2d8c3f687e50e86)) (q (w 0x138c5ae8813050a 0x8ac3fe82570c02 0x2ba213ec641121e 0x296c00584831266) (w 0x1fe4606830b184e 0x25e44c787fb02b2 0x204c3268285004e 0x9f440283c10a2a))) (q (q (w 0x1474271860104ae 0x1ff4320890f0c12 0x204213ec5910456 0x2cf213ec27d094a) (w 0x26c36742bf9372 0xc2607789930022 0xc2422785bb1235 0x2bc01588d71676)) (q (w 0x2e6c4b28aad0e72 0x303415f87f907c2 0xf040f280270ff6 0x138c1428625100a) (w 0x158c3958a3e8613 0x2bc27587fb0426 0x1c54490830f181a 0xc2412a87f9057e)))) (q (q (q (w 0x2d044098625050a 0x18bc00c88050782 0xc2627187fd03ca 0x26445d89771259) (w 0xb0c4c985c10e76 0x18040f2812b12a2 0x122c52d430b84ae 0x1fec141830a861f)) (q (w 0x138c3fc8c27061e 0xc2e1e08b450c12 0x165454180af0bcd 0x263c4c985c10132) (w 0x180424981e50506 0x4bc07183c104ae 0x1fbc0e28c16890b 0x1f7c3a18b35058e))) (q (q (w 0x13844048537177a 0xc3c1f681510046 0x4bc24287fb0916 0x1b1c342830b084a) (w 0x18bc40283c10d3a 0x95c249860909c6 0x203411683091022 0x8ac3fe851d04fa)) (q (w 0x2cfa011c641121e 0x204401180bb0d8e 0x1474249827d0612 0x8ac320890f045a) (w 0x158c1b940238c12 0x1f4c0ac88d709d2 0x2ee326898912fe 0xb04078809f03fd))))) (q (q (q (q (w 0x7943a187250586 0x12bc29e8a36813f 0x1754528866f1692 0x2ec04f87df0fda) (w 0x79426a83bb0bde 0x1a5c32686250c02 0x2e2a04fc257050a 0x12ac39787b707c6)) (q (w 0x2ec4aa87df0fa6 0xf4c20c843f1312 0x189430081e5013e 0xa1434b80990c9a) (w 0x2b6a04fc7fd04ae 0x275c49680bb9686 0x26404f88050782 0x204c12b82850d2e))) (q (q (w 0x1ad4355880d1022 0x8c4038a2f11e6 0x243c11587fd0c12 0x1474271862f0c82) (w 0x1a3c3958b8a8047 0xfb41f9844f015e 0xdac372409f850a 0x9f64e9858a81e3)) (q (w 0x2ca2184c641121d 0x311c505430b8b06 0x22c4254430f966a 0xf0c2df43bb887a) (w 0x199c25d8bf087c7 0x2b5a242c8bb0a6e 0x2042246c5ff12de 0x1a845e144a591ee)))) (q (q (q (w 0x12be224881e8957 0x1d225dca8d1571 0xeba03ac033007e 0x194c47443af827a) (w 0xe4e1c987f489c3 0x123228ac41b0ce1 0x1c84392878b0fbe 0x123612b860103fe)) (q (w 0x303a28ec28316bd 0xebe1d784a317b6 0x19ba2cac22d10a9 0x67e3008261033e) (w 0x16fe5a685331005 0x17642bd80d50df1 0x21b44b3859481ab 0x8642df88730046))) (q (q (w 0x175643782271086 0xb8458485ef11fd 0x2b5c33885350832 0x19344e587e51176) (w 0xf9c42988410c02 0x89c3fe884b109a 0x8b401186070456 0x212412e8a5087cf)) (q (w 0x214a317c2271082 0x18be3178667844e 0x235c3338bcd016d 0xf9c116862f0fa6) (w 0x16fc22788110baa 0x89c42640b78046 0x236452840b7816e 0x205c333cbcd0c5f)))))) (q (q (q (w 0x208c41088290446 0x2dc40c88251036 0x113c2df802307ce 0x2de40885d5045a) (w 0x1ff401189671015 0xa9454681028447 0x216c20c843305c2 0x1f9445d8a510ce2)) (q (w 0x217440d8bcd04c6 0x8c3fe86010446 0x2044326822d0a66 0x20442ea844f0456) (w 0x10cc5464223816e 0x88c40942a58f52 0x3ac10042238b7e 0x18040f2863f1312))) (q (w 0x22ec10c83e784ba 0x2d243f687e50e4a 0x88c42f88a3104a 0x113c2df822d016e) (w 0xb79022 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,51509978373943148108789027979674042372),(2,98966516703367),(7,1315106069726666765),(12,139103724535895),(16,619043772309031910884898939014),(17,2040039),(19,4685909879624235917343),(20,2854839792045954074922703708873050319756689558),(22,886458763716739102561779728391),(23,172884213875438210139559112320511715639361),(26,240188478467435059386320781341),(30,126457260597391),(34,9445872513888331210805),(39,11363716799951167463444),(43,5760432131980570209328342092644369),(45,13208440776058035019846),(47,8707854109071897665669),(50,4422080338314117699579800034803847),(51,61964864567030738534408327),(52,1153061706769506511),(53,15033376855),(56,673467491848248150193405566990),(58,70126220915305778919956615),(60,62870636653085369849487502),(65,9372026980363983642807),(67,130869245464505973024653331),(70,609140252142318315476731732115),(73,1040457422702567571),(74,100067639189659),(75,999917328266420381),(79,4990005140191114650248081272397877),(80,968373436358566035),(85,16979533911),(89,1787976884513071108),(91,76171514195257965956792392),(93,9003024539396548968596),(94,1693419987324936247),(98,1499256),(101,118210789040263),(103,963857191810539654),(105,23576857594774246954082331),(106,633902378212016725990781411528),(107,13490003984),(108,70622499146272975151635090492348579887),(109,1153060609606402205),(110,9224385467181551575197),(116,38387564200851427920691238),(118,11363613213309903577117),(119,287231407963689860433635999773),(120,33854018585813375246762030),(122,8781695141206782714022),(123,1153060607929073883),(124,62870636581021727692275848),(129,1044949476249731237),(130,5111711971772587458231506138464396),(134,9445818464106471563440),(135,132505782591689),(136,2619698896935045136423),(139,8560302670631463428232),(140,549700692219197856098387468438),(142,8191210137328704143390),(144,5172583969359073119696191598248070),(168,15504023685),(169,1085494519158710445),(170,8560320698772861632646),(175,14093884489946423287870),(176,1148544913673740489),(182,139104396026081),(183,33854018585804027250196524),(192,220455974060076),(203,940927521831035346569444827156),(205,5152358512251890425212172022382772),(207,114859316620756203868667949),(208,623995533130310267332200071364),(209,1135037413527748797),(210,9335137992517186986129),(212,13577312602188096593959),(216,631415919036265033522105000068),(218,123708817088660),(221,1153045214564720797),(223,125908712800453),(225,131402243891334),(235,126113435359428612),(236,11806208975238309601309),(237,160624078421806672051872830817179434975253),(238,77380144830927622167339181),(244,1032478869355459468289835966483),(246,8080520668986331078804),(249,2250741493063529701382),(253,7220847338065807797775501864902677),(254,1387141674136010772),(258,314473646385435442613838397520),(259,1581108),(261,9002857884217955745929),(263,1396149973036613654),(264,13909417040410885677094),(267,9335079445721226248392),(268,2039860),(271,12953509940),(276,51509674140275880401838574466934915076),(280,1139543212245459092),(282,11437512783995016241174),(284,130870721258093759498174490),(287,11363739315200122454036),(288,9076897086833086128283),(289,309521886338902304169849667620),(296,933445177628180510611306487837),(306,517250301749860366105474200595580567633966),(307,139101174472878),(309,1139548160517324957),(310,1139543211977056457),(311,9445872497405053116589),(313,633901773859782880618738319560),(314,224851335888900),(315,1108009218089869462),(316,11806479192864883712017),(318,13171547294508356771932),(326,1947346557761733558664032065798188),(327,15385156547615750807578),(332,38083524784862568407949342),(333,38083487868852574695555102),(334,106115691282591),(335,13422567511),(337,108203214782563847118823494),(338,1044961022732476552),(339,9408965512753745240223),(340,105015642783903),(342,9408947493956987871391),(343,11363649242107862032389),(346,1031445271953743959),(347,38388006895661207953637405),(350,309521583996816493258520043549),(351,1139547609352085638),(354,136903963402436),(356,5192925804921273141655914646347967),(360,1013431976714698945),(363,107599010100150317097787465),(370,1071984270166794375),(372,981897979001733253),(379,108203030288100962368938063),(380,11363649248705133297709),(381,140202833797270),(388,2039872),(389,9445881510652964102334),(390,999917328669073543),(391,37783101282021518969380881),(392,963883583378350217),(394,8486529181490973843486),(397,16980336836),(400,8117513263262848852100),(403,1031438677770313863),(408,1567320846489067548),(410,224306412503116),(416,4686022490505305563183),(418,122060220588179),(420,314474553374993101358751350844),(422,126034501605920164077404172),(425,130306759336135),(426,1153060606586691772),(428,7647042893973143025903810782863380),(430,77380587498737247328641172),(433,8560329705973458854023),(434,933445177517486532621052477519),(435,8449613206687204286623),(436,886400735498763035597200941135),(438,139653412757623),(441,14093884496544365289527),(442,314470925933374893678213390389),(447,9408965510005369061569),(448,71939388270291888180371598),(452,3542193746400837730332),(455,106389051217826614702506001),(457,8855337954478413062225),(461,74357940935342691024519315),(466,77379554490089513927573649),(471,77380661308244732228640913),(475,8855446076609772716231),(477,77380587588826834209931424),(478,1135037413527888044),(479,1801492083522560018),(483,9076811512392852275335),(485,76473634987712128990503090),(488,14765555860),(491,1031445274437066899),(492,138005085651092),(494,8560104498501950546056),(496,85768417058849),(497,134155116716180),(498,135254830145734),(499,940927521831035315783253532701),(503,122060220711062),(506,1013428127551529110),(507,74357461301979076927676551),(513,1139548160517578940),(516,3505268729207736336405),(518,1085494519158989007),(519,628947897159989211547749826710),(520,631423777459952433327421112520),(522,628949711360505988119847649435),(533,15385579921719079895100),(534,8707908163813708087502),(536,1153060607929049303),(537,125909182669001),(540,9335151509363181977757),(544,139103322218702),(549,9445872513899338244253),(553,1824027674583752780),(557,14093884496543895789647),(558,106389051208812818512216095),(566,9445872502354197823694),(569,51510039263260711473697133034555457540),(578,126035977494082992298827836),(582,309517654655852330344134361124),(583,140202430685341),(594,140204444549244),(597,77078356174465470442488028),(599,1139532216121606172),(603,8376944686985294753913264056713253),(605,8560302679977648242821),(608,1040455223679312073),(609,107602810183476545084489764),(610,881448370804924729786653712429),(611,1139547610292166844),(614,1099010815599329453),(615,1062977070777794724),(617,7220825053633943386412267212283925),(620,1098998718756454535),(621,864795044384989340),(622,487305453318798821111263866224356146642982),(624,314473947989642491072568983582),(625,2039862),(626,86867928686625),(629,1071984270166769830),(630,9335174033409237024968),(631,4464580473187998277652),(632,250081419315593285390900969476),(644,1783478785128718412),(645,2576175541247722071355509870936124),(646,9445881510652964200638),(647,9408924972110761763009),(648,1040457422434017446),(650,114852565098911131708907580),(653,9445872514449899561180),(654,309520675531348156986387849238),(656,1121528813736173783),(671,1080995317175402687),(675,37480722248663321169739820),(679,1139536065151434945),(681,77380144830927622167199917),(682,314474553374993101358751350876),(683,9445872502353861918877),(684,9224480049372071608498),(687,9445818460256972906672),(691,14093884491596093415511),(692,34156250045217882449068076),(698,631424986754742959876469121207),(700,136903963369668),(701,134705074331846),(703,9408947495606255362220),(704,77380144830928721678827695),(706,9408884439714383716527),(707,1724942982874325014),(709,14020097521898996146268),(710,1031448024357421262),(713,933445177628180501811991920693),(714,136902620020800),(715,765085332285368784425711026229),(727,11363937525265336819765),(732,1396180210076278806),(735,140204444491848),(737,37783396483986938697121852),(738,886439425257561279649062641747),(739,1720444882952634419),(741,1720444882952806462),(743,63478344906699133715565043604680835127),(745,1153045214429585441),(755,140202431144086),(758,1153060607593316540),(760,1148550411634614491),(761,122060220711091),(773,9445872502354197463197),(791,14130777986341253455932),(799,38388006751547119590703133),(803,15385147558008749203492),(808,14020088509751603241019),(817,76776087835077566113988807),(819,38388006967746293205286972),(820,37783212016539602115731488),(825,1711436585126035516),(826,1085495067304075400),(829,9335137994714801250492),(831,1121522214786859156),(833,1148536116574019782),(838,9335151512112028197038),(839,1720444884026638398),(840,1445725306757038142),(841,115461677007078480159907902),(843,2576175538828136249009048058765332),(845,1153061708313116862),(846,140754200363223),(849,9408979023553701331164),(851,1013430326641557663),(859,1080990367828877417),(869,314473646274736963223181254703),(870,633902378470275652120437309614),(872,218254266122244),(873,9187541525778134745284),(874,213858904293420),(875,222652312633348),(876,631423173033954123608812273836),(877,8412616123651780976745),(878,126035128903311657187844116),(879,1044961022799585444),(880,59488125434957518210115935308151054406),(881,11843318661460032880688),(883,3481873),(884,216057927548972),(885,9076811512392852299977),(886,140202699579596),(887,1693419988264484965),(888,192968183365676),(889,990906280721301637),(890,3514653),(891,130857387729079),(894,5111771407403501718994231305486532),(895,3252517),(896,8523364151434700537988),(897,2576165636215955190222519139557405),(898,9445746397716005118153),(899,1148550411634647206),(900,9335137992517187403981),(901,3320765255824928448516),(902,217707194990636),(903,216060075294796),(904,222105241501740),(905,224854020571180),(908,3350833),(909,940931148534693700615275003949),(910,125908846616709),(911,11806488217657465503775),(913,15790975927630359339028),(914,3547445),(915,9445881522749001547998),(917,3137847),(918,38388006895662307465281567),(919,3547447),(920,222657145061452),(921,1080990369707925609),(922,9408947493957323702462),(923,1153060609002791112),(926,299617157098853691636656283670),(928,14093884498193834369086),(929,3547457),(930,3187015),(932,3318085),(933,519972560685230351204675234091710829395999),(935,3252551),(936,127243944051482240049889330),(937,4686036011203080978492),(938,217709342736460),(939,74357424422003927749820550),(940,3318109),(941,1139528366354800704),(942,810733704968315012),(943,123709488029855),(945,140202833862860),(946,1153045214564819145),(947,74357940935341591244529842),(949,14020088509750731038780),(950,314473344264642967556124311583),(951,28715419661567709145317420),(952,1148554809277931677),(953,110514140233862),(955,120960373399686),(956,1148550411634393254),(957,9335065929422772338834),(959,3514721),(960,1139534415212912833),(961,1139534414272954502),(962,13171547294508356788286),(963,3416421),(964,3449189),(966,37783101291044111051563044),(967,3383655),(969,3449191),(970,108505778314892924187762710),(971,287221736446443472858439221268),(972,314473344264642967556124303389),(973,1134992872366907445),(974,33853944789819433645621292),(975,33853944789827131569438764),(977,6247269378149671555080554283057156),(978,63473212942076378570752009616767696940),(979,139103322169540),(981,9335183030162929844424),(984,3481969),(985,1085493419378811016),(987,124826092412252981700476978),(988,119860794851527),(989,14020088513050473963580),(990,8560329707622524969126),(991,13422764119),(994,1153060609405583580),(995,38388007003766291043885087),(999,819742003734659205),(1000,633901773896676373164203933900),(1002,9224480056518695641235),(1003,129757741654180),(1006,7748766872050815147554488925798470),(1008,314470926191642825358326612016),(1009,1139547611030364308),(1012,123708548292741),(1013,14130642861308592652320),(1017,900799097895395409),(1038,7932996253789706584092),(1055,136902083084340),(1077,1080989268317249641),(1109,139103322169477),(1110,4686036011203080994878),(1111,14094316844858378477599),(1113,2353039321721917269672125079879748),(1114,933442456770242035414397665302),(1115,3383607),(1116,14093884498192760234015),(1117,3416445),(1118,123709488013469),(1119,1071984270166614182),(1120,1148557009912512744),(1121,9408884439714182652111),(1122,7748648029807043737515856499236886),(1123,86321663099012),(1124,9445818460256972906545),(1125,9445872513350387933409),(1126,11437512784544503603222),(1127,314470925933311831188131192863),(1128,1148557009912430812),(1129,123708883902597),(1130,1148541614467727510),(1131,3383679),(1133,1098993771289411717),(1134,115462211281029),(1135,2576175539736601708340871393149008),(1136,1139548710609150124),(1137,1724945185656176744),(1138,8855464081656862548032),(1139,110510717608068),(1140,29017724957496355706208286),(1141,9445818456959444811977),(1142,13758783636),(1143,15053106167432971141196),(1144,1139547611097530583),(1145,140754200477928),(1146,77380661380308377741394079),(1147,140204713124072),(1148,3121461),(1149,314473344153958015459305963568),(1150,166648580784930822),(1152,1499200),(1153,524342),(1154,1017869596650700854),(1155,1148541614467727495),(1156,15827743316089871400992),(1157,1040449725517078678),(1158,1581176),(1159,983104),(1160,14093884498194169970782),(1161,1482816),(1162,1098999269451997385),(1163,14093884498194169970750),(1164,999917328266420359),(1165,14093884496543291547703),(1166,5132053817007005765912247271784605),(1167,8486529217774857560160),(1169,9445818456959310438560),(1171,3320765255823988736044),(1172,968384434159108228),(1173,1108003719121903763),(1174,136903963369620),(1175,36573843236356081890598931),(1176,139102315061396),(1178,14832746653),(1179,1044947826982305928),(1180,3416373),(1181,1139543210634780829),(1182,9076766473647195152519),(1183,112713432014995),(1184,131956697145449),(1185,1071984270166769847),(1186,140200551833772),(1187,3449209),(1188,299617157098853693286393544736),(1189,299616552193046385068060434461),(1190,299616552525263421529078882321),(1191,14093884494344469831742),(1193,633901471333153050184327495877),(1195,1013431975908999325),(1196,14020097521899533074492),(1197,1108009217821368521),(1198,9445818463007429755053),(1199,8560329695528098078856),(1200,703187724824897537175839735820),(1201,609139345669368572183893950536),(1203,38388006967746290789048373),(1204,11363716799950899028004),(1205,14020097521897922011165),(1206,1711436585125765173),(1208,112713432014996),(1209,1139531116677685405),(1210,314474553190408538990575878175),(1212,38388006895667805359087654),(1213,3121463),(1214,11843381719552337100862),(1215,2576175539735826751410799137669158),(1216,11437553318590417354790),(1217,11437512784544503603238),(1218,125909249630372),(1219,9187564042126802657476),(1220,14020097521899197399100),(1221,1153058410315186405),(1222,8855464076159572877366),(1223,37783433390982034291671069),(1224,37781330218939061262123040),(1225,287221736446443471758726266900),(1226,633898146676441616215547707565),(1227,633901471333153050184327495884),(1228,1013431975908974737),(1229,309521886338974364513270726688),(1230,34156176249234388490338350),(1231,1441249191900184608),(1232,9298194966416557285481),(1233,14020088513050675093573),(1234,1148550411634614494),(1235,14020592917858611003484),(1236,314474553374993096960435986461),(1237,127008023060630),(1238,9445818459157327061168),(1239,11363757363134139375652),(1240,134154512211989),(1241,124826276857169123924820030),(1242,1139543212715417788),(1243,100615985537171),(1245,135254830145686),(1246,14020088513050473570349),(1247,125908510998661),(1248,8302025743298779676831),(1249,14764515349),(1250,134154848600212),(1251,14093884498192089227295),(1252,9445818464106941358256),(1253,14093884496544566927454),(1254,314470925933374897526839713823),(1255,1144019871287582878),(1256,139100301344855),(1258,13171538285660035973180),(1259,1040455223410835663),(1260,1108009218089869510),(1261,1013428127618293917),(1262,118210789040275),(1263,118209782145156),(1264,122060220211335),(1265,1720444884026351671),(1266,38387490413869084560539692),(1267,1071983720276877513),(1268,14093884498192089145375),(1269,9003056068993060839629),(1270,287236245327382478658266857508),(1271,1098999269451513990),(1272,1153045213423935648),(1273,131956831363177),(1274,9445746393866707402911),(1275,9445818456958974943392),(1276,314473344264642967556929617951),(1277,4685909879623765975069),(1278,1044949476249731207),(1279,7932955736241568268447),(1280,15348263093557152038974),(1281,1013430327111630998),(1282,4686035998006323879967),(1283,63140865388220205712173265938026971165),(1284,911231467998003576728762228781),(1285,111225787599526599590420497),(1286,13208413748962578186278),(1287,633898146381262183639914414273),(1288,8892371098750475092104),(1289,1139547610023608468),(1290,61146779985817827149719797685241200684),(1291,73753035317191151982002312),(1292,8892371098750474584199),(1293,9297978754048064987190),(1294,14093884496545103724606),(1295,1085491218744918152),(1296,8855464076159304409142),(1297,1153060608063275196),(1298,138553766912117),(1299,9445818456959444811983),(1300,1148550411231920335),(1301,7379517371482253041727),(1302,5192923331761572848966106965835986),(1304,1148550411634647223),(1305,24483404489123118176370692),(1306,1085494517682479270),(1308,179774043832364),(1309,10537312390),(1310,11437661439067005837365),(1311,14093884489946423025695),(1312,7674777890300112208007),(1313,1098999269451800733),(1314,1148536116574019785),(1315,139102315454665),(1316,120960373399685),(1317,1004420928229703839),(1318,14093884494344268242975),(1319,107599010140684363347304516),(1321,66498668612138852926333076),(1322,14020088509750529458235),(1323,11806479192865823432752),(1324,9408965508355497582782),(1325,1040453574142976132),(1326,14093884496544902029359),(1327,127008492937417),(1328,1148557009375387855),(1329,114852565098911131977130029),(1330,4464643549974282149956),(1331,1085497268072390820),(1332,113945944534689999508381741),(1333,107598678076773038438522948),(1334,107598678058756989990314020),(1335,14093884495993535733819),(1336,1085493418036633764),(1337,1031445275376910484),(1338,11806488233050628382752),(1339,14093884494345342033979),(1340,13208413752811003355174),(1341,4686036011203483729982),(1342,77077913376038260135502000),(1343,118207567093831),(1344,14093884494345342009403),(1345,76171329655755785660235924),(1346,8043708269824212246660),(1347,4219251282054889266484086431613062),(1348,38387564200849226951163935),(1349,968389382095954055),(1350,123709689569481),(1351,4021822604766240948252),(1352,15237582613718174720022),(1353,2576140873485865556092630396928030),(1354,2535581006341135292622127065735221),(1355,122060219670551),(1356,8560329699926614810760),(1357,8892371093253386739848),(1358,604183655691516937863733371012),(1359,1135030266232430748),(1360,633902378211985201893505482950),(1361,752701396206757848011262664733),(1362,136904097587398),(1363,1148554810352271575),(1364,77380587633871626173907101),(1365,981902929958609095),(1366,292173496603584993957834391574),(1367,881448370804924729788667142221),(1368,14020088509751603486811),(1369,118210990350469),(1370,9076766473647598149791),(1371,12147925126),(1373,13154820243),(1374,633902378359595187678180262094),(1375,7674750867053080666247),(1376,15238014977424344145942),(1377,77078319244940828349309135),(1378,66498484090639526938181777),(1379,140204713058509),(1380,1148554810553671881),(1381,1067478469435760772),(1382,59489565169092874325779411905010057288),(1383,467977909209871162575600205856),(1384,14093884489946423107615),(1385,140202431144134),(1386,28715308972093318854197292),(1387,14020088513050138124341),(1388,1076486768202145926),(1390,15101305038),(1391,1099002018231075012),(1392,1035942826683719814),(1393,633898146455017629239802724478),(1394,1035950524204638342),(1395,136903292125332),(1396,134155183825043),(1397,1153045214363123871),(1398,76473782561672966145056988),(1399,77078208559972786263220425),(1400,9445872513900143747292),(1401,7708197100478707247403394881036341),(1402,107603142224867673034735684),(1403,5192925808246298801471710668857542),(1404,74357424376962982666748038),(1405,14765432979),(1406,487303957835889037671412652044490075652140),(1407,14093884491596093440062),(1408,77380661402831324217852123),(1410,135254360244374),(1411,134155184300228),(1412,125908847050953),(1413,77380661308245835431665824),(1414,77380144848956865694474416),(1415,8560226112736668483719),(1416,107598678099293235598630948),(1417,8302025743298712903873),(1418,9187564039927510933664),(1419,9408924968812025708745),(1420,134155184259205),(1421,136903963328645),(1422,120959769223301),(1423,1153045214363574432),(1424,9076883578784056991945),(1425,9408884439714182586569),(1426,3651220003732954158389372244975645),(1427,8302025743298712903840),(1429,114852638899398225093468189),(1430,2576165636820860997534587172610080),(1431,1873563973359403112),(1432,4686036011203685048382),(1433,125908175888532),(1434,11806479219254303629329),(1435,139103322128532),(1436,1108003719927685270),(1437,136904097587350),(1438,1139547609352085652),(1441,134154513129620),(1443,77380661380305079072579744),(1444,14093884498192558989367),(1445,93091900341310668878880788),(1447,9445881507353287975057),(1448,1108007568553951367),(1449,1080994217999245484),(1450,136904097587335),(1451,9187577559523157352663),(1452,27203708975711765798461486),(1453,8892371098750877769924),(1455,309520675531379683284700364822),(1456,9335137999112780685444),(1458,11363757332347545362452),(1459,11363865449525263376434),(1460,93091568047714663261249556),(1461,139102650998985),(1462,8892375592454497796232),(1463,138003609215111),(1464,945899833727092297571810943031),(1465,1013428127148531847),(1466,11363739317949035880468),(1467,125908847091913),(1468,125908846977172),(1469,1153045214363517088),(1470,547207885371141864842981113960),(1471,125907571474579),(1472,120960373522613),(1473,8302025738900263403679),(1474,11806488200064943972400),(1475,76171514195260163705348244),(1476,1121520016367845533),(1477,11437553318590417379350),(1478,38388007003778938715955231),(1479,11437661434119002185778),(1480,8302003219252859297939),(1481,38386715538020300621185055),(1482,1085493418707771593),(1483,114859316620751259287593005),(1484,81923415285894),(1485,11806353092076257116189),(1486,77380661380308926557970608),(1487,609136020754357694537387278470),(1488,139102986625172),(1489,1108007568822427798),(1490,1139537163924217958),(1491,8892375602350102446216),(1492,7932955736241568268438),(1493,1148557009375502556),(1494,139103322128580),(1495,623995533130310267332200112324),(1496,1144037465621373086),(1497,5111771407403501709985382783303876),(1498,1139533865389334624),(1499,1139528916715102367),(1500,1837528577726980174),(1501,132506520682669),(1502,14020088505352482988085),(1503,127008962560183),(1504,1139536064412590180),(1505,77380661434359821083853020),(1506,1099002018231066825),(1507,1108005919286091926),(1508,2535600817613557656686692804059165),(1509,136903627669652),(1510,14093884498193834369118),(1511,125908511432852),(1512,9371981942711529709673),(1513,66498668612138852926333061),(1514,2576165636820861038088427181686846),(1515,1153054010859167904),(1516,1031448023216136340),(1517,1153045214430617760),(1518,9335137996365679403184),(1519,139103322169492),(1520,9408979023553500029150),(1521,3763397025106856566790),(1522,1139547611097391305),(1523,136354877857879),(1524,3542193746400837672988),(1525,1085491218744877213),(1526,136353804632183),(1527,9408965504507206557855),(1529,314474553374930038865783070751),(1530,74356981655105213906362518),(1531,38386900045993434027507756),(1532,123709689569425),(1533,7708078258235046549356053585633300),(1534,933444573054567718107344601165),(1535,1819524072808636460),(1536,108203399286036679835312166),(1537,968361341193601156),(1538,1098999268847624326),(1539,108203214755541699262930991),(1540,63475768852545530715811022044098576478),(1541,762601591975086493424551100422),(1544,15089999637986056552494),(1545,59847953106111429574983815),(1546,9408695262138332397718),(1548,107598678099293235598630980),(1549,76473118411319672397496521),(1550,106113677393950),(1551,1819489987813892140),(1552,108206203191135883687157858),(1553,71946818278980250403999037980777005062),(1554,38388007003775639509983263),(1555,1098993771625029765),(1556,38386863053417298511839264),(1558,9445818463006959935664),(1559,1121518367435563140),(1560,16174760113),(1561,115457101795695841719599151),(1563,945882908765622199109221318703),(1564,1819515276245696551),(1566,14610393298168948572204),(1567,13208620924441176350790),(1568,74357830281905344559308966),(1569,1085491219013312672),(1570,9039904516195934159002),(1573,111225344864161882049978405),(1574,115457101795695838296924199),(1575,136903963328708),(1576,136904097628375),(1577,14093884498194371297374),(1579,70126184003803232857030790),(1580,1044962120431878255),(1581,1112516666678870180),(1582,2576175539736011340463570250334263),(1584,77380144848956864352297136),(1585,126456051982423),(1587,13245334264205454065726),(1588,11806425167262682431505),(1589,12483698833),(1591,115457101755155197461012511),(1592,1148544913942110391),(1593,596757225156310956348273844374),(1595,8560320698774204096645),(1596,15237582629113283747895),(1600,68009751991577410062631048),(1601,7084410015749225414812),(1605,126459139006569),(1607,1139547611433074913),(1608,16979828883),(1610,1044961022799741061),(1612,127008962584740),(1613,16980353230),(1614,1026935627428962436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2718336,get4 s2718336 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2718336 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x88e419847910ed 0x30644b681471465 0x14dc58886cb040a 0x26f430087870aca) (w 0x2f343f288bb0c9a 0x18bc5a445d589ea 0x8044e18c188c5f 0x1f7c3ec87250f12)) (q (w 0xec1d98c808d9f 0x7140e6817d0fee 0xd0c2b4403b8096 0x12121a1c59d0b42) (w 0x1ed43d7872516ce 0x1944327803b0686 0x30143678ad70ce6 0x50c0a28609087e))) (q (q (w 0x18bc44e84f50f1a 0x180429980230a6e 0x204a01dc25703ca 0x2645ec43438b7e) (w 0x259c1428697111a 0x86412b803b0686 0x113c2df80230612 0x138c40680b71022)) (q (w 0x138c4b382188077 0x21cc011886d016f 0x203440885bf0076 0x1f4201dc03b0b2a) (w 0x10f41a1cb09148e 0x14cc32485e10bca 0xec30286b51006 0x43423e858e8077)))) (q (q (q (w 0x287c02981770282 0x3ec00284db15ca 0x10f41e9867d1246 0x23c432485e10bca) (w 0x8ac29780230c0a 0x158458645698d7e 0x2e9a2b0c1bd0306 0xec42da895302ee)) (q (w 0x16542b0858e8b2b 0xddc5e2804b0f66 0x1a7457b85e515ca 0x8c2b4860911e6) (w 0x8b435f852f0b7e 0x202a01dc8030076 0xcf205bc023016e 0x10f407b87650e0a))) (q (q (w 0xec05b88110d6a 0x2de320890f1006 0x10fc408863f0ff1 0x138c24f87fd087a) (w 0x2c541d8822b023e 0x2dc400880d0d7e 0xee401822d0076 0x2de25684f51529)) (q (w 0xee2df803b1025 0xfc207bc43f15d1 0x2d7a115c3c90182 0xa144c943c9850a) (w 0x2a34587456183ca 0x12b44594569867a 0x263427a85650bfe 0x163e426884b1092))))) (q (q (q (q (w 0xea416f810314e1 0xcb416a8c188207 0x8143f283830f0e 0x14dc32684f5179a) (w 0x14ec0a289ec840b 0x112458e41cb8396 0x168631a8b008b2b 0x10d4306802107a5)) (q (w 0x6fc1e745bf8cb2 0x1a5e318895a8c5f 0x8c31684711601 0x291423b8abc8d9f) (w 0x293a2eec5dd0bb2 0x6fc2bc46e589ea 0xde439346f99936 0x1c1631a84870d06))) (q (q (w 0x1a542d9864b134d 0x26ec58e89de8b67 0x1c8615d89028e2b 0x1c9e2ec85eb07a9) (w 0x1c823c5c9130ff9 0x3041f747a9841a 0x14ec62584be8f6b 0x1cc01b8ae08a77)) (q (w 0x1ce01e806100f2 0x231228bc51714f9 0x1f343e0872f11ae 0x1ff23e8c625050a) (w 0x2a43fe47f5917a 0x1c261d687088153 0x104236ec6010db9 0x1ff2208c33b0902)))) (q (q (q (w 0x17344c941f183e2 0x180412a898f025e 0x15b452e859e8fef 0x23c04488d48b3f) (w 0x7de0fc81f6902f 0x1ff2056c1f90159 0x8243fe40a5814a 0x183e30787fc8413)) (q (w 0x1ff230ac6150ff9 0x82c3fe46138c26 0x88611087fc8417 0x1ff20f7c1ef0ff9) (w 0x53c3fe426984d2 0x8be0fc822e829f 0x2520abc1f902ad 0x2843fe409583f2))) (q (q (w 0x207e46e87fc8143 0x1ff242fcab70ff9 0x2acc3fe486d9492 0x1dde3bb87fc90df) (w 0x1ff226dc1f909b5 0x7e4014487398ee 0x22c60fc8c828053 0x62459c1f913a1)) (q (w 0x7e43ae401983f2 0x1dee0fc877a8ebb 0x41245ecafb0ff9 0x2e043fe410583f2) (w 0x235655d87fc918b 0x66a46cc1f91539 0x5543fe419b83f2 0x13660fc84d882ab)))))) (q (q (q (q (q (w 0x2c92002c1f90009 0x54c3fe41f983f2 0x237652187fc82a7 0x14721eec3dd0ff9) (w 0x1594566451d8172 0x118c5c947fd895a 0xd3c26748ff88d2 0x9ca489c54b0b6e)) (q (w 0xe543f042738c0a 0x29745ac4395839a 0xd942ce8ab10466 0x1ec43e188bb0692) (w 0x235c4888a7b0f92 0x18643228bfd0f82 0x992119c64d0bf2 0x11a44748291052e))) (q (q (w 0x17f4381426588c6 0x20344a085c286cb 0xc0419e45c39012 0x40428f84e701be) (w 0x4fc40585d70bb6 0x10642b1856515d2 0x155411987f9048a 0x17fc0da89a90692)) (q (w 0x20445bf88090a6e 0x203430c80090f06 0x37e4098b7f1282 0x37c40082570691) (w 0x202440685370bfe 0x250400487831022 0x37e409861916fe 0x186406f8b7d1179)))) (q (q (q (w 0x203429b85ff1282 0x20444098b7f1012 0x203a06fc0090f06 0xc6406f84e78076) (w 0x139e18c84e681bf 0x1c0e32f81ef0be9 0x18be1e086110c5d 0x217c0aa85ef1665)) (q (w 0x2354191832d006e 0x1e0e2e08c0082ab 0x1e32474c24b1821 0x231a490c261028a) (w 0xf045224925963a 0x24e445d8bfa9267 0x83411749518c02 0x5845bb873292a7))) (q (q (w 0xf140028b9892ab 0xa9658482a516f2 0x20224adc477162d 0x322c456496596ee) (w 0x5dc2d8496f8516 0xb742988563065a 0x14d446b833d0d12 0x95c37783490f82)) (q (w 0x186432685ff089e 0x206c00d88c682ef 0x1b7429a841f06be 0x1a2604c86190692) (w 0x31ac4bbc183150d 0x12842ba855b0282 0x26a4432847712b6 0x217427985350c36))))) (q (q (q (q (w 0x6c182832d06be 0x1d7c5bb86f3002e 0x23141d3863d0dd6 0x313c4308bc50bb2) (w 0x206c5b5886305ba 0xf0454581b5124a 0x1e3c0ac84dc934f 0x1f042a1821d0d12)) (q (w 0x26a413d82910f86 0x217427b88ad0dde 0xbbc182886506da 0x24ac0448817089e) (w 0x98c4d3800b068a 0x20b443189251036 0x1d7c5bb885b10c2 0xe9c19f8a8b0c7a))) (q (q (w 0x231462781b516d6 0x2f142fb85df05ba 0x276454644dd8782 0x5dc41b45df8de6) (w 0x88c18a8835005e 0x1d7c18c83db0926 0x113c1e0863d0dd6 0xbe227896f08de)) (q (w 0x9ec3c78c3f0439 0x48c32289490f82 0x225441e889d17a2 0x20420bbc36d1052) (w 0x1e6c4078177005e 0x137449f8c4f0bee 0xe9c5b582dd178a 0x11dc1778305067e)))) (q (q (q (w 0x27740618b9103ea 0x2ddc1e088bd068a 0x30e112863d0ebe 0x5040c1819d150d) (w 0x11dc4ad84a10ab6 0x48c4d083651152 0x6c413830506be 0x20ec49286f3002e)) (q (w 0x2a2c3af8b770016 0xe9c061863d0dd6 0xb7446281b516d6 0x5de11284dd0782) (w 0x17c63589770ab5 0x5042ba80170036 0x256c38a84a10016 0x1d7c5bb847702c2))) (q (q (w 0x89431e86eb1516 0x6d45b583a70186 0x17e1e08bc50bb2 0x14d437789510f85) (w 0xc141af8bd106da 0x225400586f30036 0x231412b809916ee 0x1b0a0b0c3c105ba)) (q (w 0xcb41af849f0b4a 0x2ddc00b801b005e 0x23146278b6b067e 0x17c0bb816105ba) (w 0xe9c0da822509ba 0x2c1e08a8b0186 0xbe1e08a8b0186 0xf0418286f30e01))))))) (q (q (q (q (q (q (w 0x203a02fc3a70186 0xb74627805f005e 0x15d4361402f8782 0xcb40a080770b56) (w 0x128a02fc49f0942 0xecc2ba81410d86 0x61c036805f0762 0x105c00b801b01c2)) (q (w 0xcf42ec83d108de 0x1fa458c82e31156 0x1bac545875f1636 0x30c11283c10c7a) (w 0xf04545800b005e 0x130419e405f8186 0x18f4375802f00be 0xf2442e402f8782))) (q (q (w 0x128444e86c1023e 0x187c1d8895b11d6 0x212c2378c511132 0xb6202fc02f0982) (w 0x2bcc5de8147068e 0x20d2061c537091a 0x26a414a881d012e 0x16820b0c61f0632)) (q (w 0x21740b0889d0d62 0x6bc38887490186 0x233410a8b9712da 0x1cbc39287871176) (w 0x14dc37787cd0f86 0x226c02f8733112e 0x1ddc2df80af03ca 0xc641e389d91746)))) (q (q (q (w 0x187c5bb888d0782 0x212c2378c511132 0x267202fc02f0982 0x171c61984bd08d2) (w 0x84c2e685d103d6 0x1f04397878711ae 0x225c37787cd0f86 0x187c44685fb0e66)) (q (w 0xfbc0578a1f052a 0x2dcc4f08307106a 0xf4c44e82d50042 0x175c2f08635079e) (w 0x212c628889900be 0xf0420284c108de 0x226a02fc02f16ee 0x1f4453d885d0f02))) (q (q (w 0xa5427985630dde 0xe441a832b0702 0x2240058b7313c2 0x223442585d707a6) (w 0x22741b680af0de6 0x275c37582ff1132 0x24cc1fa839d08ea 0xbc5bb83c10d2e)) (q (w 0x1ccc5f5885c8187 0x2dd4377882304ae 0x22dc49c87c11696 0x58630f888d0e52) (w 0x217441a813b1381 0x187c4668b8b052a 0x20d46458bf282ef 0x2bc4dd844f08f2))))) (q (q (q (q (w 0x212c5bb816102ee 0x2dac44d83a7005e 0x6d404c82dd118a 0x5861e08bc50bae) (w 0x208c277825d10b9 0x25542ee89250d62 0x58444e890712b6 0x226c46280990bae)) (q (w 0x2dac16e81b5178a 0x586017884b0782 0x17e061805f0679 0xb7462781611131) (w 0x2a061c3c100be 0x177c04483250066 0x175c06189ab060a 0xe9c16e81b5178a))) (q (q (w 0x2c1202fc3c100be 0x58618380c3957e 0x3344e0813b045d 0x313c0da802f0112) (w 0x2f142eb8161118a 0x5de1d382dd0782 0x214c4548b4b1051 0x1c943c788d70fba)) (q (w 0x186c32287cd0f82 0x229c2ea884e833b 0x6720d7c891114a 0x67626a81af0e66) (w 0x228441b84f717e5 0x223c451884d113e 0x113c23c82ef033a 0x5dc17d89bb07e6)))) (q (q (q (w 0xbc5bb8319124a 0x23146278b6b00be 0x5842fb81b50132 0xb741e08bc50bae) (w 0x98c40a4177874e 0x13dc4088bf309de 0x6d20d7c7ff1026 0x2f142eb8161124a)) (q (w 0x8561d382dd0782 0x6c19685a506bd 0x26ec00dc75d002e 0xbc0d784790eca) (w 0x256c04c88c516d6 0x2f142eb817712ca 0x6d41d382dd0782 0x313c407821500be))) (q (q (w 0x6a0d7c2dd0782 0x26ec04480cd13b6 0x5dc0d7844f0eca 0x2f1446285d702c2) (w 0xf041d382dd036a 0x311419e401b805e 0x26ec3ae81131632 0x44e00d83c10dd6)) (q (w 0x1d741fa80210679 0xf042eb85e11632 0xa9c11740218036 0x11cc2e2808682c3) (w 0x8d40ca82990d0e 0x13bc45a88cd047e 0x1cbc30d844f03ca 0x1f043c787cd0e4a)))))) (q (q (q (q (q (w 0x21241288818810f 0x2034043885110a6 0x19140b086c30576 0x344407861b0e66) (w 0xec42ec85f7082e 0x3458d8b19067a 0x1d7425084a30ef6 0x44c17780af0112)) (q (w 0x8437583e51376 0x13540178b770782 0x113c04c801b00be 0x2dcc42f8b73020e) (w 0xc1c4f08a1e801b 0x21bc227800b010f 0x1da420040d1917a 0x13d43ca87fd0e8a))) (q (q (w 0x1e1437241778aca 0x5dc4308781114a 0x229c41c8469052a 0x124c448884f113e) (w 0xfbc057831907b6 0x5de227800b060e 0x1c3c3c7874d0ff9 0x299432285390f82)) (q (w 0x6be2348463032b 0x22a410ac53714c9 0x6bc10a883a8447 0x15945c642158446) (w 0x85444a88331126 0xf6c3c0880d144a 0x85626a87330632 0x1f44322858716e1)))) (q (q (q (w 0x216c4478565052a 0x135439988951066 0x118c0ca880c846b 0xa6640985fb08d2) (w 0x20b441b85650fa1 0x8d43778299107a 0x2bc18c83db042a 0x113c005830707de)) (q (w 0x65210ac4d50e66 0x20ac23484630bf6 0x8544298849109a 0xf1c30b81770e66) (w 0x3440058c51120e 0x21bc46288bd05aa 0x2ddc1e0831907b6 0x6c02f84d5005e))) (q (q (w 0x332068c00d089e 0x1401089bb0112 0xbc227800d01a2 0x33413b8bf4801b) (w 0x280c19e40d1878e 0x5020bbc30707ea 0x1b0c24f84a30766 0xf740e288fa832b)) (q (w 0x88c102883b052a 0x20cc6128892842b 0x8565128215112a 0x854429858f10a1) (w 0x85640684d50e66 0x229c45285ff0409 0xe0c18f82151122 0x654168880d05aa))))) (q (q (q (q (w 0x61411e8b530d02 0x2c4c0a040e181c2 0x16240c181bd00ca 0xcf45468b270702) (w 0xfc04380e1082e 0x5dc1f580330072 0x2c641e780ad0016 0x178430b86310c6a)) (q (w 0x2ddc1e080d10bae 0x6c02f84d5005e 0x845d1403f801a 0x2241fa833d08de) (w 0x8600d8009117a 0x2dcc1e085d713dd 0x217a032c021007e 0x674406408796e6))) (q (q (w 0x17642fb83b102c2 0x44c58d8b190942 0xbbc04380ad0ef6 0xfc23c806507ca) (w 0xf0418c800d0042 0x26402f802f16ee 0x22dc3e086ee801b 0x1fec4098295119a)) (q (w 0x203c64588090ffe 0x6c0bb80af09aa 0x185c318863516e6 0xbc02f800d0fea) (w 0x28c58e800b16ee 0xf1c0054021801a 0x3458e80a30042 0xf42006c01b0782)))) (q (q (q (w 0xf4c2eb83c70ee6 0x8600d83c1001a 0x11bc5d18091082d 0x17643758021067a) (w 0x6c00683d30bae 0x25ec338400d8782 0xa54131864d119a 0x17f43fd87f91026)) (q (w 0x1b743e1401b9022 0x6c3ff40218c8a 0x19343a5401b901e 0xcf434b880e807f) (w 0x17e006843b085e 0x19636081df1859 0x21e64587531021 0x20f4414894b10c9))) (q (q (w 0x68c032808717a2 0x17cc50f820b048a 0x15ec00d805f144a 0x2bc06086eb0c2e) (w 0x24cc23a83c113ae 0x106421f8aab0d2e 0xcf41fa8089179e 0x10f421d8b91085e)) (q (w 0x10ec5c887ff001a 0x1ccc2aa401b801a 0x223444b85ff0a6e 0x17e44d8899113a) (w 0x19644a82231145 0x2134428827d0dc9 0x37a043c8531092 0x24cc1fa80890036)))))))) (q (q (q (q (q (q (q (w 0x3421d842f067a 0x278c29d8a388037 0x235c3c487b10ffa 0x1f4c3ec87db0f1e) (w 0x13d42c585ff0d96 0x3463268565095a 0x2244170852b1765 0x227c45388a501a2)) (q (w 0xd8418c83db109e 0x2e62068c57b1266 0x2ccc06fc32513c2 0x37a070c3c105c2) (w 0x2e3441940df879a 0x14dc40641139126 0x6bc5ea416194ca 0x58441d88a1052a))) (q (q (w 0x21c0328a250226 0xc641ed80d10e66 0xf5416a80e11266 0x158c02f83c10af6) (w 0x2c5b980390702 0x38406f83d505c6 0x15ec2f186170c7a 0xfd423a89d70dd6)) (q (w 0x2a3455586971266 0x10f420c83c1067a 0x6c006843b085e 0x3340198a1e8073) (w 0xbfc1fa80390036 0x17e1e086eb0c7a 0xf0406f88db0015 0x17c5b982ff0af6)))) (q (q (q (w 0xe41d8801b001a 0x10bc21d833d08ea 0x107c549400d801a 0x6e3a98a7b115a) (w 0x97400d84270ea5 0x197424086948037 0x2d843d340398c6a 0x17e00689b51156)) (q (w 0x20ec43f875f10a1 0x1d7c3ad40659112 0x2a12043c225105a 0x1af42188bdb06aa) (w 0x10f4455813b04ce 0x20ac42087a7001a 0x238a043c087108a 0xd5c4438c090a0e))) (q (q (w 0xcf4227868d079e 0x2ce45e383f11936 0xf0431e82670c32 0x32410f85fd0c1a) (w 0x20c44238bb710d2 0x194043887510b2 0x21e055881080cb 0xa5c14981b700ca)) (q (w 0x6fa032c1a70512 0xf043d38b3904ee 0xc1428f894281a3 0x38623b8b0a81bf) (w 0xb7c2a585230995 0x79412a8aac8227 0x954257887e82c3 0x2d94422417784ae))))) (q (q (q (q (w 0x2ef43ef8725044e 0x21fc116885702ee 0x14d41e784190cee 0x316c26785ef0c92) (w 0xb8429386090dbe 0x13641a887b882ef 0x5d462b832d0652 0x5dc17081958046)) (q (w 0xd4c369419d8132 0x5d42f7832d0652 0x5dc0ce82c5189e 0xf420bac2e10132) (w 0xb840ba867f032a 0xd2c2a241758432 0x95c300867115ae 0x14ac0a784ce82ef))) (q (q (w 0x148c087832c832b 0x68e1a8844c833b 0x69e13184250db9 0x290201ac41d0069) (w 0xfec40241af8742 0x317440941b7900e 0x8b456484e31002 0x203c3fc860104c6)) (q (w 0x21f20dec6111022 0x201a0bac61102ea 0xec42918175037a 0x5c3ae83ef036e) (w 0xf0c20584351666 0xd441d8839f067a 0x148c17083290646 0x7943ff41bd8832)))) (q (q (q (w 0x204c40887f9056e 0x2b43ae85e7068a 0x113400f88050816 0x44c59981430a92) (w 0x178c2f28c5b0996 0x124c29182e10c22 0x26b42058ae2840b 0x25ac40986af0afe)) (q (w 0x1ffc5b287250fbe 0x26429181df044a 0x82e1708bbb04c6 0xa6c33988f9047d) (w 0x114c2a2814b0216 0x1bc02c8055093a 0x1e8437f871703a2 0x1c44389870d0dd2))) (q (q (w 0x3cc0d58191046e 0xf8416387f712c2 0x1df437a820b1002 0x98c0d387230e76) (w 0x26420c8591096a 0x2dac18d833c80ab 0x204402ccb9505c2 0x20145e787f900aa)) (q (w 0x2ed202ac3fb040a 0x154403406f887a 0xb843608a0e8217 0x15c13d811c8323) (w 0x9e409681c70586 0x1bd439d80530fde 0x64440087230dba 0x2d6c1bb837b04c6)))))) (q (q (q (q (q (w 0x20443fc809906c2 0x2dfc0458089067a 0x10cc21d80510016 0xb84037810b0f66) (w 0x15e02a81bd0832 0x15402b800d100d 0x169c34e880e80ab 0x5c00f832d099e)) (q (w 0x7e5e7852305c2 0x2f3c00f8c2f101d 0x11342918102803f 0x3402c801f0816) (w 0x154407401f80aa 0x15e18c803a80ab 0x2a7c2a486b30b59 0xc5c18e837900ae))) (q (q (w 0x7c02a802318ae 0x7e29182e1037a 0x12c08987b30899 0x136459982310bde) (w 0xb84308801f000a 0xf1464a80ac803f 0x7c1e783d10bde 0x7e29182e10c22)) (q (w 0x1560258b6d0679 0x17bc1e1800b0226 0x18441e7871d15d2 0x15e00f852305c2) (w 0xcf4005839f064d 0x231c5994059878a 0x111c21b805500b2 0xb84291801f00ae)))) (q (q (q (w 0x164028819c80b3 0xb8400f8057086e 0x7c46a800a803f 0xea44fe405785c2) (w 0x17bc40f405580aa 0x15402b405990e6 0x148c00f805905c2 0x6542d483dc80ab)) (q (w 0x2c4fe80370086 0xf0c59988d500b2 0xb84291801f00aa 0x15602583288087) (w 0x235402c800b0086 0x7e1708523003e 0x17d2021c3c30679 0x178c39a405783e2))) (q (q (w 0x1be16682c880b3 0x6ba044c0a316fd 0x29400540498092 0x255a045cbcf10de) (w 0x117c52641038762 0x44e2238ac48217 0x31ba08ec5fd16d1 0x1c1437c41918fd6)) (q (w 0xa0c05c8160832b 0x67631684aa8173 0x1e0a0d5c18d12d1 0x1594310859f0352) (w 0x1ec43e088d70f1e 0x11a419a41a98f92 0x1d3456641af88c6 0x2a0434586e90b92))))) (q (q (q (q (w 0x301c57e41bd8c42 0x260c01588cc838f 0x82e1428b9a840b 0x192c2e48af50d01) (w 0x6660cc84c4842b 0x3427380ab1009 0x88e00387ce843f 0xe92118c75d07dd)) (q (w 0xb3c263423588fa 0x10f435e854f17b6 0xf4c1b78230846f 0x22ac1e081bb093e) (w 0x203c055880508ea 0x1af421e860d046e 0x1b6c5ee41bb843e 0x10c42c6833d10d6))) (q (q (w 0x87c40142318782 0x2f040b6887a846f 0x141428382310156 0x13cc0dd821f0d7a) (w 0x238444c4231846e 0x140c27c8679113e 0xcf44488acb04de 0x22ac34e843108da)) (q (w 0x1af421e860d0f4e 0x6ec11b823109e6 0x6444c423d843e 0x8b444f887d09fa) (w 0x8c6118823d046e 0x77c5ee87370679 0x6ec11884f30d7a 0x914277421f843e)))) (q (q (q (w 0x10c404c833d06aa 0x1af43d383c1166e 0x2ac402821f0376 0x6ee103822d101e) (w 0x1eaa10fc219101d 0x10f42f6867d06aa 0xff440242318c1a 0x91411886b5101e)) (q (w 0x9ec36642378632 0xdd44c984db1026 0x203404c811f01f6 0x9cc29787e30776) (w 0x1ad421e823109da 0x202400c81e50c06 0x87c400880f1166 0x6ec11b880507fa))) (q (q (w 0x15941ca421f8632 0x18ac09180b8846f 0x1ce42dd8c788173 0x235c6268982847b) (w 0x99e1498625116e 0x2e0c0da86a70679 0x13fc00f880284df 0xffc40142739916)) (q (w 0x203a13cc80f04ef 0x1844266427d87f6 0x95c11042938962 0x20042fc8671052f) (w 0x9ca14cc64d0f52 0xa5c400427389aa 0x1c6455183888537 0xb041a58bb9092e))))))) (q (q (q (q (q (q (w 0x101c14d89490692 0x15c438d856f0532 0x1f0c3a188bb14f6 0x9cc45686450f9a) (w 0x1ea440085f904f6 0xa6640686190c9a 0x191414dc5930441 0xa9e30c88010bf2)) (q (w 0x1c42d881e10fdd 0x200c1cc81fd0762 0x12e440383890ec2 0x1e7c24a870f0a0a) (w 0x26243b585350696 0x22ec3738a1d15ae 0x1ce439d873f11ae 0x6b40dc85730582))) (q (q (w 0x203432685f902fe 0x1c62b1825709e6 0x14d425c8a671011 0x39411c417f8286) (w 0x5fc56b899b0fbe 0x17e40f389af023a 0x12e407640e584ae 0xb0c56b898902ee)) (q (w 0x1fb43f287431176 0x1c4c1b587a1143a 0x19342fc80e502de 0x165c12b880b101a) (w 0x2024282880281cb 0x201c37b8103023b 0x235c50e844f0932 0x2b5c4cd87d3023e)))) (q (q (q (w 0x95c32685f902fe 0xb0c24d84288207 0x1fb43f287430c8e 0xccc1b58775143a) (w 0x26bc0b78713065e 0x17e407287f90206 0x95c405880d0c9a 0x3962cb80710ac6)) (q (w 0x1f643c486f70985 0x5de160871b0326 0x1dac1a5836b0711 0x22ec3238a1d15ae) (w 0x5dc39c873b11ae 0x1fe421f83d105aa 0x158c12b864d0bf2 0x3c450e4177900e))) (q (q (w 0x25d446b841f084e 0x17e40ec81230e72 0x5da078c2570c9a 0x7fc0fe85d10132) (w 0x281407887f90206 0x3940c582a90ff6 0x202c2fc856300e2 0xa9c110859704ae)) (q (w 0x9ec3d48801101a 0x8ec08040718532 0x70419e82b90826 0x18c4cc85b106fa) (w 0x273c3f78105076a 0x47c4008107024e 0x1efc1d8826e80c7 0x18c3fd875f100a))))) (q (q (q (q (w 0x3b440380990ff2 0x5fc20c849b03fa 0x26240e2811f0a6a 0x22ec16082c315ae) (w 0x1a2c3f687e50e86 0x88412b859700e2 0xa6440582a709e6 0x17e4332827b101a)) (q (w 0x193434287a91002 0x20c4f940638c32 0x159414d40719282 0x16440388a7b0c8a) (w 0x9ec342861900c6 0x18e3d488010bf2 0x1c64a485c11335 0x20e2fc825d0246))) (q (q (w 0xbea038c5f900e1 0x201c30e88050436 0x9ec12b807109ca 0x204c3d488010566) (w 0x1dd421440e580c6 0x193c1a380ed8e26 0x2b5c5de86510392 0x1f0c3a188bb14ae)) (q (w 0x139407286450f9a 0x88412b85c300e2 0x16444a2818b0bf2 0x1fec40485370106) (w 0x200403188130566 0x26ea038c27b0f52 0x31c40a8853f13be 0x18c40986370dee)))) (q (q (q (w 0x26c433840e58b22 0x396072807081e3 0x26146388311142d 0x5a42898bbf029a) (w 0x1c4258861101ca 0x1c60318813128a 0x534403843f0569 0x9ec0ec87f907f6)) (q (w 0x204c15987fb128a 0x19143e6874300c6 0x17e4038880b0c36 0x39611087a91002) (w 0x2ef41fd864f17d1 0xbdc041822115ae 0x39440485370dca 0x204c15987fb04f6))) (q (q (w 0x1f0c45d878700c6 0x186c32287c10f1e 0x20042fc80711016 0x139407640838f52) (w 0x25240e4864f068e 0x95c52b8ad7177a 0x38c3e687430442 0x22ec40485370ca2)) (q (w 0x20042fc86450f86 0x3b60e4811081cb 0x1e1c40480e50dc9 0x17e430d86450f86) (w 0x309c065800a81cb 0xbc039868301ee 0x13943f78807087e 0x25240e281cd023e)))))) (q (q (q (q (q (w 0x1844110825714ae 0xacc13d80e50782 0x18c40989450316 0x186c32287cd0e86) (w 0x20042fc80711016 0xbe04188050f52 0x186c0178bc90ff1 0x17e413d80711016)) (q (w 0xacc3fd87a91002 0x200a017c0631026 0x27cc283814d1932 0x25142c8802f1282) (w 0x6da017c0631026 0x1de44018517060a 0x202428281691862 0x9cc40540719462))) (q (q (w 0x204c155807100e7 0x1c6017880d00c6 0x16ca041c5f91791 0x70c5a3847b0832) (w 0x1e403e803100da 0x1fbc1da86ad00c2 0x139409381c5100e 0x1d0c4a482c1023e)) (q (w 0x19143e188bb0f9a 0x1fec04187f90bf2 0x202c30d82970063 0x18dc3d4880104f6) (w 0x204c15989450562 0x1c4017880d00c6 0x1e62bb80de80db 0x201c03ec4771349)))) (q (q (q (w 0x201403c880307fe 0x88412b80310c3a 0xbc406807100da 0x18dc15982b1128a) (w 0x200413d80631026 0xa142c940318f52 0x1b610f886680c7 0x2112038c51b15e1)) (q (w 0x219a03cc1bb044a 0x2b1c10f8763162e 0x9a2065c43d1756 0x4345f18c3105f2) (w 0x1a3c01585630366 0x2a4449c8a6f0b8e 0x1ce439d84f711ae 0x91416189491852))) (q (q (w 0x1e442b82850d72 0x87c43388770bf6 0x29945908ba480f3 0x178432c82d5067a) (w 0x288c33e85ed0a6a 0x47c2278079136a 0x219c491826d11d6 0x183421e8877043e)) (q (w 0x22043208bed0d72 0x10f403888450196 0x43c19240718d72 0x32e3f9839280f3) (w 0x19e206fc01f10d1 0x119414640e5945a 0x22ec0788b648203 0x19ca078c6011272))))) (q (q (q (q (w 0x210a081c263084a 0x436423810587fe 0xdfa088c3ff10e1 0x5de24388c30bd2) (w 0x5fe441850510d1 0xf045b585bf1555 0xdac0b741ad860e 0x17342e3837302df)) (q (w 0x21ec0b688768373 0x30ca0b6c5070a0a 0x71c3a041c180ca 0x1e3c46b896d137a) (w 0x106c3d787ad1176 0x12b446f859b0842 0xe4432686010a6e 0x70e27e85650c42))) (q (q (w 0x21e2008c01103ad 0x8343148bed0046 0x1fe409187fa838f 0x766272880683af) (w 0x79e097812b1029 0x201a0fec3e1100d 0x2ac42241318262 0x8e629788f08437)) (q (w 0x71a11dc44906b9 0x1aac36741c78c56 0x9b6244830c84d3 0xbda098c1310fdd) (w 0x187c466426f89ea 0x19e0998066851b 0x2372099c0a705d1 0x18d420842978c2a)))) (q (q (q (w 0x676302819c8533 0x1d5a09cc1390469 0x7c5c34235801a 0xa9e2ff8a628537) (w 0x812154c6190d15 0x15c436542058c3e 0x236047808c8563 0x22d2047c6250f29)) (q (w 0x18642aa42b58c52 0xae630c89a8856f 0x7e2162c6190691 0x4f41d741f981c6) (w 0x3562eb80d4827b 0xd920e5c6030395 0x95c4a842c98246 0x94630c8250859b))) (q (q (w 0x30da167c5c10dc1 0x18ac28e42d18c9a 0x8562dd821485bf 0x2f52072c60d01c9) (w 0x18041ac42e98c32 0x66e006819a85ef 0x1ff206cc62101b1 0x188401f42f989ea)) (q (w 0x184c0a784d0807f 0x15c460382a8861b 0xaa630c88d70f1e 0xf92186c5250619) (w 0xf0431a84770242 0x6cc0dc4121801a 0xa9c109820f03d6 0x6ce326828506e6))))))))) (q (q (q (q (q (q (q (q (w 0x7840b4851902f9 0x83e33084168373 0xc4632c82711551 0x2d9218ac38708b9) (w 0x14dc16d431d84ae 0x1f7c3a48bbd0a7a 0x19a44c98725183e 0x180412b81e5063a)) (q (w 0xc7e5918c5685b7 0x11244988a8b1249 0x189410943278782 0x18245ab432f850a) (w 0x13f443d43338a5e 0x17bc0ba898710ce 0x21f40118879079e 0x184417384f30876))) (q (q (w 0x21ec283886682eb 0x27ac005854b13fa 0x17bc1e284cb192a 0x13cc30882e7079e) (w 0xb9c3088b0702ea 0x14942db41758876 0xeb42a581df0d82 0x2f345fe8264866b)) (q (w 0x1f0c45d85651662 0x186432287c111ae 0x30841f742658c9a 0x1a2c057844f0b92) (w 0x1cbc14a828d05d2 0x1f0446b878f0f9a 0x159430c85fd0c8a 0x2a2c46383d0868f)))) (q (q (q (w 0x184437e43498782 0xd5649a8b1c86a7 0xd5456984370361 0xa0c3cb41b19266) (w 0xd760538c2e86b3 0xc7a1afc30300a9 0xf141af800b00a2 0x17f4010431f87aa)) (q (w 0x6561e081948043 0x34e09180d301e5 0x1bbc04c84850f85 0x2c643ae40f389de) (w 0xfbc01e811a86bf 0x2bfc53f89b28237 0x47c567436591ae 0x22ec46b81b286db))) (q (q (w 0x1f343e187c10e5e 0x113c633805a8367 0x18c45828b3b05de 0x3e407e892c86df) (w 0x2be203dc07b00ee 0x27c42340fd8782 0xdc58240418082 0x4c11f40338066)) (q (w 0x93c0274013802a 0xa242b88916806f 0x24446038ad4809f 0x12b44f2868b0546) (w 0x12fa144c64d0c42 0xa8e3008543028a 0x1804130854313aa 0x13fc06f888686eb))))) (q (q (q (q (w 0x37e442891f09f6 0xdde29880510659 0x1a62be80690b69 0xdee28c81671881) (w 0x289a1bfc53118c1 0x15344ae438188ea 0x241c5cf43878a4a 0xde41c4c63508ee)) (q (w 0x11dc1e083e50d36 0xe5605d83d28727 0x143419e439990be 0x2b4476430b8616) (w 0x2f5c19e439d83ea 0x2bac4fb833c874b 0xe921d3c13b13ea 0xcf21d2c9f7163e))) (q (q (w 0x2a321d6caeb08fa 0x1d8c25384a3085e 0xdf424843af93e2 0x129c5bd8997075a) (w 0x2b641f6437d9886 0x1a6434d85eb16de 0xe8c5ce43ad8c6a 0x14940a78913067a)) (q (w 0x11045e1414f8d5a 0x2d40ae82b48747 0x19ac50a42b585ea 0x2cba17ac41b0842) (w 0x8843ff43b58c36 0x186c30f884a8787 0x93449786d0878b 0x8721e4c9270eaa)))) (q (q (q (w 0x5dc19e40bf817e 0xe62bb86af0072 0x5de40685071005 0x2a820b5c16b02f9) (w 0x17a45f743cd8c66 0xe21eec63306f6 0x1abc2bb85191392 0x1a941d1403983be)) (q (w 0x30c44ca43a388ee 0x11fc15688f5079a 0x17c428c85770c66 0x1c0c0c443cd8d5a) (w 0x7be0f7876687d7 0x90a1f7c24f14a9 0x914201424384ae 0xf3c04c835716ea))) (q (q (w 0xfce30684451686 0xfc4057827b0519 0xfd61e08635075a 0x2dac37681ad07c9) (w 0x13400541ad8c6a 0x12c1924047808e 0x24d40d189290016 0xf0443788c511aa)) (q (w 0xcf2200c33d05ba 0x2b1c53086a3086a 0x192c07844038c6a 0xa3413d8a590bb2) (w 0x2bc1e082570ffe 0x18d41f2837905f6 0xf941bc8be11022 0xdc17a44078c6a)))))) (q (q (q (q (q (w 0x1f3439285fd16ea 0xcf217ac7c90f62 0x24cc0d880cd127e 0x1fe421282bc819b) (w 0x12cc02b440b9016 0x100404589290cba 0x101a02bc61510de 0x19143e687c30e5e)) (q (w 0x2d4418986b70bfa 0xf1431a83c107da 0xeb416580e08803 0xc4c20088010d62) (w 0x18d41e083ed16a2 0x2c62165c277100e 0x176432587c30856 0x95c30d8a590c8a))) (q (q (w 0xf04408880b0062 0x48440084018bfa 0x2f84165834513be 0x1adc1f88277100e) (w 0xfb45a8831306f2 0x201a090c6350782 0xbac60142cb84ee 0x9744a585c30ff6)) (q (w 0x20443ff87f90bf2 0x81c3fa880105aa 0x8841ea82cb17c2 0xde4090861510be) (w 0x2d441f886b70626 0x48631a83c107da 0x2d441f880970199 0x33609083c10c6a)))) (q (q (q (w 0x334408840b0ffd 0x3440381ad101a 0x26439340cd8242 0x19043648abd0042) (w 0x1fe41318425044a 0x202c1aa82e30c36 0x3344ef89f31022 0x24cc31a83c107e2)) (q (w 0x4840068807035a 0x3449981ad00ae 0x18d45a883ed0242 0x297c16540218782) (w 0x1342066c02100af 0x144c0df8a730b5e 0x105c04a85588243 0xf0431a81210cba))) (q (q (w 0xe8a090c4b10c22 0x20220d6c6350c1a 0x2b7412b812101e6 0x6b4408880d1002) (w 0x33401083c113ae 0x187c32287cd0e4a 0x127a090c5fd0ffe 0x176421d8adf069e)) (q (w 0x48435886990616 0x1f34397828d04f6 0x17f43ff861f0c8a 0x841e089d70c6a) (w 0x48606682fb015e 0x54419e80930015 0x275c090886b02ea 0xf041ed80cd120e))))) (q (q (q (q (w 0x267a049c02114be 0xb340eb817d0e76 0xf4404c80a7002e 0x170c34f82d509be) (w 0x2c6412b85370bb2 0x2b744088809005e 0x234c0a88169101a 0x1d7c4ef8801035a)) (q (w 0xbec1f2822513ae 0x841e08635019a 0x275c1cc40178126 0x33430a83c1120e) (w 0x2d7a00bc021002e 0x2aaa010c0af0256 0xd540d88929127e 0x1904117402f9266))) (q (q (w 0x1f3439783f48127 0xf142fe81050c8a 0x1ffa066c0170d5e 0x197434c827b0e7a) (w 0x154c1f680af1556 0x201c06685311376 0x24c0ef86af0afe 0x5c1e08635078a)) (q (w 0x297c13b40938bfa 0x15e02b8092819b 0x1ddc0f8839b1505 0x12cc494885f005e) (w 0x7c4378b5107da 0x185420183c10c6a 0x33400b80570596 0x28ac0104057900e)))) (q (q (q (w 0x7c6454021905e 0x15c03980168127 0x5c049827680e7 0x100c088409381be) (w 0x210a06fca5f002e 0xffc32183f10042 0x37c52f83c10c6a 0x2152010c05700e6)) (q (w 0x5c01c802107fe 0x86403807314be 0xa4c0bf80cd00e5 0x841ee82ad0312) (w 0x5c2bb80570c6a 0xfaa010c07314be 0x1c1c258815302ce 0x18d41e08615023a))) (q (q (w 0x15c0398a5f0042 0x168c34c4021802e 0x2c20180310802 0xd141e0863516a2) (w 0x197440882251002 0xb8c028832d021e 0x14c45a883450016 0x100c1e086350596)) (q (w 0x222202bc021002e 0x13a402c803104ee 0x15dc28c8a5f02d2 0x5c201863500ae) (w 0x16604980578042 0x297c0b487070239 0x8400b805700b2 0x2362010c0210442))))))) (q (q (q (q (q (q (w 0x30c403485250446 0x45434a843f0cbe 0x3541c9857d1452 0xbec00683c10712) (w 0x15e35683a50c6a 0x236402e804d00ed 0xa8461883870282 0x15c15589450566)) (q (w 0xe4c06a83a505f6 0x241c570803d0d5a 0x28a421f863507ca 0x341e0807d0712) (w 0xbb400e8076809b 0x5040a7806902f6 0x197c42f8c31138a 0x10fc0268207022a))) (q (q (w 0xcdc2be8a290d2a 0x3541c9803d15c2 0xe9403e8389046a 0x3417d890707ca) (w 0x18d400b80210d5a 0xffc40340178782 0x8600b8477003b 0x6fc268814d0db1)) (q (w 0x21ac2c286110962 0x2dac401404d89e6 0x120419e80579022 0x1660108017090e) (w 0x26402ec4ef0ffd 0x25c44928a8b04ae 0xf0422388031002 0x5c2438481067a)))) (q (q (q (w 0xc5406940698042 0x1c8c143877d0dea 0x109412b87f70dba 0x241424283b480e7) (w 0x2d0c59985db1012 0x109433480730132 0x20043fc825703f2 0x164034880d1006)) (q (w 0xcf419f83c107b6 0x8400b84870902 0x2641ac40698bfa 0x95c308810d1686) (w 0x215443586b7009a 0xd4a026c5fd067a 0x1ce4f98941060a 0x164332804d05ba))) (q (q (w 0x11dc1e0806909e6 0x5c2438481067a 0x5c24587fb0042 0xe740b98c14809b) (w 0x7e404187ff04f6 0x322c40587f90c36 0xc8c18283e9005e 0xea41bb801f0cea)) (q (w 0x200c400853105ba 0x122c02680570ff6 0x5c2438481067a 0xbd4484404d8042) (w 0x147c1c187cb1016 0x24dc192864504c2 0x1ffc025861f09de 0xbc1a480991476))))) (q (q (q (q (w 0x113c223813312e2 0x200c16e880d0bfa 0x120419e802100b2 0x2022034c017090e) (w 0x13bc07980991666 0x1fe413189030c3e 0x203415d83c100d2 0x8402680591006)) (q (w 0x1a4279807280d3 0x120419e880305ba 0x19940108017090e 0x98c02e406980b2) (w 0xf443fc8099044a 0x9cc19183bd005e 0xea40ee801f06fe 0x200c405853105ba))) (q (q (w 0x1a435781df0072 0xcf402680590cca 0x8400b84870902 0x206c092882c8073) (w 0xbc192404d83ce 0x1fbc3fc80530756 0x200c094812505ba 0x122c01c833d0ff6)) (q (w 0x8400b84870902 0x24a40d180c28073 0x235446280a910be 0x21bc5b582dd1686) (w 0x18d401c86151006 0x120419e84770782 0x860108017090e 0xd4419089250eb9)))) (q (q (q (w 0xca4191807500a2 0xb741e083051356 0x11dc01088068073 0x101419e4017802e) (w 0x16606487fa8043 0x214c31885331181 0x203a02ec84f1086 0x234440940698472)) (q (w 0x1bb4409407386ae 0x1ce628857900e6 0x31c1b7828509c5 0x1a141738bb11012) (w 0x1ea03ac0231016 0xf41db87ef038a 0xa1404f82370fc2 0xe4403a82270ffe))) (q (q (w 0x124c40588030aca 0xcc22783c10046 0x61c48e40758c62 0xcf41e581f7030a) (w 0xc1c259832b06e2 0x2dac5bb82270a66 0xcc406807300ea 0x31442bc82bf15d2)) (q (w 0x1a431880230c1a 0x200a039c419101e 0x9aa03bc80b09fa 0x7dc0c281870aba) (w 0xdc419e86590796 0x2ddc18384b30656 0xcc406807716d6 0x314415f8ae9044e)))))) (q (q (q (q (q (w 0x18c4034807309e6 0x1064306880f0046 0xcf4259808c80d3 0x2ce45b58b7700e7) (w 0x1d7400280ad01fa 0x8f42b0407b8782 0x1ea03ec2550416 0x18141e0892d1636)) (q (w 0x1a440780230c62 0x76c4c840698832 0x7941ac82830c52 0x1fea046c60104ae) (w 0x764300825706b2 0x24b404c84e30926 0x204c2b0858e8127 0x89c07c80cb0262))) (q (q (w 0x1a7464e803d02f2 0x31c36381bf160a 0x24c24584890906 0x8c2498a3b0066) (w 0x2c6c62882bb0c62 0x2642bc82d50782 0xce3008257125a 0x20541ac82271031)) (q (w 0x208201ec2bb009a 0x120c41481bf0cce 0x209401e848b0912 0x15e401180331046) (w 0x24b404c8c51089e 0x1b1a019c60104ae 0x14cc47982dd0dda 0x1094019403d8c62)))) (q (q (q (w 0x10646288579007a 0x203c40882bb0926 0x2a9c409403380d2 0xce40780330a5e) (w 0x246c049c0f10fc9 0x113c11387ff0187 0x95c1e08c510c12 0x203c20c80330c9a)) (q (w 0xd9a019c0691022 0x4ac04640698912 0x1a8422586ec8193 0x1a840728657033a) (w 0x220a065c3c10cae 0x323c40340cd8336 0x102069c6310a52 0x72c5ff836f13be))) (q (q (w 0x33444588870aca 0x28ec06580d30336 0x18c41e0892d1636 0x1d6411c80231016) (w 0xcc20c86650662 0x1934061404181c6 0x2d5c113888b108e 0x31443048aa7089e)) (q (w 0x30e29782570782 0x202440686671015 0x6fc409844f04ae 0x201c23a846f08ee) (w 0x20440118c510af2 0x106402088110186 0x28f41b240338066 0xb0a020c285116e))))) (q (q (q (q (w 0xb7403940c392fa 0x2b407e8b3916ee 0x2c6c30480050eba 0x8c1e08579125a) (w 0xcc20c80058c62 0x1ae407d83a48067 0x203a039cbdf00be 0x273c45840338066)) (q (w 0x10c41c0833c815b 0xf4a065c6b90e12 0xcc18440cd86be 0x34e0e188088067) (w 0xfda019c033101d 0x11d431740d58c72 0xbc423540df88de 0x3f609f83a481f3))) (q (q (w 0x41664785290335 0x43612782610e19 0xb8c19d82ff00f1 0x32a03cc35500a2) (w 0x2da087c43d01be 0x1c1464d411185aa 0x1ce410540e581ca 0xa08ac2550082)) (q (w 0xe0f2809b013a 0x5743978725063a 0x26244bf81230fbe 0x79412a82850c7e) (w 0x642090c6010c52 0x1b42092c12b08be 0x103a058c0b50162 0x1fb451a872f171e)))) (q (q (q (w 0x18e439688b902b2 0x2d614a8625060a 0xf3a094c5291315 0xafc224835d00ea) (w 0x8c4068077167a 0x1d61e0880f0c0a 0x326c3ff80591671 0x1d43fc8005022a)) (q (w 0x1dc40586310782 0x4944078023101a 0x204c1c8890d1002 0x203c011880b101a) (w 0x4a406940758066 0x204c03a86c71022 0x8c486880b101a 0x1d6249880f0c62))) (q (q (w 0x1de32b83c101c9 0x1da053c0a7137d 0x203c31886a10252 0x26fc00540d380ea) (w 0x122c1158b5506ba 0x124c31881fd09ca 0x2a9417782ce81cb 0x9ec3ef848b0ce2)) (q (w 0x264c3c887250ff6 0x18c436e831d06b2 0x95c30080231016 0x3043fd411583ca) (w 0x2ce45aa808d0016 0x2a0c0df86ed01c6 0x2644df8ae71686 0x18c41e080e5022a)))))))) (q (q (q (q (q (w 0x2044011880b0926 0x31448787ff0c0e 0x13f403a82990066 0x34c40780231016) (w 0xc742714075901a 0x1f7c57387250132 0x200405b8bbd05aa 0x202429b83c1045a)) (q (w 0x2034069881100ea 0x203c01180331016 0x236136800a80eb 0x200a069c6a10329) (w 0x8b4363407580ea 0x2bc047805a81cb 0xa1404f836f05de 0x23e2b283c10c62))) (q (q (w 0x27e40386310209 0xa6435080d300ed 0x203c03a8023013e 0x1fec145874080ef) (w 0x1ffc3e9875f11ae 0x200412b89671312 0x202c4038813045a 0x203440886010046)) (q (w 0x9ec3148b5e813f 0x3841d687ff023e 0x11dc3558227015e 0x201c40082fb0712) (w 0xf0440880231016 0x1d403b809f045a 0x82a03ac80f0066 0x39434e407784aa)))) (q (q (q (w 0xdc4552409f8a66 0xc6c64d8c1b1556 0xf0452382e116ee 0x386011880a81a7) (w 0x34c40440e5901e 0x1d44078533011e 0xafc64d8004811f 0xf04318893d156a)) (q (w 0x3940478812800b 0x1d404f880f0612 0x91c076408f901e 0x9c54489cd01d2) (w 0x20ac0e5845f0516 0x14cc06980051092 0x8c113884b0aca 0x203c113805d108e))) (q (q (w 0x23c04f80750632 0x1640780750612 0x1202ec053022d 0x164068075001a) (w 0x24d4552803d079d 0x14cc47b8aef005e 0x18241e08933045a 0xb1c2cc8bbc805f)) (q (w 0x1b74392873b0fbe 0x202201ec115063a 0x2645e78bcb0222 0xf844058811007a) (w 0x23dc017879b0046 0x14cc57788070a66 0x1d40028033121e 0x203440784e3101e))))) (q (q (q (q (w 0xbe2978aa6800b 0x308c5c580810639 0x3c43ef87290e4a 0x794142898902ba) (w 0x180412b89790c9a 0x8e411388110ffe 0x202c30384b50782 0x204c29088070046)) (q (w 0x116c16b8408807b 0x1e240a385cb0f46 0x1d440ae87e50e4a 0x3c43ef87d90486) (w 0x79414289790682 0x95c326898906ea 0x8e411388110ffe 0x18841ed83c10c12))) (q (q (w 0x202c27c84ad0c06 0x201a03ac8030046 0x204c40480750666 0x144078033007a) (w 0x203c002802f121e 0x25a40ae8010805f 0x48418e897f1716 0xf6c11387ff03ca)) (q (w 0x1c9439780231016 0x95c30086710fbe 0x20045f288110c9a 0xbc0198813045a) (w 0x14b4553880f000a 0x16002880f005e 0xf62017c0950829 0x1b8c16340338bb2)))) (q (q (w 0x7c1d7837c807b 0x19ba03ac6c10762 0x2063268989151e 0x2a047c16918e5) (w 0x1a3a04ac7e9136e 0x195446b86d71872 0x51c0a2809b0056 0x30a40b080c30e72)) (w 0x95403b80ef00fa 0x180c14281e5025e 0x57 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,51509978373943148108802538779294474246),(2,14429388853),(6,15101255881),(7,1315106069726666765),(8,166648580919173126),(9,11363739322896838205445),(11,17114521721),(12,139103723774005),(13,172884214037699963453313920239611280605213),(14,15033376841),(15,16175112393),(16,13826097243),(17,2040039),(19,4685909879624235917343),(20,2854839792045954074922703708873042622504157237),(21,2576158204041989530579966213136413),(22,886458763716739102561779728391),(23,5152356035465265054677792212607029),(24,105015642398841),(25,16846127252),(26,29319882571365127322697757),(27,11363757363134139375636),(28,70126220915313475971522613),(29,16711950408),(30,279807093712908628154850344992),(31,7748194943147648823081680679305247),(32,8377167518912596803964546518016053),(33,14161658060),(34,9445872513888331210805),(35,9799082121),(36,932355636938809479),(38,864778000343506977),(39,115457101809206639930646575),(42,1044945627757707399),(43,118211258318920),(44,118209782145054),(45,13208440776058035019846),(46,1044958822098567313),(47,1139543211977138364),(49,933445177628180501811991863349),(50,4686031507602916499503),(51,7564070381167729320071),(52,1031446924644360351),(53,15033376855),(54,76472970819350484180713527),(55,628946386445513125418317127871),(56,76473450434696399421382742),(57,1139543211977138333),(58,623994626140766117735559602336),(60,1085485721186443397),(61,42041825443644723314936356757495119925),(64,7707630123940825187667089677582364),(65,309521584181288422752305537053),(67,8322490455),(68,125907571548307),(69,1031442525657808948),(70,968387730009636996),(71,72846340961463739788550294),(73,948335822315793310938055499829),(74,8301940157310385234054),(75,999917328266420381),(80,968361341596360756),(82,10000425012),(83,125908511072389),(84,10537312308),(85,16979533911),(86,76773873955544700342730805),(88,1787959290716413956),(89,1787976884513071108),(90,23204026046882636546616934096180065724267604885535),(91,309519165776233375327597371445),(92,3210026233041367851037),(93,9003024539396548968596),(94,1693419987324936247),(95,74355948493304303359090835),(97,314473646569839811512922243104),(98,1499256),(100,309516143240161259941588623388),(101,9335137992517187502295),(102,9003002015347473834037),(103,963857191810539654),(104,9335160512714548895894),(106,8523395679382683246727),(107,13490003984),(108,8620910540316525224013882622099503),(109,1153060609606402205),(110,9224385467181551575197),(111,1031448024693047511),(112,2039910),(120,1032515744987199169631195947061),(121,2535600817613446976242041622028341),(122,8781695141206782714022),(123,134155519369363),(124,7099098405943902394214522540318750),(126,9445818456958974828701),(128,21103441779643301547947994440788197420),(129,14020088505352818434077),(133,14093884494344469569567),(134,1783494176009527342),(135,1139543212245655767),(136,487786158579730872423454089269),(137,7564011834922329342097),(140,549700692219197856098387468438),(141,569519521387264314457717989526),(142,125357748330601),(148,140754200477925),(152,123154966519841),(156,9445746396615620681873),(158,9445881507354093265041),(168,15504023685),(169,1085494519158644788),(170,8560320688878599569460),(171,1026915284114505781),(175,14093884489946423287870),(181,8560329678483184746631),(182,76472860089295312356294729),(183,33854018585813373099032620),(187,131954818097257),(192,220455974060076),(203,940927521831035346569444827156),(204,107598678058756988312461357),(207,114859316620756203868667949),(208,623995533130310267332200071364),(210,9335137992517186986129),(211,15385147560757058314260),(212,113945944480637461352546351),(213,93091568025197764837515309),(215,1837538473331490847),(217,62642445476904501538289544504690532374),(218,123708817088660),(219,15034138745),(220,8892371075658247446664),(221,139103321989175),(222,4259929638372505559577604093013725535137021996),(223,125908712800453),(224,7748194942846118547145597597253679),(227,14362271799),(235,86871888109601),(244,1032478869355459468289835966483),(246,8080520668986331078804),(247,74357940935341591244529716),(249,2250741493063529701382),(253,7220847338065807797775501864902677),(254,123155771826209),(258,11437526295343385714695),(259,1581108),(260,11074183220),(261,96718751479049958212427805),(263,8191345281055680061594),(264,13909417040410885677094),(266,7221164290312465483973489165377604),(267,9335079445721226248392),(268,2039860),(269,1139528365683712054),(271,9335079445721493610551),(272,1499188),(273,100066162565253),(276,51509674140275880401838574466934915076),(280,9445872501804441862332),(281,38388007003780588386484328),(285,9445872484210107981972),(287,11363739315200122454036),(288,9076897086833086128283),(296,113945944534690003401089053),(306,21104030033902548466414372910912946207),(307,15237582629110666403887),(308,1148554810285105371),(310,118211392823431),(311,13208377720165559361615),(313,132499272179815),(314,224851335888900),(315,13422764129),(316,16644636769),(318,16643792983),(324,520010942184180883266804128604303265316908),(326,11437526295343385714710),(327,15385156547615750807578),(329,132506655170733),(331,120960373202996),(333,9298280535364602503316),(334,106115691282591),(335,13422567511),(337,107599010100150317097590829),(338,70126147159865127035174965),(339,14020088513049668362285),(340,1022576860346047418264533614639),(343,11363649242107862032389),(344,38387896246749454301323311),(346,113945095885357028787609607),(347,38388007003782237519675484),(348,38388007003777839204311069),(350,309521583996816493258520043549),(354,38388007003782237519675452),(356,38387859353240412939870237),(358,15385147566805177770004),(360,945882908765635709908103430191),(365,170159960672069661426371556562397374349316),(367,37782141889190203077427231),(370,1071984270166794375),(372,314473344264683521396938883134),(379,933476915768205935775851126804),(380,59489565191378213216596881087583076424),(390,1085493419445878836),(391,37783101282021518969380881),(392,9445872510600132173981),(397,16980336836),(398,11363757335096324431892),(399,5172618633796383653534641902092436),(403,1139528916715102365),(407,11437553318590417354774),(409,136905372737751),(410,1085493419378843841),(417,633901773896676373163666981065),(419,4361032538129263103672664084357151),(422,126034501605920164077404172),(433,8560329705973458854023),(434,1022603457747123634779745738814),(436,886400735498763035597200941135),(438,467989998578756787108546355262),(441,14093884496544365289527),(442,37783433336941040000999469),(445,1108018014988288175),(455,106389051217826614702506001),(458,1099002018231074964),(466,1153054010859249824),(467,9445818456958974828703),(471,1153061707440529568),(477,77380587588826834209931424),(479,1801492083522560018),(481,442420),(483,9076811512392852275335),(484,1349336656931138979176610776752379323534589956),(486,1148550411634614431),(488,14765555860),(491,1031445274437066899),(497,134155116716180),(499,940927521831035315783253532701),(503,14020088509750529450037),(505,762647537982202780117746769973),(518,1085494519158989007),(534,8707908163813708087502),(537,125909182669001),(540,9335151509363181977757),(549,9445872513899338244253),(557,14093884496543895789647),(578,126035977494082992298827836),(582,309517654655852330344134361124),(583,140202430685341),(594,140204444549244),(603,8376944686985294753913264056713253),(605,8560302679977648242821),(608,1040455223679312073),(611,1139547610292166844),(615,1062977070777794724),(617,7220825053633943386412267212283925),(624,314473947989642491072568983582),(625,2039862),(629,1071984270166769830),(631,4464580473187998277652),(632,250081419315593285390900969476),(644,1783478785128718412),(645,2576175541247722071355509870936124),(647,9408924972110761763009),(648,1040457422434017446),(650,114852565098911131708907580),(651,9408924972110761762992),(675,37480722248663321169739820),(683,9445872502353861918877),(687,9445818460256972906672),(688,314471831225602389870454767636),(691,14093884491596093415511),(692,70125999554378543873982599),(704,77380144830928721678827695),(713,933445177628180501811991920693),(714,139101711081605),(732,1396180210076278806),(737,8855464044823222714428),(739,1720444882952634419),(743,63478344906699133715565043604680835127),(745,1153045214429585441),(760,1148550411634614491),(773,9445872502354197463197),(775,16980549684),(777,16443547700),(778,2007092),(799,38388006751547119590703133),(817,76776087835077566113988807),(819,38388006967746293205286972),(820,37783212016539602115731488),(825,1711436585126035516),(826,1085495067304075400),(829,9335137994714801250492),(838,9335151512112028197038),(839,1720444884026638398),(840,1445725306757038142),(841,115461677007078480159907902),(851,1013430326641557663),(872,218254266122244),(874,213858904293420),(882,13134644792563942072388),(884,216057927548972),(887,1693419988264484965),(888,192968183365676),(891,130857387729079),(896,8523364151434700537988),(901,3320765255824928448516),(902,217707194990636),(904,222105241501740),(905,224854020571180),(909,940931148534693700615275003949),(911,11806488217657465503775),(912,1581110),(914,3547445),(917,3137847),(919,3547447),(920,222657145061452),(928,14093884498193834369086),(929,3547457),(935,3252551),(937,4686036011203080978492),(942,702644564997996597),(943,123709488029855),(949,14020088509750731038780),(950,314473344264642967556124311583),(951,28715419661567709145317420),(952,1148554809277931677),(953,110514140233862),(959,3514721),(963,3416421),(965,524340),(966,37783101291044111051563044),(967,3383655),(969,3449191),(972,314473344264642967556124303389),(974,33853944789819433645621292),(978,63473212942076378570752009616767696940),(979,139103322169540),(984,3481969),(986,999917328065093779),(987,124826092412252981700476978),(989,14020088513050473963580),(990,8560329707622524969126),(991,13422764119),(994,1153060609405583580),(995,38388007003766291043885087),(1000,13909417049207180025878),(1002,9224480056518695641235),(1003,129757741654180),(1009,1139547611030364308),(1012,123708548292741),(1018,123709487816756),(1019,37782510824075525559132180),(1055,136902083084340),(1071,10000318516),(1077,1080989268317249641),(1078,120960373006388),(1079,118210989957172),(1109,139103322169477),(1110,4686036011203080994878),(1111,14094316844858378477599),(1113,139095066730549),(1115,3383607),(1116,14093884498192760234015),(1117,3416445),(1118,14765154356),(1119,1071984270166614182),(1124,9445818460256972906545),(1125,9445872513350387933409),(1127,314470925933311831188131192863),(1131,3383679),(1132,604183655691516924669258137653),(1138,8855464081656862548032),(1139,110510717608068),(1140,1842040971433844782),(1143,15053106167432971141196),(1145,140754200477928),(1150,166648580784930822),(1151,4685900878472496381983),(1152,1499200),(1153,524342),(1157,1040449725517078678),(1159,983104),(1162,1098999269451997385),(1164,999917328266420359),(1165,14093884496543291547703),(1168,4612194981816908029997),(1169,9445818456959310438560),(1171,3320765255823988736044),(1172,968384434159108228),(1176,139102315061396),(1178,14832746653),(1181,1139543210634780829),(1182,9076766473647195152519),(1183,112713432014995),(1184,131956697145449),(1187,3449209),(1188,299617157098853693286393544736),(1189,299616552193046385068060434461),(1190,299616552525263421529078882321),(1191,14093884494344469831742),(1193,136352327196725),(1196,14020097521899533074492),(1199,8560329695528098078856),(1201,609139345669368572183893950536),(1203,38388006967746290789048373),(1204,11363716799950899028004),(1205,14020097521897922011165),(1206,1711436585125765173),(1208,112713432014996),(1209,1139531116677685405),(1216,11437553318590417354790),(1217,11437512784544503603238),(1220,14020097521899197399100),(1222,8855464076159572877366),(1223,37783433390982034291671069),(1227,633901471333153050184327495884),(1233,14020088513050675093573),(1237,127008023060630),(1241,124826276857169123924820030),(1246,14020088513050473570349),(1251,14093884498192089227295),(1253,14093884496544566927454),(1259,1040455223410835663),(1263,118209782145156),(1267,1071983720276877513),(1268,14093884498192089145375),(1273,131956831363177),(1276,314473344264642967556929617951),(1277,4685909879623765975069),(1278,1044949476249731207),(1279,7932955736241568268447),(1280,15348263093557152038974),(1282,4686035998006323879967),(1283,63140865388220205712173265938026971165),(1284,911231467998003576728762228781),(1285,111225787599526599590420497),(1286,13208413748962578186278),(1288,8892371098750475092104),(1289,1139547610023608468),(1292,8892371098750474584199),(1293,9297978754048064987190),(1296,8855464076159304409142),(1298,138553766912117),(1300,1148550411231920335),(1306,1085494517682479270),(1309,10537312390),(1311,14093884489946423025695),(1317,1004420928229703839),(1318,14093884494344268242975),(1321,66498668612138852926333076),(1325,1040453574142976132),(1326,14093884496544902029359),(1327,127008492937417),(1332,113945944534689999508381741),(1333,107598678076773038438522948),(1334,107598678058756989990314020),(1338,11806488233050628382752),(1339,14093884494345342033979),(1340,13208413752811003355174),(1341,4686036011203483729982),(1350,123709689569481),(1351,4021822604766240948252),(1352,15237582613718174720022),(1355,122060219670551),(1356,8560329699926614810760),(1357,8892371093253386739848),(1365,981902929958609095),(1367,881448370804924729788667142221),(1376,15238014977424344145942),(1377,77078319244940828349309135),(1381,1067478469435760772),(1382,59489565169092874325779411905010057288),(1384,14093884489946423107615),(1387,14020088513050138124341),(1390,15101305038),(1398,76473782561672966145056988),(1407,14093884491596093440062),(1411,134155184300228),(1415,8560226112736668483719),(1416,107598678099293235598630948),(1419,9408924968812025708745),(1425,9408884439714182586569),(1429,114852638899398225093468189),(1430,2576165636820860997534587172610080),(1432,4686036011203685048382),(1433,125908175888532),(1434,11806479219254303629329),(1444,14093884498192558989367),(1445,93091900341310668878880788),(1447,9445881507353287975057),(1448,1108007568553951367),(1455,309520675531379683284700364822),(1461,139102650998985),(1464,945899833727092297571810943031),(1466,11363739317949035880468),(1471,125907571474579),(1473,8302025738900263403679),(1474,11806488200064943972400),(1476,1121520016367845533),(1477,11437553318590417379350),(1485,11806353092076257116189),(1488,139102986625172),(1491,8892375602350102446216),(1492,7932955736241568268438),(1494,139103322128580),(1495,623995533130310267332200112324),(1499,1139528916715102367),(1503,127008962560183),(1506,1099002018231066825),(1510,14093884498193834369118),(1511,125908511432852),(1513,66498668612138852926333061),(1517,1153045214430617760),(1518,9335137996365679403184),(1519,139103322169492),(1521,3763397025106856566790),(1523,136354877857879),(1526,136353804632183),(1529,314474553374930038865783070751),(1531,38386900045993434027507756),(1532,123709689569425),(1534,933444573054567718107344601165),(1538,1098999268847624326),(1541,762601591975086493424551100422),(1545,59847953106111429574983815),(1550,106113677393950),(1551,1819489987813892140),(1554,38388007003775639509983263),(1560,16174760113),(1566,14610393298168948572204),(1575,136903963328708),(1577,14093884498194371297374),(1579,70126184003803232857030790),(1580,1044962120431878255),(1582,2576175539736011340463570250334263),(1585,126456051982423),(1588,11806425167262682431505),(1605,126459139006569),(1608,16979828883),(1613,16980353230),(1614,1026935627428962436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2718336 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x193462e849b0185 0x1ac41d7407784ae 0x27e2c180f480fb 0x80a069c12d0c7d) (w 0x2012072c1ff03e6 0x3a64038005053e 0x204a076c0051009 0x17941a140ef88ae)) (q (w 0x3d630288f30bc2 0x203c01188b31135 0xa14348820a820b 0x243c12a88130aca) (w 0x1ffc07680ef020a 0x4bc48740ef901a 0x45629984a4820b 0x31407480ef101e))) (q (q (w 0x204c31f87fe81df 0xe5c06b832c822f 0x281c08140d78706 0x1c9424e87df08aa) (w 0x1fdc18e877d0502 0x10941318601034e 0xd6c2f7842c8243 0x2ccc1e883370672)) (q (w 0x35c09080990536 0x35e299866505c2 0x1cbc04d82291735 0x543ef82db0e86) (w 0x14dc05b878d0206 0x202c0f280d71012 0xc6401186690ffe 0x203c21282630c02)))) (q (q (q (w 0x3bc074890f101a 0x1fe4062810501da 0x2fe45a740d7900e 0xb0c2e9859a81db) (w 0xa144d987390f5a 0x1f1440985350aca 0x1ffc10f81290c5a 0x38427e86b5087a)) (q (w 0x203c40880e105e6 0x3be002880504aa 0x40e07089670ffd 0x202418780ed0fdd) (w 0x18b435582690252 0x1ffc05c88130ff6 0x35c40780ef0206 0xec0028805121e))) (q (q (w 0x203406280d7101e 0x2e629980f48077 0xcf201dc03b0ff1 0x5f2024c31b0092) (w 0x316294855703a6 0xcb462785ef175d 0x57a06bc60905c2 0x794142832f0e56)) (q (w 0x16c40440ed8aca 0x12460982e105de 0x26043f7815900ce 0x1d0c397879318d2) (w 0x57c05787ed0fce 0x233c14280ed0ff6 0x1ffc0f288130aca 0x4541138c050096))))) (q (q (q (q (w 0x182422483f91006 0x203c01d880501c2 0x20444878005100e 0x3ec1dd4049901a) (w 0x11c062404b8462 0x112c5c483b90992 0x17943e28bdb0952 0x4a407d81650bc2)) (q (w 0x2e402584c70c16 0x28ec64886b50886 0x203c408803b0fc6 0x14447340478092) (w 0x315c18189348093 0x22402480d70652 0x12e299802305c2 0x19c19e83a1161d))) (q (q (w 0x2dc24b8b5e80a3 0x1cc438580b3183e 0x248422a84510a12 0x13d40f2848d028e) (w 0x26418f405b8a6e 0x51c19e82d505b6 0x1264246833f016e 0x123c0f2805b092a)) (q (w 0x14dc3fd88130ffe 0x384487880909ea 0x201c304845908ae 0x89c63185330632) (w 0x3a402584b3100a 0x1401d80470cca 0x44202dc80f0046 0x1446028c570832)))) (q (q (q (w 0xec011800500a6 0x203c2998609008e 0xe5c0e6803c80a3 0x123c02881310fde) (w 0x14dc27a87fb1026 0x199402588090cce 0x243c070805b04ae 0xec002880701d2)) (q (w 0x1ffa01ec047101e 0x243c070803d0192 0xec071880f044e 0xf64068807008e) (w 0x1fec3f7812705bd 0x204c3558771027a 0x8c405843f12ce 0x14487880509c6))) (q (q (w 0xf4023803b101e 0x55c0be403b901a 0x2c0c181d502ca 0x165464880db0092) (w 0x23f44b4403d803e 0x2042023c1e50402 0x24a025c7fb140a 0x1465a482570c9a)) (q (w 0x16e401801f1011 0xac2f0803d0ff1 0x1acc40188130c92 0x203c304803b0a5e) (w 0xf635f88ca8057 0x248c04c811f0ac1 0x1afc21e80451426 0x2802033c03b101e)))))) (q (q (q (q (q (w 0x95c326856301e2 0x2f140338811132e 0x180c14285e10bca 0x204c479801f0762) (w 0x14bc401880100b6 0x8b440386090d7e 0x140e3880f0076 0xa1403b881080cf)) (q (w 0x16c27186030056 0xec40383f908ae 0x202c3138813121e 0x14402880f0046) (w 0xae01e821e8047 0x14439483df1715 0x2044326825701e2 0x19c47985e50056))) (q (q (w 0x243c00288050c12 0x89c3ff84931026 0xec29780230d7e 0x14bc4794005901e) (w 0x203c002862d0d52 0x27f418b40058076 0x7400240238646 0xe2c2708afe8057)) (q (w 0x6a403281c1070a 0x186c3e088d70a0e 0x26cc32980f88077 0x159446b828506e6) (w 0x22ac6488700807b 0x6ec40840518782 0x2f4c52d40658e42 0x19e23c843f0782)))) (q (q (q (w 0x18f445589df01a1 0x2c05387f880ef 0x3c406380c104c6 0x19341e086110236) (w 0x22600280171026 0x28ec3fd88af16a1 0x91409f8a5300ce 0x204c5a58b750ff2)) (q (w 0x2b7431c8005002e 0x1f3439283c113ae 0x19e03287c111ae 0x184440481fb0b85) (w 0x2641e883d305aa 0x2b74406806500ce 0x1f0c3c383c113ae 0x18640bb85fd0c8a))) (q (q (w 0x19e00280171026 0x34434983f305d9 0x20440578bad1156 0x20040318285065e) (w 0x18e41e081e500ce 0x1f34392872f1016 0x17f432287c111ae 0x5c409861902ee)) (q (w 0x1444084067800a 0xb2414587f90b26 0x1ffc3af87fb1206 0x5dc2fe864500ce) (w 0x1400b88130c32 0x201401583191016 0x2022028c00507fa 0x8cc13d85370112))))) (q (q (q (q (w 0x11e409d80650e82 0xd1c02087fb1002 0x235c3e1856509aa 0x18642fe86450f82) (w 0x10600280171026 0x22ac14589df06c9 0x99403288111002 0x1043ff875f0ff6)) (q (w 0x124c2fe86450f82 0x201400b88130c32 0xac1fe8051000a 0x2034002831902ee) (w 0x236405680288057 0x17c21e88ab0c1a 0xc6435c807700e6 0xa63af83c10056))) (q (q (w 0x2bb42db865b1861 0x22ac0878acb193a 0x183435c87a7087a 0x106279831902da) (w 0x14130854312b1 0x25b454783ee80a3 0x32a033c0050bfa 0x11a40334077887a)) (q (w 0x17f41278a4d0ed6 0x1b0407e4067800a 0x24e10d88508113 0x1940448b4b0ff1) (w 0x19143e68725003a 0x5c40986190bfa 0x201440082250ffe 0xcf2053c0050056)))) (q (q (q (w 0x62401780df041e 0xa4c3088add066a 0xdec00e80410782 0x29c08e840d0962) (w 0x18e400280170632 0x202c4028801044a 0x19044a9402f8056 0x2ea2020c0050576)) (q (w 0x80414581e300b2 0x17f412b85930062 0x1c9400280171026 0xa400e40a78f9a) (w 0x1ffc0b480a71022 0x18e42fe86450082 0x5c40986191016 0x83a014c0050576))) (q (q (w 0x37c0c481bf0482 0x2b741498611160e 0x12c41bd801d0782 0x14014811d081a) (w 0x201431c802b0632 0x1a32014c02f1016 0x15241bd842d086a 0x18e428c840d0962)) (q (w 0x8141e4402f8c1a 0x19c41a5876b08d2 0x27415c8c25052a 0x1fe460e826704c6) (w 0x1b0404483a50c9a 0x22ec1ff801d00ca 0x1f343e187c10e5e 0x204c30c85fd0c8a))))))) (q (q (q (q (q (q (w 0x8943ff8029002e 0x1401588051002 0xf0430883948083 0x29e08e840d003a) (w 0xac18c80050082 0xa404c88051016 0x1fe416a823a8083 0x5144b4825f0332)) (q (w 0x204435d802f1012 0x1f0c53487250f0e 0x18642fe86450f9a 0x8943ff80171026) (w 0x10405380050056 0x202c01583191002 0xa404c8005100a 0x1065ef801c805f))) (q (q (w 0x140148099100a 0x314c04283be815b 0x22fc0ff8563096e 0x5a43ce89ff03c6) (w 0x1ffc1a581810ff6 0x1d4c13d828b04fe 0x164c0318ad705a2 0x2b4408864d04ae)) (q (w 0xac40585190b22 0x1f3439287430052 0x1f0446b87c31176 0x204c30c85fd0c8a) (w 0x140178805002e 0x17f40d58b8480c7 0x23a056c253000a 0x23e28c87fb00b2)))) (q (q (q (w 0x164c22781a51021 0x6343f781ff0b8e 0xb043fc8807024e 0xa2c164802713f2) (w 0x94c05687ff011e 0x1c9446b80630316 0x19143e687c10e86 0x1864405802b0bfa)) (q (w 0xbc40280171026 0xa404c80a7000a 0xac18c8005100a 0xa600283fd1016) (w 0x200400280650039 0x309413a81ae805f 0x1fec338834b056a 0x2d2c04e82b90136))) (q (q (w 0x1b043fc83a704c6 0x1c9445d801d0112 0x17f432287cd0f86 0xa430d84ff0056) (w 0x204c017864d1002 0x240c0028805002e 0x85c34983f2805f 0xf041428005021e)) (q (w 0x1c940158319003a 0x2e2c05787c111ae 0x1cbc40280171026 0x186c2fe86450f9a) (w 0xbc002802909fe 0x10f4455807a80c7 0x743068bdf00e6 0x1354015800500f7))))) (q (q (q (q (w 0x1ffc31e88110052 0x18e402881100c6 0xc744b482050021 0x17f41428b8b07ce) (w 0x29d2008c257000a 0x106c3d28927092e 0xfa044c64d08b6 0x1fec14582c900ce)) (q (w 0xd2c3e088d70ebe 0x193456b82570ea6 0x1f0c45d80171026 0x1430d85fd0c8a) (w 0x443ff8089100e 0x95c3a98ad70696 0x235c031804f0c9a 0x1d0c39787251176))) (q (q (w 0x19143e687c30f82 0xac2c885fd005e 0x204c014861b09fe 0x460028805002e) (w 0xaa027c4ad06e9 0x1ffc31e84d500f6 0x1d0c0088725015a 0x186c2fe86450f9a)) (q (w 0x204c017802909fe 0x18e4028005002e 0x5c408c8069099d 0x3ac4ff87f902c6) (w 0x14943fd8059023e 0x20240f1828b058e 0xc438d85350326 0xb140cb8051033e)))) (q (q (q (w 0x18c408864d0ea6 0x1c9445d80ad0ffe 0x19143e687c30e86 0x440c5802f04a6) (w 0x17f440280171026 0xa430d84ff0056 0x4600283fd000a 0x17f429c8aaf0b35)) (q (w 0x1ec43e18787000a 0xe5c0e740298f92 0x1ba42cd859d0e2e 0xf5c005402b8a8e) (w 0xecc54c402f82a2 0xcf2028c51f00a6 0x166244848312e2 0x1e4648808d0679))) (q (q (w 0xcf2031c97316d6 0x297c24484830072 0x11e40f081408073 0x1dc03983a517ba) (w 0x13cc43582170d72 0xd8c01740678782 0x1f5400540698962 0x1a4591893480e7)) (q (w 0xda2034c51f0962 0xdcc0de868f0b92 0x15bc17e4077850a 0x23e28f803880f7) (w 0x23ba02cc059012d 0x12ec52d40a78842 0x10c06e833c815b 0x10fc0da8b830066)))))) (q (q (q (q (q (w 0x268c2a08a6a8067 0x14dc28082b88087 0x23fc4e540b3800a 0x2ff445d88d7137a) (w 0x2cc432287c30f82 0x18642fe856509f6 0x1f205bc64d000a 0xb5426940b9827e)) (q (w 0x17f404c83d1090a 0x30629b8787000a 0x8c23882dd0679 0xce09b80328047) (w 0x7c58b8ac315b9 0x3440140c58a62 0xaa404440c78022 0x1f343e0874311ae))) (q (q (w 0x1d4c322804f0842 0xe44058c8b095a 0x17f4025805b003e 0x200c40685310c32) (w 0x204c32686650022 0x31c4038005002e 0xe464586448097 0x204c30c85fd003e)) (q (w 0x200c2988005002e 0x1f644a380898022 0x5c40987f912d6 0x21402340c9800a) (w 0x1c943c7802d0f6e 0x1f0425684ef0e5e 0x2244058c8b0f9a 0x79402d801f0072)))) (q (q (q (w 0x32407182250ffe 0x203429886190bfa 0x204c32680111006 0x31c4038005002e) (w 0x2d2042c04b1002 0x200c11287ff03ca 0x1400b88130022 0xa2205ac7fb100e)) (q (w 0x22ec3c788d70a2a 0x1f0c3e085410522 0x191402782c5115a 0x17f405a880b1916) (w 0x1fec22f864d0c32 0x1400b8813100e 0x44401801f00b6 0x12c40080c7101a))) (q (q (w 0xe7c010404b810a 0x15042d882890752 0x2b3433685630a6a 0x1c4c22d874f014e) (w 0x22ec3c788d7021a 0x1f0c3e082b1095a 0x2243ff880b1916 0x18642fe82250072)) (q (w 0x5c409864d0a62 0x93c1308005100a 0x16c12b880103be 0x860088803003e) (w 0x2d46458bf30e41 0x44401801f1002 0x204c40387fb08be 0x840028805002e))))) (q (q (q (q (w 0x31c0258257100e 0x2cb2010c80d100a 0x2edc01c87ff1916 0x204c30c85fd003e) (w 0x444018531002e 0x9c3fd81fd000a 0x201c00280171026 0x204c01387fb00c6)) (q (w 0x444018005002e 0x8406388071022 0x30f2013c805101a 0x3643688003028a) (w 0x27404d802d12d2 0x13bc39787250f1e 0x1f343e087c9095a 0xe4044880b1916))) (q (q (w 0x18642fe805b003e 0x1440280171026 0x79400888030a62 0x1ffc40687f9020e) (w 0xe0138801044a 0x157c14e855100dd 0x25cc09a833d05a6 0x5c001893b04e2)) (q (w 0x200c2988005100a 0x200435d81df0022 0x20340108811004e 0x157c64d80cc8007) (w 0x44401860d1356 0x42c278404b8782 0x235c0ad815d12d2 0x84404e809b0e4a)))) (q (q (q (w 0x191427787cd0f82 0x7c025880b1916 0x200c2fe87f900b6 0xa5422f86190022) (w 0x13e00280171026 0xc4434685810679 0x24ec35d860d0892 0xc3fd804f00c7)) (q (w 0x77c11286bb0ffe 0x200c29880271002 0x31c40388110022 0xe402880d0042) (w 0x56453c807b1419 0x1b4403f804902fa 0x1ba438681430e9a 0xb415780d901ca))) (q (q (w 0x12b439787250f1e 0x322c3e687c10f92 0x17f401c80891016 0x1440280171026) (w 0x77c00888030a62 0x97c12681e51012 0x914401880d0cf6 0x95440082250ffe)) (q (w 0x8440880030ff2 0x2c438640278022 0x1c940ad828d055e 0x19143e682110e5e) (w 0xa54025880b1916 0x79401387fb08be 0x1aec33d87ff1012 0x97c40081df044a)))))))) (q (q (q (q (q (q (q (w 0x17f43fc824d04aa 0x204c30c80111006 0x201c4088005002e 0x20144068021018e) (w 0x112013c003048a 0xcf432c84390b4e 0x124494832b073e 0x15c30680791922)) (q (w 0x204400888030a62 0x77c0314045848a 0xc01380451002 0x203429880211022) (w 0xe40280111006 0x1914010c03913e5 0x1f6440489470a56 0x200c2fe896b0166))) (q (q (w 0x5c40986190022 0xc2c88005100a 0x9b43da800a804f 0x326c1718aab0912) (w 0xf045d083d5086a 0x13cc01040398c1a 0xe404c84ef0043 0x204402b8bb70ffe)) (q (w 0x200c0638807004e 0x164400288050022 0x12013c7f90006 0x201400888030042) (w 0x200a010c0030b22 0x852022c011011e 0xb641b0845b1936 0xabc256802905f2)))) (q (q (q (w 0x1e1c3e687250c1a 0x1f0446b878f0f86 0x1430c85fd0c8a 0x14d41a640298aca) (w 0x1f5c1c684230026 0x2024015814b001e 0x1bec3a3874d0052 0x159406c86d50dd2)) (q (w 0x8fc0a180451016 0x1cbc392878f0f62 0x1f343e187c10f92 0x2640f280210c8a) (w 0x15c5db80390ffe 0x186400888030bfa 0x1440280171026 0x19440388110006))) (q (q (w 0x93412a825f1002 0x1fe4013824504c6 0x200c0068804801f 0x27ec48040138022) (w 0x3c3fd8013100e 0x1fe400280171026 0x25043224021900a 0x1d7445b8bcf0f82)) (q (w 0x17f40578223051a 0xa5430c80111006 0x1400b88130ffe 0x27cc1a340278ff6) (w 0x1ffc01389ab1016 0x164400888030042 0x204c00787fb0006 0x3e0028805002e))))) (q (q (q (q (w 0x147c26083050159 0x175c48a402188f2 0x120c49e8935067a 0x16404b8a3b0912) (w 0x200c402800f0782 0x2b4448140278022 0x158c32287c111ae 0x5a43de84eb1282)) (q (w 0x164430c85fd0ffe 0x1fec00988070006 0x1400b8813004e 0x200c40283050a3e) (w 0x1cac4c140298022 0x14442b18159147e 0xa54002861913ce 0x56462c8a3e8057))) (q (q (w 0x19143e0821111ae 0xa414a802b1282 0x200c2fe851f060a 0xc2c886190022) (w 0x1fec009880708be 0x201400b8813004e 0xc9c3ff4029800a 0x2dc1748811052a)) (q (w 0x117c014880b13e6 0x200c2fe8013100e 0x201400b88130022 0x3c0018591000a) (w 0x2fa001c0270ff6 0x28643b9400f83ea 0x4e2988049174e 0x18ec0b48031001d)))) (q (q (q (w 0x257c33a833c801f 0x47c3f786a700a6 0x1a14298811701a6 0x4c00787ff0762) (w 0x6440880111006 0x1d2007c0050006 0x28c0194027983a 0x9c400800f0ff2)) (q (w 0x4c00c8531020e 0x200c403800307b6 0x55c0dc400f8022 0x3fc3f7806100a6) (w 0x24408f812703ae 0x95c0618add019e 0x200451a821d0516 0x18ec0b4803103ea))) (q (q (w 0x119c3e387ff044a 0x1c004800f0ff6 0x200c403801f0026 0x1430e83db0022) (w 0xc00c88110c9a 0x1e001800507f6 0xebc0f0893f0281 0x145c0098ac3067a)) (q (w 0x17c435683cd0a1e 0x1ac004c01f0a62 0x1400c80071026 0x1e00888030006) (w 0xa2401b80eb14e9 0x3e00285fd083e 0xcc01280991815 0x150400787f9012a)))))) (q (q (q (q (q (w 0xb444c48ad70ff6 0x89440089c704ae 0x1c943a180111006 0x235c3c788bb0f9a) (w 0x1f0c3c382a30f82 0x12b430e85fd0c8a 0x3e00280870c9a 0x200412b83e7008d)) (q (w 0x7944f4802d004e 0x19340f4800f0ffe 0x16c25680870156 0x22ec3e687250e5e) (w 0x1f0446b878f0f86 0xf6c40382730c8a 0x18742fe80111006 0x2b0c011400f800a))) (q (q (w 0x7c0078813018a 0x1440383b10156 0x200c298800307b6 0xfec003880b0022) (w 0x1ca003c0050006 0x10cc30883630cc6 0x12c437b8bbf02a2 0x240a007c63b0a3e)) (q (w 0x250429b82c504ae 0x17f4342800f1012 0xc043820d0156 0x200c003880d000a) (w 0x1a4152400f8022 0x5a428f809f15ba 0xb3200cc0111006 0x14dc32287c30182)))) (q (q (q (w 0x2b7400c88091282 0x204c112809f1002 0x17f428f8169001e 0x200c003880d0c3a) (w 0xc00280870022 0x121404c82cc801f 0x12200cc2570a6e 0x2a3404c832d16fe)) (q (w 0x2024170843305ee 0x200c003880d0032 0x19143e180870022 0x14001861d0bfa) (w 0x3c4f98901003f 0x2402011c005000e 0x8c29588090032 0x3c4f986450f86))) (q (q (w 0x1c406861d0bfa 0x1404380111006 0xbc152400f8006 0x684546843b13fa) (w 0x12c417084330c22 0x147c00280030156 0x28ea011c0111006 0x1fec2b1803305ca)) (q (w 0x1f440989e90466 0x20043fc88d7027e 0x191400f82630f82 0x20244a0853701e6) (w 0x18742fe851f0046 0x444018007101a 0x1ffc0018005010e 0x2ff40804023801e))))) (q (q (q (q (w 0x2f342b38a6901b2 0x21c598864d0aca 0x1f3439787c903ca 0x19143e088d70f1e) (w 0x96002861d0bfa 0x3cc20c82a51011 0x4fc3fc8263057a 0x187400f880100fa)) (q (w 0x204c04380111006 0x202c00289f3004a 0x201c00787ff0046 0x7e0018007101a) (w 0x98c40080b90ff1 0x14ac40480f30032 0x1f0c0128813003e 0x8c40589f30c8a))) (q (q (w 0x201c043800f0ffe 0x187400888030bfa 0x1c40680050006 0xe002800307f6) (w 0xcf2002cb6b0071 0x7ba003c1ed0226 0xc340df81890006 0x12c40a9840d06f6)) (q (w 0x3e00186130c72 0x152008c003040d 0xb84045852b060e 0x43c00e40198006) (w 0x2ac40280191006 0x1f440578364803f 0x8e2b282850f82 0x1e4c2dc8a9709ad)))) (q (q (q (w 0x16f43f687e70e5e 0x1594011864516e2 0xa141e386391016 0x217c40082e701be) (w 0x1040dd8bad087a 0x204c30c83c1003a 0x20340558805002e 0x200c00f81770006)) (q (w 0x204405588050032 0x88200fc0030786 0xc10c40258006 0x7c014c80f004f) (w 0xae00c8278803f 0x1fd43fc80830035 0x203c403880b04e6 0xc402801f001e))) (q (q (w 0x22ec46b85ce801f 0x1f0c3e0825d0e86 0x1fd432287f90f9a 0x3c403880d02ee) (w 0x189440082850056 0x201440785f90032 0x3e0088003003e 0x14ac2198a8d02a9)) (q (w 0x663df800305c2 0x3c40783fb100e 0x204c00b81b6801f 0x201400c880f001e) (w 0x203c0078813002e 0x6601287fe801f 0x23449a400f801e 0xc1e082970142))))))) (q (q (q (q (q (q (w 0xc10c800e803f 0xae00180a8801f 0x822016c0030149 0xc0a4402f8006) (w 0xde001860e8063 0x1e2a01cc0030c29 0xc43640418006 0x11e001886e808b)) (q (w 0x1fd2025c003107d 0xc45e404f8006 0x156001885e80a7 0x5ba001c003052d) (w 0x22b453d824b04b6 0xa1459840578a16 0x24c41e0880480b3 0xe3c0e8405b8056))) (q (q (w 0x15bc3988717006a 0x1dc38886e9129e 0x1e3c46b877f02b6 0x1f2c108818f0492) (w 0x1db422f894b0f82 0xa1400e85fb017a 0x202464587fb0ff2 0x16c02687ff101e)) (q (w 0x104007862109aa 0x1864312884e806b 0x124017816a809b 0xe402983d30016) (w 0x258c0b98a9a805f 0x7140178c9b073e 0x2bc54887390e3e 0xd440586391216)))) (q (q (q (w 0x7422f87ff0782 0x200413b8531008e 0x1c7a00ec80f0ff6 0x1d0c00189351192) (w 0x263c3f68c8b0ff2 0x1b1432688b9115a 0x117c13b801d1022 0x20243fd82850bf6)) (q (w 0x1a143ff8801101e 0x2caa001c00f0782 0xc406401d8bfe 0x7a001c807100a) (w 0x2a00fc27700f2 0x1fe2017c0471232 0xa144c7880d003e 0x3c408864d144a))) (q (q (w 0xbc1368a4a803f 0x145b5802d00aa 0x203c3ff801f04ee 0x201c0018801100a) (w 0x2bc5604003804a 0x8c40589ab14be 0x250405e87c104ee 0x1ffc00788090b22)) (q (w 0x201c402880f0006 0x246a001c0251002 0x440014005835e 0xe013827d004e) (w 0x3c404801d0ff1 0x7e043880e803b 0x2022001c003100d 0xac019402d801e))))) (q (q (q (q (w 0x34033836c805f 0x1ae4038805f074a 0x17ec406800f0576 0x13dc2fd8042806b) (w 0x6bc47480808087 0xc249808308c6 0x19143e188bb115a 0x13c40240478c32)) (q (w 0x6c02fc7f900b7 0x1e1c45d8043008e 0x191453d87c30ade 0xc24984f70562) (w 0x193414285fb0c32 0x3408e850a8037 0x16c3fc825d100a 0xa1401a88110036))) (q (q (w 0xc0168619041a 0x249a006c019001e 0xdac23180570086 0x1db453d88ad14ba) (w 0x1f0446b87870516 0xa9c3e6874314ea 0x17ec32287c31176 0x66016864d0c32)) (q (w 0x84c02181eb007d 0x1cbc00c81090366 0x22ec15387870f9a 0x2d24142864d0f86) (w 0x17ec32287c111ae 0x203a00cc619005a 0x34402880d0666 0x13c3fc400d8006)))) (q (q (q (w 0xc2a082b7084e 0x34020401b8bf6 0xd6027881a801b 0x275c02a80bb0089) (w 0xe423c80d514b6 0x12c430403f8782 0xc01787be8087 0xa24073828e805f)) (q (w 0x97421389490a16 0x1c6c01787f9003a 0x1d0c45d878f11ae 0x1f0c3e087fb08c2) (w 0x191400c88ad0f9a 0xa1401685fb0c46 0x193402080250ffe 0x2842006c00d010e))) (q (q (w 0x2b7451a830102e6 0x474645801300a6 0x360078003001a 0xf6c41589c70125) (w 0x9c006880e8027 0x144405400d901a 0x19144a680230fde 0x203c3ff85010bf6)) (q (w 0x3400188051012 0xa00cc00f009a 0x3c036401d80be 0x85419f8004805f) (w 0x22ac3d382d505da 0x3c01b8003087a 0x7243c388d70e26 0x1f0412282590492)))))) (q (q (q (q (q (w 0x1bbc4fc87990f86 0x202440785010bf6 0x48c0068003005e 0x7402687ff001e) (w 0x1fec002c8110032 0x8c010880a8033 0x202440785010dde 0x1340068003100a)) (q (w 0xf200ec00f0032 0x282401d8a770de2 0xc249856505d2 0x235c3e18787050a) (w 0x19143e487b10f82 0x8600685010bf6 0x200c010803f1015 0x740178809101e))) (q (q (w 0x14408804d0006 0x163ff800f0032 0x15ac125825b0edd 0xb1400d88ad0ada) (w 0x14dc28082b70466 0x2014404880f0bf6 0x3400287ff050a 0x160138025001e)) (q (w 0x204400181bb1001 0xc200cc0051206 0xd200dc6d50df6 0x216c472864504a2) (w 0x3400285910006 0x3c00c85f90c32 0x1402140198022 0x215a00cc0190022)))) (q (q (q (w 0x1600c80050022 0x2f8c4c04011810e 0x12f400d85d10002 0x1e1c45d89a314da) (w 0x1f0c2b68bf70e5e 0x22b4125825b0f9a 0xadc162864514f6 0x1431185370a02)) (q (w 0x3402c85f90c9a 0x601682850022 0x282c3f88139000d 0x4c01981371086) (w 0x286c46b87b10056 0x1f043e48419048a 0x263432282b7058a 0xc00088491442))) (q (q (w 0x1b0c2fc80050c46 0x199400685910576 0x3c34286410022 0x60148041004a) (w 0xa440280171025 0x1600f80038002 0xb5451486e51019 0xcf421f83d11026)) (q (w 0xfec1f18971100e 0x14000802b0072 0x2f9c37787c30f0e 0xc01684f709aa) (w 0x1e00183fd1006 0x3614180830ff1 0x5432784270e15 0x9bc58887bb0ce6))))) (q (q (q (w 0x3142e1880d0a6e 0x1fec3fc847f04ba 0x17fc332800d1026 0x1e3c3e188bb0f0e) (w 0xff427b86ef0f82 0xff44018001001e 0x1400383fb100e 0xb426a800317ce)) (q (w 0x1601280290ffe 0x2a000c0011025 0x25c43f480490ad2 0x147c01580f707c6) (w 0x201c01c880b0ff2 0x1fba003c00507f6 0x1f3402e8743166a 0x25042e1864505aa))) (q (q (w 0xfec4038009101a 0x2044003825d144a 0x14405851f0156 0xc00b8bed001e) (w 0x1efc00140018002 0x9c01280290002 0x82 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h44 h64 h76 h92 h106
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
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
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u84 := (R (R (R Z3922 u12 12) u20 20) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have good : Claims4 f s2718336 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3925 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1311 u28 28),(R u44 (R Z2244 u42 42) 44),(R u57 Z2953 57)⟩,⟨⟨(R u1 Z408 1),Z4132,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1558,Z2420,Z3209⟩,⟨Z720,Z1797,Z2658,Z3495⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2009,Z2842,Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3953,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u92 (R u84 Z1422 84) 92),Z2343,(R u57 Z3010 57)⟩,⟨⟨Z491,Z4163,Z491,Z491⟩,Z1586,(R Z2483 u108 108),Z3291⟩,⟨Z779,Z1857,Z2684,Z3568⟩,⟨(R u85 Z1109 85),Z2044,(R Z2885 u64 64),Z3817⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4050,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1493 85),Z2369,Z3052⟩,⟨Z551,(R (R Z1628 u28 28) u64 64),Z2565,Z3310⟩,⟨(R Z824 u76 76),(R u37 Z1906 37),Z2770,Z3618⟩,⟨(R u85 Z1170 85),(R u121 (R u106 Z2093 106) 121),(R u57 Z2919 57),Z3858⟩⟩,⟨⟨⟨Z287,Z4076,Z287,Z287⟩,Z1518,Z2394,(R u121 Z3150 121)⟩,⟨(R Z665 u69 69),(R u106 Z1752 106),Z2630,Z3337⟩,⟨(R (R Z959 u17 17) u20 20),Z1958,(R Z2804 u117 117),Z3690⟩,⟨(R u84 Z1227 84),(R u44 Z2179 44),(R u121 Z2935 121),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3932 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u92 Z1328 92),(R u37 Z2287 37),(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R u65 Z434 65),Z4139,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1562,Z2426,(R Z3232 u64 64)⟩,⟨Z731,Z1801,(R Z2672 u20 20),Z3517⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2022,(R Z2854 u117 117),Z3778⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3960,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u92 (R u84 Z1431 84) 92),(R Z2351 u42 42),(R u57 Z3014 57)⟩,⟨⟨(R u106 Z504 106),Z4167,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1591,(R Z2487 u108 108),Z3295⟩,⟨Z786,(R Z1868 u108 108),(R u84 Z2688 84),Z3574⟩,⟨(R u21 Z1130 21),Z2049,Z2901,Z3823⟩⟩,⟨⟨⟨Z174,Z4057,Z174,Z174⟩,Z1503,(R u106 Z2374 106),(R Z3099 u108 108)⟩,⟨Z557,(R u92 Z1637 92),Z2586,Z3316⟩,⟨(R (R Z904 u17 17) u20 20),(R u37 Z1911 37),Z2790,Z3639⟩,⟨Z1191,(R u121 Z2106 121),(R u57 Z2923 57),Z3862⟩⟩,⟨⟨⟨Z333,Z4105,Z333,Z333⟩,Z1533,Z2402,Z3175⟩,⟨Z678,(R u106 Z1756 106),Z2642,Z3410⟩,⟨(R u84 Z971 84),(R u37 Z1969 37),Z2813,Z3725⟩,⟨(R u57 Z1245 57),Z2214,(R u121 Z2939 121),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z3938 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1363 u28 28),(R u101 Z2316 101),(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u65 Z443 65),Z4145,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1569,Z2434,(R Z3236 u64 64)⟩,⟨Z748,(R Z1813 u97 97),Z2676,Z3524⟩,⟨(R u21 Z1079 21),Z2028,Z2859,Z3786⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3972,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1447,Z2358,(R u121 Z3028 121)⟩,⟨Z524,Z1597,(R u121 Z2516 121),Z3300⟩,⟨Z797,(R u37 Z1875 37),(R u84 Z2692 84),Z3591⟩,⟨(R u21 Z1141 21),Z2054,Z2908,Z3829⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4063,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1510,Z2383,(R u57 Z3112 57)⟩,⟨Z618,(R u92 Z1651 92),Z2591,Z3321⟩,⟨(R u84 Z925 84),(R u101 Z1933 101),Z2794,Z3661⟩,⟨(R Z1205 u20 20),(R (R u106 Z2165 106) u108 108),(R u57 Z2927 57),Z3868⟩⟩,⟨⟨⟨Z377,Z4112,Z377,Z377⟩,Z1542,Z2411,(R Z3181 u64 64)⟩,⟨Z690,Z1771,Z2646,Z3427⟩,⟨(R u92 (R u84 Z1017 84) 92),(R u101 Z1986 101),Z2824,Z3742⟩,⟨(R u121 Z1271 121),(R Z2219 u108 108),(R u121 Z2943 121),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3945,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u92 Z1372 92),Z2329,(R u57 Z3000 57)⟩,⟨⟨Z459,Z4151,Z459,Z459⟩,Z1577,(R u44 Z2442 44),Z3260⟩,⟨Z773,Z1818,(R u84 Z2680 84),Z3551⟩,⟨(R u21 Z1085 21),Z2032,Z2872,Z3793⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3978,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1470,Z2365,(R u121 Z3039 121)⟩,⟨Z531,Z1603,Z2554,Z3304⟩,⟨Z812,(R u101 Z1891 101),Z2765,Z3614⟩,⟨(R u21 Z1145 21),Z2060,(R u57 Z2914 57),Z3835⟩⟩,⟨⟨⟨Z262,Z4070,Z262,Z262⟩,Z1514,Z2389,(R u121 Z3137 121)⟩,⟨Z645,(R (R Z1734 u33 33) u42 42),Z2616,Z3327⟩,⟨Z936,(R u101 Z1938 101),Z2799,Z3668⟩,⟨(R u84 Z1220 84),(R (R u106 Z2169 106) u108 108),(R u121 Z2931 121),Z3876⟩⟩,⟨⟨⟨Z403,Z4126,Z403,Z403⟩,Z1548,Z2415,Z3205⟩,⟨Z708,Z1783,Z2650,Z3467⟩,⟨(R u92 (R u84 Z1033 84) 92),(R u101 Z1996 101),Z2838,Z3754⟩,⟨Z1288,(R u44 Z2228 44),(R u57 Z2947 57),(R (R Z3918 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z3928 u12 12) u76 76),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z1312 u28 28),(R u44 (R (R Z2247 u12 12) u42 42) 44),(R u57 Z2955 57)⟩,⟨⟨(R u1 Z411 1),Z4133,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1559,Z2421,Z3210⟩,⟨Z721,Z1798,Z2659,Z3500⟩,⟨(R u85 Z1060 85),Z2011,Z2849,Z3769⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3954,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u92 Z1424 92),Z2344,(R u57 Z3011 57)⟩,⟨⟨(R u106 Z492 106),Z4164,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1587,(R Z2484 u108 108),Z3292⟩,⟨Z780,(R Z1865 u108 108),Z2685,Z3569⟩,⟨(R u85 Z1111 85),Z2045,Z2893,Z3818⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4053,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1496,Z2371,(R u44 Z3060 44)⟩,⟨Z554,(R (R Z1629 u28 28) u64 64),Z2566,Z3312⟩,⟨Z883,(R u37 Z1907 37),Z2771,Z3619⟩,⟨(R u85 Z1171 85),(R u121 (R u106 Z2096 106) 121),(R u57 Z2920 57),Z3859⟩⟩,⟨⟨⟨Z288,Z4077,Z288,Z288⟩,Z1519,Z2398,(R Z3155 u117 117)⟩,⟨Z671,(R u106 Z1753 106),Z2636,Z3339⟩,⟨(R u84 Z967 84),(R u37 Z1959 37),Z2806,Z3703⟩,⟨Z1235,Z2183,(R u121 Z2936 121),Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z3933 u12 12) u76 76),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1339,(R u101 Z2304 101),(R u121 Z2977 121)⟩,⟨⟨(R u65 Z437 65),Z4140,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1563,Z2427,(R Z3233 u64 64)⟩,⟨Z740,Z1808,(R Z2673 u20 20),Z3519⟩,⟨Z1076,Z2023,(R Z2855 u117 117),Z3780⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3965,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u92 (R u84 Z1435 84) 92),(R Z2352 u42 42),(R u57 Z3015 57)⟩,⟨(R u106 Z505 106),Z1592,Z2488,Z3296⟩,⟨Z787,(R Z1869 u108 108),(R u84 Z2689 84),Z3575⟩,⟨(R u21 Z1131 21),Z2050,Z2903,Z3825⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4058,(R u84 Z177 84),(R u84 Z177 84)⟩,Z1504,Z2375,Z3105⟩,⟨Z558,(R u92 Z1638 92),Z2588,Z3317⟩,⟨(R (R Z906 u17 17) u20 20),(R u37 Z1913 37),Z2791,Z3642⟩,⟨Z1197,(R u121 Z2109 121),(R u57 Z2924 57),Z3863⟩⟩,⟨⟨⟨Z343,Z4106,Z343,Z343⟩,Z1536,Z2404,Z3178⟩,⟨Z684,(R u106 Z1758 106),Z2643,Z3412⟩,⟨(R u84 Z972 84),(R u37 Z1972 37),Z2814,Z3726⟩,⟨(R u57 Z1248 57),Z2215,(R u121 Z2940 121),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z3939 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1364 u28 28),(R u101 Z2317 101),(R u121 Z2981 121)⟩,⟨⟨(R u65 Z446 65),Z4146,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1571,Z2435,Z3257⟩,⟨Z751,(R Z1814 u97 97),(R u84 Z2677 84),Z3525⟩,⟨(R u21 Z1080 21),Z2029,Z2863,Z3787⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3973,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1449 21),Z2359,(R u121 Z3036 121)⟩,⟨Z528,Z1598,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3301⟩,⟨Z805,(R u37 Z1879 37),(R u84 Z2693 84),Z3596⟩,⟨(R u21 Z1142 21),Z2055,Z2909,Z3830⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4064,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1511,Z2385,(R u57 Z3117 57)⟩,⟨Z621,Z1656,Z2593,Z3322⟩,⟨Z927,(R u101 Z1934 101),Z2795,Z3663⟩,⟨(R u84 Z1214 84),(R (R u106 Z2166 106) u108 108),(R u57 Z2928 57),Z3873⟩⟩,⟨⟨⟨Z400,Z4113,Z400,Z400⟩,Z1544,Z2412,(R Z3182 u64 64)⟩,⟨Z694,Z1773,Z2647,Z3441⟩,⟨(R u92 (R u84 Z1023 84) 92),(R u101 Z1987 101),Z2826,Z3747⟩,⟨(R u121 Z1274 121),(R Z2220 u108 108),(R u121 Z2944 121),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3946,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u92 Z1373 92),Z2332,(R u57 Z3001 57)⟩,⟨⟨Z465,Z4152,Z465,Z465⟩,Z1579,(R u44 Z2448 44),Z3261⟩,⟨Z775,Z1845,Z2681,Z3563⟩,⟨(R u85 Z1104 85),Z2033,(R Z2880 u64 64),Z3797⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3979,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1475 85),(R u106 Z2366 106),(R u121 Z3040 121)⟩,⟨Z532,Z1606,Z2560,Z3305⟩,⟨Z813,(R u101 Z1895 101),Z2766,Z3615⟩,⟨Z1154,Z2064,(R u57 Z2915 57),Z3837⟩⟩,⟨⟨⟨Z284,Z4071,Z284,Z284⟩,Z1515,Z2390,(R u121 Z3138 121)⟩,⟨Z647,(R Z1735 u33 33),Z2618,Z3328⟩,⟨Z954,(R u101 Z1939 101),(R Z2801 u117 117),Z3670⟩,⟨(R u84 Z1221 84),Z2170,(R u121 Z2932 121),Z3877⟩⟩,⟨⟨⟨Z404,Z4129,Z404,Z404⟩,Z1553,Z2416,Z3206⟩,⟨Z709,Z1785,Z2652,Z3488⟩,⟨(R u92 (R u84 Z1035 84) 92),(R u101 Z1997 101),Z2839,Z3756⟩,⟨Z1305,(R u44 Z2229 44),(R u57 Z2948 57),(R (R Z3919 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3930 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1314 u28 28),Z2276,(R u121 Z2973 121)⟩,⟨⟨(R u1 Z415 1),Z4134,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1560,Z2424,Z3211⟩,⟨Z723,Z1799,Z2661,Z3501⟩,⟨(R u85 Z1062 85),Z2017,Z2850,Z3775⟩⟩,⟨⟨⟨Z88,Z3957,Z88,Z88⟩,(R u92 (R u84 Z1425 84) 92),Z2345,(R u57 Z3012 57)⟩,⟨⟨(R u106 Z495 106),Z4165,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1588,Z2485,Z3293⟩,⟨Z781,(R Z1866 u108 108),(R u84 Z2686 84),Z3570⟩,⟨(R u85 Z1112 85),Z2046,Z2896,Z3820⟩⟩,⟨⟨⟨Z139,Z4055,Z139,Z139⟩,Z1500,(R u106 Z2372 106),(R (R Z3074 u28 28) u64 64)⟩,⟨Z555,(R (R Z1631 u28 28) u64 64),Z2567,Z3313⟩,⟨Z901,(R u37 Z1908 37),(R Z2776 u53 53),Z3620⟩,⟨Z1182,(R u121 (R u106 Z2100 106) 121),(R u57 Z2921 57),Z3860⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4078,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1520,Z2399,Z3158⟩,⟨Z672,Z1754,Z2639,Z3341⟩,⟨(R u84 Z968 84),(R u37 Z1960 37),Z2811,Z3716⟩,⟨(R u57 Z1239 57),Z2188,(R u121 Z2937 121),Z3882⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3936 u12 12) u76 76),Z35,Z35⟩,Z1341,(R u101 Z2310 101),(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u65 Z440 65),Z4141,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1565,Z2428,(R Z3234 u64 64)⟩,⟨Z746,Z1809,Z2674,Z3521⟩,⟨(R u21 Z1077 21),Z2025,(R Z2856 u117 117),Z3783⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3966,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u92 (R u84 Z1438 84) 92),(R Z2355 u42 42),(R u121 Z3026 121)⟩,⟨(R Z506 u76 76),Z1595,(R u57 Z2490 57),Z3298⟩,⟨Z791,(R Z1870 u108 108),Z2690,Z3578⟩,⟨(R u21 Z1133 21),Z2051,Z2906,Z3826⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4061,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1506,Z2379,(R u57 Z3106 57)⟩,⟨(R Z559 u76 76),(R u92 Z1639 92),Z2589,Z3318⟩,⟨(R u84 Z922 84),Z1931,Z2792,Z3644⟩,⟨Z1202,(R u106 Z2161 106),(R u57 Z2925 57),Z3864⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4107,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1539,Z2406,(R Z3179 u64 64)⟩,⟨Z687,(R Z1761 u97 97),Z2644,Z3418⟩,⟨Z980,(R u37 Z1974 37),Z2815,Z3727⟩,⟨(R u57 Z1251 57),(R Z2217 u108 108),(R u121 Z2941 121),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3940,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1365 u28 28),(R u101 Z2322 101),(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u65 Z449 65),Z4147,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1572,(R u44 Z2436 44),Z3258⟩,⟨Z756,(R Z1815 u97 97),Z2678,Z3540⟩,⟨(R u21 Z1081 21),Z2030,Z2865,Z3789⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3974,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1452 21),(R u106 Z2361 106),(R u121 Z3037 121)⟩,⟨Z529,Z1599,Z2541,Z3302⟩,⟨Z806,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2753,Z3610⟩,⟨(R u21 Z1143 21),Z2057,Z2910,Z3832⟩⟩,⟨⟨⟨Z258,Z4067,Z258,Z258⟩,Z1512,Z2387,(R u57 Z3118 57)⟩,⟨Z622,Z1712,Z2594,Z3323⟩,⟨Z929,(R u101 Z1936 101),Z2796,Z3665⟩,⟨(R u84 Z1215 84),(R (R u106 Z2167 106) u108 108),(R u57 Z2929 57),Z3874⟩⟩,⟨⟨⟨Z401,Z4124,Z401,Z401⟩,Z1546,Z2413,(R Z3184 u64 64)⟩,⟨Z697,Z1775,Z2648,Z3456⟩,⟨(R u92 (R u84 Z1029 84) 92),(R u101 Z1988 101),(R Z2829 u53 53),Z3749⟩,⟨(R u121 Z1277 121),(R Z2221 u108 108),(R u121 Z2945 121),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3949,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1393,Z2333,(R u57 Z3002 57)⟩,⟨⟨Z476,Z4153,Z476,Z476⟩,Z1582,(R Z2459 u64 64),Z3262⟩,⟨Z776,Z1851,(R u84 Z2682 84),Z3564⟩,⟨(R u85 Z1106 85),Z2042,(R Z2881 u64 64),Z3810⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3980,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1481 85),(R u106 Z2367 106),(R u121 Z3041 121)⟩,⟨(R Z534 u12 12),Z1608,Z2562,Z3306⟩,⟨Z818,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2767,Z3616⟩,⟨(R u85 Z1159 85),(R u57 Z2080 57),(R u57 Z2916 57),Z3841⟩⟩,⟨⟨⟨Z285,Z4072,Z285,Z285⟩,Z1516,Z2391,(R u121 Z3143 121)⟩,⟨Z648,(R u106 Z1749 106),Z2619,Z3331⟩,⟨Z956,(R u101 Z1941 101),(R Z2802 u117 117),Z3672⟩,⟨Z1223,(R u44 Z2175 44),(R u121 Z2933 121),Z3878⟩⟩,⟨⟨⟨Z405,Z4130,Z405,Z405⟩,Z1554,Z2417,Z3207⟩,⟨Z712,(R Z1787 u33 33),Z2653,Z3489⟩,⟨(R u84 Z1038 84),(R u101 Z1998 101),Z2840,Z3759⟩,⟨(R Z1309 u28 28),(R u44 Z2231 44),(R u57 Z2950 57),(R (R Z3923 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3931 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u92 Z1317 92),(R u37 Z2278 37),(R u121 Z2974 121)⟩,⟨⟨Z429,Z4137,Z429,Z429⟩,Z1561,Z2425,Z3231⟩,⟨Z724,Z1800,Z2664,Z3505⟩,⟨(R u85 Z1066 85),Z2019,Z2852,Z3776⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3959,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u92 (R u84 Z1429 84) 92),Z2349,(R u57 Z3013 57)⟩,⟨⟨(R u106 Z503 106),Z4166,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1589,(R Z2486 u108 108),Z3294⟩,⟨Z785,Z1867,Z2687,Z3572⟩,⟨Z1129,Z2048,Z2899,Z3821⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4056,(R u84 Z173 84),(R u84 Z173 84)⟩,Z1501,(R u106 Z2373 106),(R u92 Z3085 92)⟩,⟨Z556,(R (R Z1632 u28 28) u64 64),Z2579,Z3314⟩,⟨Z903,(R u37 Z1910 37),(R Z2778 u53 53),Z3632⟩,⟨Z1190,(R u121 Z2102 121),(R u57 Z2922 57),Z3861⟩⟩,⟨⟨⟨Z331,Z4104,Z331,Z331⟩,Z1530,Z2401,Z3166⟩,⟨Z675,(R u106 Z1755 106),Z2641,Z3395⟩,⟨(R u84 Z969 84),(R u37 Z1961 37),Z2812,Z3722⟩,⟨(R u57 Z1242 57),Z2196,(R u121 Z2938 121),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z3937 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1362 u28 28),(R u101 Z2313 101),(R u121 Z2979 121)⟩,⟨⟨(R u65 Z441 65),Z4144,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1566,Z2432,(R Z3235 u64 64)⟩,⟨Z747,Z1811,Z2675,Z3522⟩,⟨(R u21 Z1078 21),Z2026,(R Z2858 u117 117),Z3784⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3969,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u92 (R Z1443 u76 76) 92),(R u106 Z2356 106),(R u121 Z3027 121)⟩,⟨Z512,Z1596,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3299⟩,⟨Z793,(R u37 Z1873 37),(R u84 Z2691 84),Z3579⟩,⟨(R u21 Z1140 21),Z2052,Z2907,Z3827⟩⟩,⟨⟨⟨Z180,Z4062,Z180,Z180⟩,Z1507,Z2382,(R u57 Z3111 57)⟩,⟨(R Z560 u76 76),(R u92 Z1644 92),Z2590,Z3319⟩,⟨(R u84 Z924 84),(R u101 Z1932 101),Z2793,Z3645⟩,⟨(R Z1203 u20 20),(R (R u106 Z2164 106) u108 108),(R u57 Z2926 57),Z3866⟩⟩,⟨⟨⟨Z369,Z4110,Z369,Z369⟩,Z1541,Z2409,(R Z3180 u64 64)⟩,⟨Z689,Z1765,Z2645,Z3424⟩,⟨Z982,(R u101 Z1985 101),Z2823,Z3729⟩,⟨(R u121 Z1268 121),(R Z2218 u108 108),(R u121 Z2942 121),(R (R Z3895 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3944,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1366 u28 28),Z2325,Z2999⟩,⟨⟨Z455,Z4150,Z455,Z455⟩,Z1573,Z2439,Z3259⟩,⟨Z757,(R Z1817 u97 97),Z2679,Z3546⟩,⟨(R u21 Z1083 21),Z2031,Z2866,Z3792⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3977,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1461 21),(R u106 Z2362 106),(R u121 Z3038 121)⟩,⟨Z530,Z1601,Z2548,Z3303⟩,⟨Z807,(R u101 Z1889 101),Z2764,Z3613⟩,⟨(R u21 Z1144 21),Z2058,Z2911,Z3833⟩⟩,⟨⟨⟨Z261,Z4069,Z261,Z261⟩,Z1513,Z2388,(R u121 Z3132 121)⟩,⟨(R Z643 u5 5),Z1724,Z2615,Z3325⟩,⟨(R Z934 u81 81),(R u101 Z1937 101),Z2797,Z3666⟩,⟨Z1217,(R u106 Z2168 106),(R u121 Z2930 121),Z3875⟩⟩,⟨⟨⟨Z402,Z4125,Z402,Z402⟩,Z1547,Z2414,Z3198⟩,⟨Z698,Z1782,Z2649,Z3460⟩,⟨(R u92 (R u84 Z1032 84) 92),(R u101 Z1995 101),Z2837,Z3752⟩,⟨(R Z1282 u81 81),Z2222,Z2946,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3951,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u92 Z1421 92),Z2339,(R u57 Z3003 57)⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4162,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,Z1583,(R Z2482 u108 108),Z3263⟩,⟨Z777,Z1856,(R u84 Z2683 84),Z3566⟩,⟨(R u85 Z1108 85),Z2043,(R Z2884 u64 64),Z3816⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4035,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1490 85),(R u106 Z2368 106),Z3050⟩,⟨Z550,Z1614,Z2563,Z3307⟩,⟨Z819,Z1905,Z2768,Z3617⟩,⟨(R u85 Z1166 85),(R (R Z2086 u33 33) u42 42),(R u57 Z2918 57),Z3854⟩⟩,⟨⟨⟨Z286,Z4075,Z286,Z286⟩,Z1517,Z2392,(R u121 Z3144 121)⟩,⟨Z651,Z1750,Z2626,Z3333⟩,⟨(R (R Z957 u17 17) u20 20),Z1957,(R Z2803 u117 117),Z3689⟩,⟨(R u84 Z1226 84),(R u44 Z2177 44),(R u121 Z2934 121),Z3879⟩⟩,⟨⟨⟨Z406,Z4131,Z406,Z406⟩,Z1557,Z2418,Z3208⟩,⟨Z719,Z1796,Z2655,Z3491⟩,⟨(R u21 Z1044 21),(R u101 Z2000 101),Z2841,Z3762⟩,⟨(R Z1310 u28 28),(R u44 Z2240 44),(R u57 Z2951 57),(R (R Z3924 u12 12) u76 76)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
