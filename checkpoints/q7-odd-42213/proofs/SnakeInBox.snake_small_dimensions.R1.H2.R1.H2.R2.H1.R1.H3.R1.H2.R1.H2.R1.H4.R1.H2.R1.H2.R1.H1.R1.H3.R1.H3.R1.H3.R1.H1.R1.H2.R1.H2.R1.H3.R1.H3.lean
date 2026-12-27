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
private def s2720983 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3293455) (lf 155653) (lf 155653)) (node (lf 11879653543) (lf 12885450816) (lf 11879653543) (lf 11879653543)) (lf 8486466154191170060422) (lf 132506789388457)) (node (node (lf 9887797121271134789636) (lf 3277139) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 62126769446957) (lf 131956697071716) (lf 62126769446957) (lf 62126769446957)) (lf 62128917192781) (lf 1974385)) (node (node (lf 3691241495) (lf 10939924496) (lf 3691241495) (lf 3691241495)) (lf 105565331554472) (lf 8255135771) (lf 16980582645)) (node (node (lf 2214830097) (lf 14362001443) (lf 2214830097) (lf 2214830097)) (lf 105015911309471) (lf 17248821457) (lf 2089087))) (node (node (node (lf 2483200005) (lf 3178789) (lf 2483200005) (lf 2483200005)) (node (lf 1433763) (lf 14362894422) (lf 1433763) (lf 1433763)) (lf 1044949476249747592) (lf 1958123)) (node (node (lf 783713206245908614) (lf 3342691) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8855301943827497320616) (lf 17046683755) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 123709085524113) (lf 141303419363505)) (node (node (lf 963857191810515078) (lf 11275567132) (lf 963857191810515078) (lf 963857191810515078)) (lf 68723839311931) (lf 2072801) (lf 8523800663)) (node (node (lf 123708011454621) (lf 16912769148) (lf 123708011454621) (lf 123708011454621)) (lf 1441187619047604256) (lf 130307497435301) (lf 9445881521099734106302))) (node (node (node (lf 2617319431) (lf 3424565) (lf 2617319431) (lf 2617319431)) (node (lf 12685025453) (lf 17046683715) (lf 12685025453) (lf 12685025453)) (lf 7315497029) (lf 132507057627309)) (node (node (lf 7674638256168252833928) (lf 3408241) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1482805) (lf 1728709) (lf 974947)) (node (node (lf 102815008792731) (lf 10603487262) (lf 102815008792731) (lf 102815008792731)) (lf 139101174472877) (lf 69825364451415) (lf 1693419988264583272)) (node (node (lf 55528894275589) (lf 16644374648) (lf 55528894275589) (lf 55528894275589)) (lf 1630403) (lf 128108608413863) (lf 141304224751841))) (node (node (node (lf 1140924423) (lf 3473729) (lf 1140924423) (lf 1140924423)) (node (lf 4228243471) (lf 15772336214) (lf 4228243471) (lf 4228243471)) (lf 5302181903) (lf 110620845065368920025317422)) (node (node (lf 3556941843) (lf 3375485) (lf 3556941843) (lf 3556941843)) (lf 12819292339) (lf 1108003719927611542) (lf 2023635)) (node (node (lf 88521357582479) (lf 136350046027806) (lf 88521357582479) (lf 88521357582479)) (lf 34638576148511) (lf 122610245099679) (lf 17114816731)) (node (node (lf 56628540137479) (lf 138550545711156) (lf 56628540137479) (lf 56628540137479)) (lf 1630279) (lf 66528037642341) (lf 3227907)))) (node (node (node (node (lf 1335429) (lf 3408153) (lf 1335429) (lf 1335429)) (node (lf 97318121808009) (lf 123158187999296) (lf 97318121808009) (lf 97318121808009)) (lf 4899528713) (lf 136905372803273)) (node (node (lf 918820095555379332) (lf 3539287) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 97318524493969) (lf 15435915366) (lf 97318524493969) (lf 97318524493969)) (lf 62128917192721) (lf 62129856716849)) (node (node (lf 5838921751) (lf 105562780467216) (lf 5838921751) (lf 5838921751)) (lf 4094124083) (lf 2056411) (lf 16980549861)) (node (node (lf 53328528777233) (lf 15301640227) (lf 53328528777233) (lf 53328528777233)) (lf 140200551833775) (lf 1859683) (lf 14093884496544902398014))) (node (node (node (lf 10000343173) (lf 3309863) (lf 10000343173) (lf 10000343173)) (node (lf 1925307) (lf 15302418532) (lf 1925307) (lf 1925307)) (lf 12175328519692063703106) (lf 68727060930661)) (node (node (lf 26939175837705) (lf 3457381) (lf 26939175837705) (lf 26939175837705)) (node (lf 1466419) (lf 139654083887216) (lf 1466419) (lf 1466419)) (lf 8855446076609906966672) (lf 141303419117745)) (node (node (lf 2214780949) (lf 10469531676) (lf 2214780949) (lf 2214780949)) (lf 35738221977645) (lf 2072781) (lf 7986667575)) (node (node (lf 1008911880453062800) (lf 12215189558) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 12953575585) (lf 9003056068993060733092) (lf 9408965512754617893054))) (node (node (node (lf 4764917767) (lf 3359031) (lf 4764917767) (lf 4764917767)) (node (lf 15906218149) (lf 125357748158536) (lf 15906218149) (lf 15906218149)) (lf 1712333) (lf 9298240007368016167116)) (node (node (lf 3422773267) (lf 3359091) (lf 3422773267) (lf 3422773267)) (lf 11363716796102272647188) (lf 16443285653) (lf 1007699)) (node (node (lf 1286173) (lf 100066161770526) (lf 1286173) (lf 1286173)) (lf 9298023808194401632412) (lf 69825364353055) (lf 16712114409)) (node (node (lf 95119098552453) (lf 105565196386356) (lf 95119098552453) (lf 95119098552453)) (lf 55530505183301) (lf 9076870068535266394278) (lf 141304224555201))) (node (node (node (lf 9740205138888510980100) (lf 3342661) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879702695) (lf 139652339056726) (lf 11879702695) (lf 11879702695)) (lf 16040730831) (lf 140203907735759)) (node (node (lf 29139004465157) (lf 3473789) (lf 29139004465157) (lf 29139004465157)) (lf 12282290327) (lf 794711) (lf 2056371)) (node (node (lf 8191210140627843104910) (lf 1376419) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 69823216672815) (lf 140202699579551) (lf 2072701)) (node (node (lf 127005338443943) (lf 13087719478) (lf 127005338443943) (lf 127005338443943)) (lf 118211393167559) (lf 132506789404901) (lf 3350935)))) (node (node (node (node (lf 1597575) (lf 3244315) (lf 1597575) (lf 1597575)) (node (lf 15637815465) (lf 15772155968) (lf 15637815465) (lf 15637815465)) (lf 128107132035271) (lf 9150666052579048063144)) (node (node (lf 25840603766799) (lf 3211615) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318390276241) (lf 138553901154406) (lf 97318390276241) (lf 97318390276241)) (lf 132506252353743) (lf 13577312605488510992432)) (node (node (lf 47832447049751) (lf 125353990062096) (lf 47832447049751) (lf 47832447049751)) (lf 12819341499) (lf 16846119067) (lf 16443547829)) (node (node (lf 6510092321) (lf 1925155) (lf 6510092321) (lf 6510092321)) (lf 9371810785588751548590) (lf 8634112179769926238370) (lf 141304358985967))) (node (node (node (lf 11074117765) (lf 3260715) (lf 11074117765) (lf 11074117765)) (node (lf 4094042157) (lf 1597547) (lf 4094042157) (lf 4094042157)) (lf 1925325) (lf 68727060930605)) (node (node (lf 114908697059469) (lf 3408231) (lf 114908697059469) (lf 114908697059469)) (lf 3959873587) (lf 6107586579) (lf 9445818464107209818288)) (node (node (lf 1261025489326342152) (lf 123155772080156) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 68723839311901) (lf 1135030266031079580) (lf 16712130743)) (node (node (lf 417827) (lf 13423149128) (lf 417827) (lf 417827)) (lf 17248559281) (lf 57731273252903) (lf 141304359002305))) (node (node (node (lf 13355786375) (lf 3506487) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 131954818023496) (lf 1433647) (lf 1433647)) (lf 1941709) (lf 1957999)) (node (node (lf 12013707411) (lf 3375481) (lf 12013707411) (lf 12013707411)) (lf 12148056213) (lf 6376054807) (lf 679987)) (node (node (lf 10537312397) (lf 109961766567966) (lf 10537312397) (lf 10537312397)) (lf 35738356244511) (lf 123710025195679) (lf 8523849851)) (node (node (lf 125906229502117) (lf 117659824472116) (lf 125906229502117) (lf 125906229502117)) (lf 112713432342661) (lf 9076870067985174806694) (lf 141303419248833))) (node (node (node (lf 110510650499205) (lf 3342663) (lf 110510650499205) (lf 110510650499205)) (node (lf 12819226791) (lf 15772418144) (lf 12819226791) (lf 12819226791)) (lf 13893165199) (lf 140203773452463)) (node (node (lf 10537312389) (lf 3383707) (lf 10537312389) (lf 10537312389)) (lf 16711606453) (lf 8120967241) (lf 9224480056518695862450)) (node (node (lf 2214846493) (lf 12215148598) (lf 2214846493) (lf 2214846493)) (lf 96114251527134608856825886) (lf 9371954918371161129118) (lf 1711436586065690684)) (node (node (lf 127005338427527) (lf 125356540198966) (lf 127005338427527) (lf 127005338427527)) (lf 118210990497927) (lf 136905372803303) (lf 3547567)))) (node (node (node (node (lf 1089541) (lf 3490077) (lf 1089541) (lf 1089541)) (node (lf 1433773) (lf 139650862661696) (lf 1433773) (lf 1433773)) (lf 1044949476249747652) (lf 909419)) (node (node (lf 96217938927759) (lf 3408225) (lf 96217938927759) (lf 96217938927759)) (node (lf 106114751733905) (lf 16643981419) (lf 106114751733905) (lf 106114751733905)) (lf 114912724066449) (lf 141303419363565)) (node (node (lf 118208171532423) (lf 139647641436176) (lf 118208171532423) (lf 118208171532423)) (lf 12550824091) (lf 2072795) (lf 8121147495)) (node (node (lf 123705863954589) (lf 16107462768) (lf 123705863954589) (lf 123705863954589)) (lf 11806208975238779502624) (lf 107598678076773038304280612) (lf 141304358887615))) (node (node (node (lf 13221798021) (lf 3178801) (lf 13221798021) (lf 13221798021)) (node (lf 7315234853) (lf 16643981379) (lf 7315234853) (lf 7315234853)) (lf 1794243) (lf 132507057823949)) (node (node (lf 7674566190327676371080) (lf 3211631) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12148170899) (lf 1728659) (lf 1007733)) (node (node (lf 10404369013426501156891) (lf 131951865233436) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 68723570745373) (lf 53332690001951) (lf 16577781975)) (node (node (lf 1466531) (lf 15436415078) (lf 1466531) (lf 1466531)) (lf 581699) (lf 108203214755541699262988326) (lf 141304358904033))) (node (node (node (lf 13355901063) (lf 3277119) (lf 13355901063) (lf 13355901063)) (node (lf 7449485359) (lf 123159664394326) (lf 7449485359) (lf 7449485359)) (lf 5436465223) (lf 69826572574799)) (node (node (lf 14161207443) (lf 3473785) (lf 14161207443) (lf 14161207443)) (lf 11437512784544503578662) (lf 135804653068439) (lf 2007267)) (node (node (lf 52231030431771) (lf 126454441230366) (lf 52231030431771) (lf 52231030431771)) (lf 69823350956087) (lf 140202833862863) (lf 8523833403)) (node (node (lf 8412526037914533249156) (lf 12080472116) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 15369609413) (lf 57731273498697) (lf 9482761497348356702400))) (node (node (node (lf 15944059559941) (lf 3260747) (lf 15944059559941) (lf 15944059559941)) (node (lf 16040452239) (lf 139653010145376) (lf 16040452239) (lf 16040452239)) (lf 1712209) (lf 9372026984762366017710)) (node (node (lf 1237015) (lf 3506559) (lf 1237015) (lf 1237015)) (lf 12953493673) (lf 1549304248956272712) (lf 8121131061)) (node (node (lf 4362346527) (lf 1335363) (lf 4362346527) (lf 4362346527)) (lf 140200686117047) (lf 6510338129) (lf 17249050861)) (node (node (lf 8486285992611741450374) (lf 131953610063926) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 127007486173319) (lf 136904835915945) (lf 3293449))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3457297) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11342766217) (lf 13087801408) (lf 11342766217) (lf 11342766217)) (lf 8486466157489704943750) (lf 136904835899593)) (node (node (lf 86321394720901) (lf 3359063) (lf 86321394720901) (lf 86321394720901)) (node (lf 62126769446929) (lf 136354743648356) (lf 62126769446929) (lf 62126769446929)) (lf 53331750395921) (lf 62129856946281)) (node (node (lf 5838725143) (lf 11275468816) (lf 5838725143) (lf 5838725143)) (lf 136352328237236) (lf 12765696389844703002650) (lf 16712114405)) (node (node (lf 4362346525) (lf 14362632278) (lf 4362346525) (lf 4362346525)) (lf 140200551866551) (lf 15101206689) (lf 69827243532351))) (node (node (node (lf 4630683653) (lf 3227941) (lf 4630683653) (lf 4630683653)) (node (lf 1532079) (lf 15033172035) (lf 1532079) (lf 1532079)) (lf 1044949476249731208) (lf 1925347)) (node (node (lf 927837190414786694) (lf 3375461) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 8855234388183685070992) (lf 17047576702) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 132505178546321) (lf 141303419347153)) (node (node (lf 963870386419851410) (lf 98966515908636) (lf 963870386419851410) (lf 963870386419851410)) (lf 33539064504349) (lf 1843357) (lf 8523800631)) (node (node (lf 123708011454609) (lf 17046683683) (lf 123708011454609) (lf 123708011454609)) (lf 1441187618913386528) (lf 9003074085041039229124) (lf 9445881521099733975230))) (node (node (node (lf 4764803079) (lf 3473717) (lf 4764803079) (lf 4764803079)) (node (lf 11879686285) (lf 17047249022) (lf 11879686285) (lf 11879686285)) (lf 5167947789) (lf 139104127590605)) (node (node (lf 1204243) (lf 3457393) (lf 1204243) (lf 1204243)) (lf 11363464594523139899412) (lf 1728661) (lf 974931)) (node (node (lf 120407194820755) (lf 10940039198) (lf 120407194820755) (lf 120407194820755)) (lf 139100905971885) (lf 69825364451359) (lf 17249018103)) (node (node (lf 10773132750418740527108) (lf 16912810108) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1728707) (lf 127008828350631) (lf 141304224751809))) (node (node (node (lf 4899020807) (lf 3522881) (lf 4899020807) (lf 4899020807)) (node (lf 7449600047) (lf 131955757547606) (lf 7449600047) (lf 7449600047)) (lf 7449731087) (lf 140203907735783)) (node (node (lf 1946329093) (lf 3391869) (lf 1946329093) (lf 1946329093)) (lf 12282388647) (lf 1108007568553853078) (lf 2023603)) (node (node (lf 105014166282391) (lf 138549069316126) (lf 105014166282391) (lf 105014166282391)) (lf 69823216705591) (lf 140202699612319) (lf 17114816699)) (node (node (lf 10846928735012479320070) (lf 139650057355316) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 56630151028807) (lf 62129454227529) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 3424537) (lf 1597573) (lf 1597573)) (node (lf 11342749833) (lf 125357211287616) (lf 11342749833) (lf 11342749833)) (lf 114912455614661) (lf 136905372803241)) (node (node (lf 918828892453707908) (lf 3211609) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 132503030849705) (lf 15772467302) (lf 132503030849705) (lf 132503030849705)) (lf 123709085573321) (lf 62129722695729)) (node (node (lf 30238650327059) (lf 13087408144) (lf 30238650327059) (lf 30238650327059)) (lf 4228341787) (lf 1794203) (lf 2072821)) (node (node (lf 53330676293661) (lf 15302156388) (lf 53330676293661) (lf 53330676293661)) (lf 140200551833759) (lf 6913040483) (lf 14093884496544365527102))) (node (node (node (lf 11074084997) (lf 3162411) (lf 11074084997) (lf 11074084997)) (node (lf 1053944579064430754) (lf 15435874371) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 1695949) (lf 62129722662989)) (node (node (lf 82208726765350394861289480) (lf 3506533) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3691421747) (lf 138555109113976) (lf 3691421747) (lf 3691421747)) (lf 1728595) (lf 9445818464107210014928)) (node (node (lf 188437) (lf 13087506460) (lf 188437) (lf 188437)) (lf 35738221977629) (lf 1679517) (lf 17114800375)) (node (node (lf 1335331) (lf 12886278208) (lf 1335331) (lf 1335331)) (lf 17248559295) (lf 9003074083391570215076) (lf 141304359002361))) (node (node (node (lf 4765048839) (lf 3408183) (lf 4765048839) (lf 4765048839)) (node (lf 15906349229) (lf 126457259802696) (lf 15906349229) (lf 15906349229)) (lf 15906513101) (lf 8855504637150434525356)) (node (node (lf 82814444134824463330082835) (lf 3391859) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 93091568025196665124454420) (lf 134154513055892) (lf 1007667)) (node (node (lf 85835946946058649289785356) (lf 105563719991326) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 9298023808193998979228) (lf 105784551419033653416149022) (lf 17249018089)) (node (node (lf 125905692598437) (lf 12080144436) (lf 125905692598437) (lf 125905692598437)) (lf 11953832472922519257092) (lf 8781695141208057757862) (lf 141303956250849))) (node (node (node (lf 110510650499207) (lf 3211591) (lf 110510650499207) (lf 110510650499207)) (node (lf 12819243183) (lf 125359358771296) (lf 12819243183) (lf 12819243183)) (lf 14027448463) (lf 140203907735727)) (node (node (lf 99516339626131) (lf 3506557) (lf 99516339626131) (lf 99516339626131)) (lf 9076653868811560468630) (lf 8120885321) (lf 1859795)) (node (node (lf 8191210140627843072142) (lf 12080021539) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 69823216672799) (lf 140202699514015) (lf 1711436586065756268)) (node (node (lf 127005875314855) (lf 109963377180726) (lf 127005875314855) (lf 127005875314855)) (lf 127007486189767) (lf 136904835916005) (lf 3416479)))) (node (node (node (node (lf 1335443) (lf 3293467) (lf 1335443) (lf 1335443)) (node (lf 15637749897) (lf 131954281152576) (lf 15637749897) (lf 15637749897)) (lf 114912455614601) (lf 8855486620552901755048)) (node (node (lf 9961593105863934074886) (lf 3244383) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 132503030833321) (lf 139653412798566) (lf 132503030833321) (lf 132503030833321)) (lf 123709085573265) (lf 13577312605488510795824)) (node (node (lf 100615985488019) (lf 15771762704) (lf 100615985488019) (lf 100615985488019)) (lf 12819325107) (lf 1843419) (lf 2007221)) (node (node (lf 53330676293649) (lf 1335403) (lf 53330676293649) (lf 53330676293649)) (lf 9371810785588751483038) (lf 1876069) (lf 141304358985951))) (node (node (node (lf 13221601413) (lf 3309867) (lf 13221601413) (lf 13221601413)) (node (lf 3288702989) (lf 1925315) (lf 3288702989) (lf 3288702989)) (lf 1695939) (lf 68726792429645)) (node (node (lf 114909770817677) (lf 3424615) (lf 114909770817677) (lf 114909770817677)) (lf 3691405331) (lf 12470404365078690807826) (lf 9445818464106941382832)) (node (node (lf 17044376608787) (lf 125354795368476) (lf 17044376608787) (lf 17044376608787)) (lf 33538661785629) (lf 1826911) (lf 17114783975)) (node (node (lf 811043) (lf 14362673238) (lf 811043) (lf 811043)) (lf 17248559265) (lf 56631493189671) (lf 141304358969585))) (node (node (node (lf 10134610055) (lf 3522871) (lf 10134610055) (lf 10134610055)) (node (lf 3288719399) (lf 136352864600136) (lf 3288719399) (lf 3288719399)) (lf 1679501) (lf 69826572574823)) (node (node (lf 14161191059) (lf 3408249) (lf 14161191059) (lf 14161191059)) (lf 9002857884217955877012) (lf 103367511432038389123694614) (lf 111830139851395718072385586)) (node (node (lf 6936696433977169445004) (lf 117658348077086) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 69823350956091) (lf 123710025162959) (lf 8389615707)) (node (node (lf 125906229436549) (lf 123157382692916) (lf 125906229436549) (lf 125906229436549)) (lf 15369576645) (lf 1908841) (lf 9482770506747171700928))) (node (node (node (lf 110512261111941) (lf 3162443) (lf 110512261111941) (lf 110512261111941)) (node (lf 16040452263) (lf 131956428636256) (lf 16040452263) (lf 16040452263)) (lf 16040845519) (lf 131407143362735)) (node (node (lf 12147990677) (lf 3408255) (lf 12147990677) (lf 12147990677)) (lf 12953510057) (lf 794697) (lf 2007157)) (node (node (lf 18144022470673) (lf 12885426211) (lf 18144022470673) (lf 18144022470673)) (lf 96114251522628260181950494) (lf 9371954918370892693662) (lf 14020088513050675347516)) (node (node (lf 127005875298439) (lf 126456051843126) (lf 127005875298439) (lf 127005875298439)) (lf 127007083520135) (lf 132506789404873) (lf 3383707)))) (node (node (node (node (lf 872488965) (lf 3522845) (lf 872488965) (lf 872488965)) (node (lf 1417379) (lf 13422362691) (lf 1417379) (lf 1417379)) (lf 936859236700815496) (lf 876643)) (node (node (lf 113810124972175) (lf 3490145) (lf 113810124972175) (lf 113810124972175)) (node (lf 132504104607913) (lf 16644923512) (lf 132504104607913) (lf 132504104607913)) (lf 132506252353741) (lf 132507192107217)) (node (node (lf 118209782210711) (lf 86871887822876) (lf 118209782210711) (lf 118209782210711)) (lf 16845856923) (lf 1794205) (lf 8121147479)) (node (node (lf 123705863954577) (lf 16643981347) (lf 123705863954577) (lf 123705863954577)) (lf 1441187619047702576) (lf 107598678058756990325784612) (lf 140204578824415))) (node (node (node (lf 7231862348606289805445) (lf 3309873) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7315365933) (lf 16644595832) (lf 7315365933) (lf 7315365933)) (lf 1925339) (lf 132507057823917)) (node (node (lf 7674638247921714299016) (lf 3285391) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12282388627) (lf 14698602707) (lf 958547)) (node (node (lf 10404369013426366930962) (lf 136349911810076) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 95509714816837451367415836) (lf 69825498701903) (lf 16577781943)) (node (node (lf 1859747) (lf 1376363) (lf 1859747) (lf 1859747)) (lf 680003) (lf 108203214782563297027211302) (lf 141304358904001))) (node (node (node (lf 13356032135) (lf 3375425) (lf 13356032135) (lf 13356032135)) (node (lf 4228243495) (lf 125358687682646) (lf 4228243495) (lf 4228243495)) (lf 6376005711) (lf 69826572574767)) (node (node (lf 12013756563) (lf 3539321) (lf 12013756563) (lf 12013756563)) (lf 11437512784544503578646) (lf 1108007568553951430) (lf 2007251)) (node (node (lf 86440483642843358226989070) (lf 10604077086) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 35738356146207) (lf 123710025097375) (lf 17114833147)) (node (node (lf 8412526040113556504708) (lf 15772057652) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 125907840311429) (lf 66528037642343) (lf 3162371))) (node (node (node (lf 24740957921293) (lf 3293515) (lf 24740957921293) (lf 24740957921293)) (node (lf 1450033) (lf 126459138850916) (lf 1450033) (lf 1450033)) (lf 62128917192783) (lf 8855513644349823500462)) (node (node (lf 2080563219) (lf 3539327) (lf 2080563219) (lf 2080563219)) (lf 16711688373) (lf 1794139) (lf 8389566565)) (node (node (lf 6509830175) (lf 1597603) (lf 6509830175) (lf 6509830175)) (lf 106115691307167) (lf 1585320401457250336) (lf 17249050813)) (node (node (lf 8486322024707295297670) (lf 136351656640566) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 127008023044231) (lf 128108608430249) (lf 3178765))))) (node (node (node (node (node (lf 1106053) (lf 3522833) (lf 1106053) (lf 1106053)) (node (lf 15637749927) (lf 109964048269376) (lf 15637749927) (lf 15637749927)) (lf 1646665) (lf 136904835899561)) (node (node (lf 95117487743109) (lf 3424599) (lf 95117487743109) (lf 95117487743109)) (node (lf 11216124835161333678124) (lf 138553766936676) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 62128917192777) (lf 62129856946225)) (node (node (lf 3691175943) (lf 98965710602256) (lf 3691175943) (lf 3691175943)) (lf 136352328237224) (lf 1827035) (lf 2040053)) (node (node (lf 6509830173) (lf 15033172003) (lf 6509830173) (lf 6509830173)) (lf 140200551866527) (lf 17248821409) (lf 14093884496544902529118))) (node (node (node (lf 4630814725) (lf 3211559) (lf 4630814725) (lf 4630814725)) (node (lf 1925295) (lf 15033983072) (lf 1925295) (lf 1925295)) (lf 647245) (lf 2056427)) (node (node (lf 1187857) (lf 3391845) (lf 1187857) (lf 1187857)) (node (lf 8855301943827497287824) (lf 136355548954736) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 132506252353681) (lf 141303419347121)) (node (node (lf 963870385950048390) (lf 100066027552796) (lf 963870385950048390) (lf 963870385950048390)) (lf 68723570860085) (lf 15101173917) (lf 7986798679)) (node (node (lf 864779649745649808) (lf 17046986878) (lf 864779649745649808) (lf 864779649745649808)) (lf 12953575613) (lf 9003074085041039229092) (lf 9445881521099197104318))) (node (node (node (lf 2617368583) (lf 3506485) (lf 2617368583) (lf 2617368583)) (node (lf 15906250925) (lf 117661166649416) (lf 15906250925) (lf 15906250925)) (lf 7315496973) (lf 139104127590573)) (node (node (lf 1543675923) (lf 3482023) (lf 1543675923) (lf 1543675923)) (lf 11363716799950764785700) (lf 14161584277) (lf 974899)) (node (node (lf 981886983952629915) (lf 11275583518) (lf 981886983952629915) (lf 981886983952629915)) (lf 7084401006900703232156) (lf 69825364418639) (lf 16712130793)) (node (node (lf 10773348923200854310916) (lf 17047027838) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1859779) (lf 131407143297191) (lf 141304224686305))) (node (node (node (lf 1140924421) (lf 3547567) (lf 1140924421) (lf 1140924421)) (node (lf 7449468943) (lf 136353804124246) (lf 7449468943) (lf 7449468943)) (lf 14027448519) (lf 132507192058063)) (node (node (lf 3557007381) (lf 3416479) (lf 3557007381) (lf 3557007381)) (lf 12282388631) (lf 9076798001593970114710) (lf 2056419)) (node (node (lf 8191075032088930599054) (lf 139648580960286) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 69823216705567) (lf 140202699579599) (lf 16846119099)) (node (node (lf 10847144907794593103878) (lf 105565330604086) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 56630687883271) (lf 66527500738633) (lf 3293443)))) (node (node (node (node (lf 1204359) (lf 3490073) (lf 1204359) (lf 1204359)) (node (lf 15637749925) (lf 126456722931776) (lf 15637749925) (lf 15637749925)) (lf 128106595147973) (lf 132506789159081)) (node (node (lf 1171471) (lf 3293529) (lf 1171471) (lf 1171471)) (node (lf 106114751783057) (lf 131956831289446) (lf 106114751783057) (lf 106114751783057)) (lf 132505178595529) (lf 62129722499121)) (node (node (lf 47830836371475) (lf 117657408552976) (lf 47830836371475) (lf 47830836371475)) (lf 8254906427) (lf 16846151899) (lf 16980549813)) (node (node (lf 4362346513) (lf 15435874339) (lf 4362346513) (lf 4362346513)) (lf 140200551768223) (lf 106993846205060452603936802) (lf 14093884494345342271550))) (node (node (node (lf 13221568645) (lf 3195179) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 15436636262) (lf 1417261) (lf 1417261)) (lf 1679555) (lf 62129722662957)) (node (node (lf 82209907429028706310520840) (lf 3539301) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 3959857203) (lf 139654620758136) (lf 3959857203) (lf 3959857203)) (lf 6107619411) (lf 9445818464107210014896)) (node (node (lf 270359) (lf 109961632350236) (lf 270359) (lf 270359)) (lf 68723839311925) (lf 2072733) (lf 16712130791)) (node (node (lf 303139) (lf 1376323) (lf 303139) (lf 303139)) (lf 12953559201) (lf 9003074085041038983332) (lf 141304359002353))) (node (node (node (lf 10134560903) (lf 3424567) (lf 10134560903) (lf 10134560903)) (node (lf 15906218125) (lf 13422649416) (lf 15906218125) (lf 15906218125)) (lf 1679557) (lf 9298240007368015970476)) (node (node (lf 10134659219) (lf 3539315) (lf 10134659219) (lf 10134659219)) (lf 11363716799950764670996) (lf 1761367) (lf 811091)) (node (node (lf 10478020867438799962132) (lf 10603749406) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 1564735) (lf 123710025195735) (lf 1153058410315284712)) (node (node (lf 125906229469349) (lf 13087703092) (lf 125906229469349) (lf 125906229469349)) (lf 13758963909) (lf 9076843046387410583718) (lf 141303956250817))) (node (node (node (lf 110512261111943) (lf 3227975) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879702671) (lf 126458870415456) (lf 11879702671) (lf 11879702671)) (lf 14966972615) (lf 132507191861423)) (node (node (lf 10537312403) (lf 3539325) (lf 10537312403) (lf 10537312403)) (lf 12953510069) (lf 712777) (lf 1859763)) (node (node (lf 8191210140077751713934) (lf 12080930868) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 69823216607263) (lf 9371954918371161194702) (lf 14020088513050675347516)) (node (node (lf 127004935774343) (lf 117659958689846) (lf 127004935774343) (lf 127004935774343)) (lf 113812943986823) (lf 128108608659657) (lf 3449251)))) (node (node (node (node (lf 1597587) (lf 3391773) (lf 1597587) (lf 1597587)) (node (lf 8560081976655523119240) (lf 136352327729216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 114912455598217) (lf 1925227)) (node (node (lf 87420906365063) (lf 3318163) (lf 87420906365063) (lf 87420906365063)) (node (lf 106114751766673) (lf 16107044971) (lf 106114751766673) (lf 106114751766673)) (lf 123709085556937) (lf 13577312605488242360368)) (node (node (lf 118208171532435) (lf 136349106503696) (lf 118208171532435) (lf 118208171532435)) (lf 12819325083) (lf 16980386011) (lf 2023543)) (node (node (lf 88521357631633) (lf 1925283) (lf 88521357631633) (lf 88521357631633)) (lf 1581121) (lf 59930162274341) (lf 141304358953199))) (node (node (node (lf 11074183301) (lf 3326251) (lf 11074183301) (lf 11074183301)) (node (lf 7315267629) (lf 16107044931) (lf 7315267629) (lf 7315267629)) (lf 1794255) (lf 68726792429613)) (node (node (lf 97317584773257) (lf 3457383) (lf 97317584773257) (lf 97317584773257)) (lf 12282405043) (lf 1761491) (lf 9445818463007429755056)) (node (node (lf 32437673631771) (lf 126454307012636) (lf 32437673631771) (lf 32437673631771)) (lf 68723570810925) (lf 69825498701915) (lf 17114783959)) (node (node (lf 1351843) (lf 15033761888) (lf 1351843) (lf 1351843)) (lf 1597507) (lf 108203214782563847118798918) (lf 141304358969569))) (node (node (node (lf 13355835527) (lf 3277117) (lf 13355835527) (lf 13355835527)) (node (lf 4228259887) (lf 138551887888456) (lf 4228259887) (lf 4228259887)) (lf 15906480269) (lf 62129856897103)) (node (node (lf 10403111059) (lf 3424633) (lf 10403111059) (lf 10403111059)) (lf 1499191) (lf 118211661586583) (lf 2023669)) (node (node (lf 1302559) (lf 123155906297886) (lf 1302559) (lf 1302559)) (lf 35738356211759) (lf 140202833862871) (lf 8389615675)) (node (node (lf 6641602578041397330052) (lf 125356405981236) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 13490495621) (lf 62129454243941) (lf 9482770506747171569856))) (node (node (node (lf 110512261177481) (lf 3195211) (lf 110512261177481) (lf 110512261177481)) (node (lf 12819226767) (lf 136354475212896) (lf 12819226767) (lf 12819226767)) (lf 16040714383) (lf 140203773255855)) (node (node (lf 12147925125) (lf 3441023) (lf 12147925125) (lf 12147925125)) (lf 16711688375) (lf 991329) (lf 8389599349)) (node (node (lf 35736342749213) (lf 12886237248) (lf 35736342749213) (lf 35736342749213)) (lf 106115691405471) (lf 9371950412022486253726) (lf 1711436585663037500)) (node (node (lf 6715398561535624495238) (lf 12214689846) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 127008023109831) (lf 132506789404841) (lf 3178761)))) (node (node (node (node (lf 2483101701) (lf 3490079) (lf 2483101701) (lf 2483101701)) (node (lf 1532077) (lf 13423370312) (lf 1532077) (lf 1532077)) (lf 8560226109437932765320) (lf 1007723)) (node (node (lf 113811198713999) (lf 3514795) (lf 113811198713999) (lf 113811198713999)) (node (lf 132503030800529) (lf 16912449643) (lf 132503030800529) (lf 132503030800529)) (lf 123709085556881) (lf 132507192074449)) (node (node (lf 118209782145159) (lf 10469269532) (lf 118209782145159) (lf 118209782145159)) (lf 1548349) (lf 16980336797) (lf 8121147447)) (node (node (lf 123708011454623) (lf 16644333688) (lf 123708011454623) (lf 123708011454623)) (lf 1441187619047702560) (lf 107598678076771388835266596) (lf 140204578824383))) (node (node (node (lf 1105927) (lf 3375413) (lf 1105927) (lf 1105927)) (node (lf 7315234829) (lf 16912449603) (lf 7315234829) (lf 7315234829)) (lf 1053962173398220994) (lf 139104396091597)) (node (node (lf 7674638256168252850316) (lf 3342703) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550824083) (lf 14430134419) (lf 958515)) (node (node (lf 10404369013426501148690) (lf 138548935098396) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 139101174472891) (lf 53332689936415) (lf 16577650871)) (node (node (lf 1351717) (lf 1925288) (lf 1351717) (lf 1351717)) (lf 811075) (lf 128108608643271) (lf 141304358772929))) (node (node (node (lf 7305658333200028598407) (lf 3408193) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3154436111) (lf 126458199326806) (lf 3154436111) (lf 3154436111)) (lf 7449747535) (lf 69826438291535)) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11437512780695877238806) (lf 999917328870719638) (lf 2056439)) (node (node (lf 86441664369572614550798358) (lf 15771877406) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823350956079) (lf 140202833862815) (lf 16980599003)) (node (node (lf 1368103) (lf 131953475846196) (lf 1368103) (lf 1368103)) (lf 15369543813) (lf 62129454243913) (lf 3187075))) (node (node (node (lf 42333143965709) (lf 3342667) (lf 42333143965709) (lf 42333143965709)) (node (lf 35737416622097) (lf 15301697636) (lf 35737416622097) (lf 35737416622097)) (lf 53331750412305) (lf 9372026984762365821102)) (node (node (lf 3691175955) (lf 85771570872336) (lf 3691175955) (lf 3691175955)) (lf 16711590057) (lf 6376087635) (lf 8389566517)) (node (node (lf 35736342749201) (lf 13422362659) (lf 35736342749201) (lf 35736342749201)) (lf 140200686117039) (lf 17248821471) (lf 16980484285)) (node (node (lf 11342766245) (lf 138550679928886) (lf 11342766245) (lf 11342766245)) (lf 7896134315035445444742) (lf 136905372803301) (lf 3244301))))) (node (node (node (node (node (lf 1204357) (lf 3490067) (lf 1204357) (lf 1204357)) (node (lf 11879653541) (lf 117660629778496) (lf 11879653541) (lf 11879653541)) (lf 44535120453701) (lf 128108474212521)) (node (node (lf 112711552868493) (lf 3490135) (lf 112711552868493) (lf 112711552868493)) (node (lf 11216124826914795126800) (lf 139653278580836) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 62127843385361) (lf 62129856913457)) (node (node (lf 5838659591) (lf 100065222246416) (lf 5838659591) (lf 5838659591)) (lf 4228358203) (lf 1794259) (lf 16712114357)) (node (node (lf 35736342732817) (lf 15033720928) (lf 35736342732817) (lf 35736342732817)) (lf 105015642808479) (lf 1153045214564843680) (lf 14093884496544902529086))) (node (node (node (lf 9463472261) (lf 3227943) (lf 9463472261) (lf 9463472261)) (node (lf 1532067) (lf 15301640259) (lf 1532067) (lf 1532067)) (lf 745551) (lf 1941613)) (node (node (lf 44533509398543) (lf 3424613) (lf 44533509398543) (lf 44533509398543)) (node (lf 8855301943827363070096) (lf 138554572243056) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 8855446076609906966728) (lf 132507057660081)) (node (node (lf 963870386419851398) (lf 105563585773596) (lf 963870386419851398) (lf 963870386419851398)) (lf 68723570860061) (lf 16980385949) (lf 7986798647)) (node (node (lf 1008911880453079184) (lf 12080971828) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 12953575601) (lf 8707908163813707907236) (lf 9445881518900173848766))) (node (node (node (lf 2617434119) (lf 3522869) (lf 2617434119) (lf 2617434119)) (node (lf 11611185293) (lf 123158724870216) (lf 11611185293) (lf 11611185293)) (lf 14027432133) (lf 130307497500845)) (node (node (lf 5570207763) (lf 3539313) (lf 5570207763) (lf 5570207763)) (lf 11363716799950764785684) (lf 1613973) (lf 1007715)) (node (node (lf 981886983818403986) (lf 98966650126366) (lf 981886983818403986) (lf 981886983818403986)) (lf 9298023808194401697948) (lf 69825364418591) (lf 17249018101)) (node (node (lf 99517413531813) (lf 100067638165556) (lf 99517413531813) (lf 99517413531813)) (lf 1613893) (lf 9076870068535266394310) (lf 141304224686273))) (node (node (node (lf 4899020805) (lf 3178821) (lf 4899020805) (lf 4899020805)) (node (lf 91277957943850287122137102) (lf 138552827412566) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 14966989007) (lf 132507192058031)) (node (node (lf 3556941829) (lf 3441021) (lf 3556941829) (lf 3556941829)) (lf 12819292311) (lf 8120967255) (lf 2056403)) (node (node (lf 8191210140627843104918) (lf 1376291) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638307647519) (lf 122609976598687) (lf 9372081034554964132026)) (node (node (lf 100617059377319) (lf 12214362166) (lf 100617059377319) (lf 100617059377319)) (lf 98530627489893313900199942) (lf 66528037642313) (lf 3326211)))) (node (node (node (node (lf 1335431) (lf 3522841) (lf 1335431) (lf 1335431)) (node (lf 11879653513) (lf 12885778496) (lf 11879653513) (lf 11879653513)) (lf 110514274869385) (lf 136904835670185)) (node (node (lf 17043571204103) (lf 3391835) (lf 17043571204103) (lf 17043571204103)) (node (lf 132504104607919) (lf 136354877866086) (lf 132504104607919) (lf 132504104607919)) (lf 114912858284177) (lf 13577312605488510992464)) (node (node (lf 47832446984211) (lf 123154966773776) (lf 47832446984211) (lf 47832446984211)) (lf 8254873627) (lf 14967070875) (lf 2007269)) (node (node (lf 6509830161) (lf 15436374118) (lf 6509830161) (lf 6509830161)) (lf 7084410014100092207262) (lf 15504023779) (lf 115457101795695841518534718))) (node (node (node (lf 10000375941) (lf 3244331) (lf 10000375941) (lf 10000375941)) (node (lf 3288703013) (lf 1925187) (lf 3288703013) (lf 3288703013)) (lf 1794253) (lf 68727060930637)) (node (node (lf 82209907429036952849072136) (lf 3359079) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3557187603) (lf 139654889193596) (lf 3557187603) (lf 3557187603)) (lf 5839151123) (lf 8892402629997261095088)) (node (node (lf 270357) (lf 117658213859356) (lf 270357) (lf 270357)) (lf 68723839311917) (lf 16980222109) (lf 16712130775)) (node (node (lf 319523) (lf 1597608) (lf 319523) (lf 319523)) (lf 12953460897) (lf 1892455) (lf 141304359002337))) (node (node (node (lf 11208302727) (lf 3473719) (lf 11208302727) (lf 11208302727)) (node (lf 8707709976289488437388) (lf 15772221512) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 15906480325) (lf 9298226494919463764140)) (node (node (lf 10403094675) (lf 3252619) (lf 10403094675) (lf 10403094675)) (lf 12148170901) (lf 6376054867) (lf 811059)) (node (node (lf 10478020867438799912972) (lf 13087522846) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 35738356244535) (lf 140202833862875) (lf 2056315)) (node (node (lf 125905424130181) (lf 109963242962996) (lf 125905424130181) (lf 125905424130181)) (lf 125907840344261) (lf 9076870068535266164902) (lf 141303956119745))) (node (node (node (lf 92918464454789) (lf 3293511) (lf 92918464454789) (lf 92918464454789)) (node (lf 16040468655) (lf 15033262176) (lf 16040468655) (lf 16040468655)) (lf 16040714439) (lf 140203773452495)) (node (node (lf 12147925139) (lf 3359103) (lf 12147925139) (lf 12147925139)) (lf 12282405033) (lf 991319) (lf 1728691)) (node (node (lf 1318945) (lf 12214255651) (lf 1318945) (lf 1318945)) (lf 96111964126363120197550110) (lf 9371954918371161194654) (lf 1711436586065756220)) (node (node (lf 127005875364007) (lf 123157516910646) (lf 127005875364007) (lf 127005875364007)) (lf 127008023060679) (lf 128108608659625) (lf 3514795)))) (node (node (node (node (lf 873787397950718084) (lf 3440925) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10994736881380318609442) (lf 138551351017536) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 128106595131529) (lf 893035)) (node (node (lf 113809185431687) (lf 3375457) (lf 113809185431687) (lf 113809185431687)) (node (lf 132504104607917) (lf 16108052592) (lf 132504104607917) (lf 132504104607917)) (lf 132505178579145) (lf 13577312604388730732592)) (node (node (lf 118209782145171) (lf 138548129792016) (lf 118209782145171) (lf 118209782145171)) (lf 16845889723) (lf 15101288605) (lf 8523817079)) (node (node (lf 106113677910173) (lf 16107044899) (lf 106113677910173) (lf 106113677910173)) (lf 35738356260913) (lf 107598678076773038304280644) (lf 141304358887647))) (node (node (node (lf 13221666949) (lf 3457327) (lf 13221666949) (lf 13221666949)) (node (lf 4094009381) (lf 16107724912) (lf 4094009381) (lf 4094009381)) (lf 1925327) (lf 139104396091621)) (node (node (lf 114910844690577) (lf 3539303) (lf 114910844690577) (lf 114910844690577)) (lf 12550840499) (lf 1794259) (lf 974965)) (node (node (lf 50029859676187) (lf 15771861020) (lf 50029859676187) (lf 50029859676187)) (lf 68723570810909) (lf 69825498701911) (lf 17114783927)) (node (node (lf 1368227) (lf 15302197348) (lf 1368227) (lf 1368227)) (lf 565315) (lf 108203214782563847118798886) (lf 141304358969537))) (node (node (node (lf 11208417415) (lf 3211583) (lf 11208417415) (lf 11208417415)) (node (lf 3288719375) (lf 139651399532616) (lf 3288719375) (lf 3288719375)) (lf 1695823) (lf 62129856897071)) (node (node (lf 12013723795) (lf 3449251) (lf 12013723795) (lf 12013723795)) (lf 11437260579116744491030) (lf 122609976533143) (lf 2056437)) (node (node (lf 34636696870935) (lf 125354929586206) (lf 34636696870935) (lf 34636696870935)) (lf 35738356211743) (lf 123710025162911) (lf 8523833435)) (node (node (lf 8412490009117514285188) (lf 126455917625396) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 125907571875973) (lf 66527500755045) (lf 9482770506746634698944))) (node (node (node (lf 756683911430455428) (lf 3244363) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 16040583343) (lf 138553498501216) (lf 16040583343) (lf 16040583343)) (lf 8781650092566125265038) (lf 9372026984762366017742)) (node (node (lf 810733704834072708) (lf 3473791) (lf 810733704834072708) (lf 810733704834072708)) (lf 16711606441) (lf 991305) (lf 8121131109)) (node (node (lf 2214846481) (lf 1597475) (lf 2214846481) (lf 2214846481)) (lf 140200686117051) (lf 1843297) (lf 16980599021)) (node (node (lf 8486322024707362447522) (lf 15772074038) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 118211393151111) (lf 136904835915977) (lf 3227913)))) (node (node (node (node (lf 2483134469) (lf 3522847) (lf 2483134469) (lf 2483134469)) (node (lf 1925293) (lf 14362001475) (lf 1925293) (lf 1925293)) (lf 1044945627757707400) (lf 1941739)) (node (node (lf 113810124955783) (lf 3539297) (lf 113810124955783) (lf 113810124955783)) (node (lf 7084346957107568115856) (lf 16913358972) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 132506252353737) (lf 141303419363537)) (node (node (lf 819742003734659206) (lf 10940022812) (lf 819742003734659206) (lf 819742003734659206)) (lf 35738222026805) (lf 1843405) (lf 8523800679)) (node (node (lf 123705863938193) (lf 16912449571) (lf 123705863938193) (lf 123705863938193)) (lf 11806208975238779502624) (lf 128108474179749) (lf 9445881521099734106334))) (node (node (node (lf 1006706695) (lf 3391797) (lf 1006706695) (lf 1006706695)) (node (lf 11879686309) (lf 16913031292) (lf 11879686309) (lf 11879686309)) (lf 1679437) (lf 139104396091565)) (node (node (lf 7674638256168252850312) (lf 3375473) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 6863008549520194945170) (lf 14698569875) (lf 1007735)) (node (node (lf 87421711769747) (lf 139648446742556) (lf 87421711769747) (lf 87421711769747)) (lf 139100906021045) (lf 69825498701855) (lf 2039929)) (node (node (lf 55528894341157) (lf 16107503728) (lf 55528894341157) (lf 55528894341157)) (lf 1614019) (lf 131407277777095) (lf 141304224751857))) (node (node (node (lf 1122313) (lf 3440961) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 14362173526) (lf 7449468967) (lf 7449468967)) (lf 6375989319) (lf 69826438291503)) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (lf 11437512784544503480342) (lf 1108007568553951382) (lf 2023651)) (node (node (lf 86441664369572614550765582) (lf 131951999451166) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 69823350956063) (lf 140202699612375) (lf 16980598971)) (node (node (lf 56628540203047) (lf 136351522422836) (lf 56628540203047) (lf 56628540203047)) (lf 8412634141899923931268) (lf 66527500755017) (lf 3195139))) (node (node (node (lf 9887797121270329483268) (lf 3227987) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 62126769446959) (lf 15772450916) (lf 62126769446959) (lf 62126769446959)) (lf 62127843434513) (lf 9372022478413690945710)) (node (node (lf 2080563207) (lf 86871082516496) (lf 2080563207) (lf 2080563207)) (lf 16711688361) (lf 6376087579) (lf 7852564533)) (node (node (lf 53330676293663) (lf 13423108168) (lf 53330676293663) (lf 53330676293663)) (lf 140200686117023) (lf 141302345490641) (lf 9445872513900345131196)) (node (node (lf 92919941079177) (lf 139650191573046) (lf 92919941079177) (lf 92919941079177)) (lf 8486430125394151096454) (lf 132506789388489) (lf 3293453))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x5d4558c3570739 0x2ad6296893a9567 0xdac55bc7510f11 0xdf41154ab98e46) (w 0x23944524abb86ee 0x136a55ec8c1114b 0xb7255fc7350aca 0x2122560c5b90d9e)) (q (w 0x14fc55c4ac391e2 0x2b1e47288e2958b 0x1b642d64ac99132 0x20840e245a78b4e) (w 0x16b600187db0fba 0x1e1a565c2790145 0x25c05d4acd8ca6 0x1e7a567c43d0116))) (q (q (w 0xb6a568c6e10dce 0x2b563c48ad38d96 0x1fb43f788f510a2 0x10f2442c885110e) (w 0xb6a443c55b0aa2 0x2b660888ad78556 0xffa56dc73509bd 0x2b7626e84df0e72)) (q (w 0x238456fc8f111dd 0x151c3b7878915c3 0xb4a571c7510e42 0x1b842714ae58416) (w 0x154c1f484dd89ba 0x2ba61ea84ca95cf 0x2b1c4604aeb81ea 0x2bbe347876b15db)))) (q (q (q (w 0xcac578c0e5058d 0x282235dc6d10d76 0x285a579c7c30f82 0x2bce5798a770f9e) (w 0xdd61ba837b0455 0x20521bdc58b0b69 0x23c4468481591ca 0x67450a4af591de)) (q (w 0x205a57bca7512c2 0x217257cc84111ae 0x237c43a4afb91ca 0x23bc478889695fb) (w 0x1fcc46486d295ff 0x2c06380874c9193 0x8aa581c7050e99 0x1eac3a64b05871a))) (q (q (w 0x2c2646b8840960f 0x2c2e25a856915b5 0x2c364e8894713c6 0x20f2587c5db0d29) (w 0x2be41654b119586 0x1fcc41e4af9829e 0x2c561f785cc9627 0x20fa44dc89d1135)) (q (w 0x226c2bd4b1795f6 0xc3c09e48f991f2 0xfbc270430f8a02 0x2c663a887848a03) (w 0x1e1a58dc55709bd 0x1d6c3bf4b1d8ea2 0x15a41f884e2963f 0x29fc11544e38e6a))))) (q (q (q (q (w 0x71e0da81c7039a 0x1e22590c3f109b9 0x23c442d4b2386b2 0x2c9e2eb8a6a964b) (w 0xb62594cac310b5 0xb2212ec26104ba 0x1e141b942618556 0xb0a595c6cb055a)) (q (w 0x29a2161c2cd0d7a 0x22fa166c72b0e5e 0x1c044f04b2d91e2 0x2ca41d04b2f8e0e) (w 0x1fbe3f788189663 0x10a4419889510f5 0x3bc00b4819842e 0x2cd61f880169667))) (q (q (w 0x20d610b87e91069 0x2cde41f88e511a5 0x2ae259cc7211559 0x10f257fc57b15fe) (w 0x108259dc51b0a56 0x20fa59ec41f088e 0x28ec00b4b3f91ca 0xfc42704a3b933a)) (q (w 0x2d0e1c1822a9683 0x2cd25a2cb2511dd 0x235c46a4b358782 0x1d045a4c85f168f) (w 0x22ba5a6c3a11697 0x2d3e45188af91e2 0x23ba419c833042d 0x2d463c38b2d965a)))) (q (q (q (w 0x1aca5a9c46f0cfd 0x113c3554b558fa2 0x1414226843c96af 0x2b325acc58708da) (w 0x212a5adc71f168a 0xaac41f82db0fd6 0x2d7638e86f904c2 0x253e4a1894f002d)) (q (w 0x2d7e1fa83eb1489 0xbec0fa8223057d 0xb7a5b0c1b705fe 0x295c424872306b2) (w 0xc4c41e87a90fe6 0x273c15f80e5058e 0xe725b1c2a913d6 0xd6416e8b659652))) (q (q (w 0x9c43d48a570e46 0xcc45b182fd03ea 0x292437d8b61140a 0xaa406b801707ba) (w 0x24b452a86f1030a 0x10f428d85190a12 0x7740db84cb089a 0x27ac07c8705149e)) (q (w 0x1eac52a427185d2 0xd6435f8a570ede 0x212447382d705ba 0x20f442087f30fda) (w 0x2d8e155832b058e 0x1bc411185090ecd 0x1edc3e18b6103ea 0x1bfc5b18a0505fe)))))) (q (q (q (q (q (w 0x24b44e785a91492 0x3c401b80f5006a 0x9c406f80cd002e 0x2b7407c82e913d6) (w 0x12d452781dd036e 0x239a138c7050e9a 0x1dbc1638b639612 0x2d9e37e80e5066e)) (q (w 0x28144a8835705b1 0x1fcc3db85691092 0x1afc3a8883d14ae 0xcdc1558b67058e) (w 0x2da646b88e68fe7 0xb0c5b5cb630edd 0x2dbe17b89b096db 0x1bec0ee87f313d6))) (q (q (w 0x2cce07a8b328fe7 0x292406f87f3139e 0x113452a85a30996 0x141421e852908a2) (w 0x1c1459d892d0e9a 0x9c40db8a4f096a 0x16c39683c107fa 0x9c62e185c50b82)) (q (w 0x299c53186290ee9 0xd6453487ab0f66 0x1fb442e88e7073a 0xb1c41f88410fd6) (w 0xbfc4f68a070556 0x1fb64d986ff03d6 0xcac53387c3140d 0x114421e47f3866e)))) (q (q (q (w 0x75401a84cb096e 0x168c2d481fd0492 0x1fcc3f68a5b07a6 0x29840db89d101ca) (w 0x61439687050e9a 0x108c01582d28fdb 0xf3429484490692 0x12dc25c843d002e)) (q (w 0x142437847f38dde 0x5c21e82b916e3 0x1fcc26583d5079a 0x7d410c82231666) (w 0x1fb417d82fd05e2 0x1c1453081b70292 0x2cec49747ed8e5a 0x9c41f78a610fda))) (q (q (w 0x16c1e084f316be 0xb1a138c5c30b82 0x6242bd47ed962e 0x14343c987668313) (w 0xb5a3c9c2250446 0x1fce1ab8ab31652 0x1dbc16c8ac311c1 0x2cce3a883590e46)) (q (w 0xb625afc35905b1 0x2dce391835916ca 0xe7457dcafb11c5 0x134c3f8888896eb) (w 0xf4c2d44b7790a6 0x2dee3b286f096f3 0x2df63b787f111d9 0x2cea138c4e904e1))))) (q (q (q (q (w 0xd7c1d04b7f8782 0x2e0e3ad879e9703 0x213647a88d71099 0x1f825c2c78905b2) (w 0x2e1e001882f119e 0x168c2d482490c99 0xcfc1a1822a9713 0x1fac471876e867f)) (q (w 0x2e225c5c3310687 0xaac1624b8d87ba 0x2e46471876c971f 0x168a5c9c6c70b31) (w 0xaac16c4b958c86 0xe425ccc723172f 0xe460b58165062a 0x3723f3c7e90fcd))) (q (q (w 0x1d443b547e98572 0x2e661ac8b989737 0x1bc25cec3591709 0x1d443b74b9f8eba) (w 0x2e8e470876e9743 0x26ca5d2c7030e99 0x18a44fc4ba785fe 0x2dd43b74ba993e2)) (q (w 0x2eb658b839c9757 0x190421e4baf858e 0xf0435986ad08ca 0x1acc12286aa9763) (w 0x2b663948ad89767 0x2ece3558bb30c9d 0x9a6134820103e9 0x1db25dac7630455)))) (q (q (q (w 0x1bf41d18bb795f6 0x18c43b64bb9865a 0x2e463f58b909777 0x203a5dec6850ed9) (w 0x1f84001480f8fe2 0x1c0c2d147e18fc6 0x29243148a508fc7 0x2f0625d8b7a977f)) (q (w 0x214a5e1c4410ed5 0x7a411548538fe2 0x1fc63f88846978b 0x269a423cb87042d) (w 0x20bc10b4b8785fe 0x2f1e3638596905f 0x1dd243bc8770851 0x23144614afb95f6))) (q (q (w 0x2a143d58a869187 0x2f2e17e89c29793 0x2d8637882f516c1 0x2d7a5e6c72316bd) (w 0x2cc639183591662 0x169206dc0db057d 0x40416f4bcf8c8a 0x6144934bd18e46)) (q (w 0x1b2c3c44bd38322 0xa5afcb5f17ab 0x2f423edc7dd0fb6 0x18945da47dd86d6) (w 0x2f462b187a8976b 0x235c4054bd78ec2 0x2f663ad87a09017 0xb5a134c1b704d1))))))) (q (q (q (q (q (q (w 0x220a16bc2df0d8a 0xf742d442df964a 0x2c965be88629107 0x1dba5bec7030b49) (w 0x2f761638bdb8d96 0x1fae3f5883f11c6 0x1ea4154834d175d 0x238e25b87610de2)) (q (w 0x24825efc629136d 0xaec3784be196ce 0x4fc06e4be38972 0xe143d44be581da) (w 0x23ac4228bdc97cf 0x1c8c5ce4bdd8dfa 0x2fa625d843c973b 0x2e5a5f5c0cf02c9))) (q (q (w 0x2eb41624bed86ae 0x2fc6314876a97df 0x1bc25f9c4b509bd 0x1db218dc31b0632) (w 0x22425fac631066a 0x2f9a448c42915fa 0xcdc4934afd8ec6 0xd1c10e834a97cf)) (q (w 0xd2e58882c6868f 0x2fde1d08b2905ad 0x2fe639685c11605 0x24fa5fdc72d1605) (w 0x20f416380e51676 0x42416e884911e2 0xfbc1f58a690e52 0x1bf455183c103ba)))) (q (q (q (w 0x2abc3e78a19065a 0x2fe41388a790f82 0x27140f589ff0556 0x18a42d28a869093) (w 0x13b453448f18c4e 0x39449f8b7f07ea 0xcb437e8aa3058e 0x1f0455787cf1432)) (q (w 0xaac5fc827114f2 0x295c4e281eb13fe 0x2fa456e4b3b9092 0x2594534888707ea) (w 0xb745f680f90212 0x212c473876d0d7e 0x20fc42088e511ae 0x7740fe88f11676))) (q (q (w 0x170c2e0805b0782 0x1bf43e58aa91546 0x2abc3e78a19065a 0x2fe41388a790f82) (w 0x27140f589ff0556 0x155c5f948879092 0xb745f680f912ca 0x212c473876d0d7e)) (q (w 0xff447888e511ae 0x10ac0fe883f1082 0x212438288871676 0x27140f589ff0556) (w 0x16c1e0872d03ba 0x1f2c55485c30b82 0x1f3c50c832d0dfa 0x9c453c87c1155e))))) (q (q (q (q (w 0x113c2d2484997f2 0x2712478c5a9110f 0x212642489e305fa 0x108a56ec32d0745) (w 0x2dfc4984b3b8056 0x2fa61388a7101ca 0xe8a5f6c4b50995 0xb725fec3310306)) (q (w 0xcb41558be90696 0x1eac53b81dd0dfa 0x7ac4f787b71412 0x21243da8271136a) (w 0xbf44e94bff97f2 0x27bc394810917fe 0x1ed413889b503d6 0x2ffe1f58bf91092))) (q (q (w 0x2ffc600c4ed148d 0x2fe442487b514b2 0xbf44da4bff84e2 0x2fe442487b51807) (w 0x189c1274c0584e2 0x8ac3a780870eda 0x238c57e87a9087a 0xd341418569121e)) (q (w 0x2acc1ce83a312aa 0x2dfc49883470306 0x2174473826903fa 0x20fc42088e511ae) (w 0xcb41558be9058e 0x6dc60289d30dfa 0x170c02d83c10e5a 0x29c43d98a730b8a)))) (q (q (q (w 0x1edc50487ab14ee 0x26d40f589ef03d2 0x21243da8bff07ea 0x165a043c27117f2) (w 0x1d1c04345c38d82 0xd7c3c4408797f2 0x112c35646c18a8e 0x2d44348483f8d66)) (q (w 0x26604c80be9083 0x2062424c6530f09 0x23d2471c135026e 0x8741c94b5191ae) (w 0x163c2e643938432 0x229a5bfc72d0bd6 0x154c26d4be996d2 0x12ec2a684da97f3))) (q (q (w 0x301625e84e097ff 0x28ea603c73d022e 0x15543d14c09822e 0x1e8a605c73d06f2) (w 0x11bc33e4c0d8aba 0x197432f8818981f 0x304e2c785c89823 0x1a4260ac5471571)) (q (w 0x1b1c2da4abd957a 0x229e46b88a6982f 0x23ba455c89d1155 0x2d4445948ef9626) (w 0x22d646288b49627 0x161a5a8c1590299 0x154c2c34c198aae 0x2444234c1b8922)))))) (q (q (q (q (q (w 0x57c09a8133011e 0x1db2047c17302ba 0x19443cf40918c52 0x22a646288a8826b) (w 0x1dbc46acb6911a9 0x302e3de8c0a96d3 0x1aca60ec0510b99 0xa60fc5ff093e)) (q (w 0x1ec47147e78fce 0x30860b9814d029e 0x1372611c7330b91 0x25405f4c258a9a) (w 0x309e39086c0812b 0x2d0a571c35f15c5 0x88c1a443898712 0x30a62c585b69687))) (q (q (w 0x2b6a615c3f30841 0x19443d44c2d8aaa 0x21944314c2f869a 0x30c6243869690c7) (w 0x11da619c58b0b71 0x2ed43d04c358136 0x127c2f98420986f 0x22ae455880c9873)) (q (w 0x294a61dc74f0de1 0x340914c3d89da 0x235c4594123824e 0x18e41e785a2824f) (w 0xd0419e822a9167 0x235e2c785c6867b 0xe7e3148afb073d 0x2ce240fc865103d)))) (q (q (q (w 0xfcc61c4b398e36 0x1b063a886c09873 0x1e9c3d1866b1769 0x2a441988934987f) (w 0x2954198892c9883 0x31161a687a29887 0x311e365874f05b6 0x198c57e8b05187d)) (q (w 0xe143d14b058e66 0x1e9a1c2cbb50456 0x2b2a3d2c7a50dba 0x6dc0fb47a788ea) (w 0xafe0dc82be83ef 0x19fa3b3c6250ecd 0x188433b467f8c42 0x100e1e084028cef))) (q (q (w 0x19e233dc6210cf5 0xf041ff46798c42 0x16461e2859087ff 0xf7a1fec3c107f9) (w 0x6dc0fa43df877e 0x7ee0db81fa83eb 0x10020fcc1b703f1 0x188433e44018782)) (q (w 0x192630f86488cfb 0x1932325c61f0c95 0x187c327464d8c3e 0x75e0da81d68c9f) (w 0x7620eac1b503a9 0x6d40ed41d9836a 0x2b2e3108b5283b7 0x36a5a9c72f1605))))) (q (q (q (q (w 0x188460740db8632 0x78e0d781e28633 0x12ca0f2c1af03c9 0xee41f344b38776) (w 0x70e0d681c287cf 0x19821e5c3b70795 0x186c2c646618c32 0x7160d681c48b1b)) (q (w 0x138a130c6f904c1 0x1c3c5bc44e38232 0x2de63848bce8c37 0x2b32441c70f1105) (w 0x1c8c5914bcf8e3e 0x1b0639086c09647 0x2d62442c7231109 0x87c5d84b59877e))) (q (q (w 0x2e363878b8c9763 0xe7a5c2c7231709 0x1864608439f8df6 0x304635f8c46981f) (w 0x2caa567c011159d 0x6b42d64b2b8556 0x1f963f280028b5b 0x32a001c7df0005)) (q (w 0x20ac10b40cb900e 0x201e41682168fbf 0x99a10bc831042d 0x21cc2144267906e) (w 0x20b643a84289057 0x10a2418c8790851 0x21f4214483790f6 0x21ce43f84b28853)))) (q (q (q (w 0x140a259c8810965 0x22842c64503911e 0x21d646586d28b1b 0x140a369c8cd0da5) (w 0x239443a450391ca 0x200e462880290eb 0x2032133c8c504cd 0x227440e480d913a)) (q (w 0x32e44e80ca903b 0x201240dc8651035 0x23743ef480590ca 0x20ae46e882a8fbf) (w 0x201a001c8df0005 0x237c416480791be 0x1fde46787f6905b 0x209a411c8cf1045))) (q (q (w 0x233c4364827919e 0x21b6467887290cb 0x20c210bc8bb042d 0x22543fc48319176) (w 0x1ffe44a87fe8ff3 0x204a400c8951001 0x22544374813912a 0x21ce44a888c90df)) (q (w 0x20da3f2c8950fc9 0x28cc00b4837912a 0x10ce219801690f3 0x5a1e1c3c3002d) (w 0x25dc00b43bf877e 0x21f6518801690f7 0x5a1dac3b5002d 0xf1400b43c18782)))))))) (q (q (q (q (q (q (q (w 0x10b62168016878b 0x5a21cc439002d 0x28a400b487f935e 0x223650e80169103) (w 0x5a447ca03002d 0x290c00b4895947e 0x228651b8016913b 0x5a45dca21002d)) (q (w 0x28b400b48c593d2 0x233651280169197 0x5a467c9cd002d 0x24ac00b48dd9216) (w 0x5600a843c802f 0x10f246fc97b0879 0x4421e400b8016 0x10f64ca88de8023))) (q (q (w 0x164243cc99510f1 0x6e406d45918376 0x6ae0d5887a81b7 0xed243dc99310f9) (w 0x6ec1e243b592f2 0x16360d9858c878b 0x220243ec96910fd 0x25fc446487f9316)) (q (w 0x22364ba888e9103 0x2272447c9a11129 0x26644504895934a 0x22864c188ba913b) (w 0x232a45dc9711189 0x261c46648c5931e 0x23364b688ce9197 0x5a467c90111b9)))) (q (q (q (w 0x145674017923e 0x237e3628b2a91bb 0xe62472cb4b0745 0x24061ab8ad91652) (w 0x24f2485c35f1699 0x211a495c32b065a 0x108a423c2af055a 0x127c2ff897787a6)) (q (w 0x4400a8a3a92f7 0x2424caca9b0016 0x1cec2e640918df6 0xb6a4e6c1eb135f) (w 0x156400849e990a6 0x2cdc1634a038a9e 0xe7250ec2ab0e82 0xd7c510c7411692))) (q (q (w 0xa0c3148c30944b 0x127c30684209453 0x17d433186ac945b 0x277432989d69463) (w 0xd7c1ab89fe9467 0x28fe5a58ab2946f 0x290e4ee85e113a9 0x2b3e54385e11551)) (q (w 0x2cae52b85e5150d 0x2cde2f085e71491 0x2d262eb85e11519 0x2d2e19683311245) (w 0x2d3637a86f71509 0x30c64a8835713d5 0x2402623c3c70b2d 0x7ac2e449018656))))) (q (q (q (q (w 0x312e32887869893 0x2b1c2cc86c70ed5 0x1e8a626c6fb114a 0xa341154c4f8eb6) (w 0x3f43f0428d852a 0x11ec240842898a3 0x3156315868e98a7 0x2b5262bc6e709c1)) (q (w 0x37262cc36b0202 0xae462dc4bd022a 0xb6a075c0eb027e 0x313a62ec0fd0566) (w 0x313a62fc7350ad2 0x157c4ca4c618e6a 0x319636882da98c7 0xcee19d821710a9))) (q (q (w 0x137a42ac23f03ad 0x14fc3c64c678236 0x3d41da4c6986d6 0xfb420d4c6b81de) (w 0x31be1f48abe98db 0x31c629485191329 0x2652639c4b518de 0x137c63ac5670ac2)) (q (w 0x12d4294873d0236 0x4400a888c98ef 0x1b2c16c4c798016 0x31f607c84de98f7) (w 0x2a8c00580111129 0x20c03880c098ff 0x32063d88c4e8107 0x16d204ac06b0129)))) (q (q (q (w 0x32162c58c838ca6 0x2622643c3650f11 0x32260d681b30b32 0x24d2082c10518a1) (w 0xb72628c92d07de 0x12d40d781b118fa 0x322e08082da98fb 0x2b52590c1191641)) (q (w 0x227c44b885315be 0x323e3148596991b 0xedc1de8a27147a 0x324e3a880909923) (w 0x1dba5a0c1191681 0xc9e1938c958eaa 0x20e04180951475 0x136a04ac71315d5))) (q (q (w 0x17c0984aeb8e72 0x45408c8a3a992f 0x302608e8c089933 0x326e12a82590f0d) (w 0x138264ec6510d61 0x31ec64d4c9f8236 0x136a63dc25504a6 0x21a2650c73907de)) (q (w 0xedc01183cb0fce 0x21a63d68b828047 0x328e12a825305ad 0x3252652c2310ee9) (w 0x15a450c4ca78642 0x1242dc4ca99296 0x9641298c289957 0x96645488d884a7)))))) (q (q (q (q (q (w 0x258a655c0471955 0x1aca656caaf0ad2 0x162c2cb4caf8cc6 0x95412b815e9963) (w 0x32ce1f785c684af 0x1db2619c7191865 0xe7265ac6350462 0x2f1c3b64cb786a6)) (q (w 0x32ee01c83be9973 0x32f619083510739 0x32d631a8b931969 0x2c00a801110fd) (w 0x329611a8ca4997f 0x30a2660c4b50a01 0x6d465d4cc38e32 0x331608d82ea9977))) (q (q (w 0x31e2663c53309b9 0xf846634c799422 0x33261ad83a0998f 0xb72665c7590f0d) (w 0x11342984ccd8202 0x19a45c14ccf8996 0x334e45a88d899a3 0xf02055c0810155)) (q (w 0x22f43304cd5802a 0x32de1908cb6917b 0x335e33381ef0b91 0x5400580111141) (w 0x6540414cd994c2 0x65642c83728107 0x1cf41f8811d09c1 0x336e1e6841a86e7)))) (q (q (q (w 0x157c0268995092e 0x1cd463784db09c2 0x1e2a66ec3f1096a 0x2d143c5c78d0d7e) (w 0x46c4b0478d8742 0x3386589878a99bf 0x338e64c8c7509b9 0x2b7c16d86cb1645)) (q (w 0x2aec61b4ce59586 0xa3e3dd8297051e 0x165a61bcadf0f11 0xd8c16d4ce797d2) (w 0x33ae25a8ca099d3 0x33b62f983ef0841 0x33be24684971329 0x1f74678c84d1589))) (q (q (w 0x132c22683de99e7 0x33de00380ef19eb 0xd645bacb751741 0x258c29f8aae99f3) (w 0x136c02c811e99f7 0x4465d4cfd89be 0x340600583de99ff 0x171a681c4cb089a)) (q (w 0x22da682c79f0dca 0xe3461f4d0790a6 0x2eae1988baa871b 0x21da61fcbb70739) (w 0x31fa43bc53b0a6a 0x1e1a63fcaa3002a 0x2b7c5af4d098e46 0x25425afc7231586))))) (q (q (q (q (w 0x2d4a685ca570ad2 0x2b7c55b4d0d8f66 0x15842b38c789a1f 0x344e40681309a23) (w 0x129a68ac7ab163d 0x1e7c5514d1788ca 0x5a68cc6210c4a 0x335268dc0f301ea)) (q (w 0x227266ac3e907e2 0x347654b80150022 0x216c68fcac305b5 0x33963918ce49a43) (w 0xfbc67587970b9d 0x349607783c09a47 0x252646c7231919 0xf442114d27896a))) (q (q (w 0x1daa694c49907a3 0x2bec1d14d2b8ea6 0x136a57dc32f0c62 0x1082696c3e90ace) (w 0x3bc68d4d2f80d6 0x6e45cf843c9a37 0x3392698c3c50782 0x9cc0fa4ce586b2)) (q (w 0x34a2699c5cd0b8e 0x2cf42544d2980e2 0x188c2c84d358842 0x108401684188b23) (w 0x34e607784ca9a6f 0x2e0c69dc2770cf5 0x114468a4c6198c2 0x34fe026841a9a7b)))) (q (q (q (w 0x2d6e3a88b5b0741 0x13726a0c5090ecd 0xf0a6a1c3f1023a 0x19a45d94d45897a) (w 0x14fc1af878c9a8f 0x1cac3d9874c9a93 0x35361f084209a97 0x19f26a7c10112a5)) (q (w 0x9f46644d5188d2 0x332612983a084fb 0x1bec1e486330b2d 0x13d42798a528793) (w 0x4041ab82da9aa7 0x355e0f682149aab 0x347a6acc04b07cd 0x2acc5d5885b0d96))) (q (q (w 0x285268fc10106ae 0xd5c0af4d5b89ea 0x77c16c4d5d8202 0xb726afc72706aa) (w 0x1f940828d6183c2 0x16d26b1c833105e 0x2f222ec45d08b2 0x136a013c0bf004e)) (q (w 0xd5c16b40bd8abe 0x1c9c6b14d658202 0x171c04385c89ac7 0x1db26b3c72b0f02) (w 0x11bc1ff4d69865a 0xf022dfc5bf1ad7 0x147c28980cd0016 0x75a6b6c0590996))))))) (q (q (q (q (q (q (w 0x122c2c34d6f87a6 0x2bba6b9c55b1ae3 0x28a6bac6530ea2 0x28e0b3816504ea) (w 0x22a13ac87511e5 0x90c017845302a2 0x100a017c0b9017e 0x1c14265415188da)) (q (w 0x18a43a888409aef 0x35e646186949083 0xa3e3998663051d 0x30726bdc5bf0f3d) (w 0x18e435a4c1d809e 0x2b26564857a9afb 0xcb43148ce70ee9 0x17844df4ce78dfe))) (q (q (w 0xd0c4794d7f936e 0x2f626c1c7511b03 0x122434b4bd98f62 0x137c23683fe8d2f) (w 0x1cbc25e8d8589c2 0x19541f185b49b0f 0x3626329878a87c7 0x26fa6b7c3d51add)) (q (w 0x1e226c5c9b90bb6 0x7442d24d8d8d72 0x9c42e44d8f8c76 0x163c3f142718b8e) (w 0x1c8455b4d918bd6 0x365627489b29b27 0x21f26cbc4b509c1 0x2dfa6ccc0f501de)))) (q (q (q (w 0x15a44a24d9b83e6 0x17ac2c782709b3b 0x1c7c4244d9f8e5a 0x162c37d8c8e9093) (w 0x36861f78418991f 0x313a596cb2d0d1d 0x13cc4d84da38e56 0x369e3db87a29b4b)) (q (w 0x180c6d4c4ed1361 0x36b624f86b49b57 0x1e1a6d7c4ef1365 0x13b44d94db19626) (w 0x36d608e8d969b67 0x36de2c585d50b31 0x36e61978ca50745 0x442458d3f15cd))) (q (q (w 0xfc428984c70a3e 0x36ee24f85869a7f 0xb660d781b105b1 0x1c0c6dec58f0de1) (w 0x370617f89ac9b7f 0xbf44d64dc39402 0x33e26e3c9cb1b8b 0x17e41ff4dc98306)) (q (w 0x13a45114dcb8c1e 0x373e30589ac9b9b 0x23841cd8bbd0f0d 0x21d4464885d11e6) (w 0xef41dd82ab065a 0x288a5dec3590ea2 0xcac4944dd189ea 0x1d0412c85969ba7))))) (q (q (q (q (w 0xedc37b85e11bab 0x13dc50d4dd7877a 0x375e3148dd69bb3 0x19bc6edc3eb0b8d) (w 0x198c3cf4ddd8e66 0x23245d14ddf8e66 0xef41dd82ab065a 0x378639c8cb29747)) (q (w 0x19a46f1c5590f49 0x5400583b49bcb 0x28f26f3c491076b 0x37ae37a8de98a42) (w 0x13826f6c2590b35 0x234c3a04def8e72 0x37ce3a888751be3 0x14026fac24903a9))) (q (q (w 0x126c6f345018e72 0x379e1e984ca8937 0x287a6fbc4f71436 0x37de2778df7096a) (w 0x1e926fcc3ef083d 0x1dfa6fdc6690ad6 0x1914384875b0682 0x22264f488888c8b)) (q (w 0x1d026fec4ef143d 0x163c30d4ded9bda 0x38061e985a69bff 0x161a701c0f91635) (w 0x1fc44564e058926 0x137c23684e09c0f 0x382e39784de9c13 0xb1a706c6091a95)))) (q (q (q (w 0x322a707c8c9107a 0x1eac6d14e118556 0x384e396874c9b47 0x11342654e158bee) (w 0x38662798a1a9c2f 0x2afa70dc60f1359 0x15947054e1d87ea 0x3886690839c9c3f)) (q (w 0x388e1f785f71679 0x126a712c6510b69 0x1d44591449b945e 0x2b643948b769c4f) (w 0x253450f83570222 0xeec1dc855d0aaa 0x1d3c6224ad98a66 0x1cb42f8874c96ef))) (q (q (w 0x38a62f58e12988b 0xeec1dc810909a5 0x38b61b58e109c57 0x38be3a6872f143d) (w 0x1ed4718c72b1605 0x386e70d8a1a9c67 0x23242da874f0269 0xef41dd83b9115e)) (q (w 0x3942918928826b 0x38de0cd85869c6b 0x38e626d805909bd 0x137271dc4f31445) (w 0x1d321fbc11907ee 0x12d471c4e3d8e5e 0x4d45204e3f8e5e 0x390640e8850826b)))))) (q (q (q (q (q (w 0x16d2721c2fd1395 0x2904329835919c2 0x1f0c3d58a351402 0x39161de83b90f7e) (w 0x137423384bb0021 0x1cbc2108b3d09c2 0x1392723c04f00ae 0x1f2c3a64e498232)) (q (w 0x15c2704e4b8e5e 0x2ef637e8bbc9c9b 0x393e39685f71605 0x1e8a728c5f11605) (w 0x168a69dc79f1a76 0x1bf41634e5387a6 0x7dc02e4e558556 0x396619582c69caf))) (q (q (w 0x38e26f3c70f1bcd 0xb6a72dc6dd0dce 0x379a720c15d1c82 0x60c1ce4e5d81be) (w 0x155c5904e5f8662 0x398e15582c69cc3 0xd5c732c1790739 0x126e008849a9ccf)) (q (w 0x126a1dac0110769 0x126e2248491145e 0x1d021daca2f0769 0x9ac3584e6991a2) (w 0x28043a88b8a9cd7 0x1d043e88a4111a6 0x37f425a8c1b18de 0x147c51e83b51252)))) (q (q (q (w 0x37ac29085130a46 0x15f46758dfc9717 0x175c51586651766 0x147c1da8b8b1cdb) (w 0x127c30685210a26 0x289c38e8a2f1bb2 0xcc467c8a409717 0x2ecc1da89290cd2)) (q (w 0x144c291851f147a 0x2802737ca2f0a42 0x37ac3068e6f05f2 0x2e2c2c2858302de) (w 0x2e2e6ec89e7135a 0x10640288c6b1bed 0x127c388897b07a6 0x2e2c27b8a1b0bfe))) (q (q (w 0x37ae30389ac9717 0x1d026fbc24d0c99 0x12e46f34cd399a6 0x39c62c785a89cdf) (w 0x28bc6358d3f1bf9 0x1bac6f58b8898d7 0x31ac6f385210a3e 0x2e2c517871107a6)) (q (w 0x14846eb8a3c98d7 0x279c5138a350e3a 0x2e2e6ec8b8b18d6 0xb1a635c3590735) (w 0x11a43d24d3f967e 0x39450e4dd988ce 0x148c49483370df2 0x24a638e8521147a))))) (q (q (q (q (w 0x28ac1e983eb0831 0x174c2f385db1436 0x1c746eb8a271252 0x144c1da8521147a) (w 0xfa46fe4dd78a3e 0xf4c7368a269bd7 0x14845178deb0832 0x174c28f8513076a)) (q (w 0x12d42a98aea9bd7 0x28ac50f8aeb87ea 0x37ac50d85df09d6 0x13ae28f8513076a) (w 0x37ae1de83bb1be5 0xb6c3a788751095 0x30b41a6879f01f2 0x12d42a987a50e6a))) (q (q (w 0x19a46fe83bd0776 0x13ac6f58a410f72 0x28f41da8dd7146a 0x1c7429085130a3e) (w 0x2e8a275c6f90556 0x179c4944ba38ea2 0x126c2458a351436 0x13ac2248513076a)) (q (w 0x126e4f38b8b1396 0x17ec39c83ef0b9d 0x24a63918bbc89d7 0x290451e8a351402) (w 0x1ed43e087cb0f9e 0x213c45a8c849717 0x38445158a27146a 0x174c2fc86050c16)))) (q (q (q (w 0x1cbc2ab874d129a 0xd643918b8b0772 0x2222427cad91482 0x22261558e2b0212) (w 0x222450f884f0601 0x2b64520872306b2 0x126c51c82c1072a 0x2eea427c53313ce)) (q (w 0x321409a4889865e 0xaac37f884f0e4e 0x272c5008a2b144e 0xbf417f85f90c0a) (w 0x28e44f383b9135a 0x1d242e988af0936 0x28aa09ac49b1472 0x1cac3968a411906))) (q (q (w 0xee42e981350e2a 0x22bc24d8a39077a 0xaac1ac82da826b 0x272c50081090e93) (w 0x287c4d682fd05fe 0x1c54395872f1482 0x2b0c09a8b03109f 0x4d624d8a3913ce)) (q (w 0x253624d8bfb1471 0x1c0c64885d5144d 0x213a56cc6f30e02 0x1bf43a886d310a6) (w 0x37a415583bd0776 0x2b643a689e70e4e 0x2534515849b1472 0x28e46e381351146))))))))) (q (q (q (q (q (q (q (q (w 0x1cac52043bb8936 0x28ac56c874d0776 0x228c24d8a39129a 0x157471b43bb826a) (w 0xb1c2938dd28da7 0x289c37f8e351922 0x20f417f86051402 0x126c51c81351146)) (q (w 0x279c15583bb0ba6 0x126c51c8dc7135a 0xeee3968e50826b 0x28f452086fd1745) (w 0x280438285211a96 0x126c51c89ad05fe 0x373c4f389cb0e4e 0x28d41dd8a2b1b8a))) (q (q (w 0x4d624d8a39026a 0x371a427c24b0c99 0x28e44f381351716 0x12ec71c41358936) (w 0x386c09a8e3a8937 0x2b6609a8dcc929b 0x2536382894d1c5e 0xb125c5c32d0589)) (q (w 0x391c2e64bbb967e 0x17dc1f7872f1a66 0x165c37f8e42977b 0xef41db8685135a) (w 0x4d470c8a229923 0x2cc43438c909b9b 0x173c51381dd0322 0x23ec3c586511b3e)))) (q (q (q (w 0xb6c67288531146 0xfbc2fb80f90a66 0x288c6e6850119d6 0x12d4155872f026a) (w 0xd643918ad9143e 0x1f0c50087ab1482 0xb6a648c9e7129a 0x14cc4298e0b01f2)) (q (w 0x17546428e45116e 0xd6439184b50772 0x1f0c50087ab1482 0xfa4105841e9b9b) (w 0x14643bc83b50b4e 0x13cc50d852907a6 0x26b46e68a270c0a 0x4d45118c911456))) (q (q (w 0x287c4f382ab129a 0x1a2c2da4c9195b2 0x1dd40c883a30d0a 0x1fc4457885d11da) (w 0x37c163883d167e 0x288c1de83b91bce 0x2b6450f84b50556 0xcb44f387270dfa)) (q (w 0x386409a8c91147a 0x339a6e6c1351446 0x37345138dcf8baa 0x324451e83bd076e) (w 0x388c1da43b79b86 0x31bc691855f0406 0x26b42798a1b19d6 0x1f5c397874b096a))))) (q (q (q (q (w 0x32441db8a2b1b82 0x253434081351446 0x2ef21dacad9143e 0xed46e343b78b1e) (w 0x29043918ba2876b 0x1bf43e687b31402 0x272c5a987bf147a 0x28d430489e71b8a)) (q (w 0x2b6450f43b5876a 0x4d45118e19076a 0x253624686b2876b 0xed451c81351ba1) (w 0xed61e98418826b 0x279e1f4848d0bfe 0xe72513c3eb0841 0x119c20d4a2b8316))) (q (q (w 0x2e8e33486b295b3 0x137a648c3ff09b5 0x1bac2d14dc18976 0x16a46fa85a29b87) (w 0x108a6e2c6db0dd6 0x1cf41754dc7893e 0x374621785709b9b 0x33426e9c5550f3d)) (q (w 0xee46414cd18ab2 0x91c0ea43b9877a 0x375e196839c9907 0x27926f4c0710835) (w 0x12446a34deb8212 0x35126a3c7b90856 0x1ce426e84df07f6 0x11bc02884029a8b)))) (q (q (q (w 0x171a6f9c4190846 0x1ce46604df58e66 0xd8c1b488189983 0x386601c81d49bfb) (w 0x30d270dc58f1399 0x17741f14c35891e 0x1af435b82da87c7 0x12e407787e89c57)) (q (w 0x2fae0668bea9c5f 0x420a3c315028d 0x2a3218ac48b092a 0x24e271ac5df0bce) (w 0x38ee0728e378a5a 0x347654b800b1a39 0xb3e06882cf057d 0x2f2423c847058d))) (q (q (w 0x1dba05ec7350976 0x852721c751066e 0x72603781c90522 0x1dd2148c5ef1c35) (w 0x11d433d4e1b8472 0x386c1624e4584f2 0x386e5638b3f066a 0x2e2a723c2fd12cd)) (q (w 0x2eb45c5c1ad0362 0x2eb64b586fd065a 0x19825c5c6fd1715 0x3340d546619172) (w 0x394627489849173 0x2634736c6530b6d 0x6bc2ff85ed132e 0x25f2739c5d30366)))))) (q (q (q (q (q (w 0x13bc4cd4e7589ee 0x304e0f78c129cef 0x259a73cc0ef0355 0x30cc4c64e7b85de) (w 0x30ce0d783e107de 0x6aa734cac31cd1 0x6ae0058011002a 0x261273ec10905b9)) (q (w 0x12d46f34e7f89e6 0x25041a68c5e9d03 0x6c40d78ccd05b2 0x148427a898485b3) (w 0x391c741c99b18bf 0x6c40d78bcc9d0b 0x42416c89809d0f 0x6bc5e682dd1346))) (q (q (w 0x163c65942d98362 0x12ce41884b29967 0x1e1a418cce10b6d 0x159c0d54ce1909a) (w 0x2122744c9910ac2 0x6bc7364e8b8a66 0x14dc3c24e6d8366 0x391c73b4e8d8ea2)) (q (w 0x3a3c58589809d1f 0x35944d180f91282 0x236c4298e8705ba 0x266c38e81b1035e) (w 0x2c2e73d896f1c8e 0x15544d187511739 0x267c0d881af0a66 0x260473d896f1d0a)))) (q (q (q (w 0x1b473c4b9d9d1e 0x265c4c4897b1bce 0x26342ed85d712ce 0x12d46938b9d19d6) (w 0x13d427b898512fa 0x1bd438e8b0b0e82 0x391c4cd8e85133e 0x3a3c4c08e7b12de)) (q (w 0x2c2c17c89729617 0x1d0412c8c889617 0x2c2e5858966973b 0x391e4c486291911) (w 0x172473cc46f07f9 0x322431489969cf7 0x174c302860b1312 0x3226585896b0dfa))) (q (q (w 0x3a165858b8b12d5 0x2c2c4b586fd1c8d 0x14ac28d81aa9c8f 0x17847234e879322) (w 0xbfc73b4e8f9312 0x2cfc742897312ce 0x163c2958b889cef 0x26344c4870f07a6)) (q (w 0x26444cb85db0bc2 0x19a44a64e918ba6 0x7b41f985cc929b 0x1cac3db874c9d27) (w 0x2cfc7424e958e0a 0x266c17b89669d2f 0x25ba74dc4ef1d33 0x6c40d78e9b1cfa))))) (q (q (q (q (w 0x108a73bce771096 0x112c2d14e7d8896 0x3a763318d669d37 0x39dc74fc521133d) (w 0xcac296891c9cef 0x394673b8e509d43 0x39de5858ea112d5 0x26219ec66b0679)) (q (w 0xd7c1ce40998512 0x304e39d8c129d47 0x1ca438d8e9912dd 0x17c474e4e519ca2) (w 0x2eb65858bac9d33 0x268c1ac899f0322 0x352c4b787bf130a 0x182c17b8b531c96))) (q (q (w 0x39444c0870512ce 0x3a7417f89729d3b 0xf1c06f8d769d3b 0x3a7674e89669d4b) (w 0xfbc5bf8203083d 0xa402688b89d4f 0x39444c0841f09c2 0x31f42b489409173)) (q (w 0x268c41e8ac31aca 0x60c1958b730586 0x22e41f48e87123a 0x37c753898d0e4e) (w 0x6c40d78de707a6 0x1cbc585896b035a 0x25cc17b896f096a 0x259c728898105fe)))) (q (q (q (w 0x22e46bb4c7d92fa 0x39444c084b50e5e 0x167434583a09173 0x212c56188a510b6) (w 0x25041ab8d6502f2 0x22e41e383cd1d12 0x17544c683ef19d6 0x25f463e89890dfe)) (q (w 0x25ac0d981ad035e 0x25bc74e89971616 0x174c17f897305ee 0x22e64b38e511302) (w 0x22e45a987b51cfd 0x359672889810ba6 0x3a5c4cf87c11cfd 0x35944d18b991096))) (q (q (w 0xbfc4b789731172 0x6bc2e98b5305ee 0x39444c08b0b12d6 0x3a845b948b992ce) (w 0x267c3e089850322 0x6bc5cc884b1d2e 0x2d4c585896b0362 0xbfc4b982f712de)) (q (w 0x35964b38e511302 0x22a472384f318f9 0x267c4c28b8b1086 0x35944d187ab0f6a) (w 0x25ac5a982ff12e6 0x260474e89971616 0x2e2e45c89671ca2 0x31f67428e071911))))))) (q (q (q (q (q (q (w 0x1eac3db899f12e6 0x212c73b8bba9acb 0x1c9c63e899f05b2 0xbfc17b897312de) (w 0x26340d681b11aca 0x18144c486ff0bf2 0x2c2c4b589671716 0x267c2908e7e85b3)) (q (w 0x16dc45888a51912 0xb644d186530e3e 0x183c2fc897d131a 0x6bc4b388b91716) (w 0x6ce74e89970366 0x39b20d5c9910355 0x2c2c4b586f919a6 0x6cc4cd85db0e32))) (q (q (w 0x1ad4234867e85b3 0x1be45ce48b98d5a 0x2c2c4b581b31336 0x2e2e0d98e829323) (w 0x2e760d984f51335 0x2e2c4cf4bbb930a 0x2eb45bb876e9717 0x1cd42aa8dbb02de)) (q (w 0xcb437c8e511302 0x1fc44768b0b12d6 0x2e2c0d9899b1d0a 0x2e825bbcb9d130a) (w 0x2c2c4b5832d0df2 0x266c74287f111da 0x39d263ecb8b0366 0x266c63e89a316ee)))) (q (q (q (w 0x144c0d54b778366 0x260460d81ab8a3e 0x31f65ce89851ca2 0x174c32886270d55) (w 0x1d443a087850eda 0x14cc2aa89a30e2e 0x25f424f8e511302 0x234c41e8adf09ee)) (q (w 0xb143f888ed167e 0x31f40d0891d066e 0x2ddc4b98b9d130a 0x266c37c81ad1716) (w 0x6c4585896b0366 0x136c39e896e9913 0x6ac38c83e9199a 0x2b0c6448ceb131a))) (q (q (w 0x25f416284b5107a 0x24744a084f7066e 0x261463e81a1033a 0x6b40d881af173a) (w 0x266c37c8e511302 0x2e2c585896b0366 0x1d025bbcb7712e6 0x39747474c7d8bb6)) (q (w 0x234c3f888a50592 0x1be40d681b111b6 0x2c2c4b581b31336 0x12d45bb89971716) (w 0x136a644ce511302 0x30cc4d18cd38aaa 0x1d0445787150e2e 0x262474785e11146))))) (q (q (q (q (w 0x25ac37c8e511302 0x2e2c5bb89971616 0x2e744c281b31336 0x22bc38a8e7296ef) (w 0x20f426d84191346 0x154c24583e918de 0xf4c06f81ab0592 0x25f46448b771bce)) (q (w 0x1be40d681b109ee 0x2c2c4b581b31336 0x260425a8b9d130a 0x18a44c84b779ca2) (w 0x3a444cf89971312 0x25f43e487d11bce 0x2ddc27a84f7130a 0x260425a81b31336))) (q (q (w 0xcdc06f891d1ca2 0x212c59f82c50592 0x266c37c81ad0362 0x2626585896b0366) (w 0x333416e8e031281 0x6bc3e4899f1312 0x260425a8b770362 0x1ce438b8bbb1ca2)) (q (w 0x266c4cb82d9131a 0x1f4472889810366 0x2eec179896f16ee 0x13842368e8685b3) (w 0x2f344b7873d09be 0x25cc0d881af1586 0x26267288981096a 0x20f47428c5f133d)))) (q (q (q (w 0x267a4c6c1b31336 0xd7c0bc8bad0a5a 0x2f344b7811b1282 0x24744c68ac31312) (w 0x26040d881af01ca 0x25ac16c89731ca2 0x2eb474f491d9616 0x46c4a0835f02f2)) (q (w 0x137a4a0ce511302 0x261425a89410afa 0x25bc39e8b77173a 0xb2441e8ac3179a) (w 0x6bc0d881ad0df2 0x6cc4cd8b0b12d6 0x25cc48e8e511302 0x12d44c041ad85b2))) (q (q (w 0x31bc0d541af9ca2 0x13d427b898512fa 0x6cc4cd8e511302 0x259c0d781ad1346) (w 0x6b61de858c8357 0x34520d7c4551bed 0x12d470541b18e02 0xb663d886448367)) (q (w 0x9c21dec5d71985 0x12d470f42718e5a 0x16363978b1a88ab 0x36fa322c72b1b4d) (w 0x1cf46da491d8e5a 0xee638f83b89283 0x32124b3c72318d1 0x5d4480496b8baa)))))) (q (q (q (q (q (w 0x25be2f18a289203 0x35724b9c71319ed 0x346c3497d82f2 0x5f60be827c9303) (w 0x390a13ec4371a8d 0x1c7450e49858dfa 0x26361ac8b5e9313 0x31ea4c8c18b1755)) (q (w 0x1cd463049978e46 0x267e0bf8d489337 0x28924d1c7391a45 0x1c7451f4a1d8e2e) (w 0x242e38b890a944b 0x32d2514c6fb1971 0xa0457d4a3f845e 0xa9410c82a695f7))) (q (q (w 0x15bc21a8572854b 0x172c36f85ce854f 0x15ce38f896a8adf 0x3a322e5c4b912e5) (w 0x1be44c445cf8e42 0x25ce37d8a3e92d7 0x26264e080751229 0x28fe4e0806d1475)) (q (w 0x20c2585c0cd1809 0x5467f48318e3e 0x2d7e0e082c89637 0x26aa5bbc7af1705) (w 0x16443784b8b85fa 0x2eae2748a06973b 0x381c2cd4bad9412 0xf7a5ddc6ff0592)))) (q (q (q (w 0x167e70b80390b3e 0x2f3638d8725151d 0x78a602ca7f197d 0x3d46924c338082) (w 0x14fc29c8a6898bf 0x254c29b89648a73 0x1c744ff45398a72 0x17945284c618e2e)) (q (w 0x1bc259bcb371502 0x27b23cac7950f22 0x2992634c71b0e3a 0x31ee63489fb0e52) (w 0x233a5c9cb930121 0x244c008800b002a 0x32263d58b82990b 0x1dba65ac37f1819))) (q (q (w 0x34841cd4cb9865e 0xd6439182ab197f 0x33de053857a9987 0x33fe026805109b9) (w 0x351257acaf50e81 0x4c0038557022a 0x1ce41f78bfe9a2b 0x34861ea8de897ff)) (q (w 0x348e3ab85410f09 0x6ac2a085451031 0x23b4431839a9a4b 0x1cbc3df8b009a8f) (w 0x23e0d5808e9603 0x3082471c1ab11c5 0x6ac6074c218356 0x1f6e0d587da981f))))) (q (q (q (q (w 0x1f9a001c1ab0005 0x6ac3f047e78356 0x1f960d587e48fc3 0x20d2419c1ab1065) (w 0x6ac41748358356 0x1f7e0d587de905f 0x85a403c1ab100d 0x6ac40c42178356)) (q (w 0xcee0d5833a9033 0x412011c1ab0045 0x6ac6b141058356 0x35760d58dfc9a93) (w 0x39920d5c1ab108d 0x14844da484786be 0x21f26b2c4f51ac7 0x35944e14d8781da))) (q (q (w 0x270c29689209acb 0x211c6d3c32d0656 0xcb45d04db590ba 0x14b437f89c31b7f) (w 0x3946f38921136e 0x26c46da8ac701be 0x13a44d984b509e6 0x2f563628bd49bd3)) (q (w 0x2f5416386b71b19 0x369c423885b15be 0x2cfc29f835f1bd2 0x1cb44f94d8d9b6a) (w 0x36d61ea841e9b4f 0x1ae45ea817f175d 0x37a61af853f0f12 0x20a63f2882903c9)))) (q (q (q (w 0x37de4f885d713e5 0x39427a8ab51555 0x37a41af853f156e 0x37f62828570956b) (w 0x2972701c4e108da 0x37fe5228a5b1bfe 0x2492659c5ed1965 0x27f2703c52d05ee)) (q (w 0x38446c68e0705ee 0x20ca703c35f01ca 0xbdc4f64e0b8fca 0x381a721c9b31c3f) (w 0x5fc1ce885b1586 0x37a41af853f156e 0x13ac6a94ab5956a 0x2a3c4fd89c103d6))) (q (q (w 0x2dd44fe44eb94ca 0x2ebc07289250a5a 0x1c5c39184eb05ee 0x2ad435b87210e3e) (w 0x14fc5ea878b0ca2 0x15ba275c35f02fe 0x17dc66083ef05d2 0x13ae2758d8c956b)) (q (w 0x363647d88630739 0x13ae0bf835f09d6 0x37a6124823f0d5d 0x162c32985d51061) (w 0x1a43ed87f49063 0x20bc41381e28fb7 0x1fd63958c8883c7 0x3226395872d1525)))))))) (q (q (q (q (q (q (q (w 0x5400580111195 0x33845cb4e0794e2 0x391e0ef865f06d2 0x12f439e811709bd) (w 0xcf619e8bd89ca3 0xa45ecc4490835 0x206272ec3cd1c2e 0x1c645494e658c66)) (q (w 0x6dc5e24e6d8e2e 0xb1c01085ac978b 0x116c34745ad858a 0x234456f86590f0a) (w 0x173222dc8d91186 0x39ce39c81ed07f6 0xd5c16d8b291565 0x39de014841a9ceb))) (q (q (w 0xaac394810905b5 0x2a5c14d89bc9cff 0x1c3c2f68e529d07 0x3122729c6230c3e) (w 0x16c2e34c498e76 0x13bc5304e858b92 0x39261fd8e489d0f 0x3a0a3bfc7010efd)) (q (w 0x1d445664e838bb6 0xf4c38785a2959b 0x2102744c6230c3e 0x18943bf48418ca6) (w 0x150c607477f8c3e 0x1d02746c787156e 0x32425b4c75116d2 0x1cbc71f8e8f896a)))) (q (q (q (w 0x3a5e31888189d23 0x3a76551872b0f41 0x29fa6a6cd4d0ae5 0x121c5278d4d0c36) (w 0x22bc4618b0f08f2 0x194c3a088d111b2 0x121e37c87270c46 0x2a8c3d087351d0d)) (q (w 0x276c54d8e83090e 0xbe410782ff13ee 0xbcc1d88211040e 0xe9c310862504f6) (w 0x10ec21b8299190a 0x26f414d8a970862 0xec60728936874f 0x1bc2243c4f51c0d))) (q (q (w 0x188c31284b50e7a 0x293a587c713056a 0x381c13884f30bee 0x10dc21886210f9e) (w 0x33aa642c6230876 0x293c66c8a710afa 0x2a6c27b84ef09ea 0x10ec21b8431190a)) (q (w 0x45c6908878990b 0x15c15181f50942 0x37842e885fb0be6 0x29c466083ef0e72) (w 0x13bc27a8a4f19b2 0x894310821f09ee 0x188c21d84370862 0xe9c7278a8a8547))))) (q (q (q (q (w 0x35dc00383de90f3 0xbec2f582cf057e 0x12d458186f105ea 0x293c2768cd90e0a) (w 0xa8c54d872d10f2 0x10c41148625190a 0x2a2c311843b086e 0x14b449b42cf874e)) (q (w 0x9c470343a7953e 0x169470c85a28863 0x188c30f821f086f 0x21e607c89e88877) (w 0x2a6a4f4c2010b91 0x17e44f442a38546 0xa8c39686230c42 0x1f2c25286aa93d3))) (q (q (w 0xa842f8827114e2 0x87c15189e9053e 0x188c30f82250c42 0x5e4485429f859e) (w 0x15542ab8aa312ba 0xa8e1678a1104f6 0x1692252c32d153d 0x8a41128a7f038e)) (q (w 0x31220e3c6230c3e 0xe9a485c6230c42 0x1ea21d3c32b065a 0x1ea24f4caa30ad2) (w 0x312631086250aaa 0x71e53f8711038d 0xd5c1ac89e912b9 0x27a63108625069a)))) (q (q (q (w 0x8de11b823b0b31 0x31ac642c7351545 0xb3c508827b13d2 0x35361f88c5e98d7) (w 0x27a64f483591909 0x9ec1d082ef13ee 0x236c43182cf1422 0xa7c54587190e82)) (q (w 0x38662918936990b 0x29845388c850306 0xb3c50884ef09ea 0x1bdc14f8a8b0bae) (w 0x3a2452741c7838e 0x32162eb85df14fe 0x29c44ae82a318cd 0x27dc27a81790e7a))) (q (q (w 0x236c431839b18d6 0xe9c642874111ca 0x2a2c38c827b096a 0x71c4ed86f9053e) (w 0x71e74382cf1422 0x188431287351ba5 0x2c1e3808b068547 0xbdc1c74c678e56)) (q (w 0x1ed43d0879f0aba 0x8a411286210c4a 0x4ac16d4c6b8e56 0x27a442d8baf1586) (w 0x1bf41968a610746 0x276c27481910556 0x9ec17b82fd13ee 0x31ac53882cf1422)))))) (q (q (q (q (q (w 0x2a6c6338a9f059e 0xbdc4fb4c6b838e 0x2a2c6358727190b 0x31ae0e38a9b053e) (w 0x21026e9cb170735 0xbf454d48418baa 0xe9c6614e83838e 0xb3c508827b0212)) (q (w 0x21842bc8d789987 0x29c40c883a10f1a 0x2984397874d0f82 0x2a2c329827b1986) (w 0xb3c5088701053e 0x175454f82f713ee 0x2a2c38f827b1082 0x2a6c6358aa3053e))) (q (q (w 0x15e674189db038e 0x4ac58084a5058d 0xaac66182db14c2 0x284414f8a8b0e3e) (w 0x2b0c59f8c85059e 0x6341d0885b10ba 0x15e454b829d1226 0x31ac5518a1104f6)) (q (w 0x1bfc16781c71536 0x321214fce8313b6 0x81c2d244a586b2 0x129414f8a7f0e06) (w 0x71c54d8c6b1546 0xb3c50886230c3e 0xa7e38785a4838f 0x26f20e3c1c71379)))) (q (q (q (w 0x1d020e3c1c70422 0x13a453042cf8dee 0x208c417457993d2 0x15743d449138386) (w 0x1cdc1c58c0c98d7 0x7dc02d8940990b 0x16c7264cc383f2 0x393602d83fe9af3)) (q (w 0x2df2741c6571031 0x26f25bec6230c3e 0x1cac3a64e9f85ee 0xbfc4de4ea18e02) (w 0x14dc71e8a609d4f 0x9c454586530f16 0x71c3568a970c46 0x29c2356c61f0c42))) (q (q (w 0x2b7c3568e3d8a42 0x1dfc18e839d10b6 0x3a9c50883590e02 0x3a845518e9f13ee) (w 0x149c49b46ad953e 0x1ab40c8818314e2 0x149e54f8ea71422 0x3a72356cb651cfd)) (q (w 0x1884312834d06b2 0x1ab45a98a6096cb 0x27dc5b281911d3b 0x284417e89db065a) (w 0x3a8674f85271d4e 0xcb44fb8b651d39 0x3a9c50882fd13b6 0x29c2293ce9f0a4e))))) (q (q (q (q (w 0x60c49b8ea10a46 0x149e7538a110a4e 0x1894395855d0f3d 0x149c4de49378c42) (w 0x2d963a8876c8a4f 0x149c3e084e914e1 0x3a8617e89bc9d3b 0xd6429683b1175d)) (q (w 0x3a7c1d382a913ee 0x6447448a7f0dfe 0x3a7453084b50de2 0x1c043a186230c4a) (w 0x1eac5518ea71422 0x1f045388ea113b6 0x13cc52743a78a4e 0x149c3e08a71074e))) (q (q (w 0xb6c06285ac874f 0x2440f082ab058e 0x1bf41968b991112 0x23ec3f888530ea2) (w 0xd6456688f3158e 0x27dc0ee8b98818b 0x188c310890b0b92 0x2b0c6af8d488763)) (q (w 0x216c0e081bf01c2 0xe745f78baf0eaa 0x13a453089e9187e 0x26f417b89f70556) (w 0x18a475089db065a 0x2a7c51786150df6 0x18846b38a8b074e 0x6443d98a970c46)))) (q (q (q (w 0x284429387b514e2 0x15e45f746159d4e 0xcb417b89f70556 0x3a844ed843b0dfa) (w 0x185453f8b7d037a 0x28443da8a710322 0x1d1c1d38a9f1d4e 0x33e44fb45798a4e)) (q (w 0x3a844ed832d1d3e 0x28440c88a9f0df6 0x3a9c2bc83a71546 0x12941558bee8c2b) (w 0x1bf419682f713ee 0x6f475089db0876 0x64430a8a7f16fa 0xe9c54f8ea71422))) (q (q (w 0x15e455185270e8e 0x1c8c0628a8a894b 0x214c4fb83b10c2b 0x2444de88ed05ee) (w 0x28bc75089db065a 0x1d443a18ea71422 0xe9c54f85791546 0x129453887cb152e)) (q (w 0x172430a43b18a4e 0x10ec17b81fd13ee 0x29fc5be8ea113b6 0x29c43e58a970762) (w 0x1d1c2bc8aa3094a 0x28441d38a9f0e86 0x188c31085271d4e 0x182c4de43a7945e))))))) (q (q (q (q (q (q (w 0x2f3a1d8c3a7152e 0x23dc0488691072e 0x22bc45a8ac7117e 0x1d4432986291162) (w 0x10ee3a98818872f 0x2982252c7b5126d 0xbdc1c784e90ad2 0x1e8468c8229044a)) (q (w 0xe9c3a587451546 0x26f475386210c4a 0x129474f838e8a4f 0x8a4112852714e2) (w 0x1d2c3a28aa30f42 0x3a9c3108625074e 0xbf42968344844b 0x1dfc7538229043e))) (q (q (w 0x87e4de83a70e96 0x276c062c71f0189 0xbdc17e8a8b13ee 0x8941d38a2f0bf2) (w 0x2a7c7538a110762 0x351c048421f843e 0x15602a83fe844b 0x352210fc21f1379)) (q (w 0x13d4538422981c2 0x14ec32e8784874f 0x87c27b8a9a8763 0x1abc24f83a6894b) (w 0x71c30f86210c1a 0x71e527821f1536 0x12e415d811317c9 0x12940e389bc874f)))) (q (q (q (w 0xd4c66541c7952e 0x149e1c58c6a894b 0x1bc229dc7351891 0x1db22bcc9db0e26) (w 0x242a30ac755064a 0x2a2a30fca8b0bf6 0x1d0e2e985db1216 0x1d1e10f84ef1535)) (q (w 0x71c10f87431535 0x38f454f4743937a 0x1e1611888188eff 0x1cdc31086250a4d) (w 0x22263a888488a4f 0x234456f88490c3d 0x1d4427b8a4f0e82 0xd346248aa30e2e))) (q (q (w 0x1dfc37a8a71137a 0x1cf410f8a9b038e 0x187e3a1874714c2 0x1bd438b8af5156d) (w 0x31241738c2c9217 0x187c25a890b1546 0x1dfc538873d0e86 0x1d1c530821f1536)) (q (w 0x1d0e57a88888c3f 0x293c6758a8b0bb6 0xdac4ae84f70aae 0x29c41a6853b1546) (w 0x29840e3877f0dea 0x187c4fb871d0e8e 0x15e249bc21f1536 0x3e416d82a90556))))) (q (q (q (q (w 0x188c31284b517e6 0x15e610f8a9b0e3a 0x174c2ed8de11515 0x87c54d86230c42) (w 0x155439a85788c43 0x242c46d8aa310a6 0x13dc52786210e82 0x187c4fb871d126e)) (q (w 0x1dfc37a874714c2 0x71c10f8a9b14e2 0x1a5411a868e8c3f 0x1a43fb882e8c43) (w 0x18960c88dd68c47 0x87c54d84f50c3d 0x2a6c27a877e8c3f 0x394c5274747843e))) (q (q (w 0x17842f38a8b14fe 0x201c412477f8bb6 0x2b1c317876a904b 0x3a1c54d493791a6) (w 0x1ce45454a2f843e 0x27dc4f48acd0af2 0x71c30f8533161e 0x1d1c10f8a9b0e2e)) (q (w 0x284417c89bc93d3 0x23444298adf13d2 0x1bd438b874111b6 0x28bc10f8a9b0e8e) (w 0x27a65878a2e937b 0x1d0446d88530af1 0xd344f489f70e3a 0x26f455187350a76)))) (q (q (q (w 0x1d1c37a861f0a66 0x28bc538821f1536 0x187e41281e48af3 0x2a6c3a386f50edd) (w 0xcdc70c4825843e 0x1d044698ac7104a 0x1d1c37a87170ea2 0x276c538821f1536)) (q (w 0x1afc41249bd8af2 0x217c5638b470e82 0x87c54d86f510ba 0xa8c3de8a11065a) (w 0x29c44de8aa3145e 0x20962bc89db0e8e 0x149c4fb812f12d5 0x20941ce817912ba))) (q (q (w 0x1ef41a68a11065a 0x26f455182a30a76 0x29c4517857913b6 0xa8e10f8a9b0e8e) (w 0x149e1ae83531065 0x87c54d84f50545 0x87c54d81c70efe 0x87e60b8bce838f)) (q (w 0x16da151c1dd05ad 0x2062131c25b04c6 0xdc20bec17d08fa 0x1d543b6437190ae) (w 0x65c0d0895488fb 0x14ee0e9887c832f 0x15e619481bf0585 0x1d1e2f9849f0831)))))) (q (q (q (q (q (w 0x17323bfc32108f9 0x2e6c54e482583e6 0x1d64643495d8c2e 0x276e39b82ea937b) (w 0x27a631b85ff0b4d 0x27de1a8835b105d 0x1f1e3e287c71411 0x2822018c0311905)) (q (w 0x32a508c7b10f5e 0xde43d1410f821e 0x4340654a2f8e6e 0x11bc35540cb8266) (w 0x163c2f485a2821b 0x29860e38aba949f 0x2372115c1c70455 0x71c5ac48dd838e))) (q (q (w 0xdd60e3837494e3 0x2e2253fc1c71719 0x71c5d94a8b838e 0x2a6e0e38b04952f) (w 0xcfa1c4c1c70711 0x71c1c2433f838e 0x2e0e3800a870b 0x42146c1c70519)) (q (w 0x71c00a4011838e 0x280e0e38a02802b 0x340254fc1c71a05 0x71c6b64aa3838e) (w 0xa3e0e3828e9577 0x2ef2582c1c719a9 0x71c1db4b0f838e 0xc560e38314876f)))) (q (q (q (w 0x2f1258dc1c71635 0x71c19e4b59838e 0x163c2f68a8a838f 0x2df600588cc867b) (w 0x22ea5c4c3551065 0x223a5c6c00b002a 0xc540058b99802a 0x31fa5d9c4950916)) (q (w 0x1e7a5dec4950916 0x17ec20c4bc58dca 0x1ef43dd8a7297cb 0x24c40ce891a982f) (w 0x445be4197832e 0x18ec2d24b7d802a 0x21f2624c6010396 0x1dd2635c00b002a))) (q (q (w 0x1b2c1624c83865a 0x33562f78e70990f 0x2e6600580111731 0x340618f83291065) (w 0x1dba681c3311241 0x63447e4d19990e 0x351e2c5859a91fb 0x8aa6b6c60d1b59)) (q (w 0x8aa6ebc28b0526 0x1e7a1c0c3870702 0x100c236838788de 0x38f6328837a9c33) (w 0x2c00a8011002d 0x140e3a985029ca7 0x39c624f860d0d65 0x3a1e19481bf0589))))) (q (q (q (q (w 0x2e32635c01118d5 0x17ec4e64b8d8022 0x37cc7384e89918a 0x220274ec29b0c1a) (w 0x1e1a744c3c51d12 0x8e41624e9f8cb6 0x1f443e28a169d43 0x39ee73d85cc8f8b)) (q (w 0x1f5a753c3190b91 0x39140b44ea98d52 0x2de60e58b789c8b 0x1722576caed0121) (w 0x156c4ca4eab8cce 0x18dc30085a49d5b 0xe7e141839e9d5f 0x7ea5e3cbc717e1))) (q (q (w 0xf1c2114eb180b6 0x3ad643188c69d67 0x192e69e864b0361 0x1a4275bc84b05b5) (w 0x9d46654eb9845e 0x1e1a13ac7590562 0x77c2db4ebb8d96 0x18bc74b46578cae)) (q (w 0x84c10880be9d2f 0x1cac3da874c8423 0xe361c683849d7b 0x3afe31c83cf0b4d) (w 0x3b062a785591329 0x3b0e1158b591d55 0x107c21184650805 0x73c1eb85a69d8b)))) (q (q (q (w 0x1b7c2d44ec78c0e 0x36c46144ec98daa 0x27de3f089f69853 0x1ad26d8c7331c89) (w 0x36c465a4e45892e 0x37644ca87610a16 0x1e940ce85870892 0x27ca65ac37f0aba)) (q (w 0x382a6d8c7250e52 0xa0c1d04dd983c2 0xd3c5c44e0b8326 0x3b2e1af8d889713) (w 0xe42766c5f70e99 0x3b3e339847308ea 0x3b464f5860313e1 0x313a16cc2d914c1))) (q (q (w 0x313e3ad87a108e6 0x1d3273cce791a65 0x19942b74ed38c06 0x3b5e0ce89449dab) (w 0x16a25c5cb8b1391 0x173276cc3d703a6 0x17845354edb80ae 0x19c42e44edd94e6)) (q (w 0xf5c0e78cd49dbf 0x53c03e8c2099ab 0x3a9e75385cc9843 0x5400580111101) (w 0x3b8e2eb89b89dc3 0x3b9654085db14f5 0x3b7a76ac3eb1da9 0x3b7e399822b16b2)))))))))) (q (q (q (q (q (w 0x31fa5cac3cf1729 0x376a773c6630cca 0x19b43554ddb8cca 0x2f565a28bd48cdb) (w 0x3ba61ac8b73073a 0x752775c1831261 0x2af46db4eed800a 0x2e413682a0957b)) (q (w 0x30344a3426d8182 0xd12777c34d06ae 0x19c460943458622 0x3a0e32a8e828ce3) (w 0x2b425eacbd5175d 0x374c1634ef18cde 0x34f26e9c2ab06b2 0x1ce46594d3d8e02))) (q (q (w 0x3afe2ff8ebe9967 0x38a276ac5f31da9 0x1ebc6684e298e06 0x33463908d228f5f) (w 0x2e6a691c7171631 0x1c0c7694b9b8dea 0x3abe3848eae9da7 0x36ea3a4c7230e91)) (q (w 0x1c4476c4dbb8f96 0x398e37c8e629db3 0x376a66bc73b19ad 0x1bfc5af4ddb8be6) (w 0x210638f884096bf 0x2b321cbc5d5072d 0x1bf45fa4acd8e3e 0x43e159810e97eb)))) (q (q (q (w 0x32a159c71f0761 0x1bfc74340cb895e 0x35a637e8d688763 0x2fc2641c6fd1905) (w 0x1c043254bf18df6 0x195e39386568c97 0x391a70dc6fd1c35 0x19bc7674e478e46)) (q (w 0x3a5e30b8e969d0f 0x3a0a65ac7bd1969 0xd8c13a4e838c32 0x2af62ea8abc84eb) (w 0x9d2087c4af021d 0x1f0470a42758e46 0x3af44e24ecf8e02 0x3ab62a88eac9de7))) (q (q (w 0x3bd624a848b0015 0x35c258fc451163d 0x2f541ce4d718ab2 0x17ac3378d6697ab) (w 0x38544d84ef78b1e 0x2a3a77cc7010f82 0x1efc6224efb8b16 0x3b8e77189b69dfb)) (q (w 0x3b7a77fc3591351 0x2a4a76fcdd71762 0x275a780ca870bae 0x29b2781c9d50bae) (w 0x175c4c74b27964e 0x175c5254f059316 0x177c53d4f078bca 0x308a783cf071492))))) (q (q (q (w 0x6dc0dd89a50cc6 0x5400583c49847 0x2d247724f098022 0x27742ed89d69693) (w 0x29442ed8a4a9dcb 0xb0c0e081aa9e17 0x2c0a786c6ff0af2 0x3be44da4f0f8f82)) (q (w 0x13a477cc4ed1382 0x14642948c6a9e23 0x1cb43858ecc9e27 0x3c562908a749d9b) (w 0x186a788c4ef1e21 0x65278bc58f0bda 0x9ac1154195842e 0x13a417b8a7484d7))) (q (w 0x13a44f74f119e22 0x13440984f119e22 0x3c462908f109e33 0x27ea78dc4e914e9) (w 0xf1d85fe 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(17,2804229396311583113222),(19,7674638256168252850309),(23,7674566192526900969608),(24,98967322140813),(42,1035941177416278159),(65,5030552625516973389041000359534712),(67,1121523314164293758),(71,389300641935207681905832873525591345864708),(72,14020088513050473963580),(74,115462211281029),(76,62870599741582824055120008),(81,549707643026093256057979797638),(85,370271745889421828350556932640439307141124),(94,140202431144134),(98,314474553079777614694311190581),(101,129660504112334830194294803),(109,100067639189659),(117,968373436358566035),(130,1787965339640979460),(134,77380144848956864553672903),(135,15827698258648691277843),(145,117659959279767),(147,3449191),(154,1491011),(163,981889732597473426),(168,1035950524204638342),(190,3568263527607189246879915393821370851401130001),(196,12986944728737794727953),(202,311992928758686608703401328670),(203,869283245211238428),(213,419247152002633912475140212974032112369668),(214,224307217989731),(215,138554573168781),(216,1148557009912430780),(217,136904097587350),(225,1315079681447600132),(226,1315106069726666756),(227,631425893670518123384773517474),(228,8560068465856640852101),(234,810742502202318980),(235,1026915284316102788),(236,1026919682362613892),(237,1026919682631049348),(241,32038674285319895036256262),(242,1324114368627269638),(250,819750800968704134),(251,1035927981531660455),(252,1035923583082487942),(253,1035927981531652230),(264,8597119579990615269518),(267,1806001728584532012),(271,63477898215840277688793395428265082942),(274,309521886228262374873621823536),(276,3456759802610970293228846919682433648594952196),(277,102266259734690),(283,107598678058756990325727277),(297,108203214755541699464142895),(299,86441664311034065799340054),(300,3088741),(302,11437512780695877312527),(304,11363739315200122454036),(305,108203214755541699262930991),(307,128452426897000134244352014),(308,100067437764742),(309,860289795288826018),(310,4868293345967529398097962876371080),(312,9187550532977523703905),(314,38387674912839417496821815),(318,77078319244940828349309135),(326,869296994543485073),(327,9408924972108614082722),(328,1040457421293019305),(335,1062977070778040484),(337,1396207697866973206),(338,1080969475564830864),(339,1144037465621446814),(345,14093884496543895789647),(351,837769598330101906),(353,1387141674136010772),(358,136905774579798),(359,1693419988264484965),(363,1396149973036613654),(364,9408979014204631015586),(367,2810177),(391,1270082716897075218),(394,1013429776953188487),(396,1144046262788087982),(397,9076897086833086128283),(403,1711436585662636061),(413,307041168527758110209454997532),(414,623995533130305763731096281284),(415,1139514621721690274),(417,1878069772278464572),(418,7084410015749225414812),(419,1135012671898681500),(421,11474397264393022095380),(440,118479379190005248588890142),(441,968389382095954055),(442,869299742987010207),(445,108203214782563847118823494),(448,860288145685758111),(450,633902378211913112409670434975),(451,77380661420849020725223623),(452,1148522920622260386),(454,633902378211998707190869541023),(456,5152281742740121736583994464714894),(457,1144019871287582878),(459,108505778346419773397311553),(463,309519165702284252952962269201),(467,100615985537171),(472,11363649248705133297709),(474,1044961021591625926),(475,75264155698215245596508328),(476,13208440776058102145091),(477,140754200436967),(478,13208413752811003355174),(479,887298196832829572),(480,896305396087570564),(481,950348591616016516),(482,124804368744580),(484,107599010100150317097787465),(485,1459208065542299652),(488,8560226111637156855941),(495,1026932878649892996),(497,108203214796074095909396553),(499,12027664488512367419398),(507,999917328669073543),(510,963883583378350214),(511,1035941177416278150),(512,1035945575462789254),(513,1035945575865442438),(532,15053020595190753755202),(534,923326993851793540),(536,5050909320894186727920939218616524),(537,932334193106534532),(539,604186074354943536044875022504),(540,986377388634980484),(541,2535605765745535260714062871642156),(542,119860593524899),(554,1148554808607236246),(557,933445177517486532621052477519),(558,108203214755541699263078479),(574,14020088509751603200059),(579,1008926177124515961),(589,1108007568822427783),(594,14093884494345342033979),(601,262470492332655769768214151186),(622,122060220711062),(625,1148536115969646727),(629,4685909879624235917343),(640,1040449725517078678),(641,15385147559110341443610),(659,14905541226988472623148),(668,1144031963700273247),(669,8449424029661579591814),(695,1071984270166769830),(697,13208440776058035019846),(700,11363649248705133256724),(710,9187491976835109216406),(712,15436906723),(719,73753072125096614440509588),(723,1062977070777794724),(726,51177630844841242047513453179290402822),(735,1076488417469587590),(737,107598788793268476805161028),(741,125357748822163),(743,14093884498193632993367),(778,14020088509751603191861),(781,1044961022799585444),(783,32040297616812779986280454),(784,13577312605488242360365),(785,2150113698883855842732078723547140),(786,11806479210458210877493),(802,9408965514402811355326),(804,1135039063399366860),(805,77078356174462170833584300),(806,1135039063399170220),(807,1135037413527748780),(811,108203030288100962167349295),(816,14462751817976295047214),(822,77380144848956864553672879),(824,9408884439714383716527),(827,1144046262788341966),(828,1144046262788341934),(829,1080995317645164718),(830,1144046262788145326),(831,1144045712428351662),(843,111225344855152483302244369),(854,26296534932603932728795168),(861,1387154319325175837),(864,14093884498192089227295),(873,9445881507353287975057),(929,2576175541247943486333639845535838),(931,8892371098750475092164),(932,11437553318590417379350),(947,1144052860663316666),(959,14020088509751603241019),(962,2150158270771006118243477641109550),(965,1720444884026638398),(966,38387453479834795660148768),(969,1157563659545469103),(970,77682892848727232232439986),(978,1153061708313116862),(979,131401304367238),(983,9408979023553701355727),(994,1157557610485874752),(995,1157564208629153856),(1005,21763099804354644795244548),(1006,1396185707164516383),(1007,1751958533056086060),(1008,1787965337157812228),(1009,9187541525778134745284),(1010,1823994134176776196),(1011,1842008532686258180),(1012,7748447747163028619411),(1013,15385147571202888736788),(1014,11843332145867213127700),(1015,3514653),(1016,3547445),(1017,160950341023760704156727484438),(1018,1148557009912447198),(1019,3252489),(1020,3318025),(1023,3318029),(1024,3318031),(1025,3481873),(1026,3547409),(1027,1769972931565568044),(1029,3449113),(1030,3514649),(1031,3547417),(1033,3318043),(1034,3416349),(1036,262470492037476332793191841836),(1037,3547421),(1038,3514655),(1039,3547423),(1041,3252517),(1042,74357498236005667501957255),(1043,3252519),(1044,30830043577577798159613956),(1045,14352044320389790793794),(1046,14499618272979467206722),(1047,1783483730447679532),(1048,38387564200851427920691238),(1049,1819512527466643500),(1050,1842030525603495980),(1051,14942340130748496445506),(1055,9445818464106941358256),(1056,38388006967746293205024816),(1059,1441221704109490207),(1060,14093884496544566927454),(1062,3137847),(1063,1135039063399170237),(1065,3547447),(1066,1026918033095172228),(1073,3547457),(1074,3252551),(1076,9408979023553701462238),(1078,1787978535861379090),(1079,3318087),(1081,3318105),(1082,126035018231867610875183154),(1083,119688342092277903713206338),(1084,15975560476251551883314),(1085,80273342496875),(1086,92368775725188),(1087,1026900988382969956),(1088,900800198816596040),(1089,1044961022799282309),(1090,12655038443398636167190),(1091,73753035317191154129739940),(1092,14093884498193834369118),(1094,864771401797632064),(1095,1134987379439861884),(1096,12950091770787864870978),(1098,1143994578694602878),(1101,3514721),(1102,1080944183911415920),(1104,963850593599782998),(1106,3416421),(1107,3449189),(1108,3481957),(1109,2924825),(1111,3383655),(1113,73753367372096930460573897),(1114,3481959),(1116,633902075796053850299794063534),(1117,819735405523927094),(1118,15053047628335000698926),(1121,3481969),(1122,1035908187637710950),(1124,124826092412252981700476978),(1125,1008886589873487968),(1126,810728206269186100),(1127,657604719426961424),(1130,3121529),(1131,9076870068535266418886),(1134,4422080338314117699579800034803847),(1135,7748667831708851914846762539794462),(1137,2150128559605231334346751075393563),(1138,299617157098853693286259228704),(1143,3137845),(1144,9003056068993060806820),(1148,1724931989905735712),(1150,702640711069343772),(1152,26296534901074886576562205),(1157,4686036011203080994878),(1161,32038674276312695781498884),(1166,9224493560170953719986),(1172,38388006967726499579748405),(1173,1134992872366907445),(1179,13909408048608418078797),(1184,118210789040263),(1190,77380661380308926490812592),(1191,711649014467035166),(1198,1711506405389664363),(1203,14093884489946423025695),(1205,4464580473187998277652),(1207,111225787599526599590420497),(1209,114861087508177387602190381),(1211,1044961021591625864),(1213,1085493419378811016),(1214,10551960984264655495182),(1216,9187514494832574906515),(1218,1711437685778194461),(1220,1117003217701371920),(1222,15237582613718174720038),(1224,37783433390982034291671069),(1226,1117012568181407864),(1227,14094708658021262041135),(1229,633902378470248625024578281678),(1231,4685968444011913281567),(1233,77682892794679637919211686),(1239,8560329705973257527462),(1246,14093884494344268242975),(1254,8560329705973257527465),(1261,9408695262138332397718),(1267,1085493418707771593),(1268,9335137994714801275044),(1275,2150098845719631791801134055735300),(1281,1148541615004549255),(1288,1157565308946088000),(1294,314473344264642967556929617951),(1296,299617157098853693286393544736),(1298,299616552193046385068060434461),(1299,8560329696078257004680),(1300,940942028867007175288410374204),(1301,11806353092076257116189),(1302,8892344063958369771656),(1303,9445881521098123124919),(1304,77380661380311127124476073),(1305,8855473082259450224692),(1307,1144014365272825887),(1309,1116972980930379896),(1311,9150490364358582894712),(1313,8855464075059792781364),(1319,9003096605238333579460),(1328,1148524020670759074),(1336,9445746390018014355616),(1343,76171182117838041390874757),(1349,623995533130310267332200071364),(1355,633901471333153050184327495884),(1357,633902378027486230457500319903),(1359,73752887693690172526362772),(1361,8412697195593711812805),(1368,11806208974138932199455),(1369,11806208974138932191261),(1370,9187550532426693943479),(1371,14093884498194169839678),(1372,14093884498192558907423),(1373,604182748997179258937661472919),(1374,287236245327382478658266857508),(1375,1148536116574019782),(1376,7261870196598804012851693875413014),(1377,3383607),(1378,14093884498192760234015),(1379,3416445),(1380,1715924790650994720),(1381,1144045712428294318),(1382,14093884498193834369086),(1383,9372026978707803414633),(1384,1153061708313116883),(1385,11437535333329435811862),(1386,945879886451055134943434170390),(1387,11437512784544503603222),(1388,8228180212511533465736),(1389,1148539965200285846),(1390,11806479192865219412000),(1391,3383679),(1392,3137917),(1393,38388006981248293578178591),(1394,73751411787513494880026761),(1395,1013428127551529110),(1396,1098993771289411717),(1397,127008694264015),(1398,13614260143428863828028),(1399,309521886338996907253506572368),(1400,11363716799950764785693),(1401,1157562001754161216),(1402,1724945185656176744),(1403,9150310206077084893214),(1404,2352908082848419961259257281806348),(1405,4612208498110932295712),(1406,9408947493956987871391),(1407,314474552489441279634869321759),(1408,1139547611097530583),(1409,140754200477928),(1410,65894390187793823386845316),(1411,1148557009912512744),(1412,3449141),(1413,1108003719121903763),(1414,6641503475754548494366),(1415,75264155684704446714396840),(1416,2548021),(1417,3137895),(1418,74357498236005668642955430),(1419,2629941),(1420,14093884498194169970782),(1421,981897982156251301),(1422,14093884498194169970750),(1423,9445881522748867059900),(1424,999917328266420359),(1425,14093884496543291547703),(1426,1445724208050896956),(1427,8486529217774857560160),(1428,2629943),(1429,9371972920119112179817),(1430,14130714927699797540944),(1431,136905640345652),(1432,38385793097219529056239648),(1433,314474553190286939051522408486),(1434,7933005284632488460420),(1435,1080989268317249641),(1436,139654620700759),(1437,8560226109437798293637),(1438,1044947826982305928),(1439,3416373),(1440,9076766473647195152519),(1441,9298023808193663434908),(1442,3137857),(1443,3449209),(1444,1080990369707925609),(1445,810733703222796349),(1446,138553766912117),(1447,2941285),(1448,703178656626871830444914221076),(1449,140754200363223),(1450,72846562326919316090921136),(1451,77380144857964063808397509),(1452,1040433780048076967),(1453,314474553079777614144353992736),(1454,36572293687334791498874900),(1455,11363649242107861958661),(1456,41543425797410182436457304481902772358),(1457,3121461),(1458,14020097521899197530172),(1459,563017027187785757),(1460,38388007003783337568174140),(1461,1391681012522451004),(1462,37783433390961692521037844),(1463,136902620930120),(1464,9076897086833690296498),(1465,38385793119740276106379296),(1466,38388006981236198748946464),(1467,9408979023553500029150),(1468,9335097462319832473769),(1469,74357940935341590908985522),(1470,981897982156111924),(1471,1121523316177813670),(1472,11806488200064138477599),(1473,9445881522749001547998),(1474,38387896201690914952200230),(1475,136902151143476),(1476,14905446628856175190060),(1477,136902083084340),(1478,981897982156128310),(1479,11363716799950899028004),(1480,15385147574505182167100),(1481,63145550647122476797166260155119534116),(1482,76473561146694288360972489),(1483,11437512784544503603238),(1484,1135026966690889852),(1485,1711437685778751596),(1486,75566940623003356736667826),(1487,76473634987712128990462130),(1488,1711437685778710588),(1489,77380661380308926557970608),(1490,1153058410315186405),(1491,136903560536150),(1492,8855464076159572877366),(1493,117660629868608),(1494,123159665180736),(1495,287221736446443471758726266900),(1496,633898146676441616215547707565),(1497,9298172442926567202940),(1498,1148555905367113890),(1499,11843372712352948256828),(1500,37783433354935644281241632),(1501,257522057164172478927826354196),(1502,9371959419221405409406),(1503,8855464086055177527368),(1504,74357940935341591244529842),(1505,14020088513050675093573),(1506,9445881518900173889758),(1507,7708197100478817968404084491591748),(1508,9482747975546707083364),(1509,138555176689788),(1510,136354877857879),(1511,14093884496544566927422),(1512,77078245480485829578571935),(1513,105563586043937),(1514,2576153250165031468994611160285204),(1515,9408947493956786569375),(1516,923348437818704008),(1517,1711436585662644275),(1518,1927609364018274324),(1519,1026913082406740077),(1520,6198808639035943591986),(1521,9224480056518695641235),(1522,8523332621290513662121),(1523,7084252354570109820981),(1524,3121509),(1525,8191075032088595030158),(1526,134154848600212),(1527,287221736446443471758726299680),(1528,1711436586065731685),(1529,135254830145686),(1530,14020088513050473570349),(1531,19647332212727234408218646),(1532,9076811512392852299974),(1533,140754200363239),(1534,1441220604597764125),(1535,1040455223679312073),(1536,123158724870231),(1537,136904231526496),(1538,1026940575633997924),(1539,118210789040275),(1540,9150553435095270719608),(1541,9408965501208202059959),(1542,77380661420849020926410911),(1543,314470321470415540720478142508),(1544,767600205018338591858888204310),(1545,8781695141208258961583),(1546,14093884498192089145375),(1547,1157565304919687264),(1548,9445746393866908729503),(1549,9445818456958974943392),(1550,9076843046387410083975),(1551,77380144857962415681773744),(1552,386578382675321619935310031556661039235089),(1553,1085495069048594558),(1554,1013430327111630998),(1555,14093884496542821785631),(1556,2576168112700718207387145928687654),(1557,8560329696077853819015),(1558,1148541614467727510),(1559,9408965512753543241791),(1560,7379517371482253041727),(1561,1324087980348203017),(1562,71939277553794800009076881),(1563,15237582629114894598206),(1564,8892371098750474584199),(1565,9076897086833086054523),(1566,136352864600151),(1567,309521886338974364513270726688),(1568,9298194926832661831741),(1569,9298059818841827450941),(1570,1153058410181042407),(1571,107601666485343975495213154),(1572,9003096601389706879145),(1573,14094388902452215595070),(1574,15385147566807795408932),(1575,9445881522749001294014),(1576,7932996253789706584092),(1577,123314603042287727034376258),(1578,111225344864159682825683021),(1579,1130538760830238870),(1580,115463853326544816277217311),(1581,7932901679850289528979),(1582,1396180759832092691),(1583,896315842521899142),(1584,139650191532151),(1585,77078171589914098054824056),(1586,11437512796089845473302),(1587,140204713124072),(1588,117659958976631),(1589,119860593524904),(1590,7674777890300112208007),(1591,1148536116574019785),(1592,139104865599608),(1593,9408979024651467956344),(1594,9150589481488032718968),(1595,9335169512214403211384),(1596,981897982156210240),(1597,136353804632183),(1598,13872496543863466238055),(1599,1144034165945630846),(1600,9408979023552426025150),(1601,1711436585125814325),(1602,9445881521098324369567),(1603,11363748355934951743524),(1604,136905774579814),(1605,11437512784544503578655),(1606,13023973324872827199510),(1607,107599010140684363347304516),(1608,609136020754357694537387278470),(1609,14020097521898996146236),(1610,1711436585662644283),(1611,1261083214357905428),(1612,9150553421901131186296),(1613,14093884496544902029359),(1614,9445818463005818880111),(1615,9076766473646994022559),(1616,1040453574143393993),(1617,1396146124343336982),(1618,1711436585662554157),(1619,1711436585662685243),(1620,8228216236355917185054),(1621,108203214755541699262603271),(1622,9298163434072474353694),(1623,77380661380308928101482672),(1624,107598678076773038438522948),(1625,1071983720276877513),(1626,77078171666480788405477496),(1627,11806488233050628382752),(1628,14020088513050674995245),(1629,108312969494662),(1630,11806479192865621934111),(1631,292173496603584993957834522646),(1632,127008023060630),(1633,1035946123473518759),(1634,74356870862035935812698271),(1635,118207567093831),(1636,59489443474633438990124932787513712672),(1637,14093884494345342009403),(1638,11437512780695877238815),(1639,76171329655755785660235924),(1640,1720444884026613847),(1641,9408947486809692717254),(1642,9003051565391755419781),(1643,8892375605650314944687),(1644,981902380337037398),(1645,936861435925414024),(1646,77078171670978891011383416),(1647,9150553435095270621214),(1648,11474446838078146199614),(1649,74961333834901890245099640),(1650,15237582613718174720022),(1651,309519165813126866773551358005),(1652,93696437024585678579974166),(1653,127008492937417),(1654,8892371093253386739848),(1655,9150670547930928717944),(1656,11474446839726003904543),(1657,4686035998005652668447),(1658,9003038044147445563524),(1659,106389051217802972182487055),(1660,38388006981236198614687776),(1661,9372080983420290474079),(1662,74357129229057802106028178),(1663,122060220211335),(1664,14905446628856040955950),(1665,756690507694350397),(1666,633902378211985201893505482950),(1667,2941239),(1668,14093884496544365264951),(1669,8228216240753963761694),(1670,1148554810352271575),(1671,15237582630764162039870),(1672,8228216242957416915008),(1673,1932061833804546056),(1674,1040455223410417811),(1675,8855446076609772716231),(1676,114859316620752905803571236),(1677,99515802632220),(1678,1080983771162443888),(1679,2535593389366977268538327271989277),(1680,936859236700397701),(1681,14093884498194371297374),(1682,2576128491667288936085707345477676),(1683,118210990350469),(1684,1044947826981871749),(1685,1711436585663037531),(1686,9076766473647598149791),(1687,8560226109437932347527),(1688,42041825443638678169279933591151755396),(1689,609136625549358428175966994566),(1690,594281344819589377503037358216),(1691,1044949476249747589),(1692,1098993770954137747),(1693,633902378359595187678180262094),(1694,1148557009912176828),(1695,15385107008019447037972),(1696,139654890217658),(1697,999917328266616967),(1698,8523395679379461947524),(1699,107598678058758090038738980),(1700,421967749342159459622661963987299036446724),(1701,1148554810553671912),(1702,7933005284633763659925),(1703,963857187447693335),(1704,1144046262788169902),(1705,16644636769),(1706,11437512786193771020319),(1707,70126220726137000102527111),(1708,12027664488512367419431),(1709,136352327540800),(1710,2576128490155799620174094440783916),(1711,11437445232199360462895),(1712,93696104915636158038458375),(1713,16979918944),(1714,11275305081),(1715,9408961004756541432034),(1716,14020088513050138124341),(1717,1076486768202145926),(1718,77380144848953015792959657),(1719,905331838540906661),(1720,9445881507353221210272),(1721,9445746389468392456351),(1722,314474553190503138225204027472),(1723,136903292125332),(1724,1108003719927357575),(1725,5192928283521803745930055792517254),(1726,77380144830940816776732848),(1727,1080989266169765993),(1728,1724947384947867708),(1729,1724948484660822076),(1730,74357424376962982666748038),(1731,756691059061342340),(1732,14093884491596093440062),(1733,1080990365681393769),(1734,1724914395572043808),(1735,73753367372096930460377261),(1736,1121526065091354820),(1737,14093884498192559169598),(1738,14362673249),(1739,135254360244374),(1740,99517077823622),(1741,9187519006128649724039),(1742,1148540514955755550),(1743,1121527164602982497),(1744,8560329699926614810820),(1745,1148557009912316094),(1746,13423149153),(1747,1121532109115932726),(1748,13423149143),(1749,1121524415689195607),(1750,77380144848956865694474416),(1751,14362673273),(1752,126456051982423),(1753,14362673225),(1754,1044945627757215877),(1755,107598678099293235598630948),(1756,114859759342610675168288800),(1757,9187564039927510933664),(1758,75566940623003906559590578),(1759,14020097521899197177909),(1760,1108007568822427798),(1761,9003074085041039106244),(1762,70126147096801536703266948),(1763,8892375602350102446216),(1764,38388006981236198614687773),(1765,9187528000683587739782),(1766,7932955736241568268438),(1767,309519165776233378626132254773),(1768,9371954918370355814558),(1769,314471831225602389870454898708),(1770,299617157098871729127997325380),(1771,1085469776657326242),(1772,17614360195764928077432756408097587204),(1773,9076883578784056991945),(1774,9408884439714182586569),(1775,9445881521099398504670),(1776,8781695141208057897161),(1777,9445881514501254799550),(1778,9445881516150522241214),(1779,125908175888532),(1780,8892402627796626940069),(1781,864791189852258327),(1782,299617157098853713080018829348),(1783,1040449725517054102),(1784,1873563973359403112),(1785,72241878047169870420320452),(1786,9408911461862038323398),(1787,8486529194685113376822),(1788,8560329699926145007752),(1789,9445881516149314142367),(1790,1144037465621381278),(1791,70125593482758460514418760),(1792,1062977070777835684),(1793,628947897160025245293376422038),(1794,9445746397715132317841),(1795,1008926177124515936),(1796,1108003719927685270),(1797,11806425167262682431505),(1798,1148554810553671881),(1799,2474746160557239841457292339200020),(1800,11437512784544503603231),(1801,1153058410180968679),(1802,1153058410180960457),(1803,134154513129620),(1804,633902378359595182179548192902),(1805,1878069767647412269),(1806,1148544913002610895),(1807,1121513966301528118),(1808,292173496603584993957834391574),(1809,9187518998432538239112),(1810,108207678930658481849253958),(1811,14093884498192558989367),(1812,140754200355045),(1813,1396180210076278806),(1814,11437553347727475515423),(1815,99516138307731),(1816,140754603155688),(1817,140204444549345),(1818,1080990362527146057),(1819,139104327958556),(1820,1108007568553951367),(1821,1139542654636695573),(1822,108207678930658481849278534),(1823,136904097587335),(1824,2393557084698662332589892580884502),(1825,136903559659574),(1826,77380144848956864352297136),(1827,4686022490505305563183),(1828,74357461301979076927676551),(1829,9187577559523157352663),(1830,1035941177416278183),(1831,140754200355017),(1832,122060220588179),(1833,981897982155915292),(1834,11363757332347545362452),(1835,4665444488107986224187216522969223),(1836,93091568047714663261249556),(1837,138003609215111),(1838,9002956976605441343621),(1839,1441220604597878813),(1840,1013428127148531847),(1841,11363739317949035880468),(1842,20771398479259925572409333558976823340),(1843,1441187618913443871),(1844,1400686012485501032),(1845,77380144857966262831538351),(1846,139653412757623),(1847,125907571474579),(1848,77380144857960215047700649),(1849,8560329705974398263431),(1850,292173496529775496914805170198),(1851,7674750867053080649861),(1852,40878608940755437874414784485063458950),(1853,609136625549358436973267959942),(1854,8744801638765309755528),(1855,1396163717401862197),(1856,125908511432852),(1857,279808000370424893023302664236),(1858,9076870068535266394247),(1859,591805161882311353947127013526),(1860,490279570148915054280358805576),(1861,14094316844858177626215),(1862,4259615217133407037068699517697311712884391967),(1863,74357424408490929240473734),(1864,9187514498681872695496),(1865,74357498236005667703169159),(1866,140204444549313),(1867,309519165997544756919495245870),(1868,1148554810352263394),(1869,73753035317191154398240964),(1870,42540184495352216030265569345459986601),(1871,115457101795695841719599151),(1872,93091568245876895357747245),(1873,11806488200064943783967),(1874,136903291084821),(1875,628947897750361596845895303334),(1876,77682855991259634354094257),(1877,74357830281905344559308966),(1878,9150598493085333971064),(1879,9335137994716478775460),(1880,1035937327917416615),(1881,1044949476249239621),(1882,3023169),(1883,15348222528170928521238),(1884,111225344864161882049978405),(1885,14093884494345342009395),(1886,1148554810553598177),(1887,1085493418036633764),(1888,9408956494009484279928),(1889,4990069519723467428909853051265186),(1890,70126184003803232857030790),(1891,1062975419631083653),(1892,1112516666678870180),(1893,115457101755155197461012511),(1894,1153060609539760329),(1895,1139547610426384585),(1896,9187527987482803634230),(1897,1153058410315161801),(1898,1085494517682479270),(1899,1013416030306050078),(1900,8560320698774204096645),(1901,74357498236005667501695111),(1902,8855464099249048592480),(1903,2854842513474000280329566383196065650500247714),(1904,981897982156275784),(1905,1035953269896061033),(1906,8855473082259047522356),(1907,8892407130847169839230),(1908,38386863053417298511839264),(1909,1008892084880941089),(1910,810742502202318983),(1911,42540468498610615991321886462436630580),(1912,9445881510652762808527),(1913,9187577554574884798590),(1914,1013429776953188485),(1915,1148554809681158351),(1916,9335092925177986285655),(1917,1117019159478968419),(1918,1139547611298930919),(1919,819747499681521727),(1920,9371981942711529709673),(1921,8486529193585601749044),(1922,1035953269560516713),(1923,1035953272043544681),(1924,124809201172684),(1925,8855473093254163800136),(1926,51177428023221085793878941840464576518),(1927,1139547611433074913),(1928,1139537707371520054),(1929,16980230312),(1930,139104864895072),(1931,127008962584740),(1932,10330604571072852557832),(1933,136354475212887),(1934,869294794983014454)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720983,get4 s2720983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c7e2c781cf1105 0x27361e283c11399 0xb1a788c4ef1e21 0x128421142ad855a) (w 0x3c8e07688cc9e43 0x3c9642988fb0f11 0xc0e78882d50605 0x3c9e1ab81790d59)) (q (w 0x60c794c52d1261 0x17e43a68af30f82 0x3ca2795c7690e5a 0xd6479586ad0656) (w 0x2bcc63387c114f2 0x1cb438585f90e9a 0x13a478883030ed2 0xc0c17f8f148607))) (q (q (w 0x274a181c4ef09d2 0x17e47878f2b89d2 0x13bc18189df0e5a 0x3c4416a83008607) (w 0x13bc4e04f118606 0x3be2797c3031e5b 0xc0e18184ef0aee 0x13a42768ecd148d)) (q (w 0x3c4479787c30606 0x3b362778a748607 0xefa61ec4ef1879 0xf6421e8011002a) (w 0x14847954ef987ba 0x15ae2b587f49e23 0x1464795c52916f9 0xcc01680b89e5f)))) (q (q (q (w 0x2eba799c3df1e63 0xa0c4814f358dfe 0x4279cc9bf1e6f 0x22f279dc44708d2) (w 0x370c6f348bd906a 0x1c2c31b83d30bfe 0x3a60748b5e9b87 0x71a00fc01f0389)) (q (w 0x1bc20e3c34114c2 0x6e40dd843d096e 0x298431f81b08683 0x24920d8c72b038e) (w 0xe3a0e3c9e50656 0x192a31fc219043a 0x19a42b54345868a 0x192e304874c8ad7))) (q (q (w 0x263a530c7311b4d 0x377a5afc1bb1d32 0x13c2104da78a9e 0x37ee1bf8dfa9e7b) (w 0x381a79fc48d0841 0x378a7a0c5190a52 0x394731437d86fa 0xdf633a837c9cc7)) (q (w 0x19cc0f883f90ba1 0x38d671a8f0a83e3 0x39fa785c0cd01ed 0x10f41e1434b8696) (w 0x12442ad85869cff 0x3d1604d802e9e87 0x107a7a3c3cd1c0d 0xa045c44f4987da))))) (q (q (q (q (w 0x31aa7a5c3a3073a 0x16aa7a6c499091e 0x194c6684f4f8dd6 0x289e2478a2699a3) (w 0x3d4641b8d011e95 0x107630383d30839 0xf0a7a9c6070c35 0x177c4e74f558016)) (q (w 0x6ec7a945df93ae 0x17845054f57836a 0x3b5c4d54f599426 0x3d6e08487489daf) (w 0x3d7621180510831 0x3d7e24684970015 0x108a7b0c3b91469 0x123c20d4f638416))) (q (q (w 0x1b842fd8e929ecb 0xb4410a4e938dd6 0x74c1ee85aa9ecf 0xa1c3ef88389ed3) (w 0x3bfe77f89c49ed7 0x1d663ac83630f11 0x3db61f785fb0b99 0x26ea7b7c32d187d)) (q (w 0xb9c3d14f7185ee 0x33aa7b9c73d0aaa 0x29bc5268f758aaa 0x30b27bbc4f509ee) (w 0x1e5c70a4f79896a 0x2ad63828ceb156a 0x3ddc7bdcf711531 0x2a8452f89f51512)))) (q (q (q (w 0x27d427a8f7a9eef 0x235646a87409efb 0x29f450785d71ad2 0x1be436b870f1816) (w 0x14844ec8abb153a 0xfa443d8d2707aa 0x12d45f98cd31a86 0x185c38c84f7149a)) (q (w 0x394439e861d1326 0x3df45378f7b0aaa 0x3ddc55089f514be 0x2c00a887a9817) (w 0xbcc4dd4f778022 0x12d426d4f7d941e 0x3e0627b8a989eff 0x3e0e39e83e91efd))) (q (q (w 0x3e0c5268f711f01 0x235a7c0c9f514be 0x1b6c26d48d78cca 0x3df61af8f7c9f07) (w 0x2aec2eb870f14f9 0x33ac1ea87411512 0x13dc47a8a4d168e 0x186430e89930f0e)) (q (w 0x3df425a86f50e2e 0x38e408d887b12b6 0x1cf425a8bf31efe 0x394454e8f711532) (w 0x3e044fa8a5f1816 0x14a47bb487b8a42 0x5e41af8f6e92b7 0x23cc563895c9327)))))) (q (q (q (q (q (w 0x3dc454c86f51a46 0x153430c895b153a 0x302c43d85330aa6 0x29ba43dc9f514be) (w 0x39da43dc87b09ea 0x21ec7bd495b88ce 0x17dc2e3487b93ea 0x10e4728840292bb)) (q (w 0x14401484350a0a 0x379c20c84230a62 0x169c0dd86eb0d46 0xf4c78b861b1d7e) (w 0x168c31c853094fb 0xf4c6f386eb096e 0x125c33f8de89513 0x28a605c2190856))) (q (q (w 0x19fc6f484a30352 0x302c29884350a0a 0x36440fc82eb0726 0x33406782190c76) (w 0x3dc0ea800d0576 0x1ecc1808a7d006a 0x28e3818a8907a6 0x168c01a863b03a9)) (q (w 0xf4c05186df1d92 0x100a051c7031512 0x141428481b3123a 0x3340688531086a) (w 0x1cc02883c10972 0x1a8c31c84190846 0x1f2c3818a8907a6 0x141426f41f99eae)))) (q (q (q (w 0x119424b80150806 0x34066841f0846 0x1bac0e680f70416 0x36443f185a70dbe) (w 0x2a241e981f91d8e 0x28a0fcc7cb0e06 0xf4c3e685a705a2 0x7e43e587031512)) (q (w 0x20d4629857a8147 0xe4e29e857a83f3 0x35a229ec6271ad1 0x2b7c47687870d0a) (w 0xb1c6e9883d0fe2 0x1c8c3a886fd0556 0x2a261e98d9094fb 0xb726e9c44500fd))) (q (q (w 0x77c6144f57820a 0x7d2614c72306d2 0x3dbe2e485c700b6 0x38b27b8cb630ee5) (w 0x1b7c5454e2d8e46 0x3ad43494f778daa 0x3ad671c83fe8d27 0x281a7bdc2e90b91)) (q (w 0x6ec3784f7d89de 0x2ac44ff4f818372 0x23fa558ca1912ca 0x242247fc18d02f2) (w 0x23fe47f894b02ee 0x26ca7c2c54f145d 0xfa426d4f8785e6 0x3e2e27b8a449f13))))) (q (q (q (q (w 0x1ac22dec5bd0b21 0x1c5c5344f8d88de 0x3e262a98f889f1f 0x350c7288d370785) (w 0x1cf424583e91f12 0xdb474f4d438aa6 0x119400883fe9d3f 0x38162a98e049f23)) (q (w 0x334a7c1c6d51f05 0x155c08f4cd38e6a 0x1ce428084db1f27 0x1b7636e8c569f2b) (w 0x47a62bcf1d1351 0x1ae43ba4f1d800a 0x181c2d347718ee2 0xfd46fa477587a6))) (q (q (w 0x45c1df4f978cde 0xcdc7314f99823a 0xe745948e2a9cc7 0x20ba594c35916ea) (w 0x32fa6dccdb9194e 0x17ac2e34cbf9712 0x3b827cdc72d0b1e 0x45c06e4f9d8a3e)) (q (w 0x136a7cfc4bd0576 0x136a7d0c6e30dde 0x21f27d1c3c10786 0x1d441124fa585fe) (w 0x170c3a0422586b2 0x170e37b8b47114e 0x1db445286bf1be1 0x170c47386f71452)))) (q (q (q (w 0x2d1e2408c548b87 0x13aa61bcc3710b5 0x17ac2d44c558656 0x3e9e19684ea9be3) (w 0x3ea63aa87531d2d 0x169a090c0cd0241 0xb1c0de86cb0a7a 0xd2a29ec32d0586)) (q (w 0x6ec2e6434b8556 0x1ce41f78fab836e 0x157c5be4fad9306 0x13bc4e84faf8aca) (w 0x3ece3e58c449f63 0x21f27dac865105d 0x181443e4fb78bf2 0xe6e196839a9f73))) (q (q (w 0x1e1a21dc47d0875 0x1bd43a8871715ea 0x6dc0078e7a88fb 0x2d2c5d04e7b8376) (w 0x2246448854a9f77 0x21f21a0c7610681 0x6d414f4fbd8c1a 0x16543b8429f8376)) (q (w 0x4c1f48d308b2b 0x2eba698c00f0012 0x159c21e4fbf86ae 0x17fc30d4fc18ac2) (w 0x26127e1c1bb036a 0x11941ff4fc596c6 0x3f261b58acc9f8f 0x19340dd81b511e1))))))) (q (q (q (q (q (q (w 0xbf443e48f18b4a 0x3c00480131f97 0x22ec66289429f9b 0x6e4009835906be) (w 0xd340db800f0012 0x6d410d88f09287 0xb4a478cfb90376 0xd02662c96d1a36)) (q (w 0x1d9a1a0c435085e 0x1cbc7488f81086a 0x332a68dc4b5044e 0x1c0c4784ccb86c6) (w 0x14ac7e580f691e3 0x14243b38c6f087a 0x12d439784cb1f02 0x4c27488a10e0a))) (q (q (w 0x3ee6113800f0012 0x3ee47e5c4f51475 0x25fc00780090026 0x2d3c2b94fb989e6) (w 0x23141f085d51962 0x1d9c2868ceb09b6 0x3c0048013134a 0x18a437d84b5044e)) (q (w 0xd0421e4b4f9342 0x21fc7c08b4f18de 0xf4c38284b50e5e 0x267427488a1079a) (w 0x4c7dc83c709ea 0x13cc4bf800f0012 0x2d3e329899e8683 0x47c7dcc2f710f9)))) (q (q (q (w 0x34c427084db1f82 0x228429484b50e5e 0x24009870109d2 0xd04279897f001e) (w 0x3c00480131f96 0x34c6303887c8683 0x16de2db8d590b69 0x3946acc523123d)) (q (w 0x3f3e29180f69f83 0x3c00480131f49 0x346c2a687669f4b 0x1cbc25a8f81044e) (w 0x3f460ce8c189a37 0x137c26d811f1f8e 0x172475e83189fa7 0x1cb438185eb16fe))) (q (q (w 0xc643da8b029fab 0x6dc34085c90b9a 0x261c39682210376 0x240098fb70682) (w 0x2bb43484221801e 0x18a42ea86530ea2 0x31417b88ba95db 0x25a411088c512f2)) (q (w 0x240098fa5111a 0x13b44c14221801e 0x183c4408f81096a 0x26943da872b1606) (w 0x25a41a089870442 0x886009800f0012 0x23b43f88fc1058d 0xaac110874f0122))))) (q (q (q (q (w 0xd044c382f71176 0x22344b4832d0df6 0x3c00480131f4a 0x26847e688cd0e0a) (w 0x88600780090026 0xc7419683311989 0x6e60da800f0372 0x1a0411088f11315)) (q (w 0x148400780090026 0x2202110c341130e 0x14844c348f189ee 0xbe443e49798682) (w 0x10d42a68e8e9307 0x3a3e2778a3a998b 0x3c00980090442 0x3e561f78f949f4b))) (q (q (w 0x4c00780091305 0x3e459488ba9307 0x31bc573873d134a 0x147c289843d1f12) (w 0x261c00780090026 0xcc447884b50682 0x28ec0c189791342 0x22844c1888d0442)) (q (w 0x4c00780171f4a 0x6341d149798012 0x1ce47b649838506 0x263c4bf89691f83) (w 0x6ec0db85db0bce 0x4c00482211476 0x148c4c341b7801e 0x10f24bcc9790682)))) (q (q (q (w 0x3e244c7c51f0a26 0x1cd425a84f712fe 0x3e944508341130e 0x4c00482211476) (w 0xde43d24fcd801e 0x1cd41ff8fd308de 0x35627e9c7bd0aaa 0x1d0446d87f11cc6)) (q (w 0x1be47e689a50e2e 0x28ec0db8979119a 0x22841a089870442 0x3c00980091f4a) (w 0x3f5e29089a09ab3 0x35661a089871ab2 0x1c3c7c085130ecd 0x1cf47e68227096a))) (q (q (w 0x22ec1a089870a42 0x3c7d288a11ab2 0x21fa6acc0090026 0x234c5638d5917e2) (w 0x6dc37c87170e82 0x26943a88fa51142 0x23341108a3b1f9a 0x2429089a112f2)) (q (w 0xd044c38013001e 0x88639784da836f 0xd060ee85d11189 0x23124bcc5551f45) (w 0x194c23e4d598e72 0x231444a8fa58bb6 0x28ec26d87390e6a 0x6dc1e183c10442)))))) (q (q (q (q (q (w 0x253a7e6c521111e 0x3f367e6855702f2 0x10e47e681911c0d 0x3f360db842d0866) (w 0x1cd445d83591129 0x327c4a74fd98e7a 0x22541ac835f1176 0x3f640db83c30782)) (q (w 0x25e47034fdb9f9a 0x3f347ec8fdb0322 0x6dc21684330872 0x1cd40db89789f9b) (w 0x3f663078c6692f3 0x107a7edc7ab16a5 0x15a408f4fdd80ea 0x1bc426d84e105ca))) (q (q (w 0xf0c1e083c50e16 0x3f7e3ad8735036e 0x10b42198979090d 0x38827f0c1b70872) (w 0x2eba7f1c2ab065a 0x2b1c6bb80df17b6 0x1bf4196839d10ba 0x2334178811e97b7)) (q (w 0x136c270856917b6 0x3f341e183c1077e 0x26547ef888f0e6a 0x10b421c84331fc2) (w 0x15a47d14bdb836e 0x3f861ab894f1fbf 0x381c27a8fb91329 0x10e4216843312f2)))) (q (q (q (w 0x3f8445d4979836e 0x2f6c0db873512f2 0x2f6e744887c92f3 0xd027f0c4070b2d) (w 0x1e344c68d890ca2 0x2b7c0db83c1078a 0xd061ac83a110b6 0x6dc4c6c5331f45)) (q (w 0x155c7034fe58e5e 0x138408f84f309b6 0x183c7ee4fe78e5e 0xa0c4678fe71dc2) (w 0x22ec43e8fe50682 0xefc21c872f1f72 0xf0c21684330782 0x25e444a8fcd036e))) (q (q (w 0x13847c98e068683 0xf0421c84f509b6 0x6dc1e1842d0866 0x381a7c9c3411476) (w 0x13d47dcc88f0a42 0x3f76329847d1f9b 0x3e4c39c88c50bb6 0x6dc21684330872)) (q (w 0xd6416a83411476 0x2f6a7c9c979112a 0x223c1af890b0bb6 0x14cc08d8521129e) (w 0x13dc26d84e11c0e 0x3e4c45d873d09ea 0xf0421c83411476 0x6dc1e1842d0866))))) (q (q (q (q (w 0x28ea1a0c979112a 0x2f6e397897989ee 0x189c6028d310b45 0x234c563876b17e2) (w 0x148444786f50e82 0xefc1e284f51c0e 0x176c21684390866 0x1e0c5ed8ee1036e)) (q (w 0x6dc21684390866 0x1cbc51d87150daa 0x3f323c1c739118a 0x1cbc51d8adf1112) (w 0x10e43c18739118a 0x1e0e0db842d0866 0x1d0427a86f51f71 0x2f6c3c188d097b7))) (q (q (w 0x6dc21684390866 0x1ce446285db0e2a 0x132a3c1c72f1476 0x9cc33e4c058e1e) (w 0x23c2698c5cd0b8e 0x1e043c18d310bf6 0xf140db83c10866 0x3edc51d887d0d02)) (q (w 0xf143c183c11a62 0x1a040db84330f02 0x2b7c2998d229f27 0x1484468888f09b6) (w 0x21942db4bdb97b6 0xf0c1e08bda9a47 0x6dc21684390866 0x1c7c2ed86530f06)))) (q (q (q (w 0x10e42438f93118a 0x1e0e0db842d0866 0x26541a082ff18f1 0x10b421c84330f06) (w 0x31e23c1c87d036e 0x10e4219834105ea 0x2d825edc1b7085a 0x223c3a785d10e02)) (q (w 0x2adc3c488c50ca2 0xf041e28d890f16 0x23325b0c1b70786 0x214c17d82db0556) (w 0x138407c8b6111f6 0xd0463c83c30782 0x22ec391872f0f06 0x10e4216843317b6))) (q (q (w 0x6dc397898d036e 0x176c69888c4931b 0xf041e286810ba6 0x176c6ac81b70866) (w 0x2d864c68a3b0f02 0x10cc39c8fdd1189 0x1e0c0db842d0872 0x2f6e5b0898d1476)) (q (w 0x10cc299890b1f99 0x28ec5b0842d0872 0x136c0db8783131a 0x6dc1e183c117b6) (w 0x15a408f84e08f07 0xf0c1e082f51f46 0x31e43c188950e6a 0x10b421c84330682)))))))) (q (q (q (q (q (q (q (w 0x1554110498d836e 0x10cc2aa848696c3 0x22540db842d0872 0x136c4c68a3b0f06) (w 0x1cd40db83c30782 0x34ca243c783112a 0x1c0c54547838bee 0x6fc643498d8c06)) (q (w 0x2f6e37f8bf5066a 0x5c19b88d50ee1 0x139c7034c878a46 0x223c2f08629190e) (w 0x1c3c3858a3b10fe 0x121c66c86f30e0a 0x6dc21684330872 0x33642748e0689cf))) (q (q (w 0x10e42168433090e 0x1d425446f3836e 0x1bca43fc419083e 0xf0c1df84cb1f9e) (w 0x336439284e70582 0x10e42168433090e 0x3f3c26546f3836e 0x22ec39484e710fe)) (q (w 0x1bcc4628e890bf6 0xf0c1e083bf0d02 0x10e4770848719b2 0xb040db842d0866) (w 0xbf446644e790fa 0x121c66c8e8f09ce 0x6dc21684330872 0x1bce396878289cf)))) (q (q (q (w 0x2a2a273c4e710f9 0x13b466c47838c0a 0x10e42168433090e 0x38e2273c4e7036e) (w 0x153471c48c58aa6 0x1d8c76f8df4990f 0x198c2fa86e50ec2 0x526acc7b91bbe)) (q (w 0x163c1fa86f10a22 0x38bc25c831a9beb 0x106474d8a8a9d13 0x2b1c3148b9a9d37) (w 0x94c1cc4edf91a6 0x236c431858b04c6 0x3322129c8d1115e 0x139a1ccc58b04c6))) (q (q (w 0x54664cd1d0016 0x1dc27c9c495062a 0x29a27dbc85d158e 0xaac5dd4fb989d2) (w 0x2b1c68c4fcd93fe 0x13a453c4d19967e 0x2ab417e89e29f9f 0x3f961fa88d69fbb)) (q (w 0x86411f82491171 0x167e2cf84ca9173 0x37127eecfdd1389 0x18e42d14fe787a6) (w 0x3f9e7f38de69fd3 0x2fba7f5c5611b81 0x3f3a5f7c6fd065a 0x17545544fed8a46))))) (q (q (q (q (w 0x76c2c58bbb1172 0x295c6f388b9950e 0x3fb449f80e509da 0x6f426583c70072) (w 0x3fb615586e10582 0x6f41e383d31171 0x146c63f48b98582 0x341f6844901ee)) (q (w 0x22e4762841f0846 0x37c01a84ed14ae 0xaac106820b1fda 0x1cc41668c8913fe) (w 0xb04382872f0e5a 0x22e41068b029173 0x22e62798a56841b 0x2ab44e282ff1431))) (q (q (w 0x3fb62918a789913 0x22a7f7c58114f1 0x3fbc0608fed08a6 0x302229ca790336) (w 0x114c1238fed8b02 0x21744c189190336 0x81c4ff8b8f167e 0x2aa40de82f70416)) (q (w 0x2abc19686fd0f96 0x81e1068a790f82 0xb14123c6cb0121 0x22b445487f111d2) (w 0x114e37e86291b6e 0x3fbe31488ed1905 0x73c5c78a870fe2 0xcb417b820713fe)))) (q (q (q (w 0x1f045548aaf0dfa 0x8340de8a790f96 0x3fc625a8d76840f 0x81c01c80351f72) (w 0x2ab47ee89c51912 0x3fd608a8fea9fe7 0x14a4696889518fe 0x12d42798a571682)) (q (w 0x3fcc2748a69059a 0x15dc1ca86810fae 0x27141068c89040e 0x2252106caad1fba) (w 0x22e27f9c1150232 0x3fde25a8ff30a02 0x12d401c80351aed 0x6cc2b08c7e9ff3))) (q (q (w 0x76c7f98ff71816 0x295c25a8ff91a5a 0x13a42798a69059a 0xb041068aa90c16) (w 0x3f744e28c89040e 0x3fcc7dc420d955a 0x14142b38c7e9fef 0x1c1425a81b31c2e)) (q (w 0x108c6c889809ff7 0x14ac224845101ee 0x159c2b08c7f1df2 0x29a40d98ffb0416) (w 0x81c1608ff709d2 0x8340e786051912 0x81e5568fdd138a 0x27fc51b82ab17dd)))))) (q (q (q (q (q (w 0x28640bc82f7041b 0x6f42968aaf05fe 0x2fbe4b289c5155a 0x2cfc42e82f71561) (w 0xbfc50c832b0586 0x25940b880e5037a 0x27141038bef127e 0x2a2a103caad1fba)) (q (w 0x13408f4bef8a3e 0x106c7f980cd0e7a 0x31fc5de8ae71f12 0x269428f8513160a) (w 0x13d453c4c89896a 0xf4c01a8c891fbb 0x13dc52b4c899d02 0x32261038c891fef))) (q (q (w 0x161c289851f1f21 0x13c62788a569f23 0x1384282846d1df1 0x3ff639c84b51a8a) (w 0x1ce42e3847309b5 0x11bc23984dc9fff 0x3b6e76d8d32a003 0x400e295851b0015)) (q (w 0x2fe639c83f517f1 0x147c802c5130015 0x40265738b1aa00f 0x11b458d83cd1fed) (w 0x12d436a84e109be 0x402467a500b8a26 0x12d4289900b1c2e 0xb3c54350098072)))) (q (q (q (w 0x234c2808f011cda 0x3c042c5859b114a 0x12d40de85011526 0x13c41e38a870dee) (w 0x3f72278d00914f2 0x162c6f6459b8a26 0x6f45498f011bdb 0x15ba804ca870dee)) (q (w 0x119c239842103fe 0x2c6c8048ceb0bf6 0x3fdc1e6859b160a 0x26942788f9918c2) (w 0x2c120ffc039078e 0x295c53c83cd0a9a 0x13c64d284f709ea 0x12d439e84e109be))) (q (q (w 0x2c6a2cdc2070072 0xf341f88ae7184a 0x13d444a8a5714f2 0xe44f180ef09ee) (w 0x81c64489c503fe 0x166c2c58fcc9637 0xf1c54381bd1526 0x32244e281ff01be)) (q (w 0x13822cdcb1b040e 0x269439c8d4509e2 0x3c042cd44f1896a 0x81c644803909e2) (w 0x175c2c58bba89e3 0x2b0c4138ccd03ca 0xd9c41e822d105e 0x98415581db06c2))))) (q (q (q (q (w 0x7960de82c116ba 0xf40f282d113c5 0x27fc6308965112a 0x3e47cc8ff3019a) (w 0xe40ff80df09e2 0x81c55089a5078e 0x7964e28c89150e 0x125c0ffc50518fd)) (q (w 0xfbc6758419091a 0x174c5958acf1e02 0x106424f8fdc845b 0x8645658de889e3) (w 0x2b3e3898d388b37 0xfbc209859b03b6 0xac036889509e2 0x3f720edc60d096a))) (q (q (w 0x79430681db1b8e 0x76e1038c89138a 0x318473681eb1ed9 0x18a462688d30e82) (w 0x1b5436c870b155e 0x12d40de80350996 0x132a278caa90dee 0x34c444a86d91616)) (q (w 0x2f9420f846700da 0x1ce41f78ceb0bf6 0x9646db459b896a 0x1bdc55786290e82) (w 0x14847ee42599552 0x166c5498e6d04b2 0x2a1c0de81db09e2 0x32244e281e5045a)))) (q (q (q (w 0x76e1038ff7040e 0x35606680d502a5 0x54e07283370585 0x1dc20f2c4b9159d) (w 0x29a2116c3390c62 0x81c0ed825989de 0x81e3658b2483b7 0x61e19881870745)) (q (w 0x37c219cc54d1b81 0x14f2278c7030b1e 0x236c46987f1158e 0x23a412382ca8a7b) (w 0x36dc45688a90fe2 0x1d1a123c6290dfa 0x1a8c3a642cb87de 0x13d40148aad0846))) (q (q (w 0x38e426d8c5f1e16 0x31fc282851b09be 0x1b7c75f89a513ce 0x186c37585a70996) (w 0x1c3c1e981db0bfe 0x2b3e35184228b37 0x35222cdc59b1f71 0x2b1c5498d5f194e)) (q (w 0x21742b781bf1586 0x11cc101820d10b6 0x136c21089651562 0x31fc582848d1a5a) (w 0x385c49f83d50a36 0x38407280e71aee 0x290455089a501be 0x2abc19686ff096a))))))) (q (q (q (q (q (q (w 0xbfc50c860d1602 0x1c1417b89ff0556 0x15847af8d36841b 0x2ac627084db1fe6) (w 0x8546dc81dd1ead 0x2d9a58dc01900e6 0x34449f86f10e9e 0x3fcc44a8ffb01da)) (q (w 0x2a4c2c887271636 0x2d0413d8ab107de 0x217447689650746 0x1fc41ab83551586) (w 0xb1c5d7883d167e 0xcb41558191041a 0xbfc55789ff1432 0x1c1458082cd05ee))) (q (q (w 0x271430684f5155a 0x76c5208aa10dfe 0x29a425a859b150e 0x13d4556420d89d2) (w 0x278c4e282fd0b37 0x16a2106c8b9041a 0xf4c3018de70dd6 0x2c6e3048b009563)) (q (w 0x2c9601a80d10781 0xaac0c180e5175d 0xcc437e83591657 0x30963dc8cae96bb) (w 0x269a630c2e70f49 0x3dcc6164c8985ee 0x34e675e86d70db6 0x277a320c6411c89)))) (q (q (q (w 0x10d42984db989ea 0x180c1da4df18856 0x391603a8904876b 0x39b61d189a70506) (w 0x138402b820300ed 0x1cb42b786eb13a2 0x194451982710606 0x251a7abcc6713c6)) (q (w 0x12e42808967022a 0xc0c46689c713a2 0x269c4eb806d05ee 0x278c7ab86950baa) (w 0x230c27a89df18ce 0x1a0442d886115be 0x382c1418489014a 0xbfc4e389c906b2))) (q (q (w 0xed44ea89a705ee 0x319c4f18d370842 0x13a44e846958ba6 0x14642948b051eaf) (w 0xc0c4e84f6d92da 0x1cc7b64f7387de 0x269c4ea83d30846 0x1a547b989d70baa)) (q (w 0x14a425446958ba6 0x3d5a7b6c68108ca 0x33443f84670366 0x1b44668e6f0a52) (w 0x27541e9841f00e6 0x3b942ea89df134e 0x174c2bb868113ae 0x3ee623384a890ff))))) (q (q (q (q (w 0xc0c4e8852919d6 0x15dc3408f6d10fe 0xf4c6d0487f814a 0x277c7d88a431dca) (w 0x174c340887f0d2a 0x2a34ac4f3139e 0x146443fcb0507d2 0x277c39784db1487)) (q (w 0x12d42948ceb1dca 0x108a582c68112da 0x27541e986951c8a 0x11944eb85d5134e) (w 0x2412722c5d307d6 0x27541da8695091e 0x3ec44ef89d70baa 0x27441818f2f1c8a))) (q (q (w 0x1a5627989cf160a 0x179c7728ceb139d 0x163c4414b058d02 0x178c2ee89d513ae) (w 0x7ec0e44e458ba6 0x1a54254864d0432 0x142e986810aee 0x72455d89d28393)) (q (w 0x275c2ea89d51d8e 0x136c08f8ceb1a5a 0x1cbc382896d0366 0x1124002800705ee) (w 0xf542e980730846 0x12d47fc8e45139e 0x107c282887e8393 0x1cc21184490392)))) (q (q (q (w 0x3fe472289cf07aa 0x2df20e4c5d312da 0x1a5628284670892 0x1754722c77513a9) (w 0x21fc10589d708a2 0x1a5420c842307de 0x3db62e9896d0a0a 0x278c32883590f19)) (q (w 0x268c2b78283031a 0x2d4c03a8203120a 0xbdc4e382ff1392 0x1a542104fcd87de) (w 0x275c1f78fcd9f9a 0x3db41e989d50baa 0x27527b6c5d30a66 0x3344eb8e810baa))) (q (q (w 0x38fc0d98fa319d6 0x269a7eec72f12da 0x30fa7b6cfdd1eda 0x2fc27eece750d96) (w 0x144c5be4ff3958e 0x2d2c6c18e269fef 0x3fee30289a69b07 0x402624e849316f9)) (q (w 0x1b7c28f83d31319 0x40367db8186a017 0x2fc2807c35f16e9 0x40463a88ab915c2) (w 0x3bc2809c60f134d 0x1b2c7104ef18f6a 0x1bec3148b4b187e 0x405e1cb8572a02b)))))) (q (q (q (q (q (w 0x174280cc66f0add 0x183c3a64bc5978a 0x407627689cea037 0x2cbc16a83012036) (w 0x27843d5872b072a 0x1eac7fd8b52a03f 0x45415f502193c2 0x2df4189863f1c12)) (q (w 0x14a428c86f1068a 0x182c2fc85910a5a 0x1d6c3958b2f0602 0x12d44f087ab16a6) (w 0x16f42704345a042 0xb8617082e70de2 0x31bc55f83f50c25 0xe9469e851916fa))) (q (q (w 0xb841a282ff0362 0x1d6c3958b2f12da 0x12d44f087ab16a6 0x157c79541b1a042) (w 0x1cac0d88da3189e 0x27220d8c9e10f56 0xbdc17f89c7203e 0x6c64d381b113a2)) (q (w 0x2122170c2770455 0x219441688770eae 0x348c417434590d6 0x16f6809874c874b) (w 0xcea432c7bf0c95 0x15cc158846111c6 0x2d1c645897d02ba 0x214c40f8127073a)))) (q (q (q (w 0xa0413f885b117e 0x14fc67288fb11ea 0x272c0808967133e 0x6441ac872313b2) (w 0x3cba19dc5d50ca6 0x21de25a872f1a5a 0x275c7b98fcd19d5 0x14fc58d89dd0676)) (q (w 0xbdc4e38877128e 0x3c3c4e981b113c6 0x269c30789e10e5e 0xcee5c389c9139e) (w 0xf4c28c887f083d 0x241419d807513aa 0x14fc672885b1c16 0xd6443b89470202))) (q (q (w 0x3c3c4ee89c913a6 0x1cbc58d8529170e 0x6c44f189e112da 0x269c17b89c70c1e) (w 0x14844e941b1939e 0x274478889e08677 0x14844f041b18362 0x25f63058b0090ef)) (q (w 0x271a0d8c4f30361 0x159c08f4b2f85ee 0x46408a8fa29a47 0x1407b4d3d9a8a) (w 0x382e7858cf49a8b 0x274a787c11b0601 0x161a0d8c1b110ee 0x154c46282211f8e))))) (q (q (q (q (w 0x3fec3a648778e5e 0x38142928b7c9e23 0x2ff20cfc19f0a2e 0x2ede4918b4b176e) (w 0x2ff4795c5231245 0x25bc14188c710c6 0x3e4586496f8362 0x15547778c111916)) (q (w 0x1d3c42d89e31586 0x2edc5fe8aed0d96 0x1c9c31486fb099a 0x242586cb4b1246) (w 0x2b1c1f183c90876 0x216c42e88af114a 0xf262c586290df6 0x1b4c60687612011))) (q (q (w 0xd341ac894713c6 0x9fc1e4839d1566 0x2d2c0c18b0d0502 0x25bc482819f1246) (w 0x17e44e389d70e4e 0x27644e589a705ee 0x27544e481b10e5e 0x1c0c78843c996a6)) (q (w 0x2d4a1e4c72f0792 0xf244ee89a70c16 0x311436c8e988793 0xfa41f78d3a8877) (w 0x155475e8f830dae 0x2df24b7c72f0f6a 0x1cbc25a851f1f12 0x2e02586c9cf17fe)))) (q (q (q (w 0x16fc5b04b8182f2 0x15545dbc6e71cb6 0x1acc12582e0981b 0x2fca170c3110d6a) (w 0xdea777c73d0236 0x239c45788a71fc2 0x2122788c58b11c2 0x2502797c89715be)) (q (w 0x46c4e34f7387f6 0x3f862ea8cb09f9b 0x192a5c3cb8713bd 0xd142db464b8e0a) (w 0x9a21a2c8af15be 0x9a62e385c900b6 0x2df26bec4971af9 0x2fe41658bff079a))) (q (q (w 0x147c7fb42cb896a 0xb2c78189e71ff7 0x3c0e28f8b7c8597 0xb2c2ef8bf91ff5) (w 0x143437842cb896a 0x177e06680d109be 0x3ff4804c0d70de1 0x12d42ef84cb0a12)) (q (w 0x177e2c787390e1e 0x293a7f2c7391fc9 0x1a5420c4a4f8c72 0x3c0a7fecceb07de) (w 0x3b945828bf90a9a 0x13d44e982cb13ba 0x1c2ef42cb896a 0x2f424d83fe960b))))))))) (q (q (q (q (q (q (q (q (w 0x3c0e46a8b9a9dcb 0x273a809c4f513a5 0x163c545501f89ee 0x377a810c3d30e1e) (w 0x14fc57f4ddf8f76 0x2df4245901e95ff 0x13d44e984490a26 0x408e1b5847ca03f)) (q (w 0x4072812cad1157d 0x40762248b7d0916 0x3dfa813c5d30791 0x1a543978ff708ca) (w 0x40a680f89df0892 0x40a44e885132039 0x11a42329024a03b 0x407680e89d2a053))) (q (q (w 0x1a7425385f71a75 0x1424718872b0f3e 0x277c80e8577086a 0x129e34a8449203e) (w 0x198234ec3591a11 0x1dac65c88071d2e 0x1c7c2318265194e 0x57c55b878b0d6e)) (q (w 0x225c40f8ac715be 0xd7c2bd889f1132 0x2d2a231c7510a7e 0x46c4e38b290a36) (w 0x370407c8463128e 0x11e44ec89cb0e5e 0x129c4f184fb0d2a 0x40740c889df0362)))) (q (q (q (w 0x3d5c80f8b871392 0x1cbc7bf44a7a03a 0x2df42328f570cc3 0x40742248695094e) (w 0x4072253d01f13be 0x1bac4c6489789d2 0x19824c6cde707a6 0x1982653c4491a2e)) (q (w 0x3f344a34cb988ca 0x3e40c584631652 0x146c0d989231696 0x13ec0d889d91396) (w 0x329c3d989e31a13 0x112465c8b7d094e 0x2e1c4e4889713a2 0x407c4ef84790d2a))) (q (q (w 0x3912653d01d0aee 0x1a3a68bc6270c52 0x218c461839d185e 0x345c3b888ed11d2) (w 0x278c3d989dd0392 0x34247fc8b4b1e1e 0x25b408a84390a36 0x126c28484a708f2)) (q (w 0x644653872f1b82 0x11240d88cb916fa 0x272480e889713a2 0x1a5480f89df170e) (w 0x37c5a8839c8d1f 0x146c7f889231696 0x206c44d857b0362 0x64447688eb10c6))))) (q (q (q (q (w 0x2d464ef8b871392 0x189c31485a713a9 0x2d2c78580350ee2 0x27745a8851b1fe2) (w 0x251c23189e30f66 0x104420580f90d1e 0x64465384db1b82 0x32e45be84fb0a0e)) (q (w 0x129c44b89d10e5e 0x2e1c0d889c9203a 0x1a54224901f13be 0x104623c89d91396) (w 0x194c4578adf043d 0x1bd438b8b68843f 0x626244818888c7 0x3582253caf51b11))) (q (q (w 0xd7c3c545079956 0x159c5be468f8a7e 0x45446646958ac2 0x21fc79f8b7c912f) (w 0xb646274af592da 0x21fc20c42d98e6a 0xb625a8c52907a6 0xf842da42d98f62)) (q (w 0x12ac36684db185f 0x17b413985cc8d9b 0x19f439c83ef0b1e 0x2b4c34e46778cee) (w 0x78e02581e295a7 0xcea627c4a10da5 0x1da40d889df09ea 0x329e1ea841a8677)))) (q (q (q (w 0x21a2684c42b1ba1 0x26f460748698e6a 0x19a42b28868937b 0x303e2f48fe490d3) (w 0x345e2c785ef1ce5 0x161a6b0c5472021 0x31c2594dd18822 0xfec6f740c789fa)) (q (w 0x1b41f6841c8967 0xfc43308db8883b 0x385c29580f69bdf 0x242c1b589470d2a) (w 0x14cc4f189df0596 0x137436a87350e5e 0x3419d89e109c2 0xdcc4e383f1000a))) (q (q (w 0x28b44d34e31896a 0x37bc23e89d31466 0x278c4ef836b0596 0x1cd4397873909b2) (w 0x271c1f8833b13c2 0x251c02684b506e6 0x242a26cce310232 0x33dc0494def8596)) (q (w 0x21cc09d842709f2 0x95c41988011026 0x57c0ae8331065e 0xe741d08cb718ba) (w 0x23ec42d8853103e 0x5e47138ce5191a 0xdac6f78b871392 0x278426689d90e46)))))) (q (q (q (q (q (w 0xdcc4e3803d0676 0x38c408c894701f2 0x273c26c8e390a66 0x104420d4093896a) (w 0x24c4f18faf079a 0x38c402684d91c72 0x24e25a89cf07e2 0x273a09dc36b1215)) (q (w 0x1c141e4815d8b7a 0x174c39f8b870e5e 0x13cc0ae425796a6 0x1cbc12b89d30e0a) (w 0x2e1c2be87d682bb 0x1e043b4815d0e7e 0x11347fb42578362 0x95c11081b31576))) (q (q (w 0x1c1425a896d17f2 0x57439f8b870fae 0x95e3c081b10ed2 0x17740e48f6d139d) (w 0x49c16d86cf0b6a 0x1a7447d88f510a6 0x3e417b89c706b2 0x8840d989a707c2)) (q (w 0x27744e48751096a 0x28cc0d8873f170e 0x15f412b89d70e3e 0x1cfc5c387810fae) (w 0x49e0ae81b10ed2 0x274c0e4c4f3139d 0x95e0ae81270f96 0xbdc6e687931985)))) (q (q (q (w 0x271c0688be3069a 0x248c6c180f71322 0x108c26b852b0052 0x385c1e684970832) (w 0x27243a88769096a 0x1f2c4e9873f170e 0x275437d859102ba 0x95c30485330362)) (q (w 0x3463978705024e 0x1aba1e4c0f11e45 0x32c42b8862708e6 0x132c1e384110a0a) (w 0x22945c0827b0792 0x248c47d88f310c6 0x251c1af8991156e 0x182404980d10d2a))) (q (q (w 0x12d42998257080a 0x27243a887050f02 0x1f2c4e9873f170e 0x275c38f815d024e) (w 0x3460d889d50df6 0x274c4b6887f0391 0x385c0ae81270f96 0x233212bc4b50e0a)) (q (w 0x3a4437883d501ae 0x132c12b84350a12 0x16443978705096a 0x3440d98e3f0cc2) (w 0x3a44304842284af 0xdc01484111be2 0x6cc12b83c91e16 0x6c43b480d11c7e))))) (q (q (q (q (w 0x3460ae81270f96 0x1abc06a824d0c9d 0x1d41078473034e 0xc747048d2d09b6) (w 0x33e45be887f15ea 0xf54208851b119a 0x248c1e48e170996 0xbdc4e383591322)) (q (w 0x17644d389cf0126 0x275437d80d10ba6 0x1cbc38284b512da 0x6440d887510ed2) (w 0x57409387cb13a6 0x275c39f8b871392 0x3c2c2828dc081a3 0x108c22880290a62))) (q (q (w 0x24c1e484110146 0x1cbc2028e8107a6 0x17f43e581b10ed2 0x6cc06683c08147) (w 0x72206ac6611c7e 0x1f2c4e980d10146 0x273a051c15d024e 0x274c26384f31ffa)) (q (w 0x28c2f8815d0f96 0x33ac0e440d1824e 0xba467989c6834f 0x11b4332856f03ba) (w 0x14144a38b7d1c12 0x34470b81a70d2a 0x1f2c4e980a30be2 0x1c14397815d024e)))) (q (q (q (w 0x404a051c4b50362 0x28c6dc40d18a3e 0x57608c8896824f 0x28c0d3d01313bd) (w 0x197c11d8e6484af 0x32c43b783270a86 0x22945638def08fa 0x1d044a388d306d6)) (q (w 0x271c1e383d502ba 0x1b5439e89d50996 0x273c7c48e8115ce 0x115c5fc89d709ee) (w 0x148c289892316fa 0x1c5c16589d91396 0x1d4405189df0dea 0x12d412b852113c2))) (q (q (w 0x8ee05189df01a2 0x34605180d113bd 0x248c1e484f70125 0xb2e0068d4484af) (w 0x122c78580371ced 0x13dc4e7887f15ce 0x28c4ef896d16fa 0x34409389d30476)) (q (w 0x49c4e985130292 0x34676f8740806f 0x277c11d803704ad 0x1bd45b240378146) (w 0x49e3b08d3a8147 0x274a11dc8af1c79 0x12d463784f51ff6 0x269a12bc03713c6))))))) (q (q (q (q (q (q (w 0x3acc2cb44279b96 0x239c43188a71cda 0x162c314877111da 0xcec4f086fb0baa) (w 0x3c2c0148422889b 0x11344ea8e8107a6 0x12d46378b4b084e 0x278c3828e0d13ba)) (q (w 0x64419d89e1006e 0x14ac28d887e8677 0x3fec4e9833b084f 0x277c5c389c90822) (w 0x137c71c896d04ae 0x12d4637873509b6 0x33ac4eb803713c6 0x3af43da902684af))) (q (q (w 0x2e1c4e98705089b 0x273c27b84f313be 0x95e01b89e304ae 0x13664528ac71451) (w 0xe822b8c2770cf9 0x3e6466043a186b2 0x17bc5bc459787aa 0x2c4c2b945bd8b1e)) (q (w 0x103c27845739d96 0x180c101820b0b9a 0x2daa34ac72d0b1e 0x1d8c6eb47938ea2) (w 0x9aa400c6b30f3e 0x3e3a120c3110482 0x394497426b9672 0x225e37d8d2a8623)))) (q (q (q (w 0x233607d80ff13ed 0x3ee07d80ff0fc1 0x3fe1ad83510fbd 0xd4650b82ff1385) (w 0x23d639d83f31049 0x2dea485c4bf16e1 0xba43f44923897e 0x304c13b82ea8fd3)) (q (w 0xff213bc73b03de 0xc6408b80151166 0x26bc2e482eb08de 0x2ed418b8765001a) (w 0x163c15a84b90de2 0x88c00987110e76 0x3bc3f448b3843a 0x1cec25c831b1166))) (q (q (w 0xb4a18dc7110b1e 0x169412587e981de 0x163c0f7822b03a2 0xc6c0098711056a) (w 0x169431d857083df 0x1bc411582d10f3a 0x334069827705d6 0xc6c0098711056a)) (q (w 0x7bc2e489af08de 0xb4a069c73b0b1e 0x1c440e885a50496 0x2e543ae80149167) (w 0x3641fe86f11a82 0x8ac3388277022e 0x172423780d31166 0x4c18d81ef135e))))) (q (q (q (q (w 0xad42c7873b001a 0x273443e40d38e22 0x26647e18e7a81b3 0x1c446c741ef836e) (w 0x3be47f480108637 0xbac18b86f1096e 0xad42e283fd00b2 0x335c18d822b0e22)) (q (w 0x199439d81ef0b1e 0x16a444183be8ce3 0x74c148887c939b 0x19c42e681f3139a) (w 0x7bc2c7871101a6 0x74c4e642918e76 0x17242e381f30782 0x7bc06987110b1e))) (q (q (w 0x139c44e46718e76 0x1c444e681d313ef 0x22cc26285a89453 0x1e741c486f103a2) (w 0x16413b82eb0632 0x163c51481f3135e 0x7bc0698711056a 0x36213bc6710e76)) (q (w 0x9dc14888f51db2 0x163c39d81ef0ce2 0x73429d40d981a6 0x1c442c780d3139a) (w 0x24177887c83df 0x2092069c0d303de 0x34c0f7c73b07f6 0x2662069c58f01b2)))) (q (q (q (w 0xe243b340d9836e 0x10bc18b86470c86 0x9de25d8b9e836f 0xbac02c81130781) (w 0xad40e981d10702 0x17bc2f58f2c8227 0x34c2f789b301a6 0x1424228800a8523)) (q (w 0x512175c7111ed2 0x6dc2d5852b0226 0x37346fa851107b2 0xf0408b8e2f1d12) (w 0xfd425a86f105d6 0x1cec2e0829107f6 0x36438882b50b1e 0x301c089c0d30bd2))) (q (q (w 0xbae243889c836f 0xb4c3bb8451109d 0xe0638881d31ed2 0x3734239879b0ae1) (w 0x4740f984e50ba2 0x3d41c044878e76 0xe040db82ea8703 0x1cec25a86f1090e)) (q (w 0x17a438882b50b1e 0x3e2a069c11301a6 0x34c148411389de 0x30f40898a6481a7) (w 0xa462cf82d2836f 0xad63b384350cf9 0xbae3878ef90b45 0x12dc265851b0595)))))) (q (q (q (q (q (w 0x121e28f8c6a8703 0x1bac6bb44c58a26 0x1a7c03b802904e2 0x17cc20c841f0946) (w 0x27dc2f9841e8a23 0x108a29dc3c1077e 0x38122b8c3cd092e 0x1c4c4b645ab8346)) (q (w 0x36f20dcc1b9065a 0xffc27045c18e1e 0x1b1c71287a88c8f 0x147c4ca46718e9e) (w 0x5040b4473b8a26 0xaac1b58b848283 0x1e6e5af80d88eef 0x3623cecc2301b1))) (q (q (w 0x1cfc13548259f86 0x22763808efc84d7 0x3d024ccc7bb1bf5 0x17bc78f49af8a42) (w 0xdf63de837c939b 0x10ea11ec23d1ba5 0x155c777443b8f66 0x2bd60da8b249467)) (q (w 0x2e521e4c0f30791 0x1d847c247098e12 0x185637e86149627 0x235a4aec72d12b9) (w 0x1c8c3ac48d78bd2 0x2c9625d8c868eb3 0x30125afc5ff1af9 0x1c1480d4b65896a)))) (q (q (q (w 0x2ac63828ab096f7 0x3bc2432c70110c9 0x1c8c6654b7d8ab2 0x2e562b29028970b) (w 0x3ffa062c9290189 0x1ce469e492987ea 0x90612082e0973f 0x32e2170c5652049)) (q (w 0x186445e4bb588ce 0x30162c78fd4917b 0x87a609c6fd1a31 0x1c1468d421f8e3e) (w 0x321e2ec8f109847 0x141a65cc3312019 0x1b0c36645078e4e 0x1b3637e89928d87))) (q (q (w 0x10020b9c1731841 0x175c54244019fa6 0x127c61249939522 0x293e1e78a4e9843) (w 0x332e3dc87611b4d 0x30925abcb57152d 0x124423b4c25851e 0x28c11c8b8e99af)) (q (w 0x236c3f886f5066a 0x2e6a679c8d3158e 0x8645a14b9b9d2e 0x155c77a8b9e9687) (w 0x211a67bcbff1fa2 0x166268cc6c1168a 0x1d445f84d1b845e 0x1bf419b8af09a77))))) (q (q (q (q (w 0x34f61eb85a895e3 0xc26184830705b5 0x1ce42c785ed1629 0x2a2c1fc88d6962b) (w 0x114425b83c30022 0x235e2c784cb03ca 0x351639a85551c71 0x1aba6bec5131f39)) (q (w 0x174c3138adf1896 0xe745108c3f10b6 0x1a72625c6f50ea2 0x360e0c183591b1a) (w 0x30626c7c5fd1c95 0x405c4f84c198892 0x369e4fe89ff13ca 0x19fa6dcc2030841))) (q (q (w 0x35b4239864f0432 0x28b41da820f152e 0x1c1428f849f188a 0x13b452a4dbd8c16) (w 0x154c28f8b989ba7 0x18247254dd78a9a 0x108428b887e9bdf 0x3d442508075087e)) (q (w 0x9fc2a48543122e 0x23ec5c0878b0506 0x3554561885310b6 0x268451e8a9d02f2) (w 0x28f61ac87230556 0x149629285171731 0x37841f786eb0441 0x28f432886531522)))) (q (q (q (w 0xb0416a83950602 0x28f66eb8def154e 0x24aa5c0c60f1385 0x183c18045258a4a) (w 0x145c49e4df59d7a 0x370407c8e210306 0x12f403684329bf7 0x21fc7c48d370842)) (q (w 0x37ec5d9851f1732 0xe5418082ab1342 0x10ca5d9c2d50582 0x258c69b84bd1642) (w 0x28f41f48f890916 0x2e045d9892b0a4a 0xd64391872f1342 0x37d2292c7051bae))) (q (q (w 0xe542928aaf0e0a 0x3fc2292c2c105aa 0x47c00380cd07be 0x1e94215887702c6) (w 0x88471c85bf1b96 0x1ed439582d5185a 0x3af42fc86050aaa 0xb5418084b50e0a)) (q (w 0x149629283950582 0xd4243bcd131089 0x2e542c345258a4a 0x14945e581b0947b) (w 0x1ed469c452593fa 0x303443f82209703 0x1e8c3d286e70ec2 0x1ed43978b8105ce)))))))) (q (q (q (q (q (q (w 0x26840d985250aaa 0x3e0a110c51f0aaa 0x23dc56945259d6a 0xd6445b88b510a6) (w 0x138443c88fa916b 0x1b4436484ab0d3a 0xaac5d744ab86b2 0x24ac0c18e2090f3)) (q (w 0x6cc07c8523127a 0xbf44f08dd70556 0x88455783590e46 0xbdc4fe82ff142e) (w 0x182c72542219386 0x63414183a091ef 0x3884291892a9703 0x278415582ff142e))) (q (q (w 0x299c394810905fa 0x270c17b89fd0442 0x60c291893c93c3 0xbdc4fe835913c2) (w 0x27864e182ff142e 0x1cac3da8b7b1ba5 0x88453389e1155e 0x1ed464242219386)) (q (w 0x2dee5388dc693c3 0x2d925d9c7b5189d 0x22bc5604b6587ba 0x2b0646d88d110a6) (w 0x158e3b085630f45 0x2b525e5c7bb195d 0x33044964ad586d6 0x175c2c58dd4981b)))) (q (q (q (w 0xdac6454c2d8dee 0x277c3828e0c989f 0x8dc0514c85939e 0x8de56388a50c6a) (w 0x2ca20c3c283030d 0x32be0c183310212 0x34ba689cbeb01ed 0x17dc6d04d2f87e6)) (q (w 0xc841588e209a73 0x278c6578f2a9b43 0x273c382860f1d7a 0x1cfc5c389c909da) (w 0x274c0d889a7138e 0x1292644cc8909d2 0x189c56f86ab0ca2 0x1d441ce8c3f10b6))) (q (q (w 0x2a5a6e5c3530642 0x1c1447b4dd388de 0x363a47bcc8913a2 0x1b6c2924d8f8e06) (w 0x23de47b89a68a4b 0x4054141819f1209 0x278c38f819f96b6 0x40422689d713aa)) (q (w 0x271c2fc860506ae 0x6c438282f70e9a 0x277464489d10e5e 0x2e1c4e4817911ee) (w 0x67c4eb4b5b8e7e 0x4044f18b0d0e46 0x27544e3896f06ae 0x273c76982f70c1e))))) (q (q (q (q (w 0x27240d8817916b6 0x2744397873f170e 0x67e47b89dd1912 0x271c4b7822513c5) (w 0x3b4c17b860f13aa 0x6c40cc8b4b0e5e 0x37440cd89050506 0x251c64489d10aae)) (q (w 0x1cfc5c389c9033e 0x278a112c8f713ba 0x11344eb89d515da 0x1c143a685f90c0a) (w 0x24141418225139e 0x37440cc819b1696 0x6c40cf89470aae 0x1cbc39f8b871392))) (q (q (w 0x23dc4ee8c8913a2 0xdc4f14199934e 0x27440cc87b5033f 0xcec4e441999912) (w 0x6644e9873f170e 0x10441f789d707e2 0xcee0398422844b 0x146c11243d787ae)) (q (w 0x3ebc4b6887f1b82 0x183c381874d0fae 0x6c43b486810e5e 0x198439f8b870332) (w 0x183c3a687d71f5e 0x1c0c0d887690d02 0x1cfc5c381990e5e 0x82c22585a6844b)))) (q (q (q (w 0x11361e78b3d0832 0x169a47bc007023d 0x1044211820b08a2 0x8963078225079e) (w 0xf244eb87272029 0xf3470b80931ffa 0x10140d88705096a 0xd5c0cc89d302fe)) (q (w 0x40439f8b871392 0x8944ea860f0127 0xd0425e84de8793 0x1cc1e849c782ba) (w 0x271c2b489e287a3 0x6c41f083f1202e 0x1cbc39f8b871392 0x1b6c3eb874c938f))) (q (q (w 0x1cbc26e84e10ad2 0xfbc4e389d6939f 0xf440aec15d139e 0x1cfc5c383c9128e) (w 0x183c0cc81b10ed2 0xf2611289d50d02 0x1da439f8b8702b9 0x57634081990362)) (q (w 0x183c0ae8093128d 0x3d2a049c22513aa 0x19547418837065e 0x22bc44b877f0b6a) (w 0x230445f8863158e 0x162c2ea8697118e 0x107c4eb83e10e4e 0xa0c04980731c46)))))) (q (q (q (q (q (w 0x126422389050326 0x272c4ec843f0792 0x2e1c4e4819913a6 0x18a437d860f0e7e) (w 0x24e0d8822513aa 0x183c20883d50845 0x3ebc3eb415d80e6 0x1b64375874d09b6)) (q (w 0x6c43b4873f170e 0x34c20c9c72f0332 0x12f449484db1f5e 0xfbc0c98e730682) (w 0x1cbc39f8b871392 0x67a0c9c6810c1e 0x1c1437843c99f5e 0x37044f180d70ec2))) (q (q (w 0x21fc80b83410976 0xf2433083e107e2 0x5740c989d70b22 0x25b411289d50126) (w 0x1cfc5c389c90362 0x32140cf40938e5e 0x24c4ee84050e7e 0x10ec1ff80bc8127)) (q (w 0x1d2c6bd415d886a 0x7240498b2e8327 0x33d2049c19913a6 0x269a0ccc4b501aa) (w 0xac30d40938126 0x27420cfc6eb1b8a 0x352a049c0931912 0x2a2a0d8c7030bfa)))) (q (q (q (w 0x69a0e4c5a308a2 0xdc7d841a78126 0x3eea01bc09313be 0x15a45f942258a46) (w 0x95a1a0c7370236 0x277c27789d10aaa 0x69c01b89e30126 0x24e1aa87de806f)) (q (w 0x69e14d85f51795 0x1b5c3b28c491d85 0x10d409342578b1e 0x1562388054824f) (w 0x16d21e4c46519b1 0x17cc61243d188be 0x127c74e4411893e 0x12ee02d841e88bf))) (q (q (w 0x16d659288c50021 0xc6e2c785e90635 0x17a639987610f45 0x212c59f812f1ca9) (w 0x1c741ac87491c42 0x50232ac32d0556 0x506146829506ea 0x1dc408484451121)) (q (w 0x2b1c40a8b29029e 0x216c56f8e2710ba 0x13fc1ac8331073a 0xe7442d8adf1c4e) (w 0x318a146c3590662 0x165c20f42958aca 0x111630589b086eb 0x298a27fc2ff137d))))) (q (q (q (q (w 0xbec01b469789d2 0x1d963e78e4e8e97 0x27da3bfc55f024d 0x2ba241bc0f101da) (w 0x11145a9489781e2 0x111627f87cd148a 0x13a43048b531365 0x111417f88c18f9a)) (q (w 0x371a222c4ff09d2 0x127c538815100a2 0x241617f89b0918f 0xed45ab847318d5) (w 0x393c29088c70832 0x36ec24f85050c12 0x2d4c28f82ff0f9a 0xbfc4da86090f9a))) (q (q (w 0x111648284ff088a 0x26d2463ccf11c59 0xd2a460c5211182 0x36544da494786d6) (w 0x269e49081a112db 0x18243e68b53066e 0x18245a989a6938f 0x13a44da49a78f9a)) (q (w 0xd2c1b58ed71393 0x26a44d989a701ca 0x27144e186fd138e 0x230474a8b5305ea) (w 0x18243e68445072a 0x11163a582ff120a 0x13fa3a5cfc502a5 0xcdc4b544ff888a)))) (w 0x241629189389183 0x13d4539896b066e 0x134f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(15,1315106069726666765),(17,2804229396311583113222),(19,7674638256168252850309),(23,7674566192526900969608),(24,98967322140813),(27,1474612),(42,126457260597391),(65,5030552625516973389041000359534712),(67,1121523314164293758),(71,389300641935207681905832873525591345864708),(72,14020088513050473963580),(73,117571946960034927953240108),(74,115462211281029),(76,62870599741582824055120008),(81,14020097521899533074492),(85,370271745889421828350556932640439307141124),(94,140202431144134),(98,38388006967746290789048373),(99,262472003489930288054682533909),(101,129660504112334830194294803),(104,314474553374993101359086895205),(105,127008962437301),(106,9187478466033005797508),(108,1966243),(109,100067639189659),(116,11363649242107862032389),(117,968373436358566035),(125,1787965338030366724),(127,14352044306644888551455),(130,1787965339640979460),(134,77380144848956864553672903),(135,15827698258648691277843),(137,14362935417),(144,963857191810539654),(145,117659959279767),(147,77380661402831324217852123),(154,1491011),(157,38388007003775639509983263),(160,4503172830366779974592985813885070),(163,981889732597473426),(168,1035950524204638342),(169,1387177408263913501),(174,77078208564469238393798790),(185,47189743978921096183509524786616369169),(190,3568263527607189246879915393821370851401130001),(195,11806479219254303629329),(196,12987016787982039621649),(201,5172633494215527766799702256312454),(202,311992928758686608703401328670),(203,869283245211238428),(204,616567892451831084219175813252),(207,574473397017020715468198314121),(211,9408924972109620846761),(213,419247152002633912475140212974032112369668),(214,224307217989731),(215,138554573168781),(216,140204444623077),(217,136904097587350),(219,16644751560),(220,89618586804285),(225,1315079681447600132),(226,1315106069726666756),(227,7084369465202650300469),(228,76171329727821077555200196),(234,810742502202318980),(235,1026915284316102788),(236,1026919682362613892),(237,17047003262),(241,32039153918684608174850087),(242,13154820243),(247,8560329705974398378119),(248,9076838540037728886919),(250,819750800968704134),(251,1035927981531660455),(252,479136350120297425260912114396912823926816),(253,1035927981531652230),(255,1144036914724700286),(259,1445724207647785011),(262,139654150996065),(264,8597119579990615269518),(267,1806001728584532012),(271,124826276857169123924820030),(272,138555177050236),(274,114856254708940701199925313),(276,3456759802610970293228846919682433648594952196),(277,102266259734690),(278,1711436585461194781),(283,8458079279276121550873565743300653),(285,124830408950359633001488454),(286,1207024624592855044),(288,77380144830929270763659426),(291,309519165776233357734404456468),(297,7646760605861822893731833157378080),(299,5091493949862238644995042152095906),(300,139652339056761),(302,11437512780695877312527),(304,11363739315200122454036),(305,108203214755541699262930991),(307,128452426897000134244352014),(308,74357719601440902302056625),(309,139652339015799),(310,4868293345967529398097962876371080),(312,9187550532977523703905),(314,38387674912839417496821815),(315,76473634987712128990503090),(318,77078319244940828349309135),(326,11602063187184625969806798658113034208593295138836),(327,9408924972108614082722),(328,604185166848791460549926207636),(330,9408956492909435781240),(335,129757943210147),(337,1396207697866973206),(338,1080969475564830864),(339,1144037465621446814),(342,11363716799951167463444),(345,14093884496543895789647),(346,76776087835077566113726638),(351,837769598330101906),(353,1387141674136010772),(357,98966516703367),(358,136905774579798),(359,1693419988264484965),(363,1396149973036613654),(364,77078356084376432981581986),(367,2810177),(368,9445881514500583710918),(373,8707908163813708087502),(385,139103724535895),(388,11437512783995016241174),(391,1270082716897075218),(392,963856087936049173),(394,1013429776953188487),(396,1144046262788087982),(397,1085494519158710445),(403,1711436585662636061),(412,1108009218089869462),(413,8560226109437798326405),(414,623995533130305763731096281284),(415,1139514621721690274),(416,140202162446495),(417,1878069772278464572),(418,2531777676972748915800324392997263833619170441431098130498),(419,1135012671898681500),(421,35062058781549237465686036),(424,138555176222784),(440,118479379190005248588890142),(441,968389382095954055),(442,574474001627504476472174985352),(445,108203214782563847118823494),(446,1148541613930717359),(448,1098998718756454535),(450,633902378211913112409670434975),(451,77380661420849020725223623),(452,1148522920622260386),(454,633902378211998707190869541023),(456,5152281742740121736583994464714894),(457,12986944721041146249247),(459,108505778346419773397311553),(460,7261894955399589720474234959290400),(461,11806479192865823432752),(463,309519165702284252952962269201),(464,11806488200064608370720),(466,32702415028987521927355516848328005818250493804588),(467,100615985537171),(472,11363649248705133297709),(474,1121522215256924358),(475,75264155698215245596508328),(476,13208440776058102145091),(477,140754200436967),(478,13208413752811003355174),(479,887298196832829572),(480,896305396087570564),(481,950348591616016516),(482,124804368744580),(484,8043744301370278731862),(485,1459208065542299652),(488,886400735498763035597200941135),(491,8560320688878599348357),(495,1026932878649892996),(497,108203214796074095909396553),(499,12027664488512367419398),(507,999917328669073543),(510,963883583378350214),(511,1035941177416278150),(512,5172583969359073119696191598248070),(513,1035945575865442438),(520,77077913371531360362569890),(526,8449545648294411444359),(531,968384434159239325),(532,15053020595190753755202),(534,923326993851793540),(536,5050909320894186727920939218616524),(537,932334193106534532),(539,604186074354943536044875022504),(540,986377388634980484),(541,140204444623079),(542,119860593524899),(546,1121528811319328840),(550,8560320687229332144297),(553,37783101291044111051563044),(554,1148554808607236246),(557,933445177517486532621052477519),(558,108203214755541699263078479),(559,5192893615155299808378178881724585),(561,572025880273813564),(574,4686036011203483729982),(579,123709689544872),(589,1108007568822427783),(594,14093884494345342033979),(595,2576165636820861038088427181686846),(597,4990005136561717713213331553656887),(601,1040449725516660871),(605,8560194581489681236103),(610,15101182120),(620,126035128867289459990233148),(622,122060220711062),(625,1148536115969646727),(627,80273342496881),(629,4685909879624235917343),(632,1121523316177797284),(639,136902150586440),(640,1040449725517078678),(641,15385147559110341443610),(643,886458763716739102561779728391),(648,42706500281338653501089340134167461985),(658,74357977846845786440712392),(659,14905541226988472623148),(668,1144031963700273247),(669,69822882403525879189782660),(670,7647042893973143025903810782863380),(689,9445881518898898518175),(693,9408979025202968649887),(695,1071984270166769830),(696,1085495067304075400),(697,314470925933374897526839713823),(700,11363649248705133256724),(710,9187491976835109216406),(712,15436906723),(714,14020088501502648746021),(715,8523364146487838040226),(717,139654620758113),(719,9003060562145582555284),(723,1062977070777794724),(725,9445746393866841890961),(726,51177630844841242047513453179290402822),(730,9076811512392852275335),(731,59489565169092874325779411905010057288),(734,1139537714687090857),(735,1076488417469587590),(736,9224480049372071608498),(737,37783396461468940560269372),(741,125357748822163),(743,14093884498193632993367),(751,69823915677937120580886660),(756,9445881510652762874046),(778,1711436585125765173),(781,1044961022799585444),(783,32040297616812779986280454),(784,13577312605488242360365),(785,2150113698883855842732078723547140),(786,11806479210458210877493),(799,864796144030818462),(800,77380144830927622167199917),(802,9408965514402811355326),(803,609136020496080757307890385030),(804,1135039063399366860),(805,1153058410315260105),(806,1135039063399170220),(807,1135037413527748780),(810,38388007003754196415979542),(811,108203030288100962167349295),(816,136904097587398),(822,77380144848956864553672879),(824,59488125434957518210115935308151054406),(827,76775645059170552631640265),(828,1144046262788341934),(829,1080995317645164718),(830,1144046262788145326),(831,1144045712428351662),(839,14093884489946423107615),(841,11843318662559812943920),(842,9187519006128850935945),(843,131955757547617),(846,14093884496544365289527),(854,26296534932603932728795168),(861,1387154319325175837),(864,14093884498192089227295),(865,886439425257561279649062641747),(870,38388007008281436214435871),(873,9445881507353287975057),(878,138003139313814),(889,616563963369035775440288284806),(900,9335097462319832735945),(925,136354543026296),(929,2576175541247943486333639845535838),(931,8892371098750475092164),(932,11437553318590417379350),(933,572025875709853725),(940,1720444882952609847),(946,1121523315909402817),(947,1144052860663316666),(952,208915598770236),(954,1062975419631083684),(955,38387896201687066527186975),(959,77380661402831324217827543),(961,5111783788013115531307940503388329),(962,2150158270771006118243477641109550),(965,1720444884026638398),(966,38387453479834795660148768),(969,1391682112235405372),(970,77682892848727232232439986),(973,140204443983974),(974,127558852305022),(978,1153061708313116862),(979,131401304367238),(983,9408979023553701355727),(994,1157557610485874752),(995,1157564208629153856),(1005,21763099804354644795244548),(1006,1396185707164516383),(1007,1751958533056086060),(1008,1787965337157812228),(1009,9187541525778134745284),(1010,1823994134176776196),(1011,1842008532686258180),(1012,9002857884217955877011),(1013,15385147571202888736788),(1014,11843332145867213127700),(1015,3514653),(1016,3547445),(1017,160950341023760704156727484438),(1018,1148557009912447198),(1019,3252489),(1020,3318025),(1023,3318029),(1024,42540468488705584999613945395241361570),(1025,3481873),(1026,3547409),(1027,1769972931565568044),(1029,3449113),(1030,3514649),(1031,3547417),(1033,3318043),(1034,3416349),(1036,262470492037476332793191841836),(1037,3547421),(1038,3514655),(1039,3547423),(1041,3252517),(1042,15369576611),(1043,3252519),(1044,30830043577577798159613956),(1045,14352044320389790793794),(1046,14499618272979467206722),(1047,1783483730447679532),(1048,38387564200851427920691238),(1049,1819512527466643500),(1050,1842030525603495980),(1051,131951932645510),(1055,9445818464106941358256),(1056,38388006967746293205024816),(1059,1441221704109490207),(1060,14093884496544566927454),(1062,3137847),(1063,1135039063399170237),(1065,3547447),(1066,1026918033095172228),(1073,3547457),(1074,1139547611433148617),(1076,1148557009375387855),(1078,1787978535861379090),(1079,3318087),(1081,3318105),(1082,126035018231867610875183154),(1083,1391629878520086536),(1084,287221736446443472858439221268),(1085,7181353014),(1086,92368775725188),(1087,8043748802220925706402),(1088,900800198816596040),(1089,1044961022799282309),(1090,12655038443398636167190),(1091,73753035317191154129739940),(1092,14093884498193834369118),(1094,864771401797632064),(1095,1134987379439861884),(1096,2150173131189928875084353894891550),(1098,1143994578694602878),(1099,1098993771289485445),(1101,3514721),(1102,139104932995303),(1104,963850593599782998),(1106,3416421),(1107,3449189),(1108,3481957),(1109,2924825),(1111,3383655),(1113,70126147164347284642439316),(1114,108505778314892924187762710),(1116,139651399532641),(1117,819735405523927094),(1118,33854018585804027250196524),(1120,37783396443427600794361876),(1121,3481969),(1122,9076811512392852299911),(1123,4686035998005652791327),(1124,124826092412252981700476978),(1125,1008886589873487968),(1126,262463238002884740210099412996),(1127,657604719426961424),(1130,1715937986401435752),(1131,2810228773410170096271550176414780437426241668),(1134,4422080338314117699579800034803847),(1135,7748667831708851914846762539794462),(1137,2150128559605231334346751075393563),(1138,299617157098853693286259228704),(1143,3137845),(1144,900800198816596089),(1146,8560329705973458854023),(1147,819742003734560901),(1148,1724931989905735712),(1150,702640711069343772),(1151,105563720646689),(1152,26296534901074886576562205),(1154,131956495745052),(1157,9076897086833690034323),(1161,32038674276312695781498884),(1166,9224493560170953719986),(1169,74357940935341589365407891),(1172,8560329705974398599375),(1173,1134992872366907445),(1179,13909408048608418078797),(1184,118210789040263),(1185,9076766447803705073727),(1187,314471832037259129113675030548),(1190,77380661380308926490812592),(1191,711649014467035166),(1197,67405252300894482151415941),(1198,9187550532427432140998),(1203,14093884489946423025695),(1205,4464580473187998277652),(1206,15034138792),(1207,77078208559972786263220425),(1209,114861087508177387602190381),(1211,1044961021591625864),(1212,1116972980930379849),(1213,1085493419378811016),(1214,1139547611097391273),(1216,9187514494832574906515),(1217,1441214007528095761),(1218,1711437685778194461),(1220,1117003217701371920),(1222,76171514195260163705348244),(1223,15101182115),(1224,37783433390982034291671069),(1225,9298194966416557285481),(1226,1117012568181407864),(1227,14094708658021262041135),(1228,1148550410023739551),(1229,633902378470248625024578281678),(1231,4685968444011913281567),(1233,77682892794679637919211686),(1235,594249002253462015287562248212),(1239,16980230240),(1246,519972560543226244764445460867938014035999),(1252,15033761879),(1254,127008962322565),(1261,9408695262138332397718),(1264,9408965514403012599967),(1267,1085493418707771593),(1268,9335137994714801275044),(1275,131951194325124),(1281,1148541615004549255),(1288,1157565308946088000),(1294,314473344264642967556929617951),(1296,299617157098853693286393544736),(1298,299616552193046385068060434461),(1299,8560329695528098078856),(1300,594281345004146879235148103814),(1301,11806353092076257116189),(1302,8892344063958369771656),(1303,9445881521098123124919),(1304,77380661380311127124476073),(1305,123709488029855),(1307,1144014365272825887),(1309,1116972980930379896),(1310,77380661308245835431665824),(1311,9150490364358582894712),(1313,9335020887380594319522),(1319,9003096602489420095689),(1328,136905774383158),(1336,9445746390018014355616),(1342,2576175538828136249009048058765332),(1343,76171182117838041390874757),(1348,1121526065091354825),(1349,623995533130310267332200071364),(1355,633901471333153050184327495884),(1357,633902378027486230457500319903),(1359,73752887693690172526362772),(1361,8412697195593711812805),(1368,1121522214786859156),(1369,11806208974138932191261),(1370,9408961000907109638327),(1371,14093884498194169839678),(1372,14093884498192558907423),(1373,604182748997179258937661472919),(1374,287236245327382478658266857508),(1375,1148536116574019782),(1376,933442456770242035414397665302),(1377,3383607),(1378,14093884498192760234015),(1379,3416445),(1380,1715924790650994720),(1381,1144045712428294318),(1382,14093884498193834369086),(1383,77682376308364121004867720),(1384,1153061708313116883),(1385,7748648029807043737515856499236886),(1386,945879886451055134942964211734),(1387,11437512784544503603222),(1388,8228180212511533465736),(1389,1148539965200285846),(1390,11806479192865219412000),(1391,3383679),(1392,3137917),(1393,38388006981248293578178591),(1394,73751411787513494880026761),(1395,1013428127551529110),(1396,1098993771289411717),(1397,127008694264015),(1399,309521886338996907253506572368),(1400,1387177408264028189),(1401,1157562001754161216),(1402,896314743211597958),(1403,9150310206077084893214),(1404,2352908082848419961259257281806348),(1405,4612208498110932295712),(1406,9408947493956987871391),(1407,38388006895676051696123935),(1408,1139547611097530583),(1409,140754200477928),(1410,8523427206779433664659),(1411,1148557009912512744),(1412,3449141),(1413,1108003719121903763),(1415,75264155684704446714396840),(1416,2548021),(1417,9445881507354026451127),(1418,1040457422434017446),(1419,2629941),(1420,14093884498194169970782),(1421,1139547611097391305),(1422,14093884498194169970750),(1423,9445881522748867059900),(1424,999917328266420359),(1425,14093884496543291547703),(1426,1108009218089869447),(1427,8486529217774857560160),(1428,38388006751549868503990294),(1429,35061247124809994245414941),(1430,14130714927699797540944),(1432,38385793097219529056239648),(1433,314474553190286939051522408486),(1434,7933005284632488460420),(1435,1080989268317249641),(1436,139654620700759),(1437,8560226109437798293637),(1439,3416373),(1440,9076766473647195152519),(1441,1135012671898640540),(1442,3137857),(1443,111225344864159682825822285),(1444,1080990369707925609),(1445,810733703222796349),(1446,138553766912117),(1447,38387564200849226951163935),(1448,626467786025530756280291500194),(1449,140754200363223),(1450,72846562326919316090921136),(1451,633901471333153050184327495877),(1452,1040433780048076967),(1454,4686035980413466746909),(1455,9445818459157327061168),(1456,9408960997608574828742),(1457,3121461),(1458,125908510998661),(1459,563017027187785757),(1460,38388007003783337568174140),(1461,1391681012522451004),(1462,37783433390961692521037844),(1463,136902620930120),(1464,9076897086833690296498),(1465,38385793119740276106379296),(1466,38388006981236198748946464),(1467,9408979023553500029150),(1468,9335097462319832473769),(1469,5192893615759762691163895905910920),(1470,9408961000907780808911),(1471,1121523316177813670),(1472,11806488226453558583313),(1473,9445881522749001547998),(1474,1720444884026351671),(1476,14905446628856175190060),(1477,136902083084340),(1478,981897982156128310),(1479,11363716799950899028004),(1480,15385147574505182167100),(1481,63145550647122476797166260155119534116),(1482,1153061706769506511),(1483,11437512784544503603238),(1484,1135026966690889852),(1485,63140905975324751721832615431750762542),(1486,75566940623003356736667826),(1487,8523395679379462021252),(1488,1711437685778710588),(1489,77380661380308926557970608),(1490,1153058410315186405),(1491,136903560536150),(1492,8855464076159572877366),(1493,117660629868608),(1494,123159665180736),(1495,287221736446443471758726266900),(1496,633898146676441616215547707565),(1497,9408960997607634886801),(1498,136903627776207),(1499,5172635970095348083144870864806088),(1500,37783433354935644281241632),(1501,257522057164172478927826354196),(1502,9371959419221405409406),(1503,8855464086055177527368),(1504,74357940935341591244529842),(1505,14020088513050675093573),(1506,633902378211985201343145492646),(1507,7708197100478817968404084491591748),(1508,9482747975546707083364),(1510,136354877857879),(1511,14093884496544566927422),(1512,77078245480485829578571935),(1513,105563586043937),(1514,2576153250165031468994611160285204),(1515,9408947493956786569375),(1516,923348437818704008),(1517,114859316620751259287593005),(1518,1927609364018274324),(1519,1026913082406740077),(1520,6198808639035943591986),(1521,9224480056518695641235),(1522,8523332621290513662121),(1523,7084252354570109820981),(1524,3121509),(1525,8191075032088595030158),(1526,134154848600212),(1527,623995533130310267332200243396),(1528,1711436586065731685),(1529,135254830145686),(1530,14020088513050473570349),(1531,19647332212727234408218646),(1532,1040455223410835663),(1533,140754200363239),(1534,1441220604597764125),(1535,1040455223679312073),(1536,123158724870231),(1537,136904231526496),(1538,75264487748623469815120038),(1539,118210789040275),(1540,9150553435095270719608),(1541,628946386297930151885490462885),(1542,8523364121745671389212),(1543,1085494519158989007),(1544,767600205018338591858888204310),(1545,1878069768117198884),(1546,14093884498192089145375),(1547,1157565304919687264),(1548,9445746393866707402911),(1549,9445818456958974943392),(1550,9076843046387410083975),(1551,77380144857962415681773744),(1552,77077913376038260135502000),(1553,628949711471123401617901682851),(1555,14093884496542821785631),(1556,314473646274736963223181254703),(1557,8560329696077853819015),(1558,4464643549974282149956),(1559,108206203191135883687157858),(1560,7379517371482253041727),(1561,1324087980348203017),(1562,71939277553794800009076881),(1563,11843381719552337100862),(1564,8892371098750474584199),(1565,9076897086833086054523),(1566,16644636759),(1567,309521886338974364513270726688),(1568,9298194926832661831741),(1569,9298059818841827450941),(1570,1153058410181042407),(1571,107601666485343975495213154),(1572,9003096601389706879145),(1573,328066765209693651387457608235826188615712),(1574,15385147566807795408932),(1575,11437553347727475490847),(1576,7932996253789706584092),(1577,123314603042287727034376258),(1578,4685909879623765975069),(1579,106115086876726),(1580,115463853326544816277217311),(1581,7932901679850289528979),(1582,1396180759832092691),(1583,896315842521899142),(1584,9445881514501053276311),(1586,11437512796089845473302),(1587,140204713124072),(1588,117659958976631),(1589,119860593524904),(1590,7674777890300112208007),(1591,1148536116574019785),(1592,139104865599608),(1593,9408979024651467956344),(1594,9150589481488032718968),(1595,9335169512214403211384),(1596,981897982156210240),(1597,136353804632183),(1598,13872496543863466238055),(1599,1144034165945630846),(1600,9408979023552426025150),(1601,1711436585125814325),(1603,7727890247903465320234632484626505),(1605,11437512784544503578655),(1606,13023973324872827199510),(1607,107599010140684363347304516),(1608,609136020754357694537387278470),(1609,14020097521898996146236),(1610,1711436585662644283),(1611,1261083214357905428),(1612,9150553421901131186296),(1613,14093884496544902029359),(1614,9445818463005818880111),(1615,9076766473646994022559),(1616,1040453574143393993),(1617,1396146124343336982),(1618,1711436585662554157),(1619,936859236700323973),(1620,8228216236355917185054),(1621,108203214755541699262603271),(1622,9298163434072474353694),(1623,4686035992508765757469),(1624,107598678076773038438522948),(1625,1071983720276877513),(1626,77078171666480788405477496),(1627,11806488233050628382752),(1628,4612172442924493283345),(1629,108312969494662),(1630,11806479192865621934111),(1631,67128407373934418065678652638176313366),(1632,127008023060630),(1633,1035946123473518759),(1634,74357424422003927749820550),(1635,118207567093831),(1636,8855419053362740609158),(1637,1148550411634614491),(1638,11437512780695877238815),(1639,76171329655755785660235924),(1640,14093884491596093415511),(1641,1148541614467727558),(1642,9003051565391755419781),(1643,72846562295392469364818062),(1644,981902380337037398),(1645,936861435925414024),(1646,77078171670978891011383416),(1647,9150553435095270621214),(1648,11474446838078146199614),(1649,74961333834901890245099640),(1650,15237582613718174720022),(1651,309519165813126866773551358005),(1652,93696437024585678579974166),(1653,127008492937417),(1654,8892371093253386739848),(1655,9150670547930928717944),(1657,113945944534689999508381741),(1658,9003038044147445563524),(1659,633895123882200663186245697695),(1660,38388006981236198614687776),(1661,9372080983420290474079),(1662,74357129229057802106028178),(1663,122060220211335),(1664,14905446628856040955950),(1665,756690507694350397),(1666,633902378211985201893505482950),(1667,2941239),(1668,1144037465621373086),(1669,8228216240753963761694),(1670,1148554810352271575),(1671,15237582630764162039870),(1672,8228216242957416915008),(1673,549699785008265762067788710020),(1674,1040455223410417811),(1675,1040457422433755271),(1676,4686035992508765798431),(1677,881448370804924729788666880045),(1678,1080983771162443888),(1679,2535593389366977268538327271989277),(1680,936859236700397701),(1681,67405547475812460155519110),(1682,2576128491667288936085707345477676),(1683,118210990350469),(1684,1044947826981871749),(1685,1711436585663037531),(1686,9076766473647598149791),(1687,8560329696077853892743),(1688,628947897750361596845895565510),(1689,609136625549358428175966994566),(1690,594281344819589377503037358216),(1691,1044949476249747589),(1692,9187518998432739565764),(1693,1711437685778686053),(1694,73753035317191153861034117),(1695,15385107008019447037972),(1696,139654890217658),(1697,70125999540869394259697826),(1698,1148541614467727495),(1699,107598678058758090038738980),(1700,421967749342159459622661963987299036446724),(1701,1148554810553671912),(1702,7933005284633763659925),(1703,963857187447693335),(1704,1144046262788169902),(1705,16644636769),(1706,11437512786193771020319),(1707,70126220726137000102527111),(1708,77077913371531361771659426),(1709,136352327540800),(1710,2576128490155799620174094440783916),(1711,11437445232199360462895),(1712,38388006967745192753815583),(1713,16979918944),(1714,11275305081),(1715,9408961004756541432034),(1716,14020088513050138124341),(1717,1076486768202145926),(1718,77380144848953015792959657),(1719,905331838540906661),(1720,9445881507353221210272),(1721,9445746389468392456351),(1722,314474553190503138225204027472),(1723,136903292125332),(1724,1108003719927357575),(1726,123708884189256),(1727,1080989266169765993),(1728,1724947384947867708),(1729,38387896273750158593155101),(1730,74357424376962982666748038),(1731,756691059061342340),(1732,14093884491596093440062),(1733,1080990365681393769),(1734,1724914395572043808),(1735,1121528813736173783),(1736,1121526065091354820),(1737,14093884498192559169598),(1738,14362673249),(1739,135254360244374),(1740,99517077823622),(1741,9187519006128649724039),(1742,1148540514955755550),(1743,1121527164602982497),(1744,309520675531379685483857838102),(1745,1148557009912316094),(1746,13423149153),(1747,5152356030023180206816579912515638),(1748,13423149143),(1749,1121524415689195607),(1750,77380144848956865694474416),(1751,14362673273),(1752,126456051982423),(1753,14362673225),(1754,1044945627757215877),(1755,107598678099293235598630948),(1756,8560226109437932544167),(1757,9187564039927510933664),(1758,42540448221153679781656253799280984233),(1759,14020097521899197177909),(1760,1108007568822427798),(1761,1139543212245459092),(1762,70126147096801536703266948),(1763,8892375602350102446216),(1764,38388006981236198614687773),(1765,348489191426448056668704072019377679458336),(1766,7932955736241568268438),(1767,309519165776233378626132254773),(1769,5192920853160968408155732638793927),(1772,17614360195764928077432756408097587204),(1773,9076883578784056991945),(1774,9408884439714182586569),(1775,9408965510005369061569),(1776,8781695141208057897161),(1777,9445881514501254799550),(1778,9445881516150522241214),(1779,125908175888532),(1780,8892402627796626940069),(1781,864791189852258327),(1782,299617157098853714179731783716),(1783,9187577559522687508681),(1784,138553499181212),(1785,72241878047169870420320452),(1787,8486529194685113376822),(1788,8560329699926145007752),(1790,1144037465621381278),(1791,70125593482758460514418760),(1792,1062977070777835684),(1793,628947897160025245293376422038),(1795,1008926177124515936),(1796,1108003719927685270),(1797,604183655691516937863733371012),(1798,1148554810553671881),(1799,2474746160557239841457292339200020),(1800,11437512784544503603231),(1801,1153058410180968679),(1802,1153058410180960457),(1803,134154513129620),(1804,633902378359595182179548192902),(1805,1878069767647412269),(1806,1148544913002610895),(1807,1121513966301528118),(1808,292173496603584993957834391574),(1809,9187518998432538239112),(1811,14093884498192558989367),(1812,140754200355045),(1813,1396180210076278806),(1814,1396185707164639263),(1815,99516138307731),(1817,140204444549345),(1818,1080990367828877417),(1819,139104327958556),(1820,1108007568553951367),(1821,1139542654636695573),(1823,136904097587335),(1824,2393557084698662332589892580884502),(1825,136903559659574),(1827,4686022490505305563183),(1828,74357461301979076927676551),(1829,9187577559523157352663),(1830,1035941177416278183),(1831,140754200355017),(1832,122060220588179),(1833,981897982155915292),(1834,11363757332347545362452),(1835,4665444488107986224187216522969223),(1836,93091568047714663261249556),(1837,138003609215111),(1838,9002956976605441343621),(1839,1441220604597878813),(1840,1013428127148531847),(1841,11363757365882650009629),(1843,1441187618913443871),(1844,1400686012485501032),(1845,77380144857966262831538351),(1847,125907571474579),(1848,77380144857960215047700649),(1849,8560329705974398263431),(1850,292173496529775496914805170198),(1852,40878608940755437874414784485063458950),(1854,8744801638765309755528),(1855,65894242622850078675615876),(1856,125908511432852),(1858,9076870068535266394247),(1859,591805161882311353947127013526),(1861,14094316844858177626215),(1862,4259615217133407037068699517697311712884391967),(1863,1116972980930379863),(1864,9187514498681872695496),(1865,1040447525889581191),(1866,140204444549313),(1867,309519165997544756919495245870),(1868,1148554810352263394),(1869,5111771407403501709985382783303876),(1871,115457101795695841719476255),(1872,93091568245876895357747245),(1873,11806488200064943783967),(1874,136903291084821),(1875,628947897750361596845895303334),(1876,77682855991259634354094257),(1877,74357830281905344559308966),(1878,9150598493085333971064),(1879,9335137994716478775460),(1880,1035937327917416615),(1883,15348222528170928521238),(1884,111225344864161882049978405),(1885,14093884494345342009395),(1886,1148554810553598177),(1887,1085493418036633764),(1888,9408956494009484279928),(1889,4990069519723467428909853051265186),(1890,70126184003803232857030790),(1891,1062975419631083653),(1892,1112516666678870180),(1893,115457101755155197461012511),(1894,136354475016279),(1895,1139547610426384585),(1896,9187527987482803634230),(1897,1153058410315161801),(1898,1085494517682479270),(1899,1013402285940146206),(1900,8560320698774204096645),(1901,609136625549358428175966994583),(1902,8855464099249048592480),(1904,981897982156275784),(1905,1035953269896061033),(1906,631423777459952433327421112520),(1907,8892407130847169839230),(1908,38386863053417298511839264),(1909,1008892084880941089),(1910,810742502202318983),(1913,9187577554574884798590),(1915,1148554809681158351),(1916,125908712800453),(1917,1117019159478968419),(1919,1144014372185055295),(1920,9371981942711529709673),(1921,38388007003783337568206952),(1922,1035953269560516713),(1923,1035953272043544681),(1924,124809201172684),(1925,810733704968315012),(1926,51177428023221085793878941840464576518),(1927,7932964741790884421783),(1929,16980230312),(1930,139104864895072),(1931,127008962584740),(1932,10330604571072852557832),(1933,136354475212887),(1934,819742003734659205),(1936,8560302670631463428232),(1938,11474446838078146068542),(1939,3210026235790281318431),(1940,139103254085660),(1942,16644374615),(1943,13023973340269412933726),(1944,7674732831760427630725),(1945,564563529583925776382690467982),(1946,250083535267882063511752540180),(1947,756683909819277361),(1948,1080956279209861169),(1949,1076480171736342663),(1950,8560226109437932527751),(1951,8892375592454497812616),(1953,9445818456958437687455),(1954,62871780292670594393186440),(1955,8265123243003834048608),(1956,8560221605838170685575),(1957,1000352269977598010409483690016),(1958,981899631222128785),(1959,9003074083390563582116),(1961,1031448572972048548),(1962,65894242622850079749456006),(1964,8855464081656862548032),(1965,11437553330685716389941),(1966,1044949476249731207),(1967,1085487370991116421),(1968,13208949690512576405571),(1969,8560226109437798326437),(1970,7637857378905661513864),(1971,70124376051729629281689736),(1973,33853833920188962826453008),(1975,609138438975003871658447847592),(1976,11400650854583919018044),(1977,127008022913159),(1978,1148544913673740489),(1979,76171440408285519812329668),(1980,140202833797270),(1981,74357719601440902302064791),(1982,117660630065216),(1983,135254830145734),(1984,1126035163149123747),(1985,134705074331846),(1987,117660697682006),(1988,9076811512392852299977),(1990,77380144848943670346965168),(1992,77379738971042148947386528),(1993,8855450585157538005193),(1994,571996308160244828024461213830),(1995,9408884439714182652111),(1996,7932987261437885997188),(1997,1121527164602982598),(1999,968374535534575763),(2000,122060220711091),(2001,74357129229031411410845828),(2002,4686036011203685048382),(2003,4686035998006323879967),(2004,37783470270965980770877486),(2005,1108013067185733795),(2006,1044962120633180246),(2009,1121530463808970977),(2010,1472735356159115308),(2011,176480005750844),(2012,8855446084306689687696),(2014,8892380092751898787972),(2015,2352920464364617543399433895665684),(2016,8523413693780588830886),(2019,1035942826683719814),(2020,115457101809203891151495199),(2021,1116972980930379873),(2023,139653010145367),(2024,9445746393866908999839),(2027,15100829820),(2028,1148557009912144041),(2029,1148557009912398039),(2030,1393957207461347229370157313526685973935792150),(2031,631423776906279862148512399492),(2032,107598678099293235598630980),(2033,309520675531379683284700364822),(2035,70126147051756743531069572),(2037,1108005919286091926),(2038,77681785737794598852460680),(2039,15938549891767659405365),(2040,136903627669652),(2041,1878069772278440037),(2042,1108005919286091923),(2044,136903627415685),(2048,131406069620886),(2049,13825712261),(2050,123708884222085),(2051,15101182085),(2052,75566940623001156504969363),(2053,76171514226791410088812745),(2055,38388006981236198614499359),(2059,38388006967746293205090369),(2060,9408884439712907444390),(2064,76171182117839141103829193),(2065,38388007003778938715955231)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720983 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33cc4298ce91a91 0x384073812b11b6 0x28d454a89a70e82 0x391c15586f90e3a) (w 0x29cc2908aa70ea2 0x3ddc7c449a789ea 0xf4c289851f1a3a 0x14844d385d31692)) (q (w 0x13d45318a73096a 0x269e5548a8d09de 0x4fc5f986e318b5 0x400a09fc11501da) (w 0x27dc44b86d51a5a 0x4fe25a8b21027e 0x197c0ef899704cd 0x2a9212ec36904ba))) (q (q (w 0x99e27f8a51134e 0x1dfc28f8c6f1a39 0x29cc60b8735096a 0x99c27784f514c6) (w 0x99e27f8aa514a2 0x1b8e27f84f51549 0x3dd44cbc4ef14c5 0x13fc55286e314e6)) (q (w 0x265a371c26714a2 0x2b0c716895f19ee 0x24124d3c0d9107a 0x148455389a715e2) (w 0x2ae24d3caa90556 0x265a4e3ce2d109a 0x2a9c4e3895f0aae 0x265a3e4c5330f92)))) (q (q (q (w 0x2aa44d387c919d6 0x1f2427a8a728f93 0x2a9452882670dc6 0x96c6ec426789fe) (w 0xaac38e8ad705ba 0x1cd42af8dc08dc7 0x265e4298c648f93 0x99c01b82f9137d)) (q (w 0x272e1f68418934f 0x26fa4e7c58f1d35 0x269e4d389f905e6 0x274608e811713ed) (w 0x193a46ac8d50145 0xfbc69b49d388a2 0x154c7bf49d58be6 0xfa42a9847693af))) (q (q (w 0x1be419b88d493b3 0x275e1f489d693bb 0x29724efc73d200e 0x190238dc71b0e32) (w 0x37940054297852e 0x278e3e883791626 0x29a23a3c3eb0e8d 0x13bc1358a671e06)) (q (w 0x307c2e98627169a 0x161c1d786b30d62 0x127c3e8815108de 0x1d1c29089e3000a) (w 0xda1d7c3d5200a 0x2da4176c33705da 0x9ac533892f14d2 0x17fc2908b4d09de))))) (q (q (q (q (w 0x148c1d78d370ba6 0x161a135c9e3093e 0x147c13543af8a0a 0x3e1a135c9a713be) (w 0xf0420c46b189de 0x277e08e81171f32 0x4400a83bf0831 0x350c4ef833910fe)) (q (w 0xbcc4b489df8e7a 0xce443f49e3893e 0x28d639e8117180e 0x4745928ae70021) (w 0x28d47de4aed8e7a 0x277e576849f13be 0x277c4f1860d12d1 0x9ae13589a70d62))) (q (q (w 0x9aa358c5f31f59 0xbcc4d8426b8a3e 0x185440c49df84d6 0x28c11c82c28c2b) (w 0xdb440c4239866a 0x13bc52c49e386ca 0x2c36014843295db 0xbcc589c4f51369)) (q (w 0x13bc52e4b2593be 0x8e2208022965f 0xdbe403885706dd 0x11063e687b70cf9) (w 0x260c483819b1fd9 0x252410188ed10c6 0x1d443668c051ad2 0x86471489ff0fae)))) (q (q (q (w 0x189c62481af13f2 0x1c0c0e585a5048a 0x163c5bc89fd065a 0x279417e80370bd6) (w 0x13cc4f54b3d85fe 0x3af44f78f5316b7 0x163c38181cb167a 0xf6432641cb8bd6)) (q (w 0x163c38184f10b4a 0x108c5ad4b3d8bd6 0x16862d0864d0896 0x16843f183d316b5) (w 0x319c4f78b3d0416 0x17ac2c787031d7a 0x144c3eb45a18396 0x2d6e2d082ff1c52))) (q (q (w 0x1f5c5ad851f1719 0x11bc2d082ff1c52 0x17ac0fe85c916fe 0xbaa2d0c58f0e5a) (w 0x177c5c68b5b88a2 0xc0c4f68e7309ce 0x2dfc2e4846f0b42 0x17ac2c7872d03fa)) (q (w 0x27344fc82fd12e2 0x16943bc8b3c8b43 0x17ac2c787030b42 0x27b22d0c1cb1c52) (w 0x20f41fd8adf0b9e 0xaa415e82c51176 0x95c25b8b7f0de2 0xbac4e681bd03fa)))))) (q (q (q (q (q (w 0x194434c86650b4a 0x27bc37e832d04e2 0x1f2c76189ff13fa 0x72c2d087b30f7e) (w 0xbf417f803713ca 0x17ac2c787030e5a 0x36420e5ce2912e2 0xf4c76c82d111ae)) (q (w 0x163c381872d1e2e 0x3b6c25942578bd6 0x72c4d445a187f6 0x173e34983a28397) (w 0x1d9a332c9230029 0x12f448e84df0a1a 0x7bc7cc8cbb0576 0xe410e84e91366))) (q (q (w 0x1f8c2d28437036a 0x3a6417b8e290d32 0x9c406987030e5a 0x364201cc5eb0b1e) (w 0x163c53f83dd08a2 0x1a4e01c81b58bd6 0x2f8c4fb88f51b49 0xbdc381872d0d26)) (q (w 0x17ac2c782710f22 0x15dc01c8e290fae 0x6d44fb4039872a 0x163c381872d17c6) (w 0x235e32684368d27 0x10da47ac2f71365 0x24a433e82190ef2 0xbdc3818b53096a)))) (q (q (q (w 0x248e2c785eb01a6 0x34c01c830311e9 0x23d47ed892291eb 0xe42f5858f04e2) (w 0x72c01c889d0396 0xaec25e891c8073 0x17ac2c781ef1976 0x72c17b89aa83df)) (q (w 0xe60e582f50072 0x36441248ff903a9 0x235a47ac4f101a6 0x1e5413b83190432) (w 0x2dfc1fa84d50016 0x1cb471482e505d2 0x34c2f5858f0e06 0x27441ed8f7b13a2))) (q (q (w 0x23d42f5858f0e5a 0x9dc19c87d685cb 0x1c0c71482e31df2 0x172417288f505ea) (w 0x1cb42e383f51ace 0xc6213bc58f0bd6 0x7bc10c86dd0f22 0x163c38185a5086e)) (q (w 0x7be71480d30bd6 0x235c69882190631 0x113c4da87c11d7a 0x9dc714900103de) (w 0x1c0c39688f505ca 0xe406985eb0b1e 0x1b2c69f41ef8396 0x1a4a13bcbb910ba))))) (q (q (q (q (w 0x87418c82b51b36 0x1f0446b82b58432 0x34c2f5858f0e06 0xc0c3eb42e39c52) (w 0x113c17142e594b2 0xb8c15a843685c7 0x163c38182e50f82 0x34c17a85eb1c52)) (q (w 0xb8e3658d68856b 0x38a415a87b51369 0x9240da81d4856b 0xb9627880d31b22) (w 0xce618187c114b1 0x235c10e87670d25 0xf4c1fe842b086a 0x17242e38d6703e6))) (q (q (w 0x38a419c82e5056a 0x17ac2c787030e5a 0x88453b40d381a6 0xad62a785e883e7) (w 0x72c01c81ef01a5 0x7be3a886cc81a7 0x1c0c0698fb31369 0xe60e582f70072)) (q (w 0x34e17b84f313dd 0x72e072852d1249 0x12242108075120d 0x227c2bd42e588f2) (w 0xb946758533101e 0x14645c642e587de 0x4c402f842108ce 0x33ac07c81cb05ca)))) (q (q (q (w 0x27b466083ef0a52 0x17e40c889f90606 0xdc17f89e513de 0xbdc06989eb05fa) (w 0x2f47118b8c8397 0xfbc25a8c6f0406 0x17e43828e131346 0xb9427489ec85cb)) (q (w 0x34c4f581cb0fae 0x17e44f787051c26 0xf02069c2f705fe 0x108c06080330972) (w 0x3a4c03a84a10842 0x13b425a89ec8183 0xc6413441cb93d6 0x128406080990842))) (q (q (w 0x241c0cd81cb00ea 0x23b44a488631306 0x18a41968d690d9a 0x27fc01b89fd0ea2) (w 0x384c75e82fd0f82 0x36439686db0dd6 0x27e401c89f10bf2 0x34c17b82ff13ca)) (q (w 0x147c2898b8c8133 0x1d4250842107d6 0x23b44318983120e 0xe44f885f91926) (w 0xbf401b832d13f2 0x3b3c4fe82ff13ca 0x27fa060c2f701a6 0x34c2fc80c11c66))))))) (q (q (q (q (q (q (w 0x148c49240c185ee 0x2fe45c641cb95e2 0x13b428f851313da 0x34c04c80c113d6) (w 0xfd4170409985ee 0x1bac76d40c18cde 0xfd42a98bf909ba 0x9a608c84b281a7)) (q (w 0xbc4170c0991351 0xb8e17182c685cb 0xda1edcdb31361 0x2fe4262444f85e2) (w 0x122627689b3096a 0x108c1f583cd18d5 0x41c098805f0842 0x128478689b30a26))) (q (q (w 0x9fc519880f0fe2 0x2ee44a288ed1e6e 0x27143a886cd1926 0x12244d885f71d7a) (w 0xcdc17a89ab0306 0x26dc490862901ca 0xe438289bb135a 0xdc291809905c2)) (q (w 0x1484110403985ca 0x2644df803905cb 0x122604c8d948073 0x25147878e091e25) (w 0x1cb449089c518aa 0x12d417880370132 0xb8417a84890a5a 0xb8417a80991356)))) (q (q (q (w 0x12cc70e8f128967 0x12ce2448099096a 0x2642798ab51361 0x3692244c2e10912) (w 0x12cc24487d71c9e 0xe4170809905ea 0x22945638b9285c3 0x1402244c6290df6)) (q (w 0xb844da44b38dd6 0x27ba01cc0990072 0x2dea04cc9b505ee 0x23b45d042e1893e) (w 0x17a6196879289ab 0x17c404c87cb17f5 0x1a4e27985f18072 0x1b3624684971719))) (q (q (w 0x2e3476a82031351 0x1b3469c8ced079a 0x14144f689eb0072 0x1a4c4f589ed19d6) (w 0x1b6e27485f08d9b 0x1b7617b86cd8d9a 0x26ca1ddc3bb0071 0x2dbc36646dd8dba)) (q (w 0x165c28846938d26 0x13341f78f730d62 0xe417b83bb0be2 0x1b6c34986dd0d9a) (w 0x108434f8d508073 0x2dfc3798273009e 0xeee2c7803905aa 0x388c210846703fd))))) (q (q (q (q (w 0x14461f78ceb0bee 0x2c2c2398e1703fd 0x1cc10188950ade 0x12d41f7851100da) (w 0x1cb42fb870519d6 0x144c0d4816883ff 0x50e0a1851b0a0a 0x14461e6844917c9)) (q (w 0xa0c2918cb9127d 0x3b9c55487d70c52 0x15bc3d381430a22 0x80c0ed8f17150e) (w 0xd34039806d112a 0x634356835712ca 0x2abc19680751232 0xdc0ff8a690606))) (q (q (w 0xbfc50c8e4f05fa 0x2f720a1c0390bee 0x37c09885f1901a 0x6340a1840f1aee) (w 0x1d444a89190972 0x42402f806d00e6 0xc0c557832d0072 0xbfc50c81ff14d2)) (q (w 0x2aa0a1c2fd006e 0x18cc3ff8041008a 0x320c0e08cbf1052 0x386c40182dd15e2) (w 0x2b0c59f8ac71826 0xd5442d885d10c2 0x4d40c686ad0746 0x42439482ab05aa)))) (q (q (q (w 0x144c63f4041865a 0xa743eb80458a3e 0x85413d80411232 0xe42d7808707d6) (w 0x3c5c5438e4f1542 0xbfc50c803703b6 0x7fc5348303155e 0x30c0a185f705fa)) (q (w 0x10842c08fce8157 0x7fc5348e4f0156 0x355a055c1430bee 0xf543eb853b0d52) (w 0x1a4e210841f0b02 0xf5421185811d51 0xfcc043853b042a 0x76c4d280ab0d26))) (q (q (w 0x29a418182ff1c9e 0x50c2fb82fd03fe 0x2ae125864e810f 0x27120a1c2b90fd1) (w 0x7fe45c8087810e 0x29a404384ed14ad 0x92e3e68c44810f 0xfd47048d230cc1)) (q (w 0x22945638bc68d27 0x24fa354c6290df6 0x112356c52301ca 0x12d40ff8a7917f2) (w 0xd3c6d04045810e 0x7fe79d8420810f 0x2c8a358c41f0ade 0x2e7a366c5330d72)))))) (q (q (q (q (q (w 0x194434e46db8ad2 0x23840ee8adf0b92 0x1b763a88ba11666 0x18523c8c2fd006d) (w 0x2d8c641461597ea 0x200e1ab8e208fd3 0x1d22414c35914f9 0x14cc07c878b109a)) (q (w 0x1e2e1ac84db09c2 0xaf448e48618ca2 0x21842b7475f8ebe 0x218601c872d07de) (w 0x26da44fcbe91a75 0xc641dd48b99c52 0xe416a872d1ede 0xeee71485eb0b1e))) (q (q (w 0x2f1247ac66f1bc5 0x1982491c66f08ca 0x12224d1c3f50ace 0x2b1c31484d90b2a) (w 0x13c644384f08b2b 0xa8a443cc1d1855 0xa8e270856f01f2 0xe416a84b3161d)) (q (w 0x1386296892e8967 0x365224cc4990845 0x3d7c4ea4ab585fa 0x4542b087d71196) (w 0x47a4eac5690232 0x147c2ab85b5002a 0x12cc6758bff01a6 0xe416a872d096a)))) (q (q (q (w 0x4246a740d38bee 0xd6479c8bf68b6b 0x147c2898010961f 0x27dc28980149667) (w 0x1c1c28f8fb31666 0x26da599c037012a 0x2cf64798ac71a76 0x15bc23b809d03e9)) (q (w 0x2dbe1988d82813b 0x1d4434e8b3d1272 0x27432889ab167b 0xb5403b857d0a46) (w 0xbec70a82fd0072 0x36476782570442 0x1c1c75e80451f66 0xfac2fb848b0842))) (q (q (w 0x281c6b08a0a813b 0x2cf45bcc94b1426 0xb542c285231d0e 0x134027856f0ca2) (w 0x122c1f58421013a 0xbec70a80951666 0x36476782570442 0x1c1c75e80451f66)) (q (w 0xbf406980390bee 0xc547aa404f806e 0x2a04ec4950916 0xf0c379851f07d6) (w 0x12dc25c809d110e 0x3ecc06c804f0dd6 0x1c1c01c82d50e5a 0x13e2fb803705fa))))) (q (q (q (q (w 0x7cc04ec4e914cd 0x2b1c5ef877081a7 0x95e79b83a310ba 0x2eb224ac69714e5) (w 0x23fc069849504ae 0x1e9c169816b063a 0x359c01587990f2e 0x11243eb81a90846)) (q (w 0x400c00585291a52 0x1bcc0928a2907d6 0xbf401c82d50786 0x1c1c2fb82fb1c2a) (w 0x12d425b86eb0dde 0x36426084c30972 0xfcc60e841e84af 0x125c34f84308d2f))) (q (q (w 0x2c73f44318bee 0x34c5948baa8f33 0xb4c1c8831d0b6a 0x1c401581a90f4e) (w 0xe4022870705aa 0x13a445041a997a6 0x9c433381a90723 0xe416a81250bee)) (q (w 0x282465789308353 0x14ac0d481f314b2 0x15b421884230f32 0xfac44e87b3008a) (w 0x130434b86f304ae 0x12dc25a84b90986 0xe416a86ef0dd6 0x17dc17d8e1505fa)))) (q (q (q (w 0x232a0d4c72d0e0e 0x2ad44da42578722 0x35ba1c8c2fd07de 0x22f2218c1431bd2) (w 0x1a3c3ac82310d12 0x15ec5fb8ee904a2 0x32340ee81f511f6 0xa8c022856f10a6)) (q (w 0xd5c22b8c6f08e6 0x14cc2828945002a 0x12cc67580f9022a 0x16bc4d589b30322) (w 0xbec17e803905aa 0xf34006872d0bee 0x340c4e1423183ca 0x300c27482308547))) (q (q (w 0x37e2118c3910352 0x134282856f03fe 0x21f42598ceb1af2 0x1cb404a82fd1366) (w 0xe440d484e90bee 0x26d401b804f0462 0x13e027803705fa 0x6a602680570d61)) (q (w 0x281a0ffc7971a11 0x8c63a8892f16de 0x8c40848b0f1355 0x13b4502439191ba) (w 0xfee1fd856e8967 0x23ec4318e5f1241 0x662261ce2706b2 0x93c1c2456d8aaa)))))))) (q (q (q (q (q (q (q (w 0x18a40c18c3e870b 0x3bfc4df89210df6 0x26aa333c9ab136e 0xcc449742a38546) (w 0xa8c333468f940e 0xbf401c82d50ccf 0x1d4429187071f66 0x14840f987b5008a)) (q (w 0x88c6a046978aee 0x39e415c8f6f123a 0xe416a872d13ee 0xe42358c5eb0b1e) (w 0xa84045826d11fe 0x3a143288c1d0072 0x9b639685eb0b1e 0x2c3c47d8c151295))) (q (q (w 0x16d416e88ff10a6 0xaa412680b90462 0x9b40e888b30b4a 0x11d476d81dd1d0e) (w 0x30741fc8c050ca2 0x2fe435881f11d0a 0x2a2c26084c71df2 0x1a5c2c785eb036a)) (q (w 0x16042c280450e46 0xe416a872d0f6a 0x144c3838fb305fa 0x14840f985230a3e) (w 0x1d4433341d18aee 0xb543378231808a 0x38a42bb81f30072 0x25c04f81a4849b)))) (q (q (q (w 0x22a136c58708ee 0x22e05f80b90486 0x8c205fc4c316f1 0x15dc0f9803905aa) (w 0x5941c742439c52 0x248c23581f100ae 0xc5c0a386e50b06 0x280c47a879f04da)) (q (w 0xb5439683f90486 0x26da02bc24d0072 0x2174563876f0df6 0x29c40b789ab073a) (w 0x2d0c0fa89230ba2 0x1ba43a782d3063a 0x35dc2cf834d0dca 0x1cb45be88f50f3e))) (q (q (w 0x15dc0f9803905aa 0x3d417e824d1c26 0x3ecc71485cb13ee 0xe416a82310e0e) (w 0x15dc0f98fb305fa 0x1120a3c7071c52 0x14cc2ac855b017e 0xbf401c8057028e)) (q (w 0x148c28f85131f66 0x172c2bb852103e6 0x15e38381d11c52 0x15a05fc0111991) (w 0x38a42e580bf15d6 0x144c3838fb303a2 0xbf44da82fb0a3e 0xdc02782fd1b4a))))) (q (q (q (q (w 0xcc437d8cf8809f 0x24c450481f30306 0xa4202bc03914d6 0x51e3cf8ad10dd2) (w 0x13c205fc015017d 0x1a720e8c5eb0b1e 0x7b41fd41f1909a 0x8c62fc8271078a)) (q (w 0x2642121c0110f31 0x281c3a886fb06b2 0x93652d8a67125e 0x2caa148c505017d) (w 0x3bb40fa42a18656 0x11bc3398b7f03fa 0x13c160803905aa 0x12dc3ae85c083eb))) (q (q (w 0xbac3218cd8871f 0x1d7a1c7c2bf071e 0x13cc52243918972 0x384c2fc830087f3) (w 0x13c160803905aa 0xbfc49043fb8e02 0x3692235c18517a6 0x1c043e18e1505fe)) (q (w 0x146429480be88ef 0xa82278c0c10987 0x160e503892f06b2 0x16243428687188d) (w 0x37844518b31083e 0x194467281dd0406 0x3e443083010a66 0x30342fb8ceb0f16)))) (q (q (q (w 0x24e4279892d18a2 0x1cb42d783590542 0x12d423582ab05aa 0xfec3d580450b06) (w 0x227437f852d08ee 0xe402782c10606 0xfc0c487da8b13 0x4cc074813102be)) (q (w 0x390459f880d103a 0x32344a5884b10a2 0x3e42998d1115ae 0x28142948cc119d6) (w 0x1c8c15582d5026a 0xe41fd87ab008a 0x13c072889d1426 0x13cc502459f89e6))) (q (q (w 0x252c4d184c28b83 0x1624493859f06d6 0xfec3d580450b06 0xc0c01c846b08ee) (w 0x13c37f889d0582 0xbfc6b1446b8a5a 0x160e4298e2c88ef 0xa84794458991f6)) (q (w 0x2bcc3d5804506b2 0x11ac23b83fb0f82 0x1da402780390dfe 0x11de49484c288d7) (w 0x29ac25a858f0bd6 0xb041fd87c10672 0x29aa19cc89d009e 0xce43e18e290a42)))))) (q (q (q (q (q (w 0xbfc3e188b88673 0x174627983388b3f 0x3884296832b1265 0x17445248cc101f2) (w 0x296c505819106b2 0x13c16083030556 0x1eac02287230672 0x174601c859f07f6)) (q (w 0x7d428c8df919b1 0x3c5c1e987090d2a 0x163c02782c10606 0xe3a0fac5bd0bd6) (w 0x19f41fe8223001a 0x22821c7c58f1a62 0x3a9c11581ed0722 0xb54396838f0ce6))) (q (q (w 0x13c16083030072 0x17ac2c7889d01b2 0x7d60fa89cd0b7a 0xc040fa84b508ed) (w 0x17442c785eb1b3e 0xce42cf83fb0f56 0x13c160803905aa 0x3a9a0fac46b113a)) (q (w 0x16bc0ee861f04a2 0x354405e80be84a3 0x7a4210869f08d2 0x32cc58a844d0d2a) (w 0xe416a83ef076e 0x1e0a19cce290bee 0x1c0c2c781f507a6 0xb5471487b70602)))) (q (q (q (w 0xe3e02782c10072 0xe3c1e78e7d1b21 0xb543db83010d2a 0x17dc02782c10072) (w 0x2cec0ea438f9c52 0x10dc1e781d10896 0xbfc1dd821911ae 0x13c160838f0fae)) (q (w 0x163c38185f703ea 0x2b3c6c841d19c52 0xc0434a8e290bee 0xe416a87030496) (w 0x3e6a1c7c04f0582 0x19921c8c40b0d3e 0x4c76182bd857a 0xe3c1c8888704ae))) (q (q (w 0x376c1808cd51892 0xce40e8824b149e 0x1cb4381858f1c52 0xe402782c105aa) (w 0x13a412641d18bee 0xe428d8057049b 0x114125838f83ea 0xe460e883ef0876)) (q (w 0x1734101869f0841 0x92c180839112ba 0x13c160803905aa 0xe462fb872d1c2a) (w 0x28244aa8b4b1e4d 0xb0401c81f314b2 0x1fca1dbc1f5009e 0x281c4a9892f1696))))) (q (q (q (q (w 0x16d41db84e914ce 0x93c05980b102ca 0x36c06b851b068e 0x1e5405e84211a6a) (w 0x80c1008b590f6e 0x34cc3cb81dd03fa 0xb544ae85cd1a62 0xe402782ab0582)) (q (w 0x38542fb872d03ea 0x2c61c884bf001a 0x2bc4059cb630ee1 0x93e5a5862903fb) (w 0x298c5038a5b125e 0x24c21ddc2c114ce 0x29cc5048a6b049e 0x146c1dd84e903e6))) (q (q (w 0xe402782ab0582 0x271c4a9424f83ea 0x5a429c84e914ce 0xc6413c850b0a0a) (w 0xecc02289b504e2 0x93c17f87b70756 0xe4432480b107de 0x7440fa8039009e)) (q (w 0x1cb415e8e150bee 0x271c4a240b1802a 0x12dc5b841698a72 0x110411182bf049f) (w 0xbfc05f89b504e2 0xb0401c82d50496 0x38542fb872d009e 0x59c1db42798162)))) (q (q (q (w 0xeec10a84e9016e 0xaac34f85c50952 0x2de0fa8039009e 0x359c13880570089) (w 0x225c2828035016e 0x132c06d82bf0626 0xf541278423096e 0x49412b80730016)) (q (w 0x7440fa83ef07e6 0x9e418080b11c2a 0x13c160803905aa 0x14ea02bc5f70e5a) (w 0x17340f682031b6a 0x9e418080571f56 0xb0401c82d50162 0x15e2fb872d009e))) (q (q (w 0xbfc23488871a65 0x37741f587d712ba 0x1cb470a80571bb6 0x17dc0fa803905aa) (w 0x271c4aa40578e0a 0x1cb428284da8163 0x108410189c2816f 0x2e6423984670ade)) (q (w 0x136c2fb81f5016e 0x13fa05bc72d07de 0xb74180884b1fe6 0x271c0ee820312ae) (w 0x15bc21087230ea2 0x34b42398467008a 0xaac16082d51c3a 0x17dc2028039009e))))))) (q (q (q (q (q (q (w 0x136c299850101f2 0x3c2206dc72d07de 0x136c05b80db0a0a 0x2de375872d07de) (w 0x24c431487e915e1 0x13a45358a731412 0xe402782ab0776 0x10ec28d812583ea)) (q (w 0x59e02287b7008a 0xaac5f0424f871e 0x95e3a88039009e 0x3c2412782ff02ce) (w 0x15c36c8e15016e 0x15c784851b03a2 0x2dc17f896c82cf 0xe7a127c05703a2))) (q (q (w 0x281c4868191065a 0x9c602784e914b6 0x282448782830081 0x9c452c8a6f14d6) (w 0x289c23387a9069a 0x19bc2b782030842 0x30c12783010fae 0xb0416a85af0866)) (q (w 0x1b940fa8039009e 0x38542fb872d0376 0x59c1f581d1016e 0x15c36c86eb112e) (w 0x7b480c40418d02 0x271a0ddc3010fae 0x5a452c89550a8e 0x15c05b804f0072)))) (q (q (q (w 0x15ba0b4c04503a2 0x5ac23984671e7a 0xeac1d98169013e 0x6a40dd82ff1d2a) (w 0xe416a86810082 0x38540fa804f0582 0x10d42fb80570db2 0x36e2020c16707d6)) (q (w 0x12541f58ed5091a 0xe416a84ff0602 0x17dc202804f0582 0x59c0e88057016e) (w 0x27c0208df0813f 0x2dc06981f502ce 0x1060e881f500ae 0x7cc28883ef0139))) (q (q (w 0xb54180804103ea 0x15e02782c10072 0x2761e684491a71 0x15c17f81f51385) (w 0x3f041018e2280af 0x11421d8124813f 0x274295824d016f 0x1040e881f50072)) (q (w 0x1d22069c05705fe 0x1262092c75103e2 0x2f6c40c416780ea 0x1d4c23f8b3f158e) (w 0x260c5dc85cf10ba 0x10ec53986290506 0xb5409a8125008a 0x13c1968a6f0072))))) (q (q (q (q (w 0x359c0224125831a 0xd5409283590ca2 0x243c0c68e21010e 0x28241e6832d02ce) (w 0x10fc2fb804f0556 0x74453580570082 0x34c52c81090e52 0x10404f82ff0072)) (q (w 0x27540ff856e813f 0x388c28084db0406 0x34c02081f507de 0x17dc3968e150dd6) (w 0x27e04f86d905fe 0x14ac0c68cf9016d 0x27c1e68167121e 0x34c17f8a09065a))) (q (q (w 0x1040e885f70072 0x27e02780570dfa 0x3a5429582570089 0x15c04f80410bee) (w 0xb0401c82d50602 0x2a22020c09f009e 0x2443b68a0b0c4e 0x2bc419b87f111da)) (q (w 0xaac5098523124e 0x13c01c8fb30dfa 0x1c1475e80450ea2 0x7d402082210bee) (w 0x24cc5638c9280af 0x3d6c28f898d1096 0x148c53e892f01be 0xd64150832d1f66)))) (q (q (q (w 0x17dc3828ebd008a 0x7d402082210dfa 0xa844828039009e 0x3af4022805706b2) (w 0x17dc01c87051f66 0x7d402082210dfa 0x3ecc05f4057809e 0x1c1404e84b501b6)) (q (w 0x2ffc19c81f50442 0x1043b280570082 0x147c77c8aa28083 0x3dfc5f98abb0a26) (w 0x3ecc06c80410e5a 0x15e25a8bf90e0a 0x15c2a6851f017d 0x1c147d984b517f2))) (q (q (w 0x3af42fc89b2813b 0x1f3c5ae8a06813f 0x298c6498a5b1c52 0x2bc43f888ed013a) (w 0x13c19b80390556 0x11205bc7051f66 0x1c1404e80b7013e 0xcdc3148770813b)) (q (w 0x7cc57887f111da 0xe402782ab03ea 0x25545598a08813f 0x6d471486db0f6e) (w 0x10ec539809f14d6 0x2bc459f885d066e 0x13c15581f503e6 0xbaa05bc9870072)))))) (q (q (q (q (q (w 0x6d43138b9f0ac2 0x29ac3b6858f0bd6 0xcdc37e8681013e 0x1d444c387f111da) (w 0x11471689551346 0x2bc441e8ac3016e 0xe415581f503e6 0x2d74504409f809e)) (q (w 0x11404f8a730496 0xe404e8a59016e 0x7d40f98705009e 0x27402083f8813b) (w 0x177c24d8cba813f 0x38a477c85a50f2e 0x163c2f581b51b3e 0x1dc43138bbf1b22))) (q (q (w 0x26140228e1d0876 0x1fc427988ed12fe 0xaac3968af1066e 0x1040fa8039009e) (w 0x295205bc4b50e0a 0x10405b80d389e6 0x27604e809f03ea 0x10467a80ed0461)) (q (w 0x400a04fc4b50e0a 0x1cb400380050d26 0x2de25a803905aa 0x34e02081f501a5) (w 0x17e404f879716a5 0x252c4e380451356 0x3b4299888d04d2 0xe40278cf50332)))) (q (q (q (w 0x2dc25a870512ea 0x14ac63c409f8082 0xc0468b888d0bbe 0x27c2c785eb1252) (w 0x249c4ba84b5016e 0x13c160803905aa 0x14ac00a409f81a6 0x1e2c77340db8bbe)) (q (w 0x27dc1e0842d0872 0x36e25a865101b6 0x49606c8699053d 0x5c2ef8b5b1ca5) (w 0x2d4c494812501b6 0xe439684b5139a 0x345c2f5858f009e 0xc046cf809f002f))) (q (q (w 0xe402782c105aa 0x2dc36d4125813a 0x1e6c279892d1862 0xb542d78359008a) (w 0x24e20b3c0410072 0x333c022862902ba 0x2dc67c87711266 0x37c5638cf5000a)) (q (w 0x59c3128baf10ba 0xcb40928705096a 0xe4155809f0322 0x1bf42bb804103ea) (w 0x27e027809d01a6 0x27c17f80411b49 0x34e17f89b4813f 0x155448d89c70089))))) (q (q (q (q (w 0x15e02b85330aae 0x13c01c80d30a46 0xe2069c1f503e6 0x20a202bc04f00ae) (w 0x148c02b4125865a 0x395202bc1f503e6 0x14cc06f8b2311de 0x12d405b819919ea)) (q (w 0xcb402080390e0a 0x261c0228751009e 0x5760fa81f31412 0x37c4aa81791f7d) (w 0x12d405b8cf50db6 0x2824196815d0e0a 0xaac02b89871262 0x7cc37e80410072))) (q (q (w 0x15e069804f03ea 0x2dc00b85a101b5 0xe416a872d096a 0x359c2f5858f009e) (w 0x15c2f5858f1dee 0x34c5048931130e 0x5c36e8044802f 0xaac3968a09065a)) (q (w 0x7d40f986fd0072 0x17ac2c780d3009e 0xcb436e401780ae 0x3af4022858f0dfa) (w 0x13c15587030bd6 0x249a05bc72d0072 0x5c05b80db8a46 0x27c0f980d300ae)))) (q (q (q (w 0x24ba00bc09d03ea 0x5c04e80578a46 0x27e1ab8fe2813b 0x1bf43b68b631ca9) (w 0x2742798a58816f 0x5e0208017148a 0xd64710409d89da 0x3af45028045065a)) (q (w 0x13c155870505fe 0x5c08487290082 0x291a01cc5f90072 0x10401c804589d2) (w 0x2744d8809d002e 0xcdc05b40398082 0x148c496404f81ca 0x27401c818301a7))) (q (q (w 0xbfc50240398082 0x1044d8803902bb 0x10404e8045013a 0x13cc0f94017802e) (w 0x7d4020801714aa 0xcd4750876c802f 0x13b452840398dfa 0x1161a6834a8083)) (q (w 0x88204ec52103e5 0x23b46d18c110122 0x20f43f8855d1586 0xd2c163834d1862) (w 0x148c49680e50656 0x42401b86ff0556 0x29443da872b05fa 0x27ac3028a490c16))))))))) (q (q (q (q (q (q (q (q (w 0x59e719860f05ee 0x1cac3d18bb70f49 0x34a0b4c5550f6a 0x292437f816b8542) (w 0xd3417b89eb0c0a 0x59c522879102d2 0x14920b3ce330c1e 0x6a636b8f83070e)) (q (w 0x38cc307816702b9 0x292c062815c82cf 0x1e440b38a57002e 0x57652882f713d6) (w 0x1bf43a88d811091 0x27cc4fc81c713fe 0x5c17e82f7006e 0xbdc4ff41b585fe))) (q (q (w 0x14cc0da82208377 0x2b8464941b582ce 0x2d2c5958934838f 0x1bf400b80c506b2) (w 0xcdc6c041d1806e 0x74450689271112 0xbfc00b80370dfa 0xbf40e8c2210ea2)) (q (w 0x260a0f8c1b50a66 0x1d448c8af1162e 0x2acc4b241f58662 0x136405f885d0aa2) (w 0x10841e383cd08da 0x25920ffc3310846 0x154414182cd1202 0x15fc5de89191606)))) (q (q (q (w 0xaac0fa81ff0942 0x175431482fd006e 0x286400b8a930c1e 0x144c5de41ff85fe) (w 0xaac0fa89770463 0x7fc54382fd006e 0x59c0f88a19127e 0x8840ae82ff0c1e)) (q (w 0x2d743c8415d836a 0x5745098aa91272 0x8840b382ff036a 0x2ee20aec5210a46) (w 0x193c6d641b58ea2 0x371a0f8c26f0432 0x127c3598b57041e 0x7d40f8867e83eb))) (q (q (w 0x11b428f806d12f6 0x14845a98dbd02a2 0x1f2c3058167002e 0x389c04e41f182ba) (w 0xdc3a4885311f6 0x29144f582fd0212 0x14cc2bb8b5305ee 0x59c52b87cb0c16)) (q (w 0x1a0427f81f1140a 0x8bc293415d82ba 0x2b346db869110de 0x2b7c45388c30b6e) (w 0x238447388e908ba 0x162c38f8d3b15de 0x17543148653072e 0x1bf40b541f18ea2))))) (q (q (q (q (w 0x28141ac82fd006e 0x295c17b89eb05fe 0x5ae2bb809d02ce 0x108a0fac58b1b9d) (w 0x59c0b5860f0462 0x14846e98c7e83ff 0x1f2c24f8a2d0a26 0x339c01b420f8c1e)) (q (w 0x2742ea858b05fa 0x286400b8a930aee 0x21fa110caa905fe 0x83c11042318a26) (w 0xf1c1e683d3150e 0x7fe0b3816b03fe 0x3e408481b314d1 0x2cfc72a809c841f))) (q (q (w 0x39410781311012 0xdc291893f0656 0x1d448c818d05fa 0x5742bb81ff00be) (w 0x59c0b582ff1432 0x2b320ddc1670376 0x7fe1af8847168a 0x83e25e811509bd)) (q (w 0x88602786291415 0xdac42988fb1599 0xd647f1424b9c5a 0x147c06c8230849b) (w 0x8c638286611c96 0x25244c683d71a25 0x5c4fc89f31b4e 0x24ba127c2f70c1e)))) (q (q (q (w 0x93c1ac8f5b0542 0x23b44318853108e 0x183c118832d044a 0x122c29182ff0ed2) (w 0x144c05f847107c2 0x89601b86fd0a3e 0xd2c318862f1ab9 0xcdc072804f0a82)) (q (w 0x2794509892703a2 0x1bf41128a0f140e 0xbdc09a8167006e 0x1da40ae860f0462) (w 0x5ac17f81bb0ea2 0x144c05f84570a46 0x249a0e8c2fd0a3e 0x8864f28a130442))) (q (q (w 0x33e45308da713f1 0x402c37e8221065a 0x161417e8b03006e 0x59c1f081d102de) (w 0x1d443b482f70c1e 0x148c0b582ff0376 0x27e44c1890682cf 0xaac7ad83ba83a3)) (q (w 0x23b4431885303a2 0x1bf4110832d1742 0x23f2112c7510ed2 0x95e594824f8306) (w 0xed403a82250f21 0x59c17b860f0842 0x147c28980bf0916 0x8c40dd82ff0a46)))))) (q (q (q (q (q (w 0x59e0ae816b0c1e 0x8961558359175d 0x215c692865111bd 0x9ec403807d1ce2) (w 0x2ff4117814f120e 0x2b7c0a980e50336 0x24944a488631036 0x23b447089f513da)) (q (w 0x33e41ae835f0396 0x2dd46e585e90ede 0x127c3a881351696 0x72e01b86fd02de) (w 0x17c313810d1459 0x203447681310ee6 0x39457888450fe2 0x37ac63c82ab066e))) (q (q (w 0x72c50389e5124e 0x144c01b87150dfa 0x2c0c28f816f0a46 0x1f2c6dd849f05fa) (w 0x6ec17f875102ce 0x5ac307823105ee 0x2762bb809d02ba 0x43608a81191119)) (q (w 0x125c1e78f631d7d 0x2384240834482bb 0x18a42ea8bf115de 0x1d442c5871f0ca6) (w 0x3f820b3c7510566 0x6fc55e41bb878e 0x26d20e5c2810c5a 0x35c4262422f9de6)))) (q (q (q (w 0xd3c04942318f6a 0x26e412580368127 0xbd417d84ff18ae 0x11f2137c73f002e) (w 0xfa478942719b16 0x3a4213cc4f31362 0x182400b85691332 0x66471f88f6853f)) (q (w 0xb544b487050366 0x66614f86090bfa 0x111214fc7cd16a5 0xace4da868109e6) (w 0x36cc22242bd8aaa 0x6644d442cd8d02 0xb3415e829f05ea 0xa7e29082b28333))) (q (q (w 0x144c28f8f4318d5 0xaf61ca89451dae 0x68428b8c1b090d 0x2bc427689211366) (w 0xaf4716884b167e 0xdc155829f1386 0x1f3417a82fb1352 0x6644e28681088a)) (q (w 0x3e4433041998566 0x26cc2ab829f802e 0x6743e7840509da 0x26c46b984c48567) (w 0xace3e7819d0566 0xbec01b85891b11 0x14cc2ac89c506d6 0x6644df80171372))))) (q (q (q (q (w 0xbd44d482b3128a 0xacc1378944857b 0x3dc4578426f880a 0x1bec15583370e9e) (w 0x26dc01b86450c52 0x8bc30182fb0752 0x14844e1826f138a 0x15dc0cc89bf057a)) (q (w 0x248417a89a90e0a 0x1cbc4eb42bd8342 0x148413789c2859b 0x8c615e8231138a) (w 0x5c395854f024d 0x8c611884c484df 0x221447d899709a5 0x270a15ec727159a))) (q (q (w 0xbec01b85210496 0x26fc00b89b9138a 0x26a415989450332 0xd340b442fd85ea) (w 0x13b456189b31c22 0x26e43938af1107a 0xc4e15589b1002e 0x270c18985231241)) (q (w 0x3af417d80370a42 0xbd44d4823105fa 0x8c615989450e0a 0x77c32b8d071999) (w 0x175464742b38e4e 0xdc46389a885fb 0x8c44da82fb05ea 0x2bc419b80b28627)))) (q (q (q (w 0x18a429589210167 0x31ac4db80370556 0x1dfc76982fb1352 0x5c3db82f518de) (w 0x13cc4d88199137e 0x13a44d984b50e5e 0x34ea18cc231136a 0x59e37d816715c2)) (q (w 0x248444b80ed09cd 0xdc4d482ab16ce 0x26fc74082fb05ea 0x2d043a887050332) (w 0xc644e28313128a 0x13a44d9872f096a 0x8c44da84f31362 0xc4c0b389b68627))) (q (q (w 0x13cc2748319138a 0x5c4dc89bb135a 0x6644df8231136a 0xc662c489668627) (w 0x194c18c8d2d1289 0x14646358c6f138a 0x26e430984b50a52 0x26d40cc89bf002e)) (q (w 0xdc17a89a90462 0x1c04397874d05f6 0x66618989c30f86 0x6643978ed31b49) (w 0x26d418989c30f86 0x8c44e441998462 0x6220ccc1991366 0x35720c4c36b191a))))))) (q (q (q (q (q (q (w 0x11bc5c14231968e 0xbee39a8565157e 0xc4e0cc84f51381 0x8641248f170cf5) (w 0x132a19cc64d0c92 0x26c21a2c6d70dce 0x1564262438789ee 0x13121c8c587071f)) (q (w 0x13bc4d9873513ae 0xc4c4da81991382 0x6644e08387138a 0xe4424884c4873f) (w 0xece6d789c08723 0x2340ad43b78332 0x236c4ec88e3103e 0x194432f86330c6a))) (q (q (w 0x2d3423e8f030e82 0x14844db89b91386 0x26ec4d689e719d6 0x3f444a2836b0e2e) (w 0x9ac4d4839f093e 0x6644e08681080a 0x3e40b7855308ae 0x306c0d0892115ce)) (q (w 0x2361db87d1098a 0x34dc2108cff00ed 0x154c1f4808d0ba6 0x127c1db84c50b56) (w 0x33ac771408d8fa2 0x234589415b93ce 0x3cb2046c1991382 0x3e24262426b8332)))) (q (q (q (w 0x9ac4d984b50e7a 0x342135c313136a 0x26fc38b89b71afe 0x6644e086f5073e) (w 0x7947858ae6876f 0xf4c74084c50a46 0x26d4046887d076e 0x39446043b78626)) (q (w 0x3e5401b89211b16 0xedc0038d270a46 0x26d40cc89c1011a 0x12d413589a90626) (w 0x38445888e62876f 0x26e432982708777 0x26fc1cf81991382 0x31ac0268cda87af))) (q (q (w 0x2ffc5fc8cc1062a 0xfc44a2836b07ae 0x26d4046839f1cc2 0x12d413589a90626) (w 0x6644e08daf076e 0x23429089c2811b 0x2360cc89c11626 0x1662135c11509b9)) (q (w 0x361a189c62d1d72 0x17cc61043b781e2 0x3974585887c87af 0x3d321fdc4b51c2e) (w 0x27121fecd210a0a 0xb3c63788d119ca 0x385c4db8d7f18d6 0x1a0438e84b51d02))))) (q (q (q (q (w 0x2c4a205c08d1356 0x12d423189c519a6 0x26ac3898037065a 0x35fc38589c3011a) (w 0x2f6221bc6810e1e 0x365c1e683fb009a 0x12d4637873518d6 0x13d418a89b48877)) (q (w 0x31aa18ac04d0836 0x21f41fd802915b2 0x136c5f68b0b062a 0x26a218acd97096a) (w 0xf547cc84c70816 0x10dc4b48505062a 0x3e425a84db0a66 0x9c46b243159b2e))) (q (q (w 0x1ce44e289b90ca6 0xc5439e8eff0d02 0x10ea138c08d1356 0x10dc1388315817a) (w 0x21ac22b83e684e3 0xc4c4e188071e26 0x36621f3c9bb1a76 0x180c740841f009a)) (q (w 0x9d41f389b707a6 0x12c2d981df0b62 0x23ec42982d71c56 0x238445188bf006e) (w 0x33943c584ab1b12 0x13344d5840506b2 0x3e43308533096a 0x1c7c046872f1b2e)))) (q (q (q (w 0x1c1418a89c50ca6 0x9c44e080171372 0x3cdc3c6404b87c2 0x25141fe817906be) (w 0x365c4d5811b13a2 0x23433085330e5e 0xc544e286530d02 0x270400b89b90e0a)) (q (w 0x12c4d4427184e2 0x2b4a025c3e104e2 0x236c468885315be 0x2ca2138c72306b2) (w 0x93401b80f30546 0xe5439187690202 0xe1c4e0427582f2 0x9d44d58199011a))) (q (q (w 0x26fc3148fdc84eb 0x26ac0bc810106ae 0x15b46d942d78df6 0x26dc16b864b1362) (w 0x1c9c3da872b12d2 0x248407a80171372 0x1c1418080f30546 0xe7c3b482d5138a)) (q (w 0x155406a42d784ea 0x180c4d884ed1366 0x3af418080f505ae 0x271416a89690e0a) (w 0x366216bc275073e 0x12d439a85551c72 0x13bc7f189b3006e 0x5e416b89c10e3a)))))) (q (q (q (q (q (w 0x26ac1ab89c50202 0xda16bc275073e 0x1c1472a83151a9a 0x21744e089b1167e) (w 0x25a473384f509e6 0xb5c4da89c501be 0xf9e13a839f1356 0xcb4079c0f3006d)) (q (w 0xfee4d587690546 0xb5c4da83e71b29 0x9d613a839f07f6 0xb5e3e48e0918d5) (w 0x1f4c32980171371 0x192a1cfc9c5137e 0x39ac3d043e78e56 0x15a41c643fd8cd6))) (q (q (w 0x1ecc3258da4871b 0xcb426a440b8e5e 0x10de0cc89ab0dfa 0x88c75f87671739) (w 0xaa46e68cc31c9a 0x1fc416182c7037a 0x14cc5ea834d086e 0x26a408d8d970366)) (q (w 0x10bc2158017044a 0x251437e832d0e5e 0x270c20589c51f4e 0x385c06f81991356) (w 0x26ac0c88705096a 0x79443e42238332 0x12d41e68d271682 0x10de01b872f1b4a)))) (q (q (q (w 0x218c423852b0545 0xd7c29f8ab711f6 0x102c4e2871f128a 0x26ac4e180171372) (w 0x88e11184370332 0x23845b38adf11bd 0x20643b888590ea6 0x1a34344821711c6)) (q (w 0x18941d1830b04fe 0x11ec37e819115f6 0x102e37e87ea842f 0x35429982170af5) (w 0x20cc3ff807f0032 0x260c1d1830b04fe 0x534205885d0c4a 0x24843f7889b029e))) (q (q (w 0x1bf42958bdd15f6 0x10fc4b489bb135a 0x12d470b83fb01be 0x6644d581910e0a) (w 0x3bfc7338d9c80ff 0x26ac1ce82f11352 0xfc418a42178332 0x222427989c51362)) (q (w 0x14cc10b885b15be 0xdc07a8d9901aa 0x385c1fd819100fe 0x88c4df8705096a) (w 0x5c4dc89c312d2 0x26a203fc1991356 0x365210bc10905e2 0x343c42d407f80fe))))) (q (q (q (q (w 0x2514423835f0447 0x38242998c6b0ac2 0x1cbc0cc89ab0366 0x5c4dc871f096a) (w 0xd7c29f822285e3 0x93401b4223908e 0x46408d8d991352 0xbc407c8223128a)) (q (w 0x64400b89b90e3e 0x88e0cc83fb1356 0x38fc08d8d990601 0xbc60cc85690366) (w 0xa041ad815903f1 0x189465e83a3029a 0x217444c87ef137e 0x3a442058bdd1c1a))) (q (q (w 0x14c46f884fb0abe 0x21f401b80f11242 0x26b4066811d1b32 0x37c2bb80171376) (w 0xfec38289ab0322 0x251413a89a90332 0x1fc11189c505e2 0x88c4e282d71386)) (q (w 0x1fc4e1872f096a 0x6444d541f99b2a 0x402443e42238332 0x31ac1f887610f92) (w 0x31bc1ea83150b22 0x3b9216bc4b51d02 0x3692178c4350abe 0x1cbc3828ff105ae)))) (q (q (q (w 0xb5e00b807f03f2 0xfee282856718d5 0x21f443f80d71215 0x25a40d98e3f0cc2) (w 0x10c221bc7050e5e 0x2dd401b887d063a 0x10841af8fa7009a 0x25147048bb508e6)) (q (w 0x14141fd8c6b10fe 0x7c44df8609086e 0xf544db85910df6 0x27146d284051d02) (w 0x1c1425a8ff105ae 0x26ec266872f0446 0x5c4dc89c312d2 0x7e403f81991356))) (q (q (w 0x7e615c803680ff 0x26da111c07f1b29 0x1b2c5d742b98bfa 0x1bf419589910316) (w 0xb5e30389c08317 0xda15fc2c1057d 0xb0407b42d385a6 0x3be077803681ef)) (q (w 0xda07ac0f5006d 0x1c3401b42d185a2 0x10c6389803687f7 0xda21bc711006d) (w 0x2b9401b42f985f2 0xbbe17780368877 0xda15bc2b7006d 0x74c01b41cd839a)))))))) (q (q (q (q (q (w 0xc06160830083a7 0x7620eac2c103a9 0xb041a341d98582 0xcfe19f8036868f) (w 0xda075c0eb006d 0x25401b44418b96 0x11366cc8036812b 0x3712235ce2f006d)) (q (w 0x349c01b44778582 0x121e62f803688ff 0xc0a24cced9006d 0xb0478543038582) (w 0x7960f280368937 0x382a018c2c10061 0x28a401b44a98582 0xe0616083808957))) (q (q (w 0x67a165c2c10595 0x50c01b419f8582 0xb061608fe68287 0xda18dc31b006d) (w 0x85c01b4147828e 0xde7b38036842f 0x12fe2c586530b6d 0x13562a4854313c5)) (q (w 0x2fa288c4f713bd 0x169a28bc51b0a56 0x111e31c86b5088e 0x2cc2292c75116cd) (w 0x352229cc1df04fe 0x1484533453b970a 0x296450380c50aa3 0x29748108a5a8aff)))) (q (q (q (w 0x1a042e985db0bc2 0xc1c64d87848b13 0x235422d86911a56 0x236446188d3158e) (w 0x24dc4688adf08fa 0x1d4437a87170e82 0xd941b68b9a860f 0x116e2a185491122)) (q (w 0x167e03a85fb144d 0xb942d0c5211555 0x1ac6908a3a8b57 0x1bac16b8a8a8b63) (w 0x1c3c6f3898d0b67 0x147c2d5876907a6 0x108c10886108b6b 0x22c6908f3107d6))) (q (q (w 0x2a3c0dd841a8423 0x2a94108859f08e2 0x61c48a41bb9506 0x218c45389c10376) (w 0x1cec3b888ed11ce 0x2a0c31486fb0a3e 0x285449d8331154a 0x84642e81868377)) (q (w 0x285449d83310b2a 0xfac28989948b7b 0x174c2ea8421151e 0x16f628f89150b7a) (w 0x167e4e0859f0e75 0x3f8445488e90ee1 0xcc42e2c6290df6 0x386436b84ca8b97))))) (q (q (w 0xfb41f4846f15a2 0x172c1e3841b0b0a 0x399c4fd87370e76 0x2a3c2ea859510ba) (w 0x16f40cd89610b3e 0x147c7608aa50376 0x24ec19885b51506 0x26220ddc5ab142a)) (w 0x3edc0c34595814a 0x2a0c3148595122a 0x165650a893b0662 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,2040039),(15,1315106069726666765),(17,4021714505176413519878),(19,7674638256168252850309),(23,7674566192526900969608),(24,92370050850869),(27,70124191552762044386181172),(28,114859316620756203868667949),(32,131954818023511),(34,57730487923069800329682964),(37,968384432078463047),(39,4612235516959246426141),(42,126457260597391),(43,123709420126236),(63,1135044009724805217),(65,5030552625516973389041000359534712),(67,37783285587324972227100694),(69,515044717463179285298995593348),(70,13490462888),(71,389300641935207681905832873525591345864708),(72,14020088513050473963580),(73,14352044306644888641580),(74,115462210887732),(76,136904230830134),(78,136904298537032),(79,309520675531348156986387849238),(81,14020097521899533074492),(85,1135037413527748797),(88,554644894855761138465722785845),(89,563009330606391325),(91,37783433354932895636430868),(94,140202431144134),(95,131956026753228),(96,1153061707843297487),(98,38388006967746290789048373),(99,262472003489930288054682533909),(101,129660504112334830194294803),(104,314474553374993101359086895205),(105,123708480487452),(106,9187478466033005797508),(108,1966243),(109,123707943551004),(116,11363649242107862032389),(117,968361341596360756),(119,10000425012),(121,10537312308),(122,10000310324),(123,702643465285042229),(125,1787965338030366724),(127,14352044306644888551455),(130,1787965339640979460),(134,7932964730244871258176),(135,15827698258648691277843),(137,14362935417),(144,963857191810539654),(145,117659959279767),(146,38388006967725399397015572),(147,77380661402831324217852123),(154,1491011),(157,38388007003775639509983263),(159,8855437072708851196061),(160,4503172830366779974592985813885070),(161,1098981674178469940),(163,348491517859483579957110046443217276272692),(168,1035950524204638342),(169,1387177408263913501),(173,596754202251574211750740828265),(174,8892375604549394178217),(179,21104030014092485154350856367310962754),(180,77078208528443739909718206),(181,1121520015696535624),(185,47189743978921096183509524786616369169),(190,3568263527607189246879915393821370851401130001),(195,11806479219254303629329),(196,2576145823432560001039066879672337),(197,37782510824075525559132180),(201,5172633494215527766799702256312454),(202,311992928758686608703401328670),(203,869283245211238428),(204,16711688360),(207,574473397017020715467392753717),(211,9408924972109620846761),(212,633902378212016725990781411528),(213,419247152002633912475140212974032112369668),(214,224307217989731),(215,138554573168781),(216,140204444623077),(217,136904097587350),(218,38388006945207401125904416),(219,16644751560),(220,89618586804285),(221,347129225195562005890340516325565800710264),(225,1315079681447600132),(226,1315106069726666756),(227,14130777986341253455932),(228,76171329727821077555200196),(229,287236245327359959558202499117),(230,125905424130100),(232,96722920826060015942467638),(233,125905155432500),(234,774711505958502453),(235,1026915284316102788),(236,1026913085091250229),(237,17047003262),(241,32039153918684608174850087),(242,13154541620),(247,4686036004053637832735),(248,21104030021522241120936937458296750145),(249,138555176222816),(250,37783101291044111588532277),(251,1035927981531660455),(252,12013690932),(253,1035927981531652230),(254,4612172440176049930269),(255,38388006967746290789089311),(259,1445724207647785011),(262,139654150996065),(263,1108007568553533587),(264,15348254081406537539601),(267,1121488672030883863),(271,124826276857169123924820030),(272,4868342863569469694127994506313781),(273,138555176583265),(274,314471831225602389870454767636),(276,3456759802610970293228846919682433648594952196),(277,102266259734690),(278,1711436585461194781),(279,9187577554571059249248),(280,275381894428727563850984708452245631397117784807104556),(283,8458079279276121550873565743300653),(284,940927521831035346569444827156),(285,124830408950359633001488454),(286,1207024624592855044),(288,77380144830929270763659426),(289,981900731069595794),(291,309519165776233357734404456468),(293,38388006967746290117943327),(294,314474553264073912597447180310),(295,85771571175457),(296,345767763420896643920314199892274473918470),(297,7646760605861822893731833157378080),(299,386280818272580752832618487830),(300,139652339056761),(302,8620969961438410985317472563249199),(304,11363739315200122454036),(305,108203214755541699262930991),(307,8855306411686150725685),(308,1040449725516734599),(309,999917328065093779),(310,42540123635743097766670349649155686535),(311,9445881520549575532763),(312,13909417049207180025878),(314,756686659403571231),(315,53337808919304938368753045164637028372),(316,1139528916580761697),(318,77078319244940828349309135),(326,11602063187184625969806798658113034208593295138836),(327,9408924972108614082722),(328,131956362297548),(330,9408956492909435781240),(331,77380144830927622167339181),(335,77380439947316950916989088),(336,4279937393164946939933),(337,1135012670489198653),(338,1080969475564830864),(339,1144037465621446814),(342,11363716799951167463444),(345,279805884750276584673319968799),(346,9445881510652964200638),(347,12550823988),(348,1121528814004142180),(350,21104030014091578127881686828857090070),(351,837769598262722613),(352,70126147051750145118994485),(353,1387141674136010772),(357,85771907293237),(358,1121520016703480009),(359,1693419988264484965),(360,11074183220),(361,9002857882567748780084),(363,1117020816062095480),(364,77078356084376432981581986),(367,2810177),(368,633898146455049152787792527496),(369,7708078258235046549356053585633300),(370,16711950460),(373,8707908163813708087502),(374,869295341785554973),(375,12282306612),(376,9408947489558740263112),(380,12953395252),(381,9445881522746920943823),(382,13134644792563942072388),(384,105565331456053),(385,139103723774005),(387,2576175541247758991868556340953154),(388,11437512783995016241174),(391,1270082716897075218),(392,963856087936049173),(393,7464808182514804135206361469042733),(394,9408938474111940214952),(396,4685968444011242233887),(397,1085494519158644788),(403,1711436585662636061),(412,76171182149367635486802121),(413,8560226109437798326405),(414,623995533130305763731096281284),(415,1139514621251829812),(416,140202162446495),(417,1878069772278464572),(418,16845930644),(419,1135012671898484789),(421,35062058781549237465686036),(424,138555176222784),(439,262462633466165444101101944862),(440,118479379190005248588890142),(441,968389382095954055),(442,574474001627504476472174985352),(445,108203214782563847118823494),(446,1148541613930717359),(448,1098998718756085813),(450,2854842514304727188104132917279049409438670988),(451,13423149177),(452,1148522920622260386),(454,633902378211998703342578843807),(455,140202833862824),(456,9445881516150521921696),(457,12986944721041146249247),(459,108505778346419773397311553),(460,7261894955399589720474234959290400),(461,11806479192865823432752),(463,77682855991268429306069103),(464,11806488200064608370720),(466,32702415028987521927355516848328005818250493804588),(467,100615985537171),(471,1153045214363517088),(472,11363649248705133297709),(473,16644751528),(474,1121522215256924358),(475,92369514045574),(476,13208440776058102145091),(477,309521584181099266069793857565),(478,13208413752811003355174),(479,887298196832829572),(480,896305396087570564),(481,950348591616016516),(482,124804368744580),(484,8043744301370278731862),(485,1459208065542299652),(488,886400735498763035597200941135),(491,9408924972110761762992),(493,14362935464),(495,1026932878649892996),(497,108203214796074095909396553),(499,1153061709051470025),(507,999917328669073543),(508,117661166739542),(509,16980549684),(510,633902378359595188228338614447),(511,1035941177416278150),(512,5172583969359073119696191598248070),(513,1035945575865442438),(517,1878069768117198868),(520,77077913371531360362569890),(526,8449545648294411444359),(531,968384434159239325),(532,15053020595190753755202),(534,923326993851793540),(536,2007092),(537,932334193106534532),(539,16443547700),(540,986377388634980484),(541,73751411773997746786213940),(542,119860593524899),(544,125357748543540),(546,1121528811319328840),(547,77380144830940816575168676),(550,92368977051700),(551,16711606324),(553,37783101291044111051563044),(554,1148554808607236246),(557,34712080154090341327987238398079206686231716421663),(558,108203214755541699263078479),(559,5192893615155299808378178881724585),(561,572025880273813564),(565,84672462872628),(571,70126147096801535897665589),(574,4686036011203483729982),(575,118210989957172),(579,896305396288897076),(580,126035128889807458127020068),(586,131956429471856),(588,8560320698774203703348),(589,702644564997996597),(594,14093884494345342033979),(595,2576165636820861038088427181686846),(596,604183655691516924669258137653),(597,594281345004146868788713799732),(601,109964048392256),(605,8560194581489681236103),(607,487338518047770322670398552373074110038088),(609,16980508878),(610,15101182120),(618,314468810017930061362114166815),(620,126035128867289459990233148),(622,122060220711062),(624,139102582915100),(625,1148536115969646727),(627,80273342496881),(629,4685909879624235917343),(632,9445881522748598837463),(639,136902150586440),(640,1040449725517078678),(641,15385147559110341443610),(643,886458763716739102561779728391),(648,1013416031312355440),(651,16107815069),(658,572025875709968413),(659,14905541226988472623148),(668,314470925933212746498435309600),(669,34896808379662800849669149034555489482536300724228),(670,7647042893973143025903810782863380),(680,123709420437590),(689,9445881518898898518175),(693,9408979025202968649887),(694,5172631016823627802701567135858820),(695,1071984270166769830),(696,1085495067304075400),(697,314470925933374897526839713823),(700,11363649248705133256724),(703,4340911062544107257598951643602997),(705,1950128461331210271),(708,623986464858357913336641560662),(710,9187491976835109216406),(712,15436906723),(714,5030602143119135086540559622275185),(715,8523364146487838040226),(717,139654620758113),(720,136354542354552),(723,1062977070777794724),(725,15100510328),(726,51177630844841242047513453179290402822),(728,614081131044651487698590179448),(729,41875712508993838780736670662431113336),(730,8855468603403800838264),(731,59489565169092874325779411905010057288),(735,1076488417469587590),(736,109964048474176),(737,37783396461468940560269372),(738,4612194981816908152892),(741,37783101291044111588532253),(743,279807698323392388059114111008),(756,11400659863432440848437),(760,1265580218794811412),(778,4237311749177297981555786200275051154778791982),(781,1044961022799585444),(784,13577312605488242360365),(785,2150113698883855842732078723547140),(786,11806479210458210877493),(799,864796144030818462),(800,77380144830927622167199917),(802,9408965514402811355326),(803,609136020496080757307890385030),(804,1135039063399366860),(805,1153058410315260105),(806,1135039063399170220),(807,1135037413527748780),(810,38388007003754196415979542),(811,108203030288100962167349295),(816,136904097587398),(819,42208100627671333898712746491858886778),(822,77380144848956864553672879),(824,59488125434957518210115935308151054406),(827,76775645059170552631640265),(828,1144046262788341934),(829,1080995317645164718),(831,1144045712428351662),(839,7896071240446439505981),(846,14093884496544365289527),(852,15385147569556574478404),(854,1144038008866381845),(861,1387154319325175837),(864,14093884498192089227295),(865,886439425257561279649062641747),(870,14094316844857841688631),(873,9445881507353287975057),(881,3456780220052196516919280683034774613589639172),(909,126458199482487),(925,136354543026296),(929,2576175541247943486333639845535838),(931,8892371098750877769924),(932,11437553318590417379350),(933,572025875709853725),(947,1144052860663316666),(952,208915598770236),(954,1062975419631083684),(955,38387896201687066527186975),(965,4990005140191114650248081272397877),(968,16711491636),(969,1391682112235405372),(974,127558852305022),(978,1153061708313116862),(983,9408979023553701355727),(994,1157557610485874752),(995,1157564208629153856),(996,140202431144086),(1005,21763099804354644795244548),(1006,1396185707164516383),(1007,1751958533056086060),(1008,1787965337157812228),(1009,9187541525778134745284),(1010,1823994134176776196),(1011,1842008532686258180),(1014,11843332145867213127700),(1015,3514653),(1016,3547445),(1018,1148557009912447198),(1019,3252489),(1020,3318025),(1023,3318029),(1024,42540468488705584999613945395241361570),(1025,292173496529775496914872295446),(1026,3547409),(1027,1769972931565568044),(1029,3449113),(1030,3514649),(1031,3547417),(1033,3318043),(1034,3416349),(1036,262470492037476332793191841836),(1037,3547421),(1038,3514655),(1039,3547423),(1041,3252517),(1042,15369576611),(1043,3252519),(1045,14352044320389790793794),(1046,14499618272979467206722),(1047,1783483730447679532),(1048,38387564200851427920691238),(1049,1819512527466643500),(1050,1842030525603495980),(1051,131951932645510),(1055,9445818464106941358256),(1056,38388006967746293205024816),(1059,1441221704109490207),(1060,14093884496544566927454),(1063,1135039063399170237),(1065,3547447),(1066,1026918033095172228),(1073,3547457),(1074,1139547611433148617),(1076,1148557009375387855),(1078,1787978535861379090),(1081,3318105),(1082,126035018231867610875183154),(1083,1391629878520086536),(1084,287221736446443472858439221268),(1085,7181353014),(1087,8043748802220925706402),(1088,900800198816596040),(1089,1044961022799282309),(1090,12655038443398636167190),(1091,74357498236005668173193351),(1092,14093884498193834369118),(1094,864771401797632064),(1095,1134987379439861884),(1098,1143994578694602878),(1099,1098993771289485445),(1101,3514721),(1103,1607854894349164645),(1104,963850593599782998),(1106,3416421),(1107,3449189),(1108,3481957),(1109,2924825),(1111,3383655),(1114,108505778314892924187762710),(1117,819735405523927094),(1118,33854018585804027250196524),(1120,37783396443427600794361876),(1121,3481969),(1122,9076811512392852299911),(1123,4686035998005652791327),(1124,124826092412252981700476978),(1125,1008886589873487968),(1126,262463238002884740210099412996),(1127,657604719426961424),(1137,2150128559605231334346751075393563),(1138,299617157098853693286259228704),(1144,900800198816596089),(1146,9445881510652964102334),(1148,1724931989905735712),(1151,105563720646689),(1157,9076897086833690034323),(1161,32038674276312695781498884),(1173,1134992872366907445),(1179,13909408048608418078797),(1184,118210789040263),(1185,9076766447803705073727),(1187,314471832037259129113675030548),(1190,77380661380308926490812592),(1191,711649014467035166),(1197,67405252300894482151415941),(1205,4464580473187998277652),(1207,77078208559972786263220425),(1209,114861087508177387602190381),(1212,1116972980930379849),(1213,1085493419378811016),(1214,1139547611097391273),(1216,9187514494832574906515),(1217,1441214007528095761),(1218,1711437685778194461),(1220,1117003217701371920),(1222,76171514195260163705348244),(1223,15101182115),(1224,37783433390982034291671069),(1225,9298194966416557285481),(1226,1117012568181407864),(1229,633902378470248625024578281678),(1231,4685968444011913281567),(1235,131954348261448),(1239,16980230240),(1246,519972560543226244764445460867938014035999),(1251,4686035996356385349663),(1253,8560226112736668975239),(1255,5111771407403501718994231305486532),(1256,1080982120351064196),(1257,138554371768492),(1259,1108009217821368521),(1260,71939388270291888180371598),(1261,9408695262138332397718),(1262,314474553374993096960435986461),(1263,8301904128510815764552),(1264,9408965514403012599967),(1267,1085493418707771593),(1268,9335137994714801275044),(1275,131951194325124),(1288,1157565308946088000),(1294,314473344264642967556929617951),(1296,299617157098853693286393544736),(1298,299616552193046385068060434461),(1299,8560329695528098078856),(1301,11806353092076257116189),(1302,8892344063958369771656),(1303,9445881521098123124919),(1304,77380661380311127124476073),(1305,123709488029855),(1306,68010010372119423368839315),(1307,1144014365272825887),(1309,1116972980930379896),(1310,77380661308245835431665824),(1311,9150490364358582894712),(1313,9335020887380594319522),(1343,76171182117838041390874757),(1349,623995533130310267332200071364),(1355,633901471333153050184327495884),(1357,633902378027486230457500319903),(1359,73752887693690172526362772),(1368,1121522214786859156),(1369,11806208974138932191261),(1372,14093884498192558907423),(1375,1148536116574019782),(1376,933442456770242035414397665302),(1377,3383607),(1378,14093884498192760234015),(1379,3416445),(1380,1715924790650994720),(1381,1144045712428294318),(1382,14093884498193834369086),(1384,1153061708313116883),(1386,945879886451055134942964211734),(1387,11437512784544503603222),(1389,1148539965200285846),(1390,11806479192865219412000),(1391,3383679),(1393,38388006981248293578178591),(1395,1013428127551529110),(1396,1098993771289411717),(1398,123159664599136),(1400,1387177408264028189),(1402,896314743211597958),(1403,9150310206077084893214),(1404,2352908082848419961259257281806348),(1405,4612208498110932295712),(1406,9408947493956987871391),(1407,38388006895676051696123935),(1408,1139547611097530583),(1409,140754200477928),(1410,8523427206779433664659),(1411,1148557009912512744),(1412,3449141),(1414,7637681711578803675270),(1416,2548021),(1417,15033761913),(1420,14093884498194169970782),(1421,1139547611097391305),(1422,14093884498194169970750),(1423,9445881522748867059900),(1424,999917328266420359),(1426,869295341517537352),(1427,8486529217774857560160),(1428,38388006751549868503990294),(1430,14130714927699797540944),(1431,126458199482470),(1434,7933005284632488460420),(1435,1080989268317249641),(1436,139654620700759),(1439,3416373),(1440,9076766473647195152519),(1441,1135012671898640540),(1442,3137857),(1443,111225344864159682825822285),(1444,1080990369707925609),(1446,138553766912117),(1447,38387564200849226951163935),(1448,626467786025530756280291500194),(1449,140754200363223),(1450,72846562326919316090921136),(1451,633901471333153050184327495877),(1454,4686035980413466746909),(1455,9445818459157327061168),(1456,9408960997608574828742),(1458,125908510998661),(1459,563017027187785757),(1460,38388007003783337568174140),(1461,1391681012522451004),(1462,37783433390961692521037844),(1465,38385793119740276106379296),(1466,38388006981236198748946464),(1467,9408979023553500029150),(1472,11806488226453558583313),(1473,9445881522749001547998),(1474,1720444884026351671),(1476,14905446628856175190060),(1477,136902083084340),(1479,11363716799950899028004),(1480,15385147574505182167100),(1482,1153061706769506511),(1483,11437512784544503603238),(1488,1711437685778710588),(1489,77380661380308926557970608),(1490,1153058410315186405),(1491,136903560536150),(1492,8855464076159572877366),(1495,287221736446443471758726266900),(1496,633898146676441616215547707565),(1497,9408960997607634886801),(1500,37783433354935644281241632),(1501,257522057164172478927826354196),(1503,8855464086055177527368),(1504,74357940935341591244529842),(1505,14020088513050675093573),(1508,9482747975546707083364),(1510,136354877857879),(1511,14093884496544566927422),(1512,77078245480485829578571935),(1513,105563586043937),(1514,2576153250165031468994611160285204),(1515,9408947493956786569375),(1518,1927609364018274324),(1523,7084252354570109820981),(1525,8191075032088595030158),(1526,134154848600212),(1527,623995533130310267332200243396),(1529,135254830145686),(1530,14020088513050473570349),(1532,1040455223410835663),(1534,1441220604597764125),(1536,123158724870231),(1539,118210789040275),(1540,9150553435095270719608),(1541,628946386297930151885490462885),(1543,1085494519158989007),(1544,767600205018338591858888204310),(1547,1157565304919687264),(1548,9445746393866707402911),(1549,9445818456958974943392),(1553,628949711471123401617901682851),(1555,14093884496542821785631),(1556,314473646274736963223181254703),(1558,4464643549974282149956),(1559,108206203191135883687157858),(1560,7379517371482253041727),(1561,1324087980348203017),(1562,71939277553794800009076881),(1563,11843381719552337100862),(1564,8892371098750474584199),(1565,9076897086833086054523),(1566,16644636759),(1567,309521886338974364513270726688),(1568,9298194926832661831741),(1569,9298059818841827450941),(1573,328066765209693651387457608235826188615712),(1574,15385147566807795408932),(1575,11437553347727475490847),(1577,123314603042287727034376258),(1578,4685909879623765975069),(1580,115463853326544816277217311),(1581,7932901679850289528979),(1582,1396180759832092691),(1584,9445881514501053276311),(1587,140204713124072),(1588,117659958976631),(1590,7674777890300112208007),(1591,1148536116574019785),(1592,139104865599608),(1593,9408979024651467956344),(1594,9150589481488032718968),(1595,9335169512214403211384),(1597,136353804632183),(1598,13872496543863466238055),(1600,9408979023552426025150),(1601,1711436585125814325),(1603,7727890247903465320234632484626505),(1605,11437512784544503578655),(1606,13023973324872827199510),(1608,609136020754357694537387278470),(1610,1711436585662644283),(1611,1261083214357905428),(1612,9150553421901131186296),(1613,14093884496544902029359),(1614,9445818463005818880111),(1615,9076766473646994022559),(1616,1040453574143393993),(1617,1396146124343336982),(1618,1711436585662554157),(1619,936859236700323973),(1620,8228216236355917185054),(1621,108203214755541699262603271),(1622,9298163434072474353694),(1624,107598678076773038438522948),(1625,1071983720276877513),(1626,77078171666480788405477496),(1627,11806488233050628382752),(1628,4612172442924493283345),(1630,11806479192865621934111),(1632,127008023060630),(1634,74357424422003927749820550),(1635,118207567093831),(1637,1148550411634614491),(1638,11437512780695877238815),(1639,76171329655755785660235924),(1640,14093884491596093415511),(1643,72846562295392469364818062),(1644,981902380337037398),(1646,77078171670978891011383416),(1647,9150553435095270621214),(1648,11474446838078146199614),(1649,74961333834901890245099640),(1650,15237582613718174720022),(1651,309519165813126866773551358005),(1653,127008492937417),(1654,8892371093253386739848),(1655,9150670547930928717944),(1657,113945944534689999508381741),(1658,9003038044147445563524),(1660,38388006981236198614687776),(1661,9372080983420290474079),(1662,74357129229057802106028178),(1663,122060220211335),(1664,14905446628856040955950),(1666,633902378211985201893505482950),(1668,1144037465621373086),(1669,8228216240753963761694),(1670,1148554810352271575),(1672,8228216242957416915008),(1674,1040455223410417811),(1676,4686035992508765798431),(1677,881448370804924729788666880045),(1679,2535593389366977268538327271989277),(1680,936859236700397701),(1686,9076766473647598149791),(1687,8560329696077853892743),(1691,1044949476249747589),(1693,1711437685778686053),(1694,73753035317191153861034117),(1696,139654890217658),(1698,1148541614467727495),(1699,107598678058758090038738980),(1700,421967749342159459622661963987299036446724),(1701,1148554810553671912),(1705,16644636769),(1706,11437512786193771020319),(1708,77077913371531361771659426),(1709,136352327540800),(1710,2576128490155799620174094440783916),(1711,11437445232199360462895),(1716,14020088513050138124341),(1717,1076486768202145926),(1718,77380144848953015792959657),(1721,9445746389468392456351),(1722,314474553190503138225204027472),(1723,136903292125332),(1726,123708884189256),(1729,38387896273750158593155101),(1730,74357424376962982666748038),(1732,14093884491596093440062),(1734,1724914395572043808),(1735,1121528813736173783),(1737,14093884498192559169598),(1738,14362673249),(1739,135254360244374),(1746,13423149153),(1747,5152356030023180206816579912515638),(1748,13423149143),(1749,1121524415689195607),(1750,77380144848956865694474416),(1751,14362673273),(1752,126456051982423),(1759,14020097521899197177909),(1761,1139543212245459092),(1763,8892375602350102446216),(1764,38388006981236198614687773),(1766,7932955736241568268438),(1774,9408884439714182586569),(1775,9408965510005369061569),(1778,9445881516150522241214),(1779,125908175888532),(1780,8892402627796626940069),(1781,864791189852258327),(1782,299617157098853714179731783716),(1783,9187577559522687508681),(1784,138553499181212),(1785,72241878047169870420320452),(1787,8486529194685113376822),(1790,1144037465621381278),(1791,70125593482758460514418760),(1792,1062977070777835684),(1793,628947897160025245293376422038),(1795,1008926177124515936),(1796,1108003719927685270),(1798,1148554810553671881),(1799,2474746160557239841457292339200020),(1800,11437512784544503603231),(1803,134154513129620),(1807,1121513966301528118),(1808,292173496603584993957834391574),(1813,1396180210076278806),(1814,1396185707164639263),(1818,1080990367828877417),(1819,139104327958556),(1820,1108007568553951367),(1821,1139542654636695573),(1823,136904097587335),(1824,2393557084698662332589892580884502),(1825,136903559659574),(1827,4686022490505305563183),(1828,74357461301979076927676551),(1829,9187577559523157352663),(1832,122060220588179),(1834,11363757332347545362452),(1835,4665444488107986224187216522969223),(1836,93091568047714663261249556),(1837,138003609215111),(1840,1013428127148531847),(1841,11363757365882650009629),(1843,1441187618913443871),(1844,1400686012485501032),(1847,125907571474579),(1848,77380144857960215047700649),(1850,292173496529775496914805170198),(1856,125908511432852),(1858,9076870068535266394247),(1861,14094316844858177626215),(1862,4259615217133407037068699517697311712884391967),(1863,1116972980930379863),(1864,9187514498681872695496),(1866,140204444549313),(1867,309519165997544756919495245870),(1869,5111771407403501709985382783303876),(1871,115457101795695841719476255),(1873,11806488200064943783967),(1874,136903291084821),(1877,74357830281905344559308966),(1878,9150598493085333971064),(1879,9335137994716478775460),(1880,1035937327917416615),(1883,15348222528170928521238),(1885,14093884494345342009395),(1886,1148554810553598177),(1887,1085493418036633764),(1888,9408956494009484279928),(1890,70126184003803232857030790),(1891,1062975419631083653),(1892,1112516666678870180),(1893,115457101755155197461012511),(1894,136354475016279),(1896,9187527987482803634230),(1897,1153058410315161801),(1898,1085494517682479270),(1899,1013402285940146206),(1902,8855464099249048592480),(1904,981897982156275784),(1909,1008892084880941089),(1916,125908712800453),(1917,1117019159478968419),(1919,1144014372185055295),(1920,9371981942711529709673),(1921,38388007003783337568206952),(1922,1035953269560516713),(1923,1035953272043544681),(1924,124809201172684),(1926,51177428023221085793878941840464576518),(1929,16980230312),(1930,139104864895072),(1931,127008962584740),(1932,10330604571072852557832),(1933,136354475212887),(1934,819742003734659205),(1936,8560302670631463428232),(1938,11474446838078146068542),(1939,3210026235790281318431),(1940,139103254085660),(1943,13023973340269412933726),(1945,564563529583925776382690467982),(1946,250083535267882063511752540180),(1947,756683909819277361),(1951,8892375592454497812616),(1954,62871780292670594393186440),(1955,8265123243003834048608),(1956,8560221605838170685575),(1957,1000352269977598010409483690016),(1959,9003074083390563582116),(1961,1031448572972048548),(1964,8855464081656862548032),(1965,11437553330685716389941),(1966,1044949476249731207),(1967,1085487370991116421),(1968,13208949690512576405571),(1970,7637857378905661513864),(1973,33853833920188962826453008),(1979,76171440408285519812329668),(1980,140202833797270),(1982,117660630065216),(1983,135254830145734),(1984,1126035163149123747),(1985,134705074331846),(1988,9076811512392852299977),(1990,77380144848943670346965168),(1993,8855450585157538005193),(1995,9408884439714182652111),(1996,7932987261437885997188),(1999,968374535534575763),(2000,122060220711091),(2001,74357129229031411410845828),(2002,4686036011203685048382),(2003,4686035998006323879967),(2004,37783470270965980770877486),(2010,1472735356159115308),(2012,8855446084306689687696),(2019,1035942826683719814),(2020,115457101809203891151495199),(2021,1116972980930379873),(2027,15100829820),(2028,1148557009912144041),(2029,1148557009912398039),(2031,631423776906279862148512399492),(2032,107598678099293235598630980),(2033,309520675531379683284700364822),(2037,1108005919286091926),(2039,15938549891767659405365),(2040,136903627669652),(2042,1108005919286091923),(2044,136903627415685),(2048,131406069620886),(2049,13825712261),(2053,76171514226791410088812745),(2055,38388006981236198614499359),(2059,38388006967746293205090369),(2065,38388007003778938715955231)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720983 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16540dd848b0e75 0x6ee2d58aa50b6a 0x6ea2cac85d1305 0x1fbc0b941bb8a46) (w 0xd2c72a8367108a 0x27020b9c33701ca 0x2a641b3c17305f2 0x115c54186fb1472)) (q (w 0x1dca2cfc1a3122a 0x3f8445488e905da 0x28bc47a874f151e 0xf1c2cf89fb06f2) (w 0x122c2c3893b0c52 0x1bec39d89d714ca 0x147c76085231506 0xbe430842ed8f7a))) (q (q (w 0x11bc33781730832 0xd14517879f13f6 0x2a644eb8a6505da 0x148c49d8aa51472) (w 0x161c0d1891508ae 0x32d44b0873b0916 0x3b043de8a830df6 0xd9c53241738a3e)) (q (w 0x5cc39b873513f6 0x122c2c381a3122a 0x24ec4b0873b08ae 0x6ec3de8523196a) (w 0x28e47608a830df6 0x16d428f85ab1532 0x37402e89f682e7 0x11d40a283d5082e)))) (q (q (q (w 0x1ba43b1834508de 0x7dc32287a50dce 0x27400b837d0752 0x161c3958b03080a) (w 0x2fc2ac85230916 0x1763da851f04de 0x3763b182b70de1 0x9b404b86751cad)) (q (w 0x3740a2846b13ee 0xf54260840d082e 0x122c2c38523034a 0x1ac4fb40978ab2) (w 0x2b442378d210836 0x25c6bb81e5028b 0x48c02e8301034a 0x1c14202809d002e))) (q (q (w 0x161c166872b1606 0x2fc2ac85230916 0x1763da851f04de 0x18a476b8f371971) (w 0x26fc4908903136e 0x122c2c38405013a 0x9bc05f85590a46 0x5545d987b50a3e)) (q (w 0x17600b859100ba 0x19d404481d90709 0xe2c1a287a507aa 0x3640d282a513c2) (w 0x161c3958405013a 0x2fc2ac85230916 0x113c17a851f04de 0x172c49040898f6a))))) (q (q (q (q (w 0x26fc4dc89b71356 0x12e40a24097878e 0xd1c04480971aee 0x148c02e82f5089e) (w 0x9bc05f85590916 0x5cc00b87b5013a 0x101428f85b50c92 0x102a02ec5ab0ed2)) (q (w 0x3e4a044c7690546 0xc7416940978916 0x260a091c773037a 0xcb40c6828304ee) (w 0x12ac3758de6828b 0x10642118051090e 0x6bc7a7417383ca 0x3d401d84cb035f))) (q (q (w 0xee0f28a3b03a6 0x6ee19a81bf08a5 0x1f6a0e9c4e914c9 0x57c199803f011e) (w 0x207407482c70262 0x21440998b3f101a 0x149201fce411096 0x11244ca408f8556)) (q (w 0x2b244c240e98a0a 0x107c1f480e883b3 0x9b625a8c6e83ef 0x1bf459f8ac705c5) (w 0xcac36581fc84ef 0xa961ea833a83fb 0x12fa171c7051bdd 0x234441688af10d6)))) (q (q (q (w 0x30b43a086170c56 0x30b2176c5490a86 0x1b8a19acaaf0c52 0xc9446d861710a6) (w 0x1be44b58741185a 0x175c5dd81bf0382 0x38b219dc2ab0b16 0x24fc48d83459cd2)) (q (w 0x175c37c833b01ca 0x203464b8a2c8677 0x5c407288511386 0x258c557893d1c5a) (w 0xdac1dd433b8676 0x2a1c4ab8933150a 0x102c469433b8676 0x39419b83478e82))) (q (q (w 0x37dc49289fd06cf 0xcee09a86f90676 0xaac7168b1115e1 0x24ec55689611556) (w 0x270219dc33b13f6 0x2034098805f145a 0x994471437d90a2 0x31c720815f0f1e)) (q (w 0xdac3a886350c66 0x1bec091859c818f 0x21d2091cac7114a 0x31e37d8751018e) (w 0x31c15887511d19 0x214c40e88fb06fa 0x3e422b84cd10a2 0x5c42c58a9915ce)))))) (q (q (q (q (q (w 0x31e319863506d6 0x238c40c85430a05 0x1f7436882b103be 0x18d431980c705b6) (w 0x3e8422b81350246 0x3e0c26583c70676 0x2fe407c8f890e2a 0x30c43f8553096a)) (q (w 0x162c291893b1532 0x1d440668e811506 0x25841b585211556 0x9b45568ae7022a) (w 0x144c00a82cd13f6 0x31e009851f146a 0x13e407180031115 0x2704516805f0262))) (q (q (w 0x212c40487dd03c2 0x10142668577018e 0x3e409a887f0186 0x2584291893b02e2) (w 0x9b45568ae7022a 0x144c00a82cd13f6 0xe009851f146a 0x31e3e8829b1ad9)) (q (w 0xd6462589931441 0x175c81140e3969a 0x38c50587c51296 0x289450c40e391fe) (w 0x38c7808965127e 0x2844ec86510d42 0x31c0d28b430b0e 0x1d421d831d0156)))) (q (q (q (w 0x2d347d0800d145a 0x132c1e3833b0006 0x4547c487151f06 0x154c25a8bf901f2) (w 0x21fc166826d0916 0x33474085230186 0x28d4289801515ce 0x286290851f0026)) (q (w 0xb34050808d0609 0x144c00a8013146a 0x6f46f6408d8a3e 0x161a050c3c70286) (w 0xe72071c7d1075a 0x23b44f28863146e 0x28418e876f01c6 0x25244fe875102e2))) (q (q (w 0x27fc4f88df7124a 0xcec0018b4d011a 0x28d406185230a42 0x2fe4245826d059a) (w 0x3e2438a811501f2 0x3e0c26583c71d02 0x334009887f0aa6 0x147c289801515ce)) (q (w 0x38c5064003896a 0x236548831d1652 0x38e5488c4119f1 0x215423e82491939) (w 0x1f4417c815b03ae 0x2340a180e3141a 0x1bec0b8836b0776 0x2a4c53d89f312b2))))) (q (q (q (q (w 0xc5488935151e 0x28d400385230a42 0x2fe4245826d059a 0x3e2438a811501f2) (w 0x21fc2a98f831d02 0x5457380cd0026 0xe25a851f0a26 0x1bec3148b491e05)) (q (w 0x2a3c5498a7b151a 0x99c110408d9522 0xf1c05086a90caa 0x2b1c3a8876f063a) (w 0x2a02050c74111a6 0x2b7c05089571f92 0x3622050c74111a2 0x258c553836b05da))) (q (q (w 0xf1c09a80a1150a 0x2d343a088d115be 0x2a1c19a8aa88143 0x2861e380a101c7) (w 0x27f4091c89f05f9 0x56e4ff89f113f2 0xf1c0ad8b490141 0x2ab40918aaa8143)) (q (w 0x2340508a83154a 0x3a0426583c70006 0x33408a8f830e2a 0x154c5fc8f8901f2) (w 0x21fc166826d15ce 0x13340098a35002a 0x144c29084b5080a 0x3ed2001c5230a3e)))) (q (q (q (w 0x230c25f8b850626 0x23a44578adf114e 0x1bec61488e111ce 0x194c2c585d51a76) (w 0x16c403b40a18ea2 0x106c3038cff0052 0x2a0c1e98de71d36 0x2a945568aab0142)) (q (w 0x10142668a9913f6 0x3e0c1368457096a 0x106c67f8b0c8143 0x12d41e98de70247) (w 0x48e263812283af 0x886542902312ad 0x18a4132c9a71425 0x99e3a08c2d04e2))) (q (q (w 0x2a9c1b582ed094d 0x2d34110826712c6 0x2845a4815b01c6 0x4d41368405099a) (w 0x132c1e380d903ae 0x194404684b51f06 0x27dc730805313b2 0x75c09184cb07aa)) (q (w 0x3e0c36f87150e7a 0x154c5fc8f8901f2 0x21fc166826d15ce 0x12d406c80bf012e) (w 0xc28f85130a42 0x11f41b58944811b 0x27144e089a91386 0x13451684210ba6))))))) (q (q (q (q (q (q (w 0x127c0018521023e 0x2b9c046826d05c6 0x12d47c4873d07d2 0x48c57484328143) (w 0x38e1f48f83096a 0x25a41ac80c712e9 0x86c32789a108fa 0x38c782851f0a42)) (q (w 0x127c2a980a11cc2 0x279c25a8bf90006 0x25c44d2899d011a 0xc0508e6101c6) (w 0x9b404682e3093e 0x12d47c4873d0aa6 0xd640dc839c8143 0x1f4446d810d10c6))) (q (q (w 0x35cc37d87410302 0x26944d08f05119e 0x25c44c5891f133a 0x38c61a81610012) (w 0x194466b8053023e 0xc29185210142 0x2b9c13682e3093e 0x279c1f48bf90aa6)) (q (w 0x3e2439e8715011a 0x18342624053896a 0x2c1e083bf0832 0x127c0298011131e) (w 0x144c28f8003011a 0x14e19884628007 0x244a046c2351a35 0x31343548327004a)))) (q (q (q (w 0x1e7a050c629158e 0x31e39a87610abe 0x13f443688930a95 0x38e56f88c90f12) (w 0xc091c4f71409 0x28f20adc017142a 0x1c5c74f41618aaa 0x18e42ff85a28373)) (q (w 0xcac71041d7879e 0x1384533421b8556 0x281c110c32d0656 0xec452d423585fe) (w 0x39c0de8d491562 0x1ae411282c501be 0x297c3298bcf094a 0x3f45b981df143e))) (q (q (w 0x297439382ab1c42 0x216c56f8ac3002e 0xd641ce885d167e 0xd412481d481fb) (w 0x1b8476487e31aee 0x39544f642678dbe 0x23b44d987f105ee 0x2e9c50382211906)) (q (w 0x1d34313877914ce 0x180c3828ec90b4e 0x11241e442c587a6 0x3b14211841f0702) (w 0xb364d980170416 0xb1606f82c507a6 0xf4c16282cd1561 0xb143c889b2858b))))) (q (q (q (q (w 0x181c0e685a6858b 0x17fc7af8422859b 0xbb65d38a0685c7 0x8a0e3c1c71599) (w 0x16641308d4701c2 0x8e2c585d70dee 0x2bc05681810101 0x16dc212845d08c2)) (q (w 0x20ec3fe8871050a 0x30c3f287e10fce 0x1d4036890d1142 0x70410a805f00e6) (w 0xbe401181bd037e 0x78408984050c1a 0xef41bd81dd03be 0x1fc440288a5115e))) (q (q (w 0x1d0446d88d311a2 0x287c37b85d70b16 0x281c14d89ed18d2 0x298c3318a5d0ca2) (w 0xf4c22f8a588103 0x20452d811309ea 0x298c50387bb0cc6 0x13d47388a588103)) (q (w 0x1eec14d80810226 0x2962040ca63140e 0x2b608984f5093e 0x2962040c0811365) (w 0x281c040851109ea 0x2045d38a648103 0x11242984081940e 0xa1619b840a815f)))) (q (q (q (w 0xbaa182c48f18d9 0xbae2988f090c6e 0x2992189c4f515d9 0x27ba162c70f058a) (w 0x6045048a7919f2 0x383417b86fd066e 0x29dc498890f088a 0x101416284e914ea)) (q (w 0x127c2ff86810e1e 0x126c26e83130946 0x14646f3802900ee 0x123417584b70a0a) (w 0x1064224849f0946 0xb162ff83d3083e 0x17fc294851905d5 0xa6c0ea432793ce))) (q (q (w 0x3afc5af8297006a 0x148457642978bfe 0x23340b68952866b 0x287c52f839d069a) (w 0xcee3e8845e82db 0x1ec03c816d140e 0x3340c08131029e 0xf044868e6f019e)) (q (w 0x21744d982a500ea 0x2f74205880d0fde 0xcdc3a3846d08e2 0xc444978a6719b2) (w 0x127c2ff83d3104a 0x5b64bd805f0a26 0x68c6f3802900ed 0x54419d8587033e)))))) (q (q (q (q (q (w 0x25ec24f85ff07a6 0x2d435942a58fa2 0x13bc0b640b58b0e 0xc4c28f84f5066a) (w 0x67c6f3416d858a 0x67e1e980730052 0x168c3a88627009d 0x2b6c36f89ef14f2)) (q (w 0xf4c3878bf31ca2 0x29e2189c003096a 0x1abc32887971632 0xcd629985ff16be) (w 0x8fc19dc20903a9 0x54c41e8adf066a 0x14c475f8451037a 0xf0424d83130a0a))) (q (q (w 0x17fc4128413033e 0x24c41938a771d02 0xb141f78a6d0e32 0x8fe27a816d0006) (w 0xc4e74080cd0625 0x26d44f782e90429 0x31c53c8751009e 0x189c353869b0d46)) (q (w 0xd476485a717e6 0x2bc28283130872 0x29dc498823f0846 0x5b47408003064e) (w 0x17fc1e9882509ea 0x14fc66f89fa82db 0x6143a881d9009e 0x2aac53a893b155a)))) (q (q (q (w 0x1a6c3518b53018e 0x169c23c8bf30c4e 0xd417184231d92 0x3a042ff83d30052) (w 0x23c55641d98006 0x2b6c555893b13f6 0xf0424d80d51ca2 0x12d4740882503b2)) (q (w 0x3afc0de874a811f 0x8fe3dd829683b3 0x62c0abc1570261 0x205c50a880d029a) (w 0x54c584823f108a 0x76c706856912c2 0x3a0406f818503b2 0x14c475f81bd0e1e))) (q (q (w 0x1414057842300be 0xf4c2ff8003064e 0x5740ea41d9866e 0x3afc2ff8e0d1816) (w 0x24ec0ec8a7482bb 0x108c015815d1556 0x141429880af1d7e 0xc1f78327011e)) (q (w 0xb142ff83d30e1e 0x189c641402b82da 0x8243f886af11da 0x37a450a81d502a6) (w 0x67c6f8846f054a 0xf4c76284030826 0x24ec01582c50bfe 0x23e0b68aab037a))))) (q (q (q (q (w 0x23c1f5873b1e35 0xac0b68a65058a 0x37a419d86ae811f 0x33bc01a846f1d8a) (w 0x370c31b8c710606 0x17fc1e9808f0a32 0xac0b68a65058a 0x6d44008aac806b)) (q (w 0x23e313827b0d4a 0x5944798c2712c1 0x161420581fd155a 0x57619b80e50f72) (w 0x1acc05a808f00ed 0x33c50a818302ba 0x379c1e082a50936 0x67c2388df108de))) (q (q (w 0x2aac37586270826 0x169c76281510806 0x3b2478b89e90c36 0x209449d8a65006a) (w 0x5b416285ff07a6 0x99c32540358056 0xf4c202809d0f96 0x1efc355408f8bfe)) (q (w 0x11bc0478df10c6e 0x5c76284030826 0xf4c162802b006a 0x25ec298402b8bfe) (w 0xb04375806d03ae 0xb2c1c08de71b86 0xf4c387802b000a 0x123420e402b8bfe)))) (q (q (q (w 0x12e412184770786 0xd62ff83d3104a 0x23e008848d1395 0x186c251820b00ed) (w 0xf041e2841f0832 0x209401a8de701da 0xac295851b011e 0xb8a01ac3d30bfe)) (q (w 0xac28d8035033e 0x10ca015c5ff07a6 0x1bac121808f0932 0x3cc2958de70a36) (w 0xac0f285ff104a 0x127c175403587a6 0xf0421684330832 0xac0f285ff104a))) (q (q (w 0x3d7201ac03507a6 0x252047c08f092e 0xd205ac4990dd6 0xac05a83d3011e) (w 0x38e41d940358bfe 0x17fc05a84390dbe 0xac28281e5104a 0x23e01a84b707a6)) (q (w 0x169a056c4ef0159 0x33e3a686a305a2 0x23c16686a7006d 0x1b7c067805100b6) (w 0x209405a84391eba 0xd425b8de703ca 0x1c3c1e985ff0056 0x107c0568a3e80b7)))))))) (q (q (q (q (q (q (q (w 0x1b7c71c80cf00b6 0x12dc2828de70e1e 0x2d401a84391eba 0x17fc01581e5104a) (w 0xb4430d405b87a6 0xd425b8de700b6 0xcfa015c5ff0056 0x24ea01ac77b0cda)) (q (w 0x60c53a805b8a46 0x29d2047ca150322 0xc40d740ad8a46 0xbc05c82991bce) (w 0x1403880270076 0x3c540b783d30e1e 0xac2898097011e 0x245453a873b0136))) (q (q (w 0x24ec0b889610302 0x2fac7374027815a 0x9c045806b13ee 0x147c39d8ead0136) (w 0x5c40c08961122a 0x144c04b80ad1276 0x9e0b7802b14ea 0xc12018c0ed1cdd)) (q (w 0x16c420d403b80d6 0x26c041814108da 0x20940188517091e 0x23c0b7802b07a6) (w 0x5ec4b0818f122a 0x9e01381851276 0x148c53a8e8103a5 0x1ac0788a3e80d7)))) (q (q (q (w 0x3824148406b8062 0x1dd4764845117e6 0x181c25a802b07a6 0x270451f80cd0416) (w 0x13a45328e810052 0x20e0148a3e80e3 0x147c29085b31bcd 0xac1e9870f0106)) (q (w 0x2222041c07114ea 0x2034479813109a2 0xcdc0728bdd0816 0x102c1088a14811f) (w 0x23c556879f0f7a 0x2a2c7bb81510dca 0x1dc3038df30832 0x17c0138aa5014a))) (q (q (w 0x29940158513012e 0x147c00680070006 0x2aac19b870f01ca 0x794035893b0a42) (w 0x1c453a83d30106 0x2a3a006c9890b5e 0x147c290800d067a 0xf4c387807114ea)) (q (w 0x3bc4fb400d8056 0x9e0158e8108fe 0x2a3c2c785ed0391 0x1c616b841e80d7) (w 0xdc07a84bb1475 0x213c12282d30286 0x28ea01bc4510c9a 0xb4c0a180f51e92))))) (q (q (q (q (w 0x1bb401b877d18e2 0x181c0e682cd1ea6 0x3401583d30e1e 0xb5c21140379382) (w 0xf4c53a8513012e 0x2ba03bc00d0056 0x47a041c41b017a 0xbcc19c83ab17a2)) (q (w 0x126c06687d91d8e 0x2bc5f98509024e 0xfbc21181f70892 0xf4c740873507e2) (w 0x37c401b800d0056 0x20c30380770aee 0xf4c4e084e914ca 0x52403b8577001a))) (q (q (w 0x299427480768107 0x20c49d851704da 0xfa420f40838056 0x341e984e914ca) (w 0xb5c015851700ee 0x1cf466f8bf2811f 0x222453285330a7e 0x39544fd806b09d2)) (q (w 0x23b447087f115be 0x24ec0728337130a 0x1c3c0418aad011e 0xdc0158aa507a6) (w 0x1c2035caab00ee 0x341e98c7107d2 0x3603b81d300d6 0x1c66d78003070d)))) (q (q (q (w 0x2c4a03bc7b91bc9 0x21a4789407180e2 0x23e37c8e588107 0x1c2c4b48a430629) (w 0x146405f40a58a52 0x3c4a05ac5291a5a 0x1c44e086610ace 0x148413c89b48173)) (q (w 0x113c08f40b98172 0x2484704800718aa 0x1c142968a9f19ea 0x1cbc25a81991356) (w 0x2c042fe80b9128a 0x33e03889c10a32 0xedc2268c551241 0x1c44e081991356))) (q (q (w 0x121447c8eca824f 0x14fc09380cf137e 0x26ac00b89b902fe 0x251403889c10332) (w 0x130a067c9b10172 0x20c3d5814185f6 0x14844da80cf138a 0x20e03889c1096a)) (q (w 0x49c2b98de7136d 0x12c05289c50a7e 0x219400189bf136a 0x26ac00b89b90106) (w 0x270439784b50332 0x20e05c894500e2 0x3cdc1e9803b1e25 0x194c2b9899f136e)))))) (q (q (q (q (q (w 0x26fc4da89c50096 0x26e44328003014a 0x25140cc89ab002e 0x20c71c85330172) (w 0x12d403889c10e5e 0x2314262404b9b4a 0x1cbc25a804b136a 0x12e04180711382)) (q (w 0xc041a48275028d 0xc5c4d489450c7e 0x64c173852302c6 0x3de40b4829f0b7e) (w 0x35142aa8b610f6a 0x66438289c5045e 0xc4e1872f096a 0x2704025807f136a))) (q (q (w 0x1bec15c408380e2 0xd7c0ff8b75137e 0x2ca44d48a33128a 0x26ac00b89b90306) (w 0x137c07c80831386 0xa8c490872f096a 0x66403f89b50a46 0x29602580711382)) (q (w 0x26d405285530989 0x1c44e0804b00fe 0x251451989a8814b 0x248415181ff1b06) (w 0x2c0c4df839f0a46 0x1e043a880a51c96 0x1fc4e189b50106 0x26e4382872f0096)))) (q (q (q (w 0x27040cc89ab002e 0x32409e404b80e2 0x33440a68813058e 0x1fbc293879306a6) (w 0x2f7457d8b7511e6 0x6644d589bb0112 0x5c4dc804b1366 0x1bf449080711382)) (q (w 0x360c4d4844f01ca 0x6644d589210306 0x5c4dc86530ea2 0x1e4a03fc0711382) (w 0x148c03f40838dfa 0xa344d4407f82aa 0x2054205814d089e 0x6644d589ad1376))) (q (q (w 0x26c4398864a8113 0x21741ce84ed1dfe 0x26cc0cc89ab0112 0x1f2c3c085770096) (w 0x26a2044c0711382 0x39410b844f04ae 0x161c0b7819b0112 0x148c22b84911242)) (q (w 0x1fc4df87cb098a 0x12c4d981991356 0x1fe0aa80711382 0x66403f85230545) (w 0x1fe3b480711382 0x32e43148dab136d 0x27040cc89ab1e6e 0x240c02589b300e2))))) (q (q (q (q (w 0x26fc1f38da88113 0x12c4d9819b0112 0x1c142bb822f0f6a 0x27044e285231242) (w 0x124c04440a580e2 0x2941c88587137e 0x1ed42918921098a 0x1c1403f89c5045e)) (q (w 0xb9403889c10aee 0xf6a03fc0711382 0x44410d40898096 0xd7c6c640a586ae) (w 0x110c47140b98d82 0x22bc0a7814d0732 0x23840fa88631036 0x2bec3b8844f11da))) (q (q (w 0x9d437d86291352 0x180c02e89b701be 0x26b44dd89bf0112 0x174c00b89b90e4a) (w 0x27143828577045e 0x5d402589b30172 0x1c44e081991356 0x192c6d440899386)) (q (w 0x271439587b50112 0x248415181750172 0x148429184571386 0x26ac03f8945098a) (w 0x26cc03889c10332 0x12c6ca407f8096 0x1fe03f8089936a 0x199a044c5210111)))) (q (q (q (w 0x1d4411189b50a46 0x66404489c3138a 0x131205cc0711382 0x127c20c8b5708e6) (w 0x134c1f080b90c12 0x214c4d882db0da2 0x364c44288fb09da 0x6644d589c51dfe)) (q (w 0x14cc00b89b90e4a 0x270411189b500fe 0x26cc4d4810900e2 0xe3c04489c30096) (w 0x22411189b500fe 0x1fa05cc0711382 0x270411189b5071e 0x1312064c08900e2))) (q (q (w 0x271468c89450ab6 0x2e4227832d0192 0x12c4d981991356 0x88c4da89c300fe) (w 0x2e603889c10112 0x12c4d9802b1b51 0x12841da40c98172 0x13b448183e11362)) (q (w 0x3bfc0848b81057a 0x26cc0cc89ab1352 0x218c11189b50096 0x26e44e2888911f6) (w 0x14cc03889c1002e 0x33e04489c300fe 0x1cc4088ced31b51 0x26cc06489bf019e))))))) (q (q (q (q (q (q (w 0x2e403889c10096 0x32439581108193 0x270402589b30172 0x88c4da857d00e2) (w 0x1fc03889c10112 0xd7c61b8ea28097 0x2e5c0238ad680e3 0x2261ac8a2a80ff)) (q (w 0x194c3648e8b0d85 0x1e0038f1c8173 0x12a064c2f90095 0x5ac4d840cf85fe) (w 0x49e2a689948223 0x1600280070c8d 0x29639481750149 0x29cc553819115b9))) (q (q (w 0xbbc02541519426 0x5960148bec82bb 0x12a0b4c2f30095 0x9fc0f1416b8c02) (w 0x63e0f5804a82db 0x6662aa8d590095 0x12a0cfc2f70095 0x6d611081af8f22)) (q (w 0x254c2b5808914d1 0x2cfc561885d1aaa 0x24bc66c82c3107a 0x14b429485190622) (w 0x6f40d782ab036a 0x2974393852114b2 0x12c17b89ed002e 0x3abc36f874c8113)))) (q (q (q (w 0x6d630587bf0e02 0xaac11083111e69 0x319c534879106b2 0x182c2908a590322) (w 0x296c29682f713da 0xbb40258089036a 0x6d67ec804a8113 0x2914279852114b1)) (q (w 0x2cb43c341c9836a 0x75e5a3881883ab 0x3f20ecc57f1c3d 0x29640c88a45046a) (w 0x6bc5d38a07013a 0x298c02581c914d2 0x13cc0258e1f0112 0x29a40d78ba703b2))) (q (q (w 0x224531804b0392 0x12a044c01714ba 0x183402540fd8bea 0x7667af841a8393) (w 0x12a0f1c6050095 0x73402541eb83da 0x34247dc841a839b 0x7a402541ed89ae)) (q (w 0x1af43658b9083d3 0x7de1ce8e2110ba 0x27f2104c00d1505 0x1bf41a14211833e) (w 0x886307804a842f 0x29da111c3370ee1 0x377a117c0df1182 0x8d62b28f970dca))))) (q (q (q (q (w 0x69c2fa844b1c0e 0x31c4c3828f1462 0x69e02586630f76 0x69c52c80171d99) (w 0x159c2b08e06834f 0x90e2948a42847f 0x9163918f2515ad 0x95e2ee85e7151d)) (q (w 0x99e0c8817912a9 0x243a13ac1911dd5 0x5e44b042798322 0xa3e0c1893a851b) (w 0x1bd43198bc31859 0x8fc61a8e068523 0x14744c3852f10fe 0xa662908a46852f))) (q (q (w 0xa7e25a84db0486 0xa8e53c800314ad 0x2fa152c4f509ee 0x2d8215cc55f0aca) (w 0x308c25a842b07fe 0xaf600b8d8f07be 0x25e2160c00311e1 0x22041df8769057a)) (q (w 0xefc7eb89f70006 0xb0e2768880857b 0xb1615e88a1079a 0x3a3a10ac2150095) (w 0xaf4450804b013a 0x27616283df080a 0xefc04e88250585 0x232a04ec2bd1142)))) (q (q (q (w 0xb0e04e82bd89ea 0x27dc3058d4b1a81 0x12d43828f81044e 0x12c3b483bf0e5e) (w 0xefc45082c3133a 0xb16305804a844f 0x89c4d082cd9602 0xefc161899d13ee)) (q (w 0x27446584e91142 0xfa4294843c813b 0x232c24f85150832 0x183458d8a3b09ea) (w 0x12c478809d13ee 0x25f44ce4227911e 0x12c44789f7044e 0x13a429088ca844f))) (q (q (w 0x89e44782271142 0x10cc44784e9135d 0xb347e54227844e 0x223c29088cb13ee) (w 0x3f7a113c2271142 0x127c04b42c38e6a 0x50e2188142812f 0xfda137c7b504dd)) (q (w 0x119c07442d18ace 0x8fe2ab823e81d3 0x26020c6c18d04f1 0x5c7484279802e) (w 0xb8e38e8ad685af 0x3312173c73505e1 0xac80542e98006 0xbbe015898c85d7)))))) (q (q (q (q (q (w 0x1fa178c7350719 0x20945a8407f8e3a 0xbde39188b485e7 0x2b0211bc6f7046d) (w 0x1c5c78142f98e4e 0xc0638b89dc85ff 0xeea0d4c6d50351 0x1bfc0e543058e3a)) (q (w 0x9de19682768397 0x64a189c6bf0ce1 0x1c8c62c41938e8a 0xc5e3918ad4862b) (w 0x129a01ac77d0069 0x1bf429e43278e2e 0x976393825c866b 0x12fa19cc0030ad9))) (q (q (w 0xa4c025433b8baa 0xa6e14d804a8527 0x12a19ec5ef0095 0x17ec02543438c0e) (w 0xa7614e804a8693 0x12a145c28b0095 0x80402542898512 0x1d603a804a8403)) (q (w 0x12a037c06f0095 0x84c025406d80da 0x816102804a8427 0x12a0f3c1e70095) (w 0x1cc02541cf839e 0x80e101804a80e7 0xa9a025c20b0095 0x1bf42f441ed83da)))) (q (q (q (w 0x51e21881468417 0x16a2050c6fb0141 0x232a153c437039a 0x5ac153437d89d2) (w 0x1e741e085c6854f 0x22541e289f70cc6 0x3fc429180f68703 0xc44084f71476)) (q (w 0xf0464f4385813a 0x33e44a1894f1176 0xe1e1138b75201e 0x1ecc0c8832d112a) (w 0x13fc397864b111a 0x13d42798a3b1102 0x27dc27383851196 0x89e25a82270dfa))) (q (q (w 0xe064fb80fd0701 0x1cd42aa84011efd 0x22821c2c003096a 0xb143a6438d89de) (w 0x1c146bb87cb0dc2 0x27dc07b84ef1476 0x148c11388a1013a 0x3de11c836e813b)) (q (w 0xdf211cc7330701 0x6bc11388a1013a 0x326c7b5409d9476 0xaf4160809c844f) (w 0x8e444a42bd813a 0x27415e838c8473 0xb0627b8a54857b 0x285c5038b1b1409))))) (q (q (q (q (w 0xdea1b7c26509fe 0xa2c115437d8cba 0x11ec1c943818526 0xe3e1968e54871b) (w 0x3b121c8c7ed1e95 0x32ac09843939bba 0x22c412a8f0d00c6 0x9dc61f8bb91012)) (q (w 0xb1c36586c50b16 0x49a1cfc6ff065a 0x1c1472541278aa6 0x169a1d6c2c50757) (w 0xd121d8c63907b2 0xaf21a2c7170df2 0x10fc7708a7f160a 0x212c2a18ac70c2a))) (q (q (w 0x7741fa8b970eee 0x1a0c2e48e850b8e 0x364328865b0cb2 0x1d445268a1b0d02) (w 0x174c39c836b14aa 0xc942d643b38b1e 0x1fc01c810b04a2 0x1fc456382e3172e)) (q (w 0x2c7447d88f310a6 0x2cdc2f0858f0766 0x292c39c83450ba6 0x1be4155836b1f4a) (w 0x286c34087170f02 0xe652a8751149a 0xe6c03fc1691409 0x1fa051c0a30d16)))) (q (q (q (w 0x28a085ca55065a 0x28e38b8b1d168a 0x28c03fc35f00fd 0x2b7c03f8b1c8147) (w 0x194408580a311c2 0x2cdc0c7858f0b92 0x295434087170ba6 0xe601c89eb0e7a)) (q (w 0x1fe38b86f916d1 0x13d4051c523148d 0x1fc19b810b925a 0x3a5a01cca550072) (w 0x2b7c44485430a92 0x2344183836d06ca 0x292c3a086531f4a 0x1c5c37c80391c6a))) (q (q (w 0x29545268a1b0d02 0x144c05f4039948a 0xdac43d845a80ff 0x2b1c7d28889126e) (w 0x1d044688adf11a6 0x1372128c7510e2e 0x3e429986c7185e 0xdac17183270f0e)) (q (w 0x2b7c45788db10a6 0x1c5c37c874111a2 0x13dc01c42e38ca6 0x13dc14c403989de) (w 0x283201cc03909ea 0x1cf426f432782b6 0xb8c42489ef0a66 0x12d46608a6d0bb6))))))))) (q (q (q (q (q (q (q (q (w 0x14cc39e829e868b 0x176c171884913de 0xd96576868101b2 0xdb6265895b135d) (w 0xdac4f7859713a2 0xfbc67585330f12 0x12d41a2836514da 0x36401c84f70e16)) (q (w 0xd1657687170d02 0x3b74535862905fd 0x14cc58c86511966 0xd9638b868119d6) (w 0xd9453685db04a1 0x1be4266834514ee 0xe657680391446 0x11a44438d370579))) (q (q (w 0x32cc2f6858f0cee 0x34da1a2c3ef0e72 0x4741b2c2bd0392 0x2ae453b439b980e) (w 0x14cc07289310a5a 0x12f40bb84db0262 0x1b403a811f121e 0x23ec0e4842100be)) (q (w 0x38b44288853101a 0x47e4f780f912aa 0x47c08a811906c9 0xabc16441198736) (w 0x14b453b411f81c2 0xcb41b2c93102ef 0x13d40bb43b38656 0xede11f8954876b)))) (q (q (q (w 0x29b412e8fb50675 0x38b44aa823f19d6 0x26bc22b826d14f2 0x236442988af15be) (w 0x1be43a088db11a2 0x13bc52c852914de 0x1c7427a84f7148e 0xaf41ea836c84bb)) (q (w 0x1cf41b98c07053e 0x24c4191825d13de 0x261c53b870b076a 0x296425a84f7148e) (w 0x3b7453981bf09de 0x29e212ec4f50b26 0x3b74136862905fe 0x225c387900314d6))) (q (q (w 0xeda14fc681096a 0x29b456f8ca10072 0xc1c3a0865311a2 0x9b453c87170ea2) (w 0x29bc51186f90856 0x1a043148517096a 0x13bc52c84f7148e 0xb8c536403989ea)) (q (w 0x29e41a289ef12aa 0xaf4136894105a2 0xe453580310a2e 0x13dc523829f0d02) (w 0x1be427a84ef14b2 0xf4c38789ce8073 0x174c2ed8edd14da 0x13dc52386810072))))) (q (q (q (q (w 0x381a01cc76909ea 0x106424b848d0a0a 0xcee05e8e06853f 0x271c1b6ca7904da) (w 0x3e6411f89ef12aa 0x14cc14f83d5079a 0x2c9c6608ca107de 0x296425a89870ba6)) (q (w 0x13dc523802b09de 0x4ec1b643b589ea 0x3e6411f89ef12aa 0x33044c383d5079a) (w 0x12d4650853307de 0x17cc65083ef053e 0x1cc0ec436d896a 0x27bc1178930876f))) (q (q (w 0x3e0c39e88970996 0xedc28c850509b6 0x12d427b8a4708fe 0x8be27a84ef14b2) (w 0xede23f81e51195 0x1bdc1db83b506cd 0x27bc1b9802b14d6 0x296425a84f7148e)) (q (w 0xeee38b84ef09ea 0x143c37884c91f3d 0x164415d887f0a1a 0x165c26f88cb1b2e) (w 0x261c1ea83cd1f32 0xef625a83730e7a 0x21fc703848d0831 0xefe4c385290a32)))) (q (q (q (w 0xefc53b83bb14f1 0x72401589ef077a 0x13bc52c84f7148e 0xd8c6a443bb89ea) (w 0x38e5378a2301c6 0x38c62e84b11ab9 0x21d4716829106fa 0x13bc3a88e4719e6)) (q (w 0x2b1c27a8a6f1446 0x22bc28380230382 0x162c42982ab11a2 0x234c45288db0fe2) (w 0x13dc38e86f70e82 0x38e2958e068047 0xefe136837d8a36 0x13dc52384ef14b2))) (q (q (w 0xf0e1ab88788783 0x3a021e2c2c51a95 0x159426e43c981be 0x1f244c3887f1c0e) (w 0xf662ca890e879f 0x38a1edc0cf1411 0xf9e00b82e708aa 0x352071c56501c5)) (q (w 0x1ecc63043eb81e2 0xbd45048ce714e6 0x17642c58cf5000e 0x291c00b8a6d0b26) (w 0x99c04f42f58e0a 0x27444f7872707b6 0xbd453581b107ba 0x11bc07c8a6d12aa)))))) (q (q (q (q (q (w 0x5c33084b505ae 0x27e3828bed078e 0x282467383c514e5 0x29ac2ec858b019e) (w 0x27c08a82c307ba 0x38e41f58bed078e 0x29b4395898701c6 0x1c1400b82e7148e)) (q (w 0x29d40d783e7096a 0x27c29681f2813f 0x38e1e08a75077e 0x43a0d8c1b503e5) (w 0x7046a488130272 0x1d4c1aa8b89108a 0xe3c229884b061a 0x3c9c15580b70696))) (q (q (w 0x27bc0dd832d04ee 0x88474a819f1412 0x29b45378a230c52 0x1c147068a73002e) (w 0xec1ec410f8dfa 0x282419685170816 0x29ac76983d30f6e 0x3c4076809d021e)) (q (w 0x1cac0a480df01e6 0x29d43828e0d14e6 0x3b6036841e8077 0x1cc1c940f187da) (w 0x132c25c80f1013a 0x1f945c489ee81e3 0x39c097819f073a 0x43c0dd832d01c2)))) (q (q (q (w 0x29bc511803d035e 0x3f8445688630292 0x3a5450480f1078e 0x29b428d8e070b22) (w 0x38345398629002e 0xbbc53586fb0e0a 0x6c401d87690a56 0x29642768a4714ea)) (q (w 0x30ea01ec3c101c6 0x13040fa876b03f2 0x22a4474803d013a 0x3c41e383d51fc2) (w 0x29b43958e951412 0x5c2c8851b1c0e 0xbbc53586290df6 0x29cc01d87690a56))) (q (q (w 0x291c0d887051c1a 0x29d40718a5909da 0x13b452382210782 0xf0453a80e314b2) (w 0x284417d89ae8077 0x12d419b832b14ee 0x27637c8346807b 0x532071c4b50281)) (q (w 0x15ba078c17511c6 0x220a087c3f303d6 0x4e619e858f039e 0x3a0409c849b0a01) (w 0x12d42ed8edd14da 0xfbc1ba41418d02 0x5a44f741498692 0xf40a0896b02eb))))) (q (q (q (q (w 0x29d4498803d81ca 0x106a0d8ca47019e 0x381c29483cd015e 0x242a0f5c26d017a) (w 0x7e466783ef0b22 0x2cd42438027135e 0x10c404a81eb07e2 0x9b425a8735130e)) (q (w 0x2540d88a08812b 0xc144aa41b1948e 0x29dc4f7834d06fe 0x1d8428c8a2f0f46) (w 0x7242b88e070abe 0x2540d88a73182e 0x33c53a87351262 0x6c6523826d1412))) (q (q (w 0x4c407c8451079d 0x19441bd88b7101e 0xf8420986b50d66 0x1d4487818100be) (w 0x291c0158a6b0392 0x24c4072871909ee 0x3d1c14f41eb8076 0x12d439a80bd09b6)) (q (w 0xeda14fc1c904da 0x2c9c14f840f03d6 0x69c14d802b14da 0x291c0368a73182e) (w 0x69e0678a7509ee 0x9b41e6840f0675 0x7ac01e83b683d7 0x291c0d8806d034e)))) (q (q (q (w 0x24c40678a7509ee 0x385a01eca090076 0x15a470380050936 0x1cd46cb8661157e) (w 0x5c1738705096a 0x385c16583fe800b 0x1fd46f841a78856 0x69c703856508de)) (q (w 0x5c1738705096a 0x6c40cf80048363 0x291c27b8a75035e 0xaac1c840058076) (w 0x29dc0cf86fd13de 0x38347ed887314e6 0x1cfc382822109f2 0x10140c184cd14de))) (q (q (w 0xf419580e5000a 0x29ca0d8c03b1262 0x1401d83b50282 0x23a14fc1b114ea) (w 0xd9c36286bf16d6 0xf419580e5053e 0x29d437c803b1262 0x26bc53b403d8362)) (q (w 0xf6002826d007a 0x25403681eb076d 0x16002803b007a 0x2be201ec0290935) (w 0x784034801d0036 0x217416e8131030e 0x2cfc3fc8ac3101a 0xe3c1c8883d108a))))))) (q (q (q (q (q (q (w 0x60c4f781090556 0x88474a8a09033e 0x1c9453783370dfa 0x3834539801714da) (w 0x760728a470e0a 0x296400e81b514ed 0x13b453a81af148e 0x24c40028a5909de)) (q (w 0x6bc53a40058076 0xee1ed8a74803b 0x14cc11f813b12a9 0x137408a88ca811f) (w 0x32450440959642 0x2b7c75d8c8a8363 0xdac46d88d110a6 0x1ae46708e2a836b))) (q (q (w 0xdac08081b50e82 0x316c2858f46836b 0xedc1f4848703f2 0x261c59080951196) (w 0x1bd43a141eb88fe 0x14cc11f852914ee 0x1c7c0da895503d6 0x13dc52384ef14b2)) (q (w 0x176c0028a790ca6 0xb0e1de83b6853f 0x1346fe8f6503d9 0x12d400283b704d2) (w 0x7b667583ef1982 0x23444298adf062d 0x3b744aa82cf11b6 0xf341e9823f14d6)))) (q (q (q (w 0x29d438b868103da 0x3e40028a79002e 0x7b667585331982 0x125c246823f1bf9) (w 0xfbc67587390232 0x6c40028a791982 0x400c1dd89308233 0x26f458c4269800a)) (q (w 0x39447f5853312aa 0x13ec13488cb022e 0x1cf416a8a23086a 0x162c11b84b506e6) (w 0x2b1c14888d115be 0x29b459382cf11a6 0x1c5c0158a6b0ea2 0x3822134c00514f2))) (q (q (w 0x381c43f848d0736 0x29d2148c73d130e 0x101434084ff164a 0x10641f0802285df) (w 0x14a41e6849714ee 0x1453c81c914d6 0x160c4aa42f58056 0x23c167809511b6)) (q (w 0xbee0028a790e2e 0x3e465888ab0261 0x400431380e50302 0x14b435986b51262) (w 0x243c17d8a770f8e 0x34dc1e3805f00ea 0x21fc24684190842 0x29ac37f89871c0e))))) (q (q (q (q (w 0x27bc17a829b0392 0x29b40158b2705de 0x1a0427f8a750232 0xc360d88a09080a) (w 0xf8417d83d5045d 0xc3428c8a770046 0x2c9c17789ef05ea 0x29ac53a811914da)) (q (w 0x29e4340802b09fe 0x10140d88a09000a 0x1fc473189308047 0x23c4aa88db027e) (w 0x288c2ed82510e82 0x29cc38b86f9099a 0x14cc11f80b0811f 0x23e0478a6d19d6))) (q (q (w 0x29ac76e86290601 0x45c01c83451262 0x1453c8cc107de 0x46c7f540b194e6) (w 0x29b42ed825112aa 0x23c4f7873d0162 0x13340028a791446 0x23e37c842f14e6)) (q (w 0x23e047851914ed 0x23c058c0cf14e9 0x46601181b11412 0xe601c83e90a2d) (w 0xe4498814106cd 0x29e438b8a730dfa 0x5060588039800a 0xef44e880730835)))) (q (q (q (w 0x214c56f831713de 0x3b743a088db11a2 0x1453c87170df2 0xf420d422f81f2) (w 0x8bc74083d30a5a 0x136c4aa853308ce 0xf625a8d2d1c12 0x107c12e834314d5)) (q (w 0x394014896b0592 0x4fc1ea893117da 0x236c11f80950fe2 0xaac171874112aa) (w 0x1cf453689ef0bb6 0x1be438b803d0e72 0x381c43f83db14ea 0x50453b870b0a52))) (q (q (w 0x261c0118a730232 0x6c4504800514f2 0x296427780b08047 0x2322011ca090046) (w 0x1c7c4578adf0172 0x291c27b803a8053 0x21fc79f40238046 0x87a01dc9871c0e)) (q (w 0x25656f8d89198e 0x7652384f70039 0x724058c5190075 0x2964294829f14e6) (w 0x6bc53a801d09de 0xdcc01382c28173 0x17cc0584119896a 0x2e453681ed14e6)))))) (q (q (q (q (q (w 0x296408c89ef0a52 0x740d78a7509de 0x1bd41988b748163 0x24c413a80b114ee) (w 0x296408c89ef06b2 0x740d78a7509de 0x2c6011800514f2 0x7b42338ced14e5)) (q (w 0x4644f784b51942 0x2c41be84ef14b2 0x2e600e81af14ea 0xa7c53981c90075) (w 0x146c29580b914da 0x296408c89ef0162 0x740d78a7509de 0x6cc3668bae8077))) (q (q (w 0x216c07c812b15be 0xd64391839d1c42 0xaac011800514f2 0x21cc27c40b18076) (w 0x2c6c53985391a02 0x29bc058832d14ee 0x1453c84cd080a 0x29b401d82ab0046)) (q (w 0xa5a05cca75002e 0x50616a81fb04e6 0x8541448679052d 0xb2459081bd0282) (w 0x2f3c6c486b90a66 0xe3c53b8b1b14e6 0x212c4298b3f11f6 0x63413a8ad70442)))) (q (q (q (w 0x2e4096812f04ce 0x1c8c53a801714da 0x8c0028a7906b2 0x5da05cc03b0556) (w 0x29e409682750caa 0x2e401d8023000a 0x6c610d8f288283 0x261c12184dd01f2)) (q (w 0x1453c83590e46 0x7b60a0803b0046 0x8fc4aa81010361 0xd64391852903da) (w 0xec011800514f2 0xed451041ed8282 0x7b453b8039065a 0xd6405c86f90282))) (q (q (w 0xec0028a790e46 0x15c414840b98046 0xed41b682690392 0x27bc01d84b50072) (w 0x2e404c41418172 0x29dc0a08a7503db 0x14a428c82908283 0x7ee05c89ef096a)) (q (w 0x29d2117c11b12a9 0xf47034251833e 0x29d4047852910fe 0x261c0a081fb03da) (w 0x2e44f7873d0076 0x29642778250807b 0x29da05cc03d011f 0xd64390824d0362))))) (q (q (q (q (w 0x8c05c89ef0212 0xf452c800514f2 0xe3c0bb41418076 0x2cfc0a0812f04ea) (w 0x2e44f78f5b1096 0x1453c803d14b2 0x1d2201ec0230076 0x85c058884b025a)) (q (w 0xb3453b8751065a 0x8c01d800514f2 0x13dc53a84ed14b2 0x94205cc03d148e) (w 0x27bc01e8a4709ee 0x361205cc0b9025b 0x10240984141896a 0x216c42f821f1016))) (q (q (w 0x46c4aa835f108e 0x39419580b113de 0xec53c893104ea 0x8c00284ed14b2) (w 0x29b405c8a730bba 0x291c27b8a75002e 0x27ba058c0f9007a 0xcb406281ff045e)) (q (w 0x504058852d14ee 0x8c01d800514f2 0x29b42768a590e5e 0x291c27b8a75002e) (w 0x2c605c8a73007a 0x47402c878b13dd 0x296425a872f0076 0x29cc329802309da)))) (q (q (q (w 0x29b40028a790172 0x291c27b8a75002e 0x29da02cc0b1007a 0x29e401d80c50986) (w 0x2e45398023000a 0x12d4704801714da 0x13dc53a872f00b2 0xf452384ed14b2)) (q (w 0x1446cb403b825a 0x1f5c109874c807b 0x1cbc01d8023072a 0x86a028c0050d02) (w 0x9d400e89ef06b2 0x34b470480f90236 0x14429684c31262 0x1cbc25a80230d02))) (q (q (w 0x5c536871f0e0a 0x592028c00514f2 0x2d7404c402d805a 0x1453c88cb03ca) (w 0x24c4382803b005a 0x13401e40598046 0x14ac02c8a76807b 0x3fac43f8b1b081e)) (q (w 0x29cc08a82791b2e 0xf4465898700a2 0xec382802d0e5e 0x3540668e02809b) (w 0x1c1439784b517da 0x9e42078d9680a3 0x3f8c1b240598e5e 0x5c536871f0436)))))))) (q (q (q (q (w 0x3e453c895506be 0x45c4f7802304ce 0x14026805100b2 0x1cbc01e88cb130e) (w 0x6bc01d8705005a 0x13602582d2807b 0x29dc76e8035135d 0x25541338b75143a)) (q (w 0x1453c8359130e 0xc7453586f70046 0xd411f81ea806b 0xf3407781f9009a) (w 0xedc4658417082a 0xec23f8431004e 0x4ac710403594ea 0xecc1558359044a))) (q (q (w 0x1c5c01d8075031a 0x1be4011800514f2 0xd601e8a75006a 0x130a026c3b30045) (w 0x29dc4e880519c12 0xac3878039005a 0x46439e84b50076 0xd341018dcc8073)) (q (w 0xaec6608b271442 0x1d4465818d022e 0x1be401c804d00e6 0x8c01a89ef0232) (w 0xf453a87170076 0x291a01ac00514f2 0xf453a803509ee 0x13dc0368a46806b)))) (q (q (q (w 0xec01e8a75006a 0xec03a8c00806b 0x6ba01cc03514b2 0x13bc0848a75049a) (w 0xd452c8721031a 0x8c0028a790072 0x24c410d81ae8077 0x29d40c681090a5a)) (q (w 0xd6401d8a7709de 0xd452c87210046 0x8e01c800514f2 0x8c4f78035011d) (w 0xe640383708047 0x166201dc3250559 0xf637e8635037e 0xff2026c4651f19))) (w 0x18f458f833f0892 0x2cc3fb0eb6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,15101255881),(2,17114595424),(3,100066162565253),(5,119860593524869),(6,136354811420792),(8,119860593524871),(10,119860593524883),(11,2040039),(14,123158724870196),(15,1315106069726666765),(17,1835104),(19,1031442525657808948),(20,562187348275293266236191923118097965006898),(21,16175112393),(22,134154848116869),(23,7674566192526900969608),(24,125907571548307),(26,15034146912),(27,1117018615159128116),(28,311992928795602617047980539934),(29,11363757363134139375636),(30,107599010100150317097590829),(31,127943905626919233609600886658443953069989723008269059461967167508),(32,131954818023511),(34,57730487923069800329682964),(37,1351817),(38,9445818463005751959728),(39,4612235516959246426141),(40,9335160518761191719062),(41,4686036011203080757277),(42,126457260597391),(43,123709420126236),(44,633902378470275652668515172404),(45,136354542321692),(46,9408920465210988462200),(53,1135043460908785784),(54,13490004103),(55,9731907717),(56,314473646569839811512787795999),(57,13490004101),(58,13490069641),(59,1148550411231813822),(63,131956496515276),(64,1148535560240545856),(65,1391682112234946613),(67,37783285587324972227100694),(68,139104932773974),(69,515044717463179285298995593348),(70,107598678058756990325628973),(72,14020088513050473963580),(73,14352044306644888641580),(74,1022603457747123634779745738814),(75,123709689569481),(76,136904230830134),(78,37783396506504934082387988),(79,631417127814443117372970565728),(80,69288544861295685584007325708196347933),(81,109961699655752),(82,3210026233041367851037),(85,1135037413527748797),(86,136349978919008),(87,1135030266031120540),(89,563009330606391325),(90,76473634969691682562973855),(91,37783433354932895636430868),(94,140202431144134),(95,131956026753228),(96,1153061707843297487),(98,38388006967746290789048373),(99,1153061708313092311),(100,1581108),(101,129660504112334830194294803),(103,2040001),(104,314474553374993101359086895205),(105,123708480487452),(106,9187478466033005797508),(108,1966243),(109,123707943551004),(110,77078097897519442973646900),(113,1153061709319897303),(116,136354408833144),(117,968361341596360756),(118,1044945627757707399),(119,10000425012),(120,3166850110876437549467120197369369862517006356),(121,10537312308),(122,10000310324),(123,284377893881886573043762910845767015357435314295783444),(125,1787965338030366724),(126,16175145191),(127,14352044306644888551455),(130,1787965339640979460),(133,109959283539996),(134,7932964730244871258176),(135,1071984270166794375),(136,136904298790984),(137,14362935417),(143,1387172460461588499),(144,963857191810539654),(145,109964048670784),(146,38388006967725399397015572),(147,9150598493086072537208),(154,1491011),(156,15504023685),(157,38388007003775639509983263),(159,8855437072708851196061),(161,103365100068916),(162,309520072839564478126647050257),(163,42540468488704678120736745594020855860),(164,8523364146486898344072),(168,792357796324725164831194652720),(169,1387177408263913501),(171,84627131806909561951125512),(173,1040455223410688064),(174,1499188),(176,9445881507353758130336),(179,21104030014092485154350856367310962754),(180,1581239),(181,16175145189),(182,2292174749961798894652036592533543),(185,594281345004065825439253545012),(186,123158255108150),(190,3568263527607189246879915393821370851401130001),(195,11806479219254303629329),(196,2576145823432560001039066879672337),(197,37782510824075525559132180),(199,15503646887),(201,631424987086797864001720606854),(202,311992928758686608703401328670),(203,869283245211238428),(204,9408924972110761877666),(207,2039991),(211,604184260154449274174459576373),(212,77380661398322226495414472),(213,419247152002633912475140212974032112369668),(214,224307217989731),(215,2039860),(217,136904097587350),(218,38387859416315550157430815),(219,16644751560),(220,115457101795697490986917919),(221,4612194981816908029997),(225,1315079681447600132),(226,1315106069726666756),(227,38388006967746293205024828),(228,16175145161),(229,34156213151735781605679149),(230,15369281588),(231,15369281669),(232,96722920826060015942467638),(233,136353804124257),(234,2576168112700828914875934930763838),(235,33615797800456339924670013967238978609165938049068),(236,72845824317529935047622789),(237,17047003262),(241,16712016101),(243,12282355879),(244,15503581351),(247,4686036004053637832735),(248,21104030021522241120936937458296750145),(249,138555176222816),(250,37783101291044111588532277),(251,2535593386949125638319018499899414),(252,12013690932),(254,4612240020559544885277),(255,38388006967746290789089311),(256,1450151),(258,1908903),(259,1445724207647785011),(260,136352931709028),(261,1391682112234987573),(262,139654150996065),(263,1108007568553533587),(264,138555176222774),(265,1908873),(266,1044931881714614408),(267,1878069772278005813),(269,292173496603562474858977927190),(272,16712016073),(273,1711436585125715997),(274,314471831225602389870454767636),(275,63473212966842433723160133025906655248),(276,3456759802610970293228846919682433648594952196),(277,102266259734690),(278,1711436585461194781),(280,275381894428727563850984708452245631397117784807104556),(282,77077913376038259464462529),(283,1032480380771010924905849700397),(284,1040411787265081470),(285,124830408950359633001488454),(286,1207024624592855044),(288,77380144830929270763659426),(289,1139528916715233442),(290,38387896201690914952224790),(291,309519165776233357734404456468),(293,38388006967746290117943327),(295,85771571175457),(297,7646760605861822893731833157378080),(299,1117019159009239113),(300,139652339056761),(304,11363739315200122454036),(305,108203214755541699262930991),(306,131948912115776),(309,999917328065093779),(310,140202162643145),(311,1148554810285105371),(312,13909417049207180025878),(315,15385147566805177770004),(318,77078319244940828349309135),(322,1878069767647240212),(325,16174686383),(326,1116979577060073505),(327,1116978477548445729),(329,16174686381),(330,9408956492909435781240),(332,139101643472968),(333,16174817457),(334,16174686353),(336,4279937393164946939933),(337,1144032511308595272),(338,139652406165625),(339,1085493419445878836),(345,279805884750276584673319968799),(346,9445881510652964200638),(347,12550823988),(348,1148549861341847756),(350,9798992004),(351,837769598262722613),(352,138551887888505),(354,16712081641),(357,85771907293237),(358,139104932995287),(359,1693419988264484965),(360,118211392823431),(363,1121518367436030152),(364,77078356084376432981581986),(367,2810177),(368,633898146455049152787792527496),(370,16711950460),(371,1148544363515273416),(372,9076834035889151336582),(373,9298280545261885071561),(374,136903559659584),(376,77380661380299578292846751),(377,76473118411319672397496521),(379,13245334262553636167702),(380,113945095885355379520225302),(382,13134644792563942072388),(383,4686036011203886415976),(384,38388007003777839204311069),(385,139103723774005),(386,37783396254276416444817437),(387,2576175541247758991868556340953154),(388,11437512783995016241174),(391,1270082716897075218),(392,963856087936049173),(393,7261734061884462672133291944763462),(394,14094708658023879335967),(396,4685968444011242233887),(397,1085494519158644788),(403,1013428126544085056),(410,933476915768205935775851126804),(412,631424684670853003259468333188),(416,140202162446495),(417,15638241481),(420,15638257865),(421,35062058781549237465686036),(424,138555176222784),(435,37783396506511534104944669),(439,9187037056639573753920),(441,968389382095954055),(448,132503634845858),(450,77077507516134642892816518),(451,334873576312257703424252493143263655985184),(452,1148522920622260386),(454,12987016787981033013279),(455,11363757335096324431892),(459,108505778346419773397311553),(460,7261894955399589720474234959290400),(463,28135300462214386229782490319611274109648107733012),(464,11806488200064608370720),(466,32702415028987521927355516848328005818250493804588),(467,100615985537171),(469,1121528813937500375),(470,136905372737751),(471,1153045214363517088),(472,1085495068914720932),(476,13208440776058102145091),(481,287221736372633977464543240212),(484,125908511432725),(485,1459208065542299652),(488,886400735498763035597200941135),(491,9408924972110761762992),(495,1026932878649892996),(497,108203214796074095909396553),(501,9187478466033005863061),(508,117661166739542),(511,1035941177416278150),(517,1878069768117198868),(520,77077913371531360362569890),(531,968384434159239325),(532,15053020595190753755202),(536,2007092),(537,932334193106534532),(539,16443547700),(544,125357748543540),(547,77380144830940816575168676),(553,37783101291044111051563044),(554,1148554808607236246),(561,572025880273813564),(575,118210989957172),(579,896305396288897076),(580,126035128889807458127020068),(586,131956429471856),(596,604183655691516924669258137653),(601,109964048392256),(609,16980508878),(618,314468810017930061362114166815),(620,126035128867289459990233148),(622,122060220711062),(625,1148536115969646727),(627,80273342496881),(629,4685909879624235917343),(632,9445881522748598837463),(639,136902150586440),(643,886458763716739102561779728391),(651,16107815069),(658,572025875709968413),(669,34896808379662800849669149034555489482536300724228),(680,123709420437590),(689,9445881518898898518175),(697,314470925933374897526839713823),(700,11363649248705133256724),(708,623986464858357913336641560662),(710,9187491976835109216406),(712,15436906723),(717,139654620758113),(720,136354542354552),(723,1062977070777794724),(725,15100510328),(736,109964048474176),(737,37783396461468940560269372),(738,4612194981816908152892),(743,279807698323392388059114111008),(760,1265580218794811412),(781,1044961022799585444),(784,13577312605488242360365),(785,2150113698883855842732078723547140),(786,11806479210458210877493),(800,77380144830927622167199917),(806,1135039063399170220),(807,1135037413527748780),(811,108203030288100962167349295),(816,136904097587398),(829,1080995317645164718),(831,1144045712428351662),(839,7896071240446439505981),(846,14093884496544365289527),(854,1144038008866381845),(861,1387154319325175837),(873,9445881507353287975057),(909,126458199482487),(925,136354543026296),(947,1144052860663316666),(952,208915598770236),(965,4990005140191114650248081272397877),(969,1391682112235405372),(978,1153061708313116862),(983,9408979023553701355727),(1005,21763099804354644795244548),(1006,1396185707164516383),(1007,1751958533056086060),(1008,1787965337157812228),(1009,9187541525778134745284),(1010,1823994134176776196),(1011,1842008532686258180),(1015,3514653),(1016,3547445),(1019,3252489),(1023,3318029),(1025,292173496529775496914872295446),(1030,3514649),(1033,3318043),(1036,262470492037476332793191841836),(1037,3547421),(1039,3547423),(1041,3252517),(1043,3252519),(1045,14352044320389790793794),(1047,1783483730447679532),(1048,38387564200851427920691238),(1049,1819512527466643500),(1050,1842030525603495980),(1051,131951932645510),(1055,9445818464106941358256),(1056,38388006967746293205024816),(1059,1441221704109490207),(1060,14093884496544566927454),(1065,3547447),(1073,3547457),(1076,1148557009375387855),(1078,1787978535861379090),(1082,126035018231867610875183154),(1083,1391629878520086536),(1085,7181353014),(1087,8043748802220925706402),(1092,14093884498193834369118),(1101,3514721),(1106,3416421),(1107,3449189),(1108,3481957),(1111,3383655),(1118,33854018585804027250196524),(1121,3481969),(1123,4686035998005652791327),(1138,299617157098853693286259228704),(1146,9445881510652964102334),(1157,9076897086833690034323),(1173,1134992872366907445),(1179,13909408048608418078797),(1187,314471832037259129113675030548),(1190,77380661380308926490812592),(1205,4464580473187998277652),(1207,77078208559972786263220425),(1209,114861087508177387602190381),(1217,1441214007528095761),(1218,1711437685778194461),(1220,1117003217701371920),(1224,37783433390982034291671069),(1226,1117012568181407864),(1229,633902378470248625024578281678),(1251,4686035996356385349663),(1256,1080982120351064196),(1257,138554371768492),(1261,9408695262138332397718),(1263,8301904128510815764552),(1275,131951194325124),(1296,299617157098853693286393544736),(1299,8560329695528098078856),(1305,123709488029855),(1307,1144014365272825887),(1309,1116972980930379896),(1311,9150490364358582894712),(1355,633901471333153050184327495884),(1357,633902378027486230457500319903),(1359,73752887693690172526362772),(1369,11806208974138932191261),(1377,3383607),(1378,14093884498192760234015),(1379,3416445),(1381,1144045712428294318),(1382,14093884498193834369086),(1387,11437512784544503603222),(1391,3383679),(1393,38388006981248293578178591),(1400,1387177408264028189),(1402,896314743211597958),(1403,9150310206077084893214),(1405,4612208498110932295712),(1406,9408947493956987871391),(1407,38388006895676051696123935),(1409,140754200477928),(1411,1148557009912512744),(1420,14093884498194169970782),(1421,1139547611097391305),(1422,14093884498194169970750),(1424,999917328266420359),(1428,38388006751549868503990294),(1431,126458199482470),(1436,139654620700759),(1439,3416373),(1440,9076766473647195152519),(1447,38387564200849226951163935),(1449,140754200363223),(1450,72846562326919316090921136),(1454,4686035980413466746909),(1456,9408960997608574828742),(1458,125908510998661),(1459,563017027187785757),(1461,1391681012522451004),(1462,37783433390961692521037844),(1467,9408979023553500029150),(1472,11806488226453558583313),(1473,9445881522749001547998),(1474,1720444884026351671),(1477,136902083084340),(1479,11363716799950899028004),(1482,1153061706769506511),(1488,1711437685778710588),(1489,77380661380308926557970608),(1490,1153058410315186405),(1492,8855464076159572877366),(1495,287221736446443471758726266900),(1496,633898146676441616215547707565),(1500,37783433354935644281241632),(1503,8855464086055177527368),(1504,74357940935341591244529842),(1505,14020088513050675093573),(1508,9482747975546707083364),(1510,136354877857879),(1513,105563586043937),(1514,2576153250165031468994611160285204),(1515,9408947493956786569375),(1518,1927609364018274324),(1523,7084252354570109820981),(1526,134154848600212),(1527,623995533130310267332200243396),(1529,135254830145686),(1530,14020088513050473570349),(1532,1040455223410835663),(1534,1441220604597764125),(1539,118210789040275),(1540,9150553435095270719608),(1543,1085494519158989007),(1544,767600205018338591858888204310),(1548,9445746393866707402911),(1549,9445818456958974943392),(1560,7379517371482253041727),(1561,1324087980348203017),(1564,8892371098750474584199),(1566,16644636759),(1567,309521886338974364513270726688),(1569,9298059818841827450941),(1575,11437553347727475490847),(1577,123314603042287727034376258),(1578,4685909879623765975069),(1587,140204713124072),(1591,1148536116574019785),(1592,139104865599608),(1593,9408979024651467956344),(1594,9150589481488032718968),(1595,9335169512214403211384),(1597,136353804632183),(1598,13872496543863466238055),(1600,9408979023552426025150),(1601,1711436585125814325),(1603,7727890247903465320234632484626505),(1606,13023973324872827199510),(1608,609136020754357694537387278470),(1610,1711436585662644283),(1612,9150553421901131186296),(1617,1396146124343336982),(1618,1711436585662554157),(1619,936859236700323973),(1620,8228216236355917185054),(1622,9298163434072474353694),(1624,107598678076773038438522948),(1627,11806488233050628382752),(1628,4612172442924493283345),(1630,11806479192865621934111),(1632,127008023060630),(1637,1148550411634614491),(1638,11437512780695877238815),(1639,76171329655755785660235924),(1640,14093884491596093415511),(1646,77078171670978891011383416),(1649,74961333834901890245099640),(1650,15237582613718174720022),(1653,127008492937417),(1655,9150670547930928717944),(1660,38388006981236198614687776),(1661,9372080983420290474079),(1662,74357129229057802106028178),(1666,633902378211985201893505482950),(1669,8228216240753963761694),(1670,1148554810352271575),(1672,8228216242957416915008),(1674,1040455223410417811),(1679,2535593389366977268538327271989277),(1686,9076766473647598149791),(1687,8560329696077853892743),(1691,1044949476249747589),(1693,1711437685778686053),(1694,73753035317191153861034117),(1698,1148541614467727495),(1700,421967749342159459622661963987299036446724),(1701,1148554810553671912),(1705,16644636769),(1709,136352327540800),(1711,11437445232199360462895),(1716,14020088513050138124341),(1717,1076486768202145926),(1722,314474553190503138225204027472),(1723,136903292125332),(1726,123708884189256),(1729,38387896273750158593155101),(1732,14093884491596093440062),(1739,135254360244374),(1747,5152356030023180206816579912515638),(1750,77380144848956865694474416),(1752,126456051982423),(1759,14020097521899197177909),(1763,8892375602350102446216),(1764,38388006981236198614687773),(1766,7932955736241568268438),(1779,125908175888532),(1781,864791189852258327),(1785,72241878047169870420320452),(1790,1144037465621381278),(1791,70125593482758460514418760),(1792,1062977070777835684),(1796,1108003719927685270),(1799,2474746160557239841457292339200020),(1800,11437512784544503603231),(1803,134154513129620),(1808,292173496603584993957834391574),(1814,1396185707164639263),(1818,1080990367828877417),(1819,139104327958556),(1820,1108007568553951367),(1821,1139542654636695573),(1823,136904097587335),(1825,136903559659574),(1827,4686022490505305563183),(1828,74357461301979076927676551),(1829,9187577559523157352663),(1832,122060220588179),(1834,11363757332347545362452),(1837,138003609215111),(1843,1441187618913443871),(1850,292173496529775496914805170198),(1856,125908511432852),(1867,309519165997544756919495245870),(1874,136903291084821),(1877,74357830281905344559308966),(1878,9150598493085333971064),(1880,1035937327917416615),(1883,15348222528170928521238),(1886,1148554810553598177),(1890,70126184003803232857030790),(1896,9187527987482803634230),(1897,1153058410315161801),(1898,1085494517682479270),(1916,125908712800453),(1917,1117019159478968419),(1923,1035953272043544681),(1926,51177428023221085793878941840464576518),(1930,139104864895072),(1932,10330604571072852557832),(1933,136354475212887),(1936,8560302670631463428232),(1943,13023973340269412933726),(1945,564563529583925776382690467982),(1954,62871780292670594393186440),(1957,1000352269977598010409483690016),(1964,8855464081656862548032),(1965,11437553330685716389941),(1968,13208949690512576405571),(1980,140202833797270),(1982,117660630065216),(1983,135254830145734),(1985,134705074331846),(2001,74357129229031411410845828),(2002,4686036011203685048382),(2003,4686035998006323879967),(2004,37783470270965980770877486),(2019,1035942826683719814),(2037,1108005919286091926),(2039,15938549891767659405365),(2040,136903627669652),(2042,1108005919286091923),(2044,136903627415685),(2049,13825712261),(2055,38388006981236198614499359),(2059,38388006967746293205090369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2720983 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23e3348b950d65 0x2c607e81e91d55 0x136a05cc2190cf5 0xa4c35a404d809a) (w 0x3242066c16b0c76 0x45e39a85551a8a 0x45a08cc1c904f9 0x12d47bf87a508de)) (q (w 0x385c03f411d8aaa 0xad405f407f890e 0x2c15e40bf91ea 0x147c005c0150022) (w 0x144c60d800a8023 0x4200ac19d1832 0x4ae60d80118a26 0x4b6289855b0015))) (q (q (w 0x5062c38513012d 0x5042ac854f0015 0x11cc2ba41658a3e 0x161c1d78a97025a) (w 0x35ac26d41778a3e 0x1e8c3d286e71cb6 0x164005418d8e6a 0x2c2488ba28363)) (q (w 0x1ee40b581cd088e 0x1c6438e89f283cb 0x158c320800a83d3 0x1eec4a6837f05e2) (w 0xf46a441eb8e6a 0x31c11a800a807b 0x2a0f6c6630f76 0x21a43d68059018e)))) (q (q (q (w 0x1b4039823880b3 0x7ee3998d04818f 0x198c07e883f03d9 0x6c20f6c29b0f76) (w 0x3d2a0d8c7b90f5e 0xe045d842038fca 0x157457e8a9b03f6 0x332c07e86630e66)) (q (w 0x5ec65440fd8f72 0x87e15b8bc083f7 0x2a117c6bf1321 0x1ee403b87a30ec2) (w 0x325203bc5550e6a 0x90c7bf4235864a 0x36439a85290572 0x8e628c800a81b3))) (q (q (w 0xaf211fc52910d2 0x260098009001e 0x3cca007c7b11335 0x27dc1ee89110336) (w 0x35c15f4013822a 0xddc23786f109ca 0x1ec46408b830b22 0x1cd43ad82d90e16)) (q (w 0x80a06bc009096a 0x39c070812f03c2 0x1fc4196838f05f2 0x293452a89eb10c6) (w 0x13dc46d8a511496 0xf8426f80f90e82 0x11bc5bb86f91c6a 0x12d426d8e3907fe))))) (q (q (q (q (w 0x4560f481350e6a 0x1ef40c683a902c1 0x38e41ff81150246 0x1439a84b509b6) (w 0x7140a9411589ea 0xc4c410892d0122 0x2b1c45780ff0a46 0x2344140834d0fe2)) (q (w 0x239451088db11a6 0x1c6419681790e82 0x29445258a5512a2 0xe1400c812309ee) (w 0x39444e8811b10f6 0x145bb811505aa 0x137c26686f909ea 0xffc2378e3507c2))) (q (q (w 0x1cd425a84db1c72 0xd627a80348123 0x30c446980a10025 0x2bec3a0828304fe) (w 0x60c37a88e51442 0x2934621892d14aa 0x148c09184f714a2 0x7a401a8b770192)) (q (w 0x10c4243815d0996 0x3f1c215846f0122 0x137c71a83ff00aa 0x1cd425a84db1c72) (w 0xc01a40138012 0x13c2009c0130123 0x13dc4f540ff8f62 0x2fe427b8d7c822b)))) (q (q (q (w 0x4c67584b5006a 0x3dfc5fc807e8027 0x10c425a87351a8a 0x24213407f8012) (w 0x5ac00384a88247 0x148c3b18381011e 0x47433481630f3e 0xc25a81170352)) (q (w 0x1ee409587351ef2 0x240cc412f8012 0x21403780ba82a7 0xe0406681a50952) (w 0xe0c1c4838b06f2 0x6a40958f79025e 0x3f1c02a87b9023a 0x148c39a8f7f1a8a))) (q (q (w 0x2400184b502a6 0xf7c01980ba80df 0x6940f2808f0426 0x1d8c243838117da) (w 0x148c03780c902c6 0x3f1c21586690f3e 0xba40d4811d00aa 0x3dfc0958153022e)) (q (w 0x1ee40018f791a8a 0x12d439a8013006a 0x35c00740138012 0x4c2aa8034801f) (w 0xce0c881fa8027 0x22643f7838d01e1 0x62c2058bdd06b6 0xcb45f34085865a)))))) (q (q (q (q (q (w 0xfbc2248418811f 0x3361a480bb879a 0x21ea06bc1c5023d 0x3c630e86190d3a) (w 0x27fc3978221160d 0x39d208fc9fb13d6 0xaac1e181010d6e 0x294a097c0e50656)) (q (w 0x2a3c12b85d50412 0x27e437f82248333 0x40440141a99502 0x80433f883e838b) (w 0x7966e681e7040a 0xd3c14080210451 0xe8c6af8b8f071e 0x218c42987f10c4a))) (q (q (w 0x8615586fd065a 0x71615587270389 0x2a0f3c5610015 0x34f20fdc493093a) (w 0x80638181e3039e 0x80e0cf81ff1291 0x75209ec13d0295 0x29d20a5c71f0ca6)) (q (w 0x5a44fd41d59aa6 0x392409c82bc840b 0x392209cc4b50e72 0x68409542138e72) (w 0x9360cf89e48453 0x75a007c565001d 0x230c32b8b850c42 0x20f442188af15be)))) (q (q (q (w 0xe920ebc58b0ca6 0x2b5a128c7270cae 0x22bc42988bf0462 0xccc1918251116e) (w 0xaac07281d7058e 0x162c37f86530e4e 0x1d5c797857a83af 0x106c23c81d70a6a)) (q (w 0x137403983d501f2 0x3443f8ce31506 0x25842b38d53080a 0x3c55686530632) (w 0x28e454c84cd05aa 0x2a940cc8a8f030a 0x329a007c00908ae 0x136c60480e900e6))) (q (q (w 0x1cf46a9887f1c12 0x130c294800f13f6 0x2449d84b50a32 0x6244c4400f94ea) (w 0x3a407c842112c2 0x33041a48d2d0a66 0x12d439c8d5319d6 0x130c556820507ea)) (q (w 0x29d40078aa501fe 0x4dc415400f9276 0xd044338961071a 0xbf44fd84430796) (w 0x226c72a814f029a 0x23ac3f8881b114e 0x88c0e088ed11ce 0x59c3148247155a))))) (q (q (q (q (w 0x354c202800d1506 0x28e454c84cd151e 0x3a619b80e5030a 0x88c52986290411) (w 0x39543f888ed09e6 0x81407fc33701ca 0x29d449d800f1556 0x4de296800f954a)) (q (w 0x13cc00681671505 0x28e454c84cd1aa6 0x31d20c4ca8f154a 0x75e67583490176) (w 0x62446389611aa6 0x4de53a81371556 0x146c637852b1329 0x29d400784b51aa6))) (q (q (w 0x3e1028137155a 0x4de6778d3719c5 0x2429485190486 0x14fc1b5803e8313) (w 0xaac07281851c5a 0x2ab201fc1010dfe 0x6244b0803f047e 0x2a0c0e48a391532)) (q (w 0x1ec3ed403f8056 0x4cc098801b1a92 0x4040ef81e106c2 0x3334708814d029e) (w 0x2b0c40687ef12c2 0x2ab441e884503d6 0x2aac19b852515e2 0x354c27981c9007e)))) (q (q (q (w 0x28e454c82ab0e4e 0x24ec07281850536 0x3c54782050012 0x13cc01f401b94ea) (w 0x5a44fd87231aa6 0x7b4556893b14ea 0x81201fc00f0036 0x261447687f11caa)) (q (w 0x2ab401f8aab066e 0x24ec072801b03da 0xfe296801b801e 0x4ce37e8b6b1ca9) (w 0x616295851b0015 0x14ac28d887f026d 0x29d46a980090392 0x612007c01b001e))) (q (q (w 0x77e6a9813784da 0x3c4b088c7155a 0xfc555801b14ea 0x10d41f481d8801f) (w 0x6e801807307aa 0x2a3a007c00f0409 0x23b40058021019a 0x2ab4641826d0a36)) (q (w 0x2aac1968cf90c52 0x3454186ff0a5a 0x2a940c88a391532 0xfe53a800f142a) (w 0x75c63b80e91555 0x7664348c70819b 0x7ae19686fd19f1 0x8944b080cd13f5))))))) (q (q (q (q (q (q (w 0x2a0c37f819118aa 0x336072832b001a 0xfbc0a48c07018d 0x2aac07f80e913f6) (w 0x2a940668aad01b2 0xa547c140c78012 0xf1c5568bed0246 0x52454781f503e2)) (q (w 0x14ac43189831312 0xdcc641883711da 0x2aac4fd832d0c52 0x31c49d852d007e) (w 0x285454c84cd154a 0x1bfc25a84f3001e 0x29d46a9800d1506 0xaa40f2403f8012))) (q (q (w 0x31d40c58525069a 0x2fcc7048aab0faa 0x46c0eb81890e7a 0x3154112896113f6) (w 0x1bfc25a8191155a 0xfc0e4800d1506 0x28541958a751aa6 0x652063c0e5001e)) (q (w 0x1e4098810501f6 0x1f7c41c82870152 0x9541858233105e 0x1fbc5fe814d029e) (w 0xa145ee885d1012 0x1e040ec8aab0316 0x2a6419580e5018e 0x3c50a81911472)))) (q (q (q (w 0x1e601f868114ea 0x1cf41b983a7070d 0x33e480789fb12c2 0x2ab42968aab065a) (w 0x1e449d801b026e 0x3c50a8191007e 0x3454186ff096a 0x812007ca751aa6)) (q (w 0x39455687510266 0x3c2908aab066e 0x5841d4811c8037 0x1cd43de873b0182) (w 0x6e007893b0036 0xcdc07288771ca9 0x1e6291800e807f 0x3a00dca150036))) (q (q (w 0x8aa00dc01b0006 0x2421940c18012 0x336004887e818f 0x902074c0091f45) (w 0x2406a40fb8012 0x3fe004841081ab 0x5ca082c0090671 0x24121411b8012)) (q (w 0x48e00483ea823b 0x16209bc0090701 0x240d840598012 0x2600480fc8293) (w 0x1ba07ec101007d 0x3a037caad0aaa 0x55c18741738a42 0x7f411e800100ce))))) (q (q (q (q (w 0x204c411801f16da 0xc2c419882f0ffe 0x61c5fe839d04fe 0x1fbc42e814d029e) (w 0x2f742058afb101a 0x164c0b98aab0dfa 0xa3c5528a531532 0x6c49d832b01ca)) (q (w 0x25840318156803f 0x27ec3f88a331e1a 0x30fc476827f029a 0x2ee440687ef0266) (w 0x18a45ee81fd1906 0x2a0c37f81731556 0xa3c072832b003e 0x3c51c8a991276))) (q (q (w 0x148c5528a530036 0x28cc4b0401f801e 0x3c5ae900f13f6 0x6c49d832b051e) (w 0x2aac007806f0dfa 0x6e03c801f02e6 0x6a00fc3c703e9 0x142007c00f0006)) (q (w 0x120c0be401b896a 0x3234672857b10b6 0x14629f835902fe 0x6ca031c1e31749) (w 0x19e07c81011952 0x38fc1078b6501d1 0x2f4c019894b0246 0x29ea019c72f02f6)))) (q (q (q (w 0x38a037c5dd0bc6 0xb4406340798f56 0x2c29581a6818f 0x12d43978d9708aa) (w 0x38e00b82e70e0a 0x14b407c821b1259 0x67c4f583590036 0x1cbc0678a050322)) (q (w 0x3c00b8a4b0e3e 0x33c3eb401b89e6 0x59c524806301d3 0x133452b801b14aa) (w 0x293450d85770e5e 0x294400780171496 0x115c7d4401b89e6 0xd54641876f05ae))) (q (q (w 0x71471088ed1a16 0x27ac15587270042 0x286c071819f01f2 0x1e0400b8a4b149a) (w 0x281419681910dfa 0x1e452a8a51019e 0x6e279800f0036 0x6c03cc5210045)) (q (w 0x23c06f813281c7 0x1634086852316ca 0x28643a8824b1296 0x3ada091c4b5064e) (w 0xd6409982170252 0xaac3a8872303d6 0x3ea46414129865a 0x22c44768d5f07c6)))))) (q (q (q (q (q (w 0x102c3f886c71096 0xcb4155838f0266 0x2a4c35681578e4e 0x48e00b81230252) (w 0x154016802f16c9 0x139c0e885850b02 0x83c4318f7f1c7e 0x1dbc10188ed0aae)) (q (w 0x27fc4f28751065a 0x1f5c09a812313e6 0x5c03180cf033e 0xb638286fd0e5e) (w 0x194c38f8c871ae9 0x286450686291a76 0x7d2017c06f1416 0x2a4c54381571d4a))) (q (q (w 0x4d4067802f0252 0x12d437e801705aa 0x28cc0f7895880ab 0x2a4c53d89f30c52) (w 0x28cc4ab412394da 0x3dfc1f08da7202e 0x238456f88890a66 0xe7a0b3cba103fe)) (q (w 0x35dc0bc87f101be 0x320c1e3896511da 0x27fc31481f51466 0x2640b38a41150e) (w 0x33c017832d0246 0xb4037805510f6 0x1bf43978017099a 0x257a016c4b503e6)))) (q (q (q (w 0x23b45198863108e 0xcb40948ba113f2 0x29cc55480cf1426 0xb60f986fd005a) (w 0x27c49880e502ad 0x3c00b8a6d1412 0x412017c2d5026a 0x6340f18163000e)) (q (w 0x3af43da800782c2 0xbc7bc81170aaa 0x1c1425a801705aa 0x30fa017c00f019e) (w 0x27940b7834d0e9e 0x78c0c9808f1752 0x148c0cf8161031a 0x3af43da8d4516c2))) (q (q (w 0xbc01181170aaa 0x12d40f986fd002e 0x38c01680cf0e0a 0x1a017c00f0036) (w 0x155475e87b5033e 0xbc5398f79022e 0x5c25a8705005a 0x1e071801b001e)) (q (w 0x3c0038111148d 0x12d405a40078036 0xc644a5801b8e5e 0x28645068a090ca6) (w 0x2832016c017019e 0x2d4a017c017019e 0x238202ac22101d2 0x17542c58d3b0052))))) (q (q (q (q (w 0x3b4c50540298ea2 0x33c50c87d70052 0x1cbc01783510dfa 0x932014c02d0556) (w 0xc014802d819e 0x33423386608053 0x14a428c84c305e6 0xa842968934805f)) (q (w 0xd640178a7b0dfe 0xa411080171526 0x1e2a037c00f000e 0x194c39784b5023a) (w 0x24fa047c007001e 0x6c4b2812f0a5a 0x3c00380290322 0x1c014806f011e))) (q (q (w 0x1c02a8023001e 0xc7c0b6406f801e 0x13ac5a785731062 0x25240e5853f06be) (w 0x884017801b13e2 0x27cc32984cd10f6 0x47c4f78017033e 0x1c202800f033e)) (q (w 0x1c014806f00aa 0x1d4790401b801e 0x6a02ac3c70053 0x38da00dc0070006) (w 0xbc71d81a90656 0x2a9c16a800f0442 0x1014132819103d6 0x6c5398aa9000e)))) (q (q (q (w 0xbc0cf89f8805f 0x1c001800f0036 0x3a5c1c680388037 0xb74111822d04b6) (w 0x212c44c88ed05b6 0xa143f887530eaa 0x145c4938af116ce 0xaac740803301be)) (q (w 0x19c50782d5026a 0xbe00b8a0d0e4e 0x18a40598517124d 0x282450b802f1416) (w 0x25bc3c0826d019e 0x1c110801b18ce 0x1932017c2ab001e 0xd3422587a90172))) (q (q (w 0x86c2d384230dca 0x3e47fc80730402 0x7146568bf301aa 0x5c548893d0e4e) (w 0xf4c74087810e5e 0x319c13685171256 0x73c06a40338442 0x189c2bd85a70a66)) (q (w 0x23b41d18c830d1a 0x102c3f8885d1132 0x145c4958033071e 0x319c74083d301be) (w 0xce0c8822104da 0x20f4057823b17ad 0x86c1638423069a 0x24f41f0807307aa)))))))) (q (q (q (q (q (q (q (w 0x19844fb80f91256 0x138c1078bf3027e 0xaac4b7872f0ad2 0x8846338a910e4e) (w 0x145a01cc6ff002e 0xe44b1406784da 0x24f40e285d501ca 0x1e0400b8a911792)) (q (w 0x319c033892b16a6 0xf4453d40398442 0x18a474b86850af6 0x20d4641868b18a6) (w 0x1d541aa88ed0746 0x1afc30e86c70ea6 0x1fc442e88991162 0xe3c2058133175e))) (q (q (w 0x2bec16a81350556 0x24d2037c6fd0322 0x3947f88933003e 0xcc01c806f01be) (w 0x19c49580170322 0x25bc002822118ce 0x1c00d802f0442 0x319c108401f801e)) (q (w 0x12042bd402f8442 0xc2c0ca808502b2 0x1fbc1d1814d04fe 0xa145ee885d1132) (w 0x4d449280e50316 0x21ec3c0819f00ce 0x64457d832d099a 0x25bc002802f0dfa)))) (q (q (q (w 0x6c00f802d0442 0x8f2002c00f000e 0xfc00c87fb0152 0x329407c89f70126) (w 0x23b45f9820f029e 0x15a427187ef02a2 0x257c5ee885d0fe2 0x62c1428af10166)) (q (w 0x24e415581c501ca 0xcb40cf806713f2 0x29cc55381910dfa 0x145098a8d152a) (w 0x6c4b78c67019e 0x1c39780170442 0x33c2e04005801e 0x231c4a54007801e))) (q (q (w 0x282200cc0cf1432 0x1c16280cf0756 0x3432003c00f000a 0x4a4548401b858a) (w 0x27aa00fca9313e6 0xb652b8a550252 0x29e40f9812913dd 0x67c279802c805f)) (q (w 0x67c017402d859a 0xb1438282cd1c96 0x2562016c02d005f 0xce53689f31466) (w 0x1c002802d001d 0x1e00780050036 0x4340d9852b1a21 0x149469689272006))))) (q (q (q (q (w 0x12d44f282ab0032 0x13341b7872f033e 0x1a0420284ff1432 0x66003800f000a) (w 0x13fc00c80031411 0x143408007080a 0x3941124019801e 0x1bfc0c2893d1256)) (q (w 0x2c6c5428aaf13fa 0x6e015819f0322 0x125c10e89d30d5d 0x16ec06687670ca2) (w 0x1240238d971fd6 0x184378813101f2 0x89c16381ab0552 0x162c0e081bf0fe2))) (q (q (w 0x3c44f88b6d11da 0x1c7c3a88ba1196e 0x95413d820d0252 0x22c447986250746) (w 0x1334205885d1012 0x4d40c886090d02 0x2c6c00f802b0b22 0x1bf400b8705033e)) (q (w 0x12d4696801b065a 0x3fd415e402d8e5e 0x385c1ea81850a62 0x34b401680df1fe2) (w 0x15dc58d872f1682 0x245a016c705096a 0x10843ab807500a2 0xfa4194831f048a)))) (q (q (q (w 0x13ac51b8101091a 0x33ec4b189fd0036 0x182458d8aaf153a 0x6e016819f026a) (w 0xcb40f581c512c9 0x27fc7d389488073 0x7c016801b0072 0x64458d8017033e)) (q (w 0x140038019005e 0x1c3048d0d001e 0x6dc002c005001e 0x2aac2908f1a800f) (w 0x74a007c00514ca 0x13c1024019800a 0x6e54186290ea2 0x1453284e90159))) (q (q (w 0x1ac00d893b003f 0x3c5528aad0ed2 0x50200dca15000e 0x29d40cd851f1d5a) (w 0x1c0028a6509d2 0x25844318983122a 0x2e843e98ae311da 0x1bf400d8395065a)) (q (w 0x2994556800f0ed2 0x11200dcaa5000a 0x37c49d80bf066e 0x1c02e85230a3e) (w 0x29941818aab0dfa 0x285400d87bd000a 0x2a3c4fd801914ea 0xbe0b48a14805b)))))) (q (q (q (q (q (w 0x32c01e402d805a 0x21141b08ac31152 0xd2c032883d1086 0x245419b803f15e2) (w 0x68c06f82b31276 0x1740b78af70342 0x13a453a87bd02ca 0x1ac0cc8a830b16)) (q (w 0x28545528a991472 0x1da408482ab0b5e 0x2994016800f0dfa 0x3e00d8007000a) (w 0x3e007802f13f5 0x18a405b81fd00b5 0x3402e8a8301be 0x1484555832d187a))) (q (q (w 0x6c5528a6513f6 0x6453a8005001e 0xbe00c8f14805b 0xe60cd8f450e75) (w 0x8540908af513b5 0xd240c78d2f0842 0x7041f28068807b 0x6642c584530b72)) (q (w 0x30cc01e8a8f179a 0xa0441787f7104e 0x4c41a6835b04f6 0x40c65e839d0746) (w 0x128401c8961051a 0x262442e88091162 0x18a40a28277122a 0x3402e8a8301be)))) (q (q (q (w 0x1bf419684ed187a 0xb416a802f1556 0x6c5528a651532 0x6453a8005001e) (w 0xac0b28176801b 0x724007c7d1093e 0x2bdc2908005001a 0x55450a801914ea)) (q (w 0x3ac4210401b800e 0x27ec07e805f042a 0x864124816902e2 0x25846f983cd0c9e) (w 0xac2908aab0036 0x1acc6d685231276 0x29d43e8849f0536 0x340e48a150032))) (q (q (w 0xb60028a65187a 0x3fc55689470409 0x1bf400d8961005a 0x148c49d833701ca) (w 0x145328c3d001a 0x6453a85211556 0x2b1c6df401b942a 0x53a016c8090dfa)) (q (w 0x1f41968bdd0fde 0x26c39d403d8852 0x11648a819b0116 0x15142a087e70079) (w 0x383c61c8efa807b 0x3406182af1476 0x39400d832b000e 0x184032803c808f))))) (q (q (q (q (w 0xf6072802d1e32 0xf545418047008a 0x133c6e383d3079a 0x127c2a389610e42) (w 0x3c6402f87510dfa 0x29d42908aab005a 0x2a6400680070a6e 0xa3c49d80e51472)) (q (w 0x7240028a650036 0x462016c007001a 0x13a453a873b0056 0x29940168aad005e) (w 0x7c003800d000a 0x39419585f0803f 0x1bf43c98aac805b 0x6c195802f1556))) (q (q (w 0xb7c5fe40459276 0x184021828709a6 0x1f7c08388390262 0x11435d85791e1a) (w 0x2f541ae8353005a 0x2a6451c8aad1672 0xcac147801f0d02 0x1bf449d80e50036)) (q (w 0xac541802f1556 0x34003800514ca 0xac01781188037 0x29d4006801b000e) (w 0x6453a873b0032 0x1e00c8a750a46 0xfe2006c7bd02c9 0x8c00cc00509d2)))) (q (q (q (w 0x3b141658de68037 0x169c3f1804b0dd6 0x18a452d860307a6 0x27b415580b30c4e) (w 0x140448a67002e 0x67c003401f800e 0x14531801f005b 0x24ba00dc4e90036)) (q (w 0x8c00d800509d2 0x1c00282ec8037 0x7c06784b2803f 0x7ec369402f800e) (w 0x1db42a28e968087 0x23b44448cd1170a 0xb1c41e87f115be 0x194c15586fd1c8e))) (q (q (w 0x10c48640458ea2 0x1ed413789531306 0x2cfc53483c310ba 0x7cc72a80c50dfa) (w 0x140448a5d13da 0xcac2bb8007002e 0x6a021c18301ca 0x292a023c00705ca)) (q (w 0x18c5df404989da 0x1ed42ae8c111ad2 0x254456188ed0e56 0x29441e87f114ae) (w 0x27ac0848e55018a 0x10c023804909da 0xcac00d8007002e 0x298a017c02f01ca))))))) (q (q (q (q (q (q (w 0xb4002802f0082 0x1061728006805f 0x4d419b80e50089 0x28343828ebd1432) (w 0x33c50389e5002e 0x99400380050442 0xbac5814043880a 0x1162028ed113e2)) (q (w 0x6c017802d0085 0x494534402d808e 0x10e002831113da 0x1264f98b5d1525) (w 0x2174098810903a1 0x2f74205805f101a 0xf4c04b80290846 0x31454340298a26))) (q (q (w 0x188c01f404f93e2 0x4241a785071542 0x1460c182ab018a 0x369c04183e50355) (w 0xe6402889f513fe 0x217442588b1073a 0x6ec0a282770382 0x162c2ea862908a6)) (q (w 0x60c0248029009e 0x1bf43b4840501ca 0x36c409a8395066e 0x5c3828ebd0086) (w 0xbc00382210036 0x2aa2014c02d008e 0x27e43828ebd16ba 0xb4023801b0052)))) (q (q (q (w 0x67c01780070442 0x33c0034029800e 0x14276892e805b 0x2494062893e805f) (w 0x24b4110819f1d7a 0x5c49a8705005e 0x11c0168927000e 0x6e01489390036)) (q (w 0x8a014c08914cd 0x13a4014402f89d2 0x1040118007000a 0x10e017801e8083) (w 0x11e039806d0579 0x107c76283ed0a2d 0x5c1e98031008e 0x847f740318442))) (q (q (w 0x297c52e89ed14b6 0x6440038017000a 0x67c01884e9026a 0x6c00380050032) (w 0x125401180410086 0x6600d8523000a 0xa4721819103d5 0x6e002801f000e)) (q (w 0x2c0c398812913d9 0xb1400d8a590f96 0x7c00380290032 0x352c534401b800a) (w 0x1c1400c82c50036 0x10a002c007000a 0x4f200dc00705ca 0x1f846a4881100f6))))) (q (q (q (q (w 0x3940c0803f00ca 0x1fbc41e8ac3066e 0x7e1558af1108a 0x1d40cd82e10841) (w 0xb740f0801f1212 0xda425684af1586 0x383c41e894b06c6 0xcdc57889470696)) (q (w 0x283c50086fd01ca 0x127c15587510e4a 0xac505858b01b6 0x37ac4f284ed140a) (w 0x2c0c75e87311432 0x1f2c0168a0d0e0a 0x1400b801b0086 0x6e0038019058a))) (q (q (w 0x212a00fc02f0009 0xcb47ad8751042e 0x8541458aca8043 0x148c12740298842) (w 0xa402f80750262 0x2b0c40682dd03ba 0x1ab41c7883d108a 0x186c24f851f152e)) (q (w 0x1b7c01081db14ae 0xb143828b031a96 0x5c6d8801b0032 0x424155801f000e) (w 0x1043b4800509da 0x2c6401e82268043 0x102c42e88f317fa 0x15e401d8651055e)))) (q (q (q (w 0x147c1058a9715e2 0x27ac24f802b008a 0x36c409a868109da 0x1d4437e89f5002e) (w 0xcb4291892501ca 0x142bb852103e6 0x1c146a589ff0036 0x60c00c8007058a)) (q (w 0x7c0108523124a 0x6e003819f0036 0x1c00d87cb005d 0xd9a002c0050032) (w 0x1e00287170df2 0x29a200cc4f70009 0x4c4ff401b8102 0x4c52e401f93da))) (q (q (w 0x345409c40219526 0x4c53340298aae 0x65c095402d955e 0xc62bb83270fa2) (w 0xf600286f90469 0xfe4a9801312c9 0x10650c8013140d 0x10e52c801314f1)) (q (w 0x2a82022c7d10451 0x132023ca5f0026 0x12600580ab0aa6 0x2962026c5290471) (w 0x4c52d404f8aa2 0x148452a4051950e 0x8c00c804f0006 0x2cba027c00509ea)))))) (q (q (q (q (q (w 0x1e202dca4b0006 0xa94534405f89ea 0x28140b489ea80c3 0x298c0098aa880c7) (w 0x19e0018a5080cb 0x159c2b080bb0015 0x13d4002406999d6 0x14277804e80d7)) (q (w 0x27b40b48a06809f 0x291c1e48a6a80df 0x1d600982a280e7 0x1e60a0851f0259) (w 0x24bc034c34900d1 0x79a03dc91b126a 0xec07b407d8ace 0x295a01dc0050df2))) (q (q (w 0x24ba040ca450026 0x3802041c93f0026 0x67403c40858686 0x1d452c8a690f7a) (w 0xfe020803f0102 0x1e63a883370265 0x256452e8557027d 0x2922044ca4b126a)) (q (w 0xa652289510052 0xd24045c0031bfd 0x148c03d408f8052 0x2242f0802900f7) (w 0x1403580230d02 0x34ec04740938032 0x1fc45638261037a 0x24c3a088db11a6)))) (q (q (q (w 0x6437c80790112 0x8c002804f0e2e 0x2972044c68100d6 0x24403740338066) (w 0x178417f40298052 0xcc0148629011f 0x6401f86f90112 0x1ac0118005009e)) (q (w 0x1ec0188a448053 0xc603580230032 0x24450389df13d9 0xc403c806300f7) (w 0x13c011802904ca 0x1400c806b007e 0x25540348a588053 0xc02b403194da))) (q (q (w 0x24b2018c03100af 0x39400c80310146 0x296a014c06b0052 0x6f40698003010a) (w 0x236c3f882610063 0x194c18386290c4e 0x1d0446888af0772 0x142ed87190df2)) (q (w 0x1b3c01882c880d3 0x8c034803b04c6 0x1c18386270c52 0x1fc43298fa50772) (w 0x22bc4698ac711b6 0x1be42ed874111a2 0x1401f80050e32 0x2814022892c800f))))) (q (q (q (q (w 0x25443e880148063 0xee0018015940a 0x254c0e4819d001d 0x8c01d8a45140e) (w 0x1da4003800f84ca 0xaac723853a800f 0x234456f88db10a6 0x1bc00180728077)) (q (w 0xc1c314803b00c6 0x1d4432983b917ea 0x1ac00380e101ce 0x234c5638019009e) (w 0x176c3a088d1115e 0x1401487190df2 0x64002803f001e 0x1e035804f0ed2))) (q (q (w 0x3e50289df13d5 0xa65e186331961 0x1e00284ef000d 0x293401dc00314bd) (w 0x140038a6f09de 0x35a003c06b0032 0x208c43a886d0002 0x178441a882f035a)) (q (w 0x2fd43a081b9007a 0x2cfc56388d111f6 0x212c56188530a86 0x1be41558e2d138e) (w 0x63a880050e2e 0xc0201ec1751411 0xfe00286290bc2 0xf4031800300dd)))) (q (q (q (w 0x1c035804f0002 0xc452240018032 0x1a614d8b54808b 0x1be506815b140d) (w 0x1944022849f00d2 0x1d0458e80230ba6 0x2b0c42988d111f6 0x1be41b58e2d060a)) (q (w 0x27b2022c0050e2e 0x2444f640738006 0x18c01e806f13be 0x640008265008a) (w 0x1c035804f000a 0x3d8426a88488003 0x2b1c4578adf17ea 0x1d0446988d1126e))) (q (q (w 0x1be434085db1f4a 0xf63a880050e2e 0x3c1b583050061 0xc61328005148a) (w 0x19440348003140d 0x38b442988fb163a 0x724002871706d6 0x8c018807b093e)) (q (w 0x64000803d04ca 0x1c035804f000a 0x25ac28f85888003 0x6844978311066e) (w 0x1da403a8a69001a 0x1402180190102 0x7a003c06b009e 0x1e002800702d2))))))))) (q (q (q (q (q (q (q (w 0x1c00d801300c1 0x600280010082 0x4526803b14dd 0x14277806b0032) (w 0x1e27780048003 0x34c00185230621 0x8c07280070032 0x15c069400d80d6)) (q (w 0xcb437c900e8037 0x2db200fc183000a 0x6437c808b037a 0x13c000832d000a) (w 0xc61a4800d000e 0xfc5318ed50021 0x1d44019818f0062 0x1be40c1822500e6))) (q (q (w 0x7c001832d000a 0x64003806b0036 0xc60278001001a 0x1419685d708c5) (w 0x298c19a8c7c8067 0x296c1a1802b07a6 0x1c5c00180310066 0x400680050df2)) (q (w 0x27aa018c007009e 0xc452289511466 0x6c0c18225003e 0xcb400c80050df2) (w 0x13c0008007001a 0x4200dc06b0046 0x460e4802b04fa 0x5142e180551219)))) (q (q (q (w 0x1437c86290bc2 0x2fba00fc003065a 0x1442c783d30e1e 0x13c3b48349003e) (w 0xc531800d0002 0x6c040806b0086 0x7e00380050032 0x8438d85db0139)) (q (w 0x29a40088a63003e 0x13c19687690006 0x10c00c8081001a 0x1403580070036) (w 0x13d401140018002 0xb4413582bc800b 0x1341ea80cd0ace 0x1c2c25a84cb0a32))) (q (q (w 0xa7429581a4800f 0xf5c13e800b02ca 0x332c3dc800901fe 0x1a004c02b0392) (w 0x410f40078a52 0x2c41538ef90182 0x1ce42c7831b181e 0xb02005c001086e)) (q (w 0x13d453b8a670006 0x32200cc4ef001b 0xfc4076401b8002 0x41e980270686) (w 0x9c407c8094803f 0x9e329835911a2 0x57200cc05f0031 0x40d740318002))))) (q (q (q (q (w 0xee00c8aab0067 0x354a01ec0f516c9 0xcc78a8033003e 0x6da00fc03b0032) (w 0x400f8019006e 0x25c08d401f8066 0x41e983430a26 0x24b46218dc88077)) (q (w 0x1da401580810a46 0x298a01fc01f0dea 0x6c502404180ce 0xae020802b007e) (w 0xaa01ec0010079 0xae277800509ee 0x30fc6c186831441 0x1da41ac8c430306))) (q (q (w 0x24b43a8871d0dea 0xfc0648a04807f 0xec00f80810a46 0x13bc27b80010d02) (w 0x752015c0050056 0xee000802b006e 0x1b7c2d286270ee1 0x7c21b80f917e6)) (q (w 0x21745638b290002 0xec40938359073a 0xcc414781cd02d6 0x24ec00f801b142a) (w 0x2994552803b0a46 0x50a01fc0010056 0x3dfc51d8fc701f6 0x1ee403b87351a8a)))) (q (q (q (w 0x2c093803f155a 0x734552816b0762 0xec01e84b5006e 0x2e000802b14ca) (w 0x194c5478bf90e75 0xcc425a87511b06 0xfe291893b003e 0x39d455986bd040d)) (q (w 0x326454789610e4e 0x15547bc807f01f2 0x7c198803f155a 0xec291893b007a) (w 0x2c340802b14ca 0x32450a400b8002 0x30f4000802b0016 0x2e000802b006e))) (q (q (w 0x45200fc4f70215 0x13bc005800500e6 0xc44fd402b8062 0x2e015800b006f) (w 0x612015c53f00e1 0xee00080eb018e 0x2e00081af0015 0x3ba01ec00101e5)) (q (w 0x407a403f8002 0x13600081f8808b 0x10c2027c0010385 0x422040558002) (w 0x18e000847e80af 0x50a033c0011715 0x40a340698002 0x1c600080a080d7)))))) (q (q (q (q (q (w 0x7203bc00101b9 0x40a4401d8002 0x166000805880f3 0x2852000c00100fd) (w 0xcc552407f8036 0x2263918c4e810b 0x2952045c1f31555 0x10c53a40918532)) (q (w 0x1c5c39189fa8127 0x25e27a8aaa812b 0x20e414380a715fd 0xe84651815f0fbe) (w 0xcbc42d8853103e 0xac0438ce511f6 0xd64080853f158a 0xd44fd8a9912c2))) (q (q (w 0xae0c880950ea2 0x10840258069147d 0x724638848d07d2 0x399c18e8d5300c6) (w 0x40429f8ce510b6 0xd44fd8aa512c2 0x2992015c02b012e 0x8c6ad802b09ea)) (q (w 0x18c59082bc8057 0xee031803a8097 0x14a401f807d0095 0x1bec4c84007800e) (w 0x1c49d8aab0ea2 0x354c0058a830076 0xd44fd8359000f 0x14532402b8056)))) (q (q (q (w 0x281a015c02b0077 0x8c0158a15006a 0xfc02282bc8057 0xae018802a806b) (w 0xc240af846104a1 0xbdc47d8853103e 0x194c2c58d890ae6 0x2a0c54c8a8f0332)) (q (w 0x37f201fc00b06b2 0xfc6758349144e 0x2543c08a531312 0xe841408b81122a) (w 0x339442d8e670322 0x25844fd81010a7e 0x27ec1ac800709e6 0x8c01d802b000a))) (q (q (w 0x146ad8a08800b 0x13a4019801b0062 0xc52440058046 0x1e002800b09ee) (w 0x2a0a011c00b14b6 0x14cc18a402b8066 0x8c1d68a828077 0x2c52d8a81000a)) (q (w 0x8e005802b09de 0x20642eb86f70051 0x12d402b8cfc8053 0xc002403f8016) (w 0x14290800c808b 0xc029801e801b 0x2fe46be401f800a 0x179425a80031e0e))))) (q (q (q (q (w 0x8c002800d003e 0x13dc048401f8016 0x12e02280050aee 0xac411b80291179) (w 0x15242a1825f0d9e 0x4ec3ee80890c32 0x214c16a8135036a 0x234c56388a511b6)) (q (w 0x1c5c01186f70e82 0x13dc00a40298ea2 0x7c00280450052 0x6c03740158096) (w 0x8c00a85d7000a 0x101403d4015803e 0xa427b800e8053 0x3e00a801f000a))) (q (q (w 0x299c00ac5210009 0x3722014c00f003f 0x14291892f0d1e 0x281c01480230dee) (w 0x27b2014c01b001e 0x3e00780290062 0x3c00284050081 0xa427b8a508053)) (q (w 0x144c54f400f801e 0x155c1098bf9006a 0xa600584b500aa 0x106002800f0b55) (w 0x2992025c0671429 0x148c00240538066 0xa3c1988cf880af 0x1bec02b80679276)))) (q (q (q (w 0x1fc0208023001e 0xdc00283ad001e 0xde00283ad001e 0x14a020c06713f5) (w 0x21201bc00f006e 0x3e2778037001e 0x148c01186fb00cd 0x142908aab000a)) (q (w 0xc44fd801b142a 0x16a007c033001e 0x3c00284f7004e 0xfc01d89508047) (w 0x1ce4002802909ee 0x236c42980450046 0x178416788d115be 0x1e0078095000e))) (q (q (w 0x1c08a80730009 0x1c2d58004800f 0x2a0c37d80408047 0x8c00385230016) (w 0x1e0198031000a 0x23c532401f803e 0x3c00f86290df6 0x8e005800714b6)) (q (w 0x2294128840705f9 0xa04479832108b2 0x210456681c70296 0x17542c59017072e) (w 0x8c00b8a5d0ca6 0x3c00f87510c52 0xd640038a5f14b6 0xc400389ed0016))))))) (q (q (q (q (q (w 0x1f7c410804e800f 0x1400685a0802f 0x3d64068400d8066 0x3c00386811416) (w 0x2c00686f50e2e 0x1c025400d8036 0x5a003c00d0036 0x13bc003400d804a)) (q (w 0x5e005802b000f 0x24ec1478331187d 0xcc4fd835900ae 0x22c31486fb0ea2) (w 0x142bb8007002a 0x1fa002c017001e 0xc40198005000e 0x2a0c2778050800b))) (q (q (w 0xb2003c0050016 0x24a007c00500be 0x2aac2908c731aa6 0x1400c8aad14ca) (w 0x645558f1509d2 0x440388064802b 0x60c5fe8253011a 0x29a429180830d1e)) (q (w 0x1da42c583950006 0x236c43180470df6 0x175c16788d3114a 0x16bc0f48015000a) (w 0x1427a8043000e 0x5c27b8080802f 0x1344854017800a 0x15401a82bd199e)))) (q (q (q (w 0x3e41ab81f68033 0x2a946cb89610c52 0x6466e83f109c6 0x6440c2893b0662) (w 0x18c25a826d0126 0x299439a87690006 0xe72001c005155a 0xa00cc321069e)) (q (w 0x1c00a85af0b22 0x2c00b89fb0e4e 0xcc40c88d1e8007 0x8e0018d52803f) (w 0x4dc13e804900d5 0x3dfc237842b0f72 0x351401a87350aaa 0x2a92012c00b096a))) (q (q (w 0x2fb41e380250b8a 0x35141738331006a 0x12d403b893b022e 0x16bc2c880550a46) (w 0x1cd400a8769000e 0x299401180930006 0x2c0028017155a 0x7da00bc4ef0007)) (q (w 0x172011caa50c52 0x8a012c03d0022 0x258414683570022 0x2ab4012893b0662) (w 0x32e2011c0050ed2 0xe2013c6290506 0x1b401389150942 0x44552805d006a))))) (q (q (q (q (w 0xbc012893b0046 0x2f3400a8769000e 0x27ec0848aad0b5e 0x30f40028003002e) (w 0x182001c0310006 0x22003c4ef000a 0x3426c40118a42 0xcc44b9827f0912)) (q (w 0x60c5fe80190c52 0x218c0078ac7114a 0x17843a088db11a6 0x148c041801100ca) (w 0x27b463d84f50086 0x8402380070026 0x1402886f70006 0x1c00981130016))) (q (q (w 0x77c049400789de 0x2ab45328153001b 0x140018007151e 0x2f401a8cce801f) (w 0x198c02c83ef19ba 0x12d402a8aad0e66 0x8bc00f4011800a 0x446a9401586ae)) (q (w 0x29940a98093001e 0xc0038a8f155a 0x148c006400f800a 0x140038a65155a) (w 0x299406c8aac801b 0x460028007001e 0x446a985210039 0x294a008c0071556)))) (q (q (q (w 0x25842b484f319d6 0x2a0c37d8aad002a 0x56002800b1276 0x5404985550001) (w 0x2994007800d0022 0x1c54789fb155a 0x13a4000c0050006 0x1e40048c3c801b)) (q (w 0xc54787331996 0x3453a8001155a 0x173a004c005000e 0x2aac14186290662) (w 0x11e42508521122a 0x1b408784210ca2 0x24ec147803507e6 0x2a0c1a4852300ba))) (q (q (w 0x29d40018a8f155a 0x1c0048aa5001a 0x461e80050016 0x166a000c0330062) (w 0x1d412c4003800a 0xc55684f7000a 0x47be4003800a 0x1fc00d80030026)) (w 0x330002 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  intro h12 h20 h44 h64 h76 h92 h106 h110
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720983 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3388,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u92 Z1020 92),Z4065,(R u92 Z1020 92),(R u92 Z1020 92)⟩,Z1815,Z2686⟩,⟨⟨(R Z272 u5 5),Z3703,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1197,Z4144,Z1197,Z1197⟩,Z2025,Z2859⟩,⟨⟨(R u12 Z518 12),Z3899,(R u12 Z518 12),(R u12 Z518 12)⟩,(R u92 (R Z1441 u76 76) 92),(R u37 Z2296 37),(R u121 Z2973 121)⟩,⟨⟨(R u12 Z788 12),Z3997,(R u12 Z788 12),(R u12 Z788 12)⟩,Z1591,(R u110 Z2475 110),Z3211⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3488,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 Z1065 85),Z4084,(R u85 Z1065 85),(R u85 Z1065 85)⟩,(R Z1869 u108 108),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z347 u69 69),Z3774,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1230,Z4160,Z1230,Z1230⟩,Z2055,Z2894⟩,⟨⟨(R Z560 u76 76),(R Z3943 u20 20),(R Z560 u76 76),(R Z560 u76 76)⟩,Z1504,(R u110 (R u106 Z2367 106) 110),(R u57 Z3011 57)⟩,⟨⟨Z819,Z4014,Z819,Z819⟩,(R (R Z1631 u28 28) u64 64),Z2586,Z3259⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3566,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1104 85),Z4101,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u37 Z1911 37),Z2795⟩,⟨⟨Z405,Z3827,Z405,Z405⟩,Z1288,(R u110 (R u106 Z2148 106) 110),(R u57 Z2920 57)⟩,⟨⟨Z647,Z3961,Z647,Z647⟩,Z1541,Z2394,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z903,(R Z4031 u20 20),Z903,Z903⟩,(R u101 (R u65 Z1698 65) 101),Z2630,Z3302⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3617,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u21 Z1143 21),Z4128,(R u21 Z1143 21),(R u21 Z1143 21)⟩,(R u37 Z1971 37),Z2829⟩,⟨⟨(R u12 Z462 12),Z3873,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u92 Z1368 92),(R Z2220 u108 108),(R u121 Z2937 121)⟩,⟨⟨Z755,Z3978,Z755,Z755⟩,Z1565,Z2421,(R u121 Z3143 121)⟩,⟨⟨Z956,Z4048,Z956,Z956⟩,Z1765,Z2658,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3433,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1027,Z4070,Z1027,Z1027⟩,(R u44 Z1827 44),Z2690⟩,⟨⟨(R Z295 u69 69),Z3724,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1214,Z4148,Z1214,Z1214⟩,Z2031,Z2869⟩,⟨⟨(R u12 Z522 12),Z3903,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u21 Z1452 21),(R u110 (R u101 Z2310 101) 110),(R u121 Z2977 121)⟩,⟨⟨Z792,Z4001,Z792,Z792⟩,Z1597,Z2488,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3505,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 Z1073 85),Z4088,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u37 (R Z1888 u5 5) 37),Z2764⟩,⟨⟨Z365,Z3780,Z365,Z365⟩,⟨Z1235,Z4164,Z1235,Z1235⟩,Z2061,Z2905⟩,⟨⟨(R u12 Z566 12),Z3947,(R u12 Z566 12),(R u12 Z566 12)⟩,Z1511,(R u110 (R u106 Z2372 106) 110),(R u57 Z3015 57)⟩,⟨⟨(R Z829 u76 76),(R Z4018 u20 20),(R Z829 u76 76),(R Z829 u76 76)⟩,(R u92 Z1638 92),Z2591,Z3263⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3572,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 Z1109 85),Z4106,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u110 (R u101 Z1933 101) 110),Z2800⟩,⟨⟨(R u1 Z423 1),Z3833,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1312 u28 28),(R u106 Z2163 106),(R u57 Z2924 57)⟩,⟨⟨Z671,Z3965,Z671,Z671⟩,Z1550,Z2402,(R u92 Z3093 92)⟩,⟨⟨Z921,Z4035,Z921,Z921⟩,Z1724,Z2642,Z3306⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3641,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u85 Z1156 85),Z4132,(R u85 Z1156 85),(R u85 Z1156 85)⟩,(R u101 Z1987 101),Z2840⟩,⟨⟨Z476,Z3877,Z476,Z476⟩,(R u92 Z1375 92),(R u44 (R u12 Z2230 12) 44),(R u121 Z2941 121)⟩,⟨⟨Z774,(R Z3982 u20 20),Z774,Z774⟩,Z1571,Z2427,Z3158⟩,⟨⟨Z969,Z4052,Z969,Z969⟩,Z1796,Z2674,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3445,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u92 Z1033 92),Z4074,(R u92 Z1033 92),(R u92 Z1033 92)⟩,Z1850,Z2695⟩,⟨⟨Z308,Z3752,Z308,Z308⟩,⟨Z1220,Z4152,Z1220,Z1220⟩,Z2045,(R Z2881 u64 64)⟩,⟨⟨Z531,Z3910,Z531,Z531⟩,(R u85 Z1475 85),(R u101 Z2322 101),(R u121 Z2981 121)⟩,⟨⟨(R u12 Z796 12),Z4006,(R u12 Z796 12),(R u12 Z796 12)⟩,Z1601,Z2537,Z3239⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3522,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1078 21),Z4093,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R u101 Z1892 101),Z2768⟩,⟨⟨Z383,Z3786,Z383,Z383⟩,(R u57 Z1248 57),(R u57 Z2083 57),Z2909⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z3952,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,Z1516,(R u110 Z2379 110),(R u121 Z3029 121)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),(R Z4022 u20 20),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u92 Z1650 92),Z2604,Z3294⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3578,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1129,Z4110,Z1129,Z1129⟩,(R u110 (R u101 Z1939 101) 110),Z2806⟩,⟨⟨(R u65 Z440 65),Z3858,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u92 Z1328 92),(R u44 Z2177 44),(R u57 Z2928 57)⟩,⟨⟨(R u110 Z715 110),Z3969,(R u110 Z715 110),(R u110 Z715 110)⟩,Z1556,Z2412,(R u57 Z3106 57)⟩,⟨⟨Z927,Z4040,Z927,Z927⟩,Z1751,Z2646,Z3310⟩⟩,⟨⟨⟨Z180,Z3651,Z180,Z180⟩,⟨(R u85 Z1166 85),Z4136,(R u85 Z1166 85),(R u85 Z1166 85)⟩,(R u101 Z1997 101),Z2850⟩,⟨⟨(R u106 Z503 106),Z3881,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u92 Z1424 92),(R u44 Z2240 44),(R u121 Z2945 121)⟩,⟨⟨(R u12 Z778 12),Z3986,(R u12 Z778 12),(R u12 Z778 12)⟩,Z1577,Z2432,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z981,Z4057,Z981,Z981⟩,Z1800,Z2678,Z3339⟩⟩⟩,⟨⟨⟨⟨Z35,Z3456,Z35,Z35⟩,⟨(R u85 Z1060 85),Z4078,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R Z1865 u108 108),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z334,Z3759,Z334,Z334⟩,⟨Z1225,Z4156,Z1225,Z1225⟩,Z2050,Z2887⟩,⟨⟨Z556,Z3917,Z556,Z556⟩,(R u85 Z1490 85),(R u110 (R u106 Z2361 106) 110),(R u57 Z3001 57)⟩,⟨⟨Z807,Z4010,Z807,Z807⟩,(R Z1627 u28 28),Z2563,Z3246⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3545,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1083 21),Z4097,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u101 Z1898 101),Z2791⟩,⟨⟨Z401,Z3820,Z401,Z401⟩,(R u121 Z1271 121),(R u121 (R u106 Z2100 106) 121),(R u57 Z2915 57)⟩,⟨⟨(R Z642 u5 5),Z3957,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1520,Z2389,(R u121 Z3039 121)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),(R Z4027 u20 20),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u37 (R u1 Z1672 1) 37),Z2618,Z3298⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3610,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1133 21),Z4124,(R u21 Z1133 21),(R u21 Z1133 21)⟩,(R u37 Z1959 37),Z2814⟩,⟨⟨(R u65 Z447 65),Z3862,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1363 u28 28),Z2215,(R u121 Z2932 121)⟩,⟨⟨Z740,Z3974,Z740,Z740⟩,Z1560,Z2416,(R u57 Z3118 57)⟩,⟨⟨Z933,Z4044,Z933,Z933⟩,(R u106 Z1755 106),Z2650,Z3316⟩⟩,⟨⟨⟨Z258,Z3666,Z258,Z258⟩,⟨(R u85 Z1171 85),Z4140,(R u85 Z1171 85),(R u85 Z1171 85)⟩,Z2011,Z2854⟩,⟨⟨Z512,Z3885,Z512,Z512⟩,(R u92 Z1431 92),(R u44 (R Z2244 u42 42) 44),(R u57 Z2950 57)⟩,⟨⟨(R u12 Z783 12),Z3991,(R u12 Z783 12),(R u12 Z783 12)⟩,Z1586,(R u44 Z2440 44),(R u110 Z3198 110)⟩,⟨⟨Z985,Z4061,Z985,Z985⟩,Z1810,Z2682,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3395,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u92 Z1023 92),Z4066,(R u92 Z1023 92),(R u92 Z1023 92)⟩,Z1817,Z2687⟩,⟨⟨Z284,Z3716,Z284,Z284⟩,⟨Z1202,Z4145,Z1202,Z1202⟩,Z2026,Z2860⟩,⟨⟨(R u12 Z519 12),(R Z3900 u20 20),(R u12 Z519 12),(R u12 Z519 12)⟩,(R u92 (R Z1443 u76 76) 92),(R Z2299 u46 46),(R u121 Z2974 121)⟩,⟨⟨(R u12 Z789 12),Z3998,(R u12 Z789 12),(R u12 Z789 12)⟩,Z1592,(R u110 Z2476 110),Z3227⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3491,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 Z1066 85),Z4085,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R Z1870 u108 108),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z349 u69 69),Z3775,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1231,Z4161,Z1231,Z1231⟩,Z2056,Z2899⟩,⟨⟨(R Z561 u76 76),Z3944,(R Z561 u76 76),(R Z561 u76 76)⟩,Z1506,(R u110 (R u106 Z2368 106) 110),(R u57 Z3012 57)⟩,⟨⟨Z823,Z4015,Z823,Z823⟩,(R (R Z1632 u28 28) u64 64),Z2588,Z3260⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3568,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1105 85),Z4102,(R u85 Z1105 85),(R u85 Z1105 85)⟩,(R u37 Z1912 37),Z2796⟩,⟨⟨Z406,Z3829,Z406,Z406⟩,(R Z1309 u28 28),(R u110 (R u106 Z2150 106) 110),(R u57 Z2921 57)⟩,⟨⟨Z657,Z3962,Z657,Z657⟩,Z1544,Z2398,(R u92 Z3085 92)⟩,⟨⟨(R Z904 u20 20),(R Z4032 u20 20),(R Z904 u20 20),(R Z904 u20 20)⟩,(R u101 (R u65 Z1703 65) 101),Z2636,Z3303⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3619,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u21 Z1144 21),Z4129,(R u21 Z1144 21),(R u21 Z1144 21)⟩,(R u37 Z1974 37),Z2837⟩,⟨⟨(R u12 Z470 12),Z3874,(R u12 Z470 12),(R u12 Z470 12)⟩,(R u92 Z1369 92),(R Z2221 u108 108),(R u121 Z2938 121)⟩,⟨⟨Z756,Z3979,Z756,Z756⟩,Z1566,Z2424,(R u121 Z3144 121)⟩,⟨⟨(R Z957 u20 20),Z4049,(R Z957 u20 20),(R Z957 u20 20)⟩,Z1771,Z2659,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3434,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u92 Z1029 92),Z4071,(R u92 Z1029 92),(R u92 Z1029 92)⟩,Z1845,Z2691⟩,⟨⟨(R Z298 u69 69),Z3726,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1215,Z4149,Z1215,Z1215⟩,Z2042,Z2872⟩,⟨⟨Z524,Z3905,Z524,Z524⟩,(R u21 Z1461 21),(R u110 (R u101 Z2311 101) 110),(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨Z793,Z4002,Z793,Z793⟩,Z1598,(R u57 Z2490 57),(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3517,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4089,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u101 Z1889 101),Z2765⟩,⟨⟨Z374,Z3782,Z374,Z374⟩,⟨(R u57 Z1239 57),Z4165,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2064,Z2906⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z3948,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,Z1512,(R u110 (R u106 Z2373 106) 110),(R u121 Z3026 121)⟩,⟨⟨Z830,(R Z4019 u20 20),Z830,Z830⟩,(R u92 Z1639 92),Z2592,Z3291⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3574,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 Z1111 85),Z4107,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u101 Z1934 101),Z2802⟩,⟨⟨Z429,Z3835,Z429,Z429⟩,Z1313,(R (R u106 Z2167 106) u108 108),(R u57 Z2925 57)⟩,⟨⟨Z692,Z3966,Z692,Z692⟩,Z1552,Z2404,(R u92 Z3096 92)⟩,⟨⟨Z922,Z4036,Z922,Z922⟩,(R Z1734 u42 42),Z2643,Z3307⟩⟩,⟨⟨⟨Z174,Z3644,Z174,Z174⟩,⟨(R u85 Z1157 85),Z4133,(R u85 Z1157 85),(R u85 Z1157 85)⟩,(R u101 Z1988 101),Z2841⟩,⟨⟨Z491,Z3878,Z491,Z491⟩,Z1393,(R u44 Z2231 44),(R u121 Z2942 121)⟩,⟨⟨Z775,Z3983,Z775,Z775⟩,Z1572,Z2428,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z971,Z4053,Z971,Z971⟩,Z1797,Z2675,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3447,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u92 Z1035 92),Z4075,(R u92 Z1035 92),(R u92 Z1035 92)⟩,Z1851,Z2696⟩,⟨⟨(R Z323 u5 5),Z3753,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨Z1221,Z4153,Z1221,Z1221⟩,Z2046,(R Z2883 u64 64)⟩,⟨⟨Z550,Z3913,Z550,Z550⟩,(R u85 Z1484 85),(R u110 (R u106 Z2356 106) 110),(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨Z797,Z4007,Z797,Z797⟩,Z1603,Z2541,Z3240⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3524,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1079 21),Z4094,(R u21 Z1079 21),(R u21 Z1079 21)⟩,(R u101 Z1894 101),Z2770⟩,⟨⟨Z394,Z3787,Z394,Z394⟩,(R u57 Z1251 57),(R Z2086 u42 42),Z2910⟩,⟨⟨Z619,Z3953,Z619,Z619⟩,Z1517,Z2382,(R u121 Z3036 121)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4024 u20 20),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u92 Z1651 92),Z2610,Z3295⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3579,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1130 21),Z4111,(R u21 Z1130 21),(R u21 Z1130 21)⟩,(R u110 (R u101 Z1940 101) 110),Z2811⟩,⟨⟨(R u65 Z441 65),Z3859,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1339,Z2196,(R u57 Z2929 57)⟩,⟨⟨Z718,Z3971,Z718,Z718⟩,Z1557,Z2413,(R u57 Z3111 57)⟩,⟨⟨Z929,Z4041,Z929,Z929⟩,(R u106 Z1752 106),Z2647,Z3312⟩⟩,⟨⟨⟨Z183,Z3661,Z183,Z183⟩,⟨(R u85 Z1168 85),Z4137,(R u85 Z1168 85),(R u85 Z1168 85)⟩,(R u101 Z1998 101),Z2851⟩,⟨⟨(R u106 Z504 106),Z3882,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u92 Z1425 92),(R u44 (R u12 Z2241 12) 44),Z2946⟩,⟨⟨Z779,Z3987,Z779,Z779⟩,Z1579,Z2433,(R Z3183 u46 46)⟩,⟨⟨Z982,Z4058,Z982,Z982⟩,Z1801,Z2679,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3458,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1061 85),Z4079,(R u85 Z1061 85),(R u85 Z1061 85)⟩,(R Z1866 u108 108),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z335,Z3762,Z335,Z335⟩,⟨Z1226,Z4157,Z1226,Z1226⟩,Z2051,Z2888⟩,⟨⟨Z557,Z3940,Z557,Z557⟩,(R u85 Z1493 85),(R u110 (R u106 Z2362 106) 110),(R u57 Z3002 57)⟩,⟨⟨Z812,Z4011,Z812,Z812⟩,(R (R Z1628 u28 28) u64 64),Z2565,Z3251⟩⟩,⟨⟨⟨Z87,Z3550,Z87,Z87⟩,⟨(R u21 Z1085 21),Z4098,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u101 Z1901 101),Z2792⟩,⟨⟨Z402,Z3823,Z402,Z402⟩,(R u121 Z1277 121),(R u121 Z2102 121),(R u57 Z2917 57)⟩,⟨⟨(R Z643 u5 5),Z3958,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1525,Z2390,(R u121 Z3040 121)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4028 u20 20),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u37 (R u1 Z1677 1) 37),Z2620,Z3299⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1140 21),Z4125,(R u21 Z1140 21),(R u21 Z1140 21)⟩,(R u37 Z1960 37),Z2815⟩,⟨⟨(R u65 Z449 65),Z3864,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1364 u28 28),(R Z2217 u108 108),(R u121 Z2933 121)⟩,⟨⟨Z745,Z3975,Z745,Z745⟩,Z1561,Z2417,(R u121 Z3132 121)⟩,⟨⟨Z934,Z4045,Z934,Z934⟩,Z1757,Z2652,Z3317⟩⟩,⟨⟨⟨Z261,Z3668,Z261,Z261⟩,⟨Z1182,Z4141,Z1182,Z1182⟩,Z2019,Z2855⟩,⟨⟨(R u12 Z513 12),Z3886,(R u12 Z513 12),(R u12 Z513 12)⟩,(R u92 Z1433 92),Z2276,(R u57 Z2951 57)⟩,⟨⟨(R u12 Z784 12),Z3992,(R u12 Z784 12),(R u12 Z784 12)⟩,Z1587,(R (R Z2459 u46 46) u64 64),(R u110 Z3200 110)⟩,⟨⟨Z988,Z4062,Z988,Z988⟩,Z1811,Z2683,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3399,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u92 Z1024 92),Z4067,(R u92 Z1024 92),(R u92 Z1024 92)⟩,Z1818,Z2688⟩,⟨⟨Z285,Z3719,Z285,Z285⟩,⟨(R Z1204 u20 20),Z4146,(R Z1204 u20 20),(R Z1204 u20 20)⟩,Z2028,Z2863⟩,⟨⟨(R u12 Z520 12),Z3901,(R u12 Z520 12),(R u12 Z520 12)⟩,(R u92 (R Z1445 u76 76) 92),(R u110 (R u101 Z2304 101) 110),(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R u12 Z790 12),Z3999,(R u12 Z790 12),(R u12 Z790 12)⟩,Z1595,(R u110 Z2477 110),(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3500,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1068 85),Z4086,(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R u37 Z1873 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z353,Z3776,Z353,Z353⟩,⟨Z1233,Z4162,Z1233,Z1233⟩,Z2057,Z2900⟩,⟨⟨(R Z562 u76 76),Z3945,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1507,(R u110 Z2370 110),(R u57 Z3013 57)⟩,⟨⟨(R Z824 u76 76),Z4016,(R Z824 u76 76),(R Z824 u76 76)⟩,(R u92 Z1633 92),Z2589,Z3261⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3569,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 Z1106 85),Z4104,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u37 Z1915 37),Z2797⟩,⟨⟨(R u1 Z408 1),Z3830,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1310 u28 28),(R u106 Z2152 106),(R u57 Z2922 57)⟩,⟨⟨(R Z668 u69 69),(R Z3963 u20 20),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1547,Z2399,(R u92 Z3087 92)⟩,⟨⟨(R Z906 u20 20),(R Z4033 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,(R u101 (R u65 Z1704 65) 101),Z2639,Z3304⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3620,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u21 Z1145 21),Z4130,(R u21 Z1145 21),(R u21 Z1145 21)⟩,(R u101 Z1985 101),Z2838⟩,⟨⟨(R u12 Z471 12),Z3875,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u92 Z1370 92),Z2222,(R u121 Z2939 121)⟩,⟨⟨Z772,Z3980,Z772,Z772⟩,Z1569,Z2425,(R u121 Z3150 121)⟩,⟨⟨(R Z959 u20 20),Z4050,(R Z959 u20 20),(R Z959 u20 20)⟩,Z1785,Z2661,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3437,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u92 Z1030 92),Z4072,(R u92 Z1030 92),(R u92 Z1030 92)⟩,Z1847,Z2692⟩,⟨⟨Z300,Z3730,Z300,Z300⟩,⟨Z1216,Z4150,Z1216,Z1216⟩,Z2043,Z2875⟩,⟨⟨Z525,Z3908,Z525,Z525⟩,(R u21 Z1462 21),(R u101 Z2316 101),(R u121 Z2979 121)⟩,⟨⟨(R u12 Z794 12),Z4003,(R u12 Z794 12),(R u12 Z794 12)⟩,Z1599,Z2511,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3519,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,Z4090,Z1076,Z1076⟩,(R u101 Z1890 101),Z2766⟩,⟨⟨Z376,Z3783,Z376,Z376⟩,⟨(R u57 Z1242 57),Z4166,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u57 Z2076 57),Z2907⟩,⟨⟨(R u44 (R u12 Z572 12) 44),Z3949,(R u44 (R u12 Z572 12) 44),(R u44 (R u12 Z572 12) 44)⟩,Z1513,(R u110 (R u106 Z2374 106) 110),(R u121 Z3027 121)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4020 u20 20),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u92 Z1644 92),Z2593,Z3292⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3575,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1112 85),Z4108,(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u110 (R u101 Z1936 101) 110),Z2803⟩,⟨⟨(R u65 Z434 65),Z3841,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1314 u28 28),Z2170,(R u57 Z2926 57)⟩,⟨⟨(R Z694 u46 46),Z3967,(R Z694 u46 46),(R Z694 u46 46)⟩,Z1553,Z2409,(R Z3099 u108 108)⟩,⟨⟨Z924,Z4037,Z924,Z924⟩,(R u106 Z1749 106),Z2644,Z3308⟩⟩,⟨⟨⟨Z177,Z3645,Z177,Z177⟩,⟨(R u85 Z1158 85),Z4134,(R u85 Z1158 85),(R u85 Z1158 85)⟩,(R u101 Z1995 101),Z2842⟩,⟨⟨(R u106 Z492 106),Z3879,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u92 Z1421 92),(R u44 (R u12 Z2232 12) 44),(R u121 Z2943 121)⟩,⟨⟨Z776,Z3984,Z776,Z776⟩,Z1573,Z2429,(R Z3180 u64 64)⟩,⟨⟨Z972,Z4055,Z972,Z972⟩,Z1798,Z2676,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3452,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1038,Z4076,Z1038,Z1038⟩,Z1857,Z2700⟩,⟨⟨Z331,Z3756,Z331,Z331⟩,⟨Z1222,Z4154,Z1222,Z1222⟩,Z2048,(R Z2884 u64 64)⟩,⟨⟨Z551,Z3915,Z551,Z551⟩,(R u85 Z1487 85),(R u110 Z2358 110),Z2999⟩,⟨⟨Z805,Z4008,Z805,Z805⟩,Z1606,Z2560,Z3242⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3525,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 Z1080 21),Z4095,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u101 Z1895 101),Z2771⟩,⟨⟨Z396,Z3789,Z396,Z396⟩,(R u121 Z1265 121),(R u121 (R u106 Z2093 106) 121),Z2911⟩,⟨⟨Z621,Z3954,Z621,Z621⟩,Z1518,Z2385,(R u121 Z3037 121)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4025 u20 20),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1659,Z2615,Z3296⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3602,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1131 21),Z4112,(R u21 Z1131 21),(R u21 Z1131 21)⟩,(R u101 Z1941 101),Z2812⟩,⟨⟨(R u65 Z443 65),Z3860,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1341,Z2211,(R u121 Z2930 121)⟩,⟨⟨Z724,Z3972,Z724,Z724⟩,Z1558,Z2414,(R u57 Z3112 57)⟩,⟨⟨Z930,Z4042,Z930,Z930⟩,(R u106 Z1753 106),Z2648,Z3313⟩⟩,⟨⟨⟨Z186,Z3663,Z186,Z186⟩,⟨(R u85 Z1169 85),Z4138,(R u85 Z1169 85),(R u85 Z1169 85)⟩,(R u101 Z2000 101),Z2852⟩,⟨⟨(R u106 Z505 106),Z3883,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u92 Z1427 92),(R u44 (R u12 Z2242 12) 44),(R u57 Z2947 57)⟩,⟨⟨Z780,Z3988,Z780,Z780⟩,Z1582,Z2434,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨Z983,Z4059,Z983,Z983⟩,Z1808,Z2680,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3465,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1062 85),Z4080,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1867,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z336,Z3763,Z336,Z336⟩,⟨Z1227,Z4158,Z1227,Z1227⟩,Z2052,Z2891⟩,⟨⟨Z558,Z3941,Z558,Z558⟩,Z1500,(R u110 Z2365 110),(R u57 Z3003 57)⟩,⟨⟨Z813,Z4012,Z813,Z813⟩,(R (R Z1629 u28 28) u64 64),Z2566,Z3252⟩⟩,⟨⟨⟨Z88,Z3563,Z88,Z88⟩,⟨(R u21 Z1086 21),Z4099,(R u21 Z1086 21),(R u21 Z1086 21)⟩,(R u101 (R Z1904 u69 69) 101),Z2793⟩,⟨⟨Z403,Z3825,Z403,Z403⟩,(R u121 Z1280 121),(R u121 Z2106 121),(R u57 Z2918 57)⟩,⟨⟨(R Z644 u5 5),Z3959,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1530,Z2391,(R u121 Z3041 121)⟩,⟨⟨Z883,(R Z4029 u20 20),Z883,Z883⟩,(R u37 (R u1 Z1678 1) 37),Z2623,Z3300⟩⟩,⟨⟨⟨Z139,Z3615,Z139,Z139⟩,⟨(R u21 Z1141 21),Z4126,(R u21 Z1141 21),(R u21 Z1141 21)⟩,(R u37 Z1961 37),Z2823⟩,⟨⟨Z455,Z3866,Z455,Z455⟩,(R Z1365 u28 28),(R Z2218 u108 108),(R u121 Z2935 121)⟩,⟨⟨Z747,Z3976,Z747,Z747⟩,Z1562,Z2418,(R u121 Z3137 121)⟩,⟨⟨Z936,Z4046,Z936,Z936⟩,(R u106 Z1758 106),Z2653,Z3318⟩⟩,⟨⟨⟨Z262,Z3670,Z262,Z262⟩,⟨Z1190,Z4142,Z1190,Z1190⟩,Z2020,Z2856⟩,⟨⟨(R u12 Z515 12),Z3896,(R u12 Z515 12),(R u12 Z515 12)⟩,(R u92 Z1435 92),(R u37 Z2287 37),(R u57 Z2953 57)⟩,⟨⟨Z785,Z3993,Z785,Z785⟩,Z1588,(R u110 Z2464 110),(R u110 Z3204 110)⟩,⟨⟨(R u92 Z1017 92),Z4063,(R u92 Z1017 92),(R u92 Z1017 92)⟩,Z1813,Z2684,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3408,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u92 Z1026 92),Z4069,(R u92 Z1026 92),(R u92 Z1026 92)⟩,Z1819,Z2689⟩,⟨⟨Z289,Z3722,Z289,Z289⟩,⟨(R Z1205 u20 20),Z4147,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2030,Z2866⟩,⟨⟨(R u12 Z521 12),Z3902,(R u12 Z521 12),(R u12 Z521 12)⟩,(R u21 Z1449 21),(R u110 (R u101 Z2307 101) 110),(R u121 Z2976 121)⟩,⟨⟨Z791,Z4000,Z791,Z791⟩,Z1596,(R Z2486 u108 108),(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3501,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1069 85),Z4087,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u37 Z1879 37),Z2753⟩,⟨⟨Z363,Z3778,Z363,Z363⟩,⟨Z1234,Z4163,Z1234,Z1234⟩,Z2058,Z2901⟩,⟨⟨(R Z563 u76 76),Z3946,(R Z563 u76 76),(R Z563 u76 76)⟩,Z1510,(R u110 Z2371 110),(R u57 Z3014 57)⟩,⟨⟨(R Z828 u76 76),(R Z4017 u20 20),(R Z828 u76 76),(R Z828 u76 76)⟩,(R u92 Z1637 92),Z2590,Z3262⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3570,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u85 Z1108 85),Z4105,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u101 Z1932 101),Z2798⟩,⟨⟨(R u1 Z415 1),Z3832,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1311 u28 28),(R u110 (R u106 Z2161 106) 110),(R u57 Z2923 57)⟩,⟨⟨(R Z669 u69 69),Z3964,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1549,Z2401,(R u92 Z3091 92)⟩,⟨⟨Z920,Z4034,Z920,Z920⟩,Z1712,Z2641,Z3305⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3632,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1154,Z4131,Z1154,Z1154⟩,(R u101 Z1986 101),Z2839⟩,⟨⟨(R u12 Z473 12),Z3876,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u92 Z1373 92),(R u44 Z2229 44),(R u121 Z2940 121)⟩,⟨⟨Z773,(R Z3981 u20 20),Z773,Z773⟩,Z1570,Z2426,Z3155⟩,⟨⟨Z967,Z4051,Z967,Z967⟩,Z1787,Z2664,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3439,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u92 Z1032 92),Z4073,(R u92 Z1032 92),(R u92 Z1032 92)⟩,Z1848,Z2693⟩,⟨⟨Z305,Z3735,Z305,Z305⟩,⟨Z1217,Z4151,Z1217,Z1217⟩,Z2044,(R Z2880 u64 64)⟩,⟨⟨Z528,Z3909,Z528,Z528⟩,(R u21 Z1467 21),(R u101 Z2317 101),(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u12 Z795 12),Z4004,(R u12 Z795 12),(R u12 Z795 12)⟩,Z1600,(R u121 Z2516 121),Z3237⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3521,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1077 21),Z4092,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u101 Z1891 101),Z2767⟩,⟨⟨Z378,Z3784,Z378,Z378⟩,⟨(R u57 Z1245 57),Z4167,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u57 Z2080 57),Z2908⟩,⟨⟨(R u44 (R u12 Z578 12) 44),Z3951,(R u44 (R u12 Z578 12) 44),(R u44 (R u12 Z578 12) 44)⟩,Z1515,(R u110 Z2375 110),(R u121 Z3028 121)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4021 u20 20),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u92 Z1649 92),Z2594,Z3293⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3577,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1128,Z4109,Z1128,Z1128⟩,(R u101 Z1937 101),Z2804⟩,⟨⟨(R u65 Z437 65),Z3854,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u92 Z1317 92),(R u44 Z2171 44),(R u57 Z2927 57)⟩,⟨⟨(R Z697 u46 46),Z3968,(R Z697 u46 46),(R Z697 u46 46)⟩,Z1554,Z2411,Z3105⟩,⟨⟨Z925,Z4038,Z925,Z925⟩,Z1750,Z2645,Z3309⟩⟩,⟨⟨⟨Z179,Z3649,Z179,Z179⟩,⟨(R u85 Z1159 85),Z4135,(R u85 Z1159 85),(R u85 Z1159 85)⟩,(R u101 Z1996 101),Z2849⟩,⟨⟨(R u106 Z495 106),Z3880,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u92 Z1422 92),(R u44 (R u12 Z2233 12) 44),(R u121 Z2944 121)⟩,⟨⟨Z777,Z3985,Z777,Z777⟩,Z1574,Z2431,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z980,Z4056,Z980,Z980⟩,Z1799,Z2677,Z3337⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3454,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4077,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1860,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z333,Z3758,Z333,Z333⟩,⟨Z1223,Z4155,Z1223,Z1223⟩,Z2049,(R Z2885 u64 64)⟩,⟨⟨Z554,Z3916,Z554,Z554⟩,(R u85 Z1488 85),(R u110 Z2359 110),(R u57 Z3000 57)⟩,⟨⟨Z806,Z4009,Z806,Z806⟩,Z1608,Z2562,Z3245⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3540,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 Z1081 21),Z4096,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u101 Z1896 101),Z2790⟩,⟨⟨Z399,Z3792,Z399,Z399⟩,(R u121 Z1268 121),(R u121 (R u106 Z2096 106) 121),(R u57 Z2914 57)⟩,⟨⟨Z622,Z3956,Z622,Z622⟩,Z1519,Z2388,(R u121 Z3038 121)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4026 u20 20),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u37 (R u1 Z1666 1) 37),Z2616,Z3297⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3608,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u21 Z1132 21),Z4113,(R u21 Z1132 21),(R u21 Z1132 21)⟩,Z1958,Z2813⟩,⟨⟨(R u65 Z446 65),Z3861,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1362 u28 28),Z2214,(R u121 Z2931 121)⟩,⟨⟨Z736,Z3973,Z736,Z736⟩,Z1559,Z2415,(R u57 Z3117 57)⟩,⟨⟨Z932,Z4043,Z932,Z932⟩,Z1754,Z2649,Z3314⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3665,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u85 Z1170 85),Z4139,(R u85 Z1170 85),(R u85 Z1170 85)⟩,Z2009,Z2853⟩,⟨⟨(R Z506 u76 76),Z3884,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u92 Z1429 92),(R u44 (R u12 Z2243 12) 44),(R u57 Z2948 57)⟩,⟨⟨(R u12 Z782 12),Z3990,(R u12 Z782 12),(R u12 Z782 12)⟩,Z1583,Z2435,(R u110 Z3192 110)⟩,⟨⟨Z984,Z4060,Z984,Z984⟩,Z1809,Z2681,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3467,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1064 85),Z4083,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R Z1868 u108 108),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z344,Z3764,Z344,Z344⟩,⟨Z1229,Z4159,Z1229,Z1229⟩,Z2054,Z2893⟩,⟨⟨(R Z559 u76 76),Z3942,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1501,(R u110 (R u106 Z2366 106) 110),(R u57 Z3010 57)⟩,⟨⟨Z818,Z4013,Z818,Z818⟩,(R Z1630 u64 64),Z2583,Z3258⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3564,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1103 85),Z4100,(R u85 Z1103 85),(R u85 Z1103 85)⟩,Z1905,Z2794⟩,⟨⟨Z404,Z3826,Z404,Z404⟩,Z1282,(R u121 Z2109 121),(R u57 Z2919 57)⟩,⟨⟨Z645,Z3960,Z645,Z645⟩,Z1533,Z2392,Z3052⟩,⟨⟨Z901,(R Z4030 u20 20),Z901,Z901⟩,(R u101 (R u65 Z1692 65) 101),Z2626,Z3301⟩⟩,⟨⟨⟨Z141,Z3616,Z141,Z141⟩,⟨(R u21 Z1142 21),Z4127,(R u21 Z1142 21),(R u21 Z1142 21)⟩,(R u37 Z1969 37),Z2824⟩,⟨⟨Z459,Z3868,Z459,Z459⟩,(R Z1366 u28 28),(R Z2219 u108 108),(R u121 Z2936 121)⟩,⟨⟨Z749,Z3977,Z749,Z749⟩,Z1563,Z2420,(R u121 Z3138 121)⟩,⟨⟨Z954,Z4047,Z954,Z954⟩,Z1761,Z2655,Z3319⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3701,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1191,Z4143,Z1191,Z1191⟩,Z2021,Z2858⟩,⟨⟨(R u12 Z517 12),Z3897,(R u12 Z517 12),(R u12 Z517 12)⟩,(R u92 Z1438 92),(R u37 Z2291 37),(R u57 Z2955 57)⟩,⟨⟨Z787,Z3994,Z787,Z787⟩,Z1589,Z2469,Z3206⟩,⟨⟨Z1018,Z4064,Z1018,Z1018⟩,Z1814,Z2685,Z3378⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
