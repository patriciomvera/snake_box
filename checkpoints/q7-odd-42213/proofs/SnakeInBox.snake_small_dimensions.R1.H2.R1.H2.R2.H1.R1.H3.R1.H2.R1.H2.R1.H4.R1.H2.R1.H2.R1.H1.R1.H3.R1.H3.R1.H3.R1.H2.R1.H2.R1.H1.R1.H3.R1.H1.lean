import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260715) (lf 57349) (lf 57349)) (node (lf 106113677893777) (lf 117660629778496) (lf 106113677893777) (lf 106113677893777)) (lf 55531042054213) (lf 130307766132933)) (node (node (lf 6198790635083801870468) (lf 3162467) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879686285) (lf 136354743648356) (lf 11879686285) (lf 11879686285)) (lf 745549) (lf 139104127590605)) (node (node (lf 7822122132367603810436) (lf 13087473688) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11437512784544503578646) (lf 51132995510293) (lf 7852433461)) (node (node (lf 981886983818403986) (lf 15033172003) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115557138605) (lf 123709622493337) (lf 16510730430))) (node (node (node (lf 2483101701) (lf 3277117) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 15033983072) (lf 1351717) (lf 1351717)) (lf 7822338331541218279556) (lf 131407277777095)) (node (node (lf 927837190414786694) (lf 3482023) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040468655) (lf 7315496973) (lf 7584211053)) (node (node (lf 84022336846697872777953286) (lf 98966515908636) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 16711606441) (lf 65427317907527) (lf 7986798679)) (node (node (lf 846764701413228692) (lf 12215189558) (lf 846764701413228692) (lf 846764701413228692)) (lf 35738356244511) (lf 6376087635) (lf 3227907))) (node (node (node (lf 4764803079) (lf 3293511) (lf 4764803079) (lf 4764803079)) (node (lf 10847144912192639614982) (lf 126457259802696) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 127008023060679) (lf 62129454227529)) (node (node (lf 14161207443) (lf 3309947) (lf 14161207443) (lf 14161207443)) (lf 97318390276241) (lf 16040730831) (lf 1007699)) (node (node (lf 7896026205551489900690) (lf 11275583518) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 1116998272919339160) (lf 1777753) (lf 16712114409)) (node (node (lf 105014031999119) (lf 105565196386356) (lf 105014031999119) (lf 105014031999119)) (lf 12819325087) (lf 105181121531399715726917660) (lf 3358995))) (node (node (node (lf 40133852209159) (lf 3490133) (lf 40133852209159) (lf 40133852209159)) (node (lf 483363) (lf 126458199326806) (lf 483363) (lf 483363)) (lf 99135754491495030974873608) (lf 1049465172316979368)) (node (node (lf 46731190509573) (lf 117657408552976) (lf 46731190509573) (lf 46731190509573)) (lf 29140480991253) (lf 941365585509941392) (lf 2056403)) (node (node (lf 10805780629) (lf 1376291) (lf 10805780629) (lf 10805780629)) (lf 35738222026805) (lf 66526963769417) (lf 68727731888189)) (node (node (lf 53330676293661) (lf 13087719478) (lf 53330676293661) (lf 53330676293661)) (lf 12953559217) (lf 15101198496) (lf 3522845)))) (node (node (node (node (lf 1106053) (lf 3375413) (lf 1106053) (lf 1106053)) (node (lf 123708011454617) (lf 12885778496) (lf 123708011454617) (lf 123708011454617)) (lf 55531042021381) (lf 8707908163813707907236)) (node (node (lf 9887797121270329483268) (lf 3391845) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 15906218149) (lf 136354877866086) (lf 15906218149) (lf 15906218149)) (lf 12175328519692063703106) (lf 1135037413930598604)) (node (node (lf 30238247673875) (lf 123155503644696) (lf 30238247673875) (lf 30238247673875)) (lf 12819292339) (lf 102762974708232082422267924) (lf 16712114357)) (node (node (lf 51131384602653) (lf 15435874339) (lf 51131384602653) (lf 51131384602653)) (lf 139101174472877) (lf 136904298930377) (lf 8389599297))) (node (node (node (lf 4630683653) (lf 3375425) (lf 4630683653) (lf 4630683653)) (node (lf 125905692598437) (lf 876611) (lf 125905692598437) (lf 125905692598437)) (lf 47834058006599) (lf 9076870068535266394278)) (node (node (lf 82209907429028706310520840) (lf 3506547) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 12819226767) (lf 15906480325) (lf 7584194665)) (node (node (lf 118208171548823) (lf 109961632350236) (lf 118208171548823) (lf 118208171548823)) (lf 16711688373) (lf 103367511432038939215151126) (lf 16712130791)) (node (node (lf 1302559) (lf 13423149128) (lf 1302559) (lf 1302559)) (lf 34638576148511) (lf 16846119067) (lf 3326211))) (node (node (node (lf 4765048839) (lf 3457353) (lf 4765048839) (lf 4765048839)) (node (lf 127004935774343) (lf 138551887888456) (lf 127004935774343) (lf 127004935774343)) (lf 118211393151111) (lf 136904835916005)) (node (node (lf 15944596496403) (lf 3539325) (lf 15944596496403) (lf 15944596496403)) (lf 3691421747) (lf 16040714383) (lf 679987)) (node (node (lf 13745439023113) (lf 10603749406) (lf 13745439023113) (lf 13745439023113)) (lf 4094124059) (lf 48934106603545) (lf 8389615707)) (node (node (lf 855771900802154638) (lf 116560312827956) (lf 855771900802154638) (lf 855771900802154638)) (lf 12819226783) (lf 53332690001951) (lf 3522835))) (node (node (node (lf 9740205138888510980100) (lf 3473751) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1532077) (lf 138552827412566) (lf 1532077) (lf 1532077)) (lf 114912455614661) (lf 876643)) (node (node (lf 99516339626131) (lf 9664593936) (lf 99516339626131) (lf 99516339626131)) (lf 11363716799950764785684) (lf 5704933395) (lf 1728691)) (node (node (lf 17044376608787) (lf 12214255651) (lf 17044376608787) (lf 17044376608787)) (lf 35738221977629) (lf 123709622509781) (lf 139104664527037)) (node (node (lf 87046201075363972919820304) (lf 123157516910646) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1597507) (lf 6913040483) (lf 3326241)))) (node (node (node (node (lf 1204359) (lf 3506485) (lf 1204359) (lf 1204359)) (node (lf 303139) (lf 138551351017536) (lf 303139) (lf 303139)) (lf 125907840344261) (lf 1892455)) (node (node (lf 112710479126669) (lf 3359079) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433647) (lf 16643981419) (lf 1433647) (lf 1433647)) (lf 1695939) (lf 62129856897103)) (node (node (lf 30238247673863) (lf 15771828248) (lf 30238247673863) (lf 30238247673863)) (lf 12953510069) (lf 119311307415701) (lf 16443547861)) (node (node (lf 85837127663781805736230924) (lf 1925283) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 139100905971869) (lf 8265118743802991411352) (lf 8121098337))) (node (node (node (lf 11074117765) (lf 3547567) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436549) (lf 16643981379) (lf 125906229436549) (lf 125906229436549)) (lf 56629748359175) (lf 1908841)) (node (node (lf 7674638256168252850312) (lf 3449251) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416622097) (lf 1695823) (lf 974965)) (node (node (lf 118208171532435) (lf 126454307012636) (lf 118208171532435) (lf 118208171532435)) (lf 12953395353) (lf 119311441649815) (lf 2023639)) (node (node (lf 86441664369572614550798358) (lf 15302197348) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12953575611) (lf 51133398294557) (lf 3547567))) (node (node (node (lf 10134610055) (lf 3244363) (lf 10134610055) (lf 10134610055)) (node (lf 6715398561535624495238) (lf 126458065109076) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 8486430125394151096454) (lf 136904835915945)) (node (node (lf 46731190509587) (lf 86871082516496) (lf 46731190509587) (lf 46731190509587)) (lf 3691405331) (lf 62128917192777) (lf 2007267)) (node (node (lf 10330320810210796666888) (lf 117658348077086) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 8254873627) (lf 66526426882121) (lf 16980598971)) (node (node (lf 18144022437905) (lf 126455917625396) (lf 18144022437905) (lf 18144022437905)) (lf 4362592317) (lf 1843297) (lf 3473689))) (node (node (node (lf 110512261111943) (lf 3244381) (lf 110512261111943) (lf 110512261111943)) (node (lf 1532067) (lf 15772418144) (lf 1532067) (lf 1532067)) (lf 128107132035269) (lf 1925347)) (node (node (lf 117108525703317) (lf 86871619387416) (lf 117108525703317) (lf 117108525703317)) (lf 12685058213) (lf 14698586323) (lf 8121131109)) (node (node (lf 102815008792731) (lf 1335363) (lf 102815008792731) (lf 102815008792731)) (lf 68723570810909) (lf 123709622509769) (lf 139105000063164)) (node (node (lf 123705863954589) (lf 15772074038) (lf 123705863954589) (lf 123705863954589)) (lf 811075) (lf 1876069) (lf 3309861)))) (node (node (node (node (lf 1597587) (lf 3473719) (lf 1597587) (lf 1597587)) (node (lf 1351843) (lf 14228676692) (lf 1351843) (lf 1351843)) (lf 125908377247941) (lf 108203214782563847118798886)) (node (node (lf 96217938927759) (lf 3539303) (lf 96217938927759) (lf 96217938927759)) (node (lf 91277957943850287122137102) (lf 16643981424) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1679437) (lf 16040911023)) (node (node (lf 47832446984211) (lf 86871887822876) (lf 47832446984211) (lf 47832446984211)) (lf 12953510057) (lf 9002984002601856041108) (lf 2023543)) (node (node (lf 103914386186389) (lf 16644333688) (lf 103914386186389) (lf 103914386186389)) (lf 9298010295745849426076) (lf 1794139) (lf 1729450434685042752))) (node (node (node (lf 7231862348606289805445) (lf 3260741) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 56628540203047) (lf 116561655005256) (lf 56628540203047) (lf 56628540203047)) (lf 98531217821735768159698950) (lf 66528037642343)) (node (node (lf 10403094675) (lf 3162491) (lf 10403094675) (lf 10403094675)) (lf 106114751783081) (lf 6375989319) (lf 1007735)) (node (node (lf 118209782210711) (lf 136349911810076) (lf 118209782210711) (lf 118209782210711)) (lf 864791196094234776) (lf 1108004270019068054) (lf 16577650871)) (node (node (lf 105014166282391) (lf 1376368) (lf 105014166282391) (lf 105014166282391)) (lf 12953575599) (lf 68725987057693) (lf 3326217))) (node (node (node (lf 13355901063) (lf 3375445) (lf 13355901063) (lf 13355901063)) (node (lf 11879653513) (lf 136353669906516) (lf 11879653513) (lf 11879653513)) (lf 40136939708425) (lf 128108474212521)) (node (node (lf 46731190542357) (lf 105562780467216) (lf 46731190542357) (lf 46731190542357)) (lf 12282388627) (lf 123709085556937) (lf 2023651)) (node (node (lf 10330573015638421454856) (lf 10604077086) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12550824091) (lf 53332287332377) (lf 2072701)) (node (node (lf 53330676293663) (lf 136351522422836) (lf 53330676293663) (lf 53330676293663)) (lf 11806208975238779502624) (lf 123709622460577) (lf 3277083))) (node (node (node (lf 110511187370117) (lf 3244383) (lf 110511187370117) (lf 110511187370117)) (node (lf 4094009381) (lf 126459138850916) (lf 4094009381) (lf 4094009381)) (lf 8560262138234951729288) (lf 62129722662989)) (node (node (lf 117108525670533) (lf 98966247473176) (lf 117108525670533) (lf 117108525670533)) (lf 1499191) (lf 14698569875) (lf 8389566549)) (node (node (lf 120407194820755) (lf 14227767331) (lf 120407194820755) (lf 120407194820755)) (lf 139101174472891) (lf 119311441666201) (lf 16779231470)) (node (node (lf 123705863954577) (lf 12885450816) (lf 123705863954577) (lf 123705863954577)) (lf 1859779) (lf 107598678076773038304280644) (lf 3309863))))) (node (node (node (node (node (lf 286725) (lf 3309867) (lf 286725) (lf 286725)) (node (lf 123705863938193) (lf 123158187999296) (lf 123705863938193) (lf 123705863938193)) (lf 46734143692805) (lf 130307497435301)) (node (node (lf 7379454317793767399558) (lf 3309923) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 15906250925) (lf 138553766936676) (lf 15906250925) (lf 15906250925)) (lf 745551) (lf 139104127590573)) (node (node (lf 7822230218758660702340) (lf 109961363914776) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11437512780695877238806) (lf 102762974726248130400632900) (lf 16980582645)) (node (node (lf 981886983952621714) (lf 15033720928) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115557138589) (lf 136903762026697) (lf 137455464202430))) (node (node (node (lf 4630585349) (lf 3326269) (lf 4630585349) (lf 4630585349)) (node (lf 55528894341157) (lf 15301640259) (lf 55528894341157) (lf 55528894341157)) (lf 8412634141899923931268) (lf 128108608413863)) (node (node (lf 927837191354318991) (lf 3359091) (lf 927837191354318991) (lf 927837191354318991)) (lf 12819226791) (lf 14027432133) (lf 62129856946257)) (node (node (lf 87421443301523) (lf 100066027552796) (lf 87421443301523) (lf 87421443301523)) (lf 16711606425) (lf 52232641372183) (lf 7986798647)) (node (node (lf 846764701413228684) (lf 12886278208) (lf 846764701413228684) (lf 846764701413228684)) (lf 35738356211759) (lf 8255168603) (lf 3252619))) (node (node (node (lf 2617368583) (lf 3342663) (lf 2617368583) (lf 2617368583)) (node (lf 96218610196615) (lf 13422649416) (lf 96218610196615) (lf 96218610196615)) (lf 118210990497927) (lf 66527500738633)) (node (node (lf 12013756563) (lf 3342715) (lf 12013756563) (lf 12013756563)) (lf 106114751766673) (lf 14027448463) (lf 1007667)) (node (node (lf 7896026202252887867526) (lf 98966650126366) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1116998272785121432) (lf 53332287348821) (lf 16712114393)) (node (node (lf 720663361889681550) (lf 12080144436) (lf 720663361889681550) (lf 720663361889681550)) (lf 105015642808479) (lf 105181121517887267174711324) (lf 3391763))) (node (node (node (lf 13745036271621) (lf 3539285) (lf 13745036271621) (lf 13745036271621)) (node (lf 10994736881380318609442) (lf 15772336214) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 99135754527523827993837576) (lf 1117020816129196200)) (node (node (lf 46732801187861) (lf 123154966773776) (lf 46732801187861) (lf 46732801187861)) (lf 33538661720085) (lf 1728595) (lf 2056371)) (node (node (lf 14563877013) (lf 1376419) (lf 14563877013) (lf 14563877013)) (lf 33539064504349) (lf 53332287234073) (lf 8389369917)) (node (node (lf 35736342700049) (lf 109963377180726) (lf 35736342700049) (lf 35736342700049)) (lf 12953559201) (lf 123709555343520) (lf 3359007)))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 1204357) (lf 1204357)) (node (lf 123708011454609) (lf 15772155968) (lf 123708011454609) (lf 123708011454609)) (lf 97926090784102505085681668) (lf 9003056068993060733092)) (node (node (lf 86321394720901) (lf 3457381) (lf 86321394720901) (lf 86321394720901)) (node (lf 15906349229) (lf 138553901154406) (lf 15906349229) (lf 15906349229)) (lf 1695949) (lf 1067481769849749676)) (node (node (lf 47830433718291) (lf 125354526933016) (lf 47830433718291) (lf 47830433718291)) (lf 12819292327) (lf 102762974726246480931749908) (lf 16980549861)) (node (node (lf 85835946946058649289785356) (lf 15436374118) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 139101174472861) (lf 123709622395033) (lf 8389533793))) (node (node (node (lf 4630814725) (lf 3408193) (lf 4630814725) (lf 4630814725)) (node (lf 125906229469349) (lf 1925187) (lf 125906229469349) (lf 125906229469349)) (lf 56630151028807) (lf 9076843046387410583718)) (node (node (lf 6493974569610265067656) (lf 3252619) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040583343) (lf 13758931085) (lf 7584194641)) (node (node (lf 100615582834823) (lf 116558702215196) (lf 100615582834823) (lf 100615582834823)) (lf 12148088985) (lf 103367511405016791359471638) (lf 16712130775)) (node (node (lf 34636831121435) (lf 14228455508) (lf 34636831121435) (lf 34636831121435)) (lf 34638307647519) (lf 137453652033690) (lf 3350935))) (node (node (node (lf 10134560903) (lf 3490121) (lf 10134560903) (lf 10134560903)) (node (lf 127005875364007) (lf 117661971955796) (lf 127005875364007) (lf 127005875364007)) (lf 127008023044231) (lf 128108608659657)) (node (node (lf 29138736029715) (lf 3383707) (lf 29138736029715) (lf 29138736029715)) (lf 3959857203) (lf 1712209) (lf 111830139851395718072385586)) (node (node (lf 18143619768329) (lf 13087522846) (lf 18143619768329) (lf 18143619768329)) (lf 8254890043) (lf 53332287348809) (lf 13946297033705294348346)) (node (node (lf 1318945) (lf 117659824472116) (lf 1318945) (lf 1318945)) (lf 7084410014100092207262) (lf 52232909938719) (lf 3277079))) (node (node (node (lf 92918464454791) (lf 3490135) (lf 92918464454791) (lf 92918464454791)) (node (lf 1433763) (lf 125359358771296) (lf 1433763) (lf 1433763)) (lf 119310502125765) (lf 1007723)) (node (node (lf 117108525670547) (lf 136349106503696) (lf 117108525670547) (lf 117108525670547)) (lf 11363716796102272647188) (lf 6107619411) (lf 9224480056518695862450)) (node (node (lf 10404369013426501156891) (lf 12215148598) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 68723839311925) (lf 119311441764553) (lf 139105000128748)) (node (node (lf 88521357631641) (lf 125356540198966) (lf 88521357631641) (lf 88521357631641)) (lf 565315) (lf 106993846205060452603936802) (lf 3178789)))) (node (node (node (node (lf 1335431) (lf 3522869) (lf 1335431) (lf 1335431)) (node (lf 319523) (lf 13422362691) (lf 319523) (lf 319523)) (lf 125908377215173) (lf 57731273252903)) (node (node (lf 918828891648401540) (lf 3408231) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4228243495) (lf 16644923512) (lf 4228243495) (lf 4228243495)) (lf 1794255) (lf 62129856897071)) (node (node (lf 47830433718279) (lf 10201464856) (lf 47830433718279) (lf 47830433718279)) (lf 12282405033) (lf 1098997070630109380) (lf 16443547829)) (node (node (lf 88521223397525) (lf 917539) (lf 88521223397525) (lf 88521223397525)) (lf 139100905906333) (lf 9150593986187843240088) (lf 8121098305))) (node (node (node (lf 13221601413) (lf 3178821) (lf 13221601413) (lf 13221601413)) (node (lf 6641602578041397330052) (lf 16644595832) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 56630687948871) (lf 62129454243941)) (node (node (lf 7674638256168252833928) (lf 3473785) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446959) (lf 5436465223) (lf 958563)) (node (node (lf 118209782145171) (lf 10469859356) (lf 118209782145171) (lf 118209782145171)) (lf 16711688361) (lf 118211661586583) (lf 2023607)) (node (node (lf 86441664369572614550765582) (lf 15436415078) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115691372703) (lf 53332555767885) (lf 3383707))) (node (node (node (lf 11208351879) (lf 3260747) (lf 11208351879) (lf 11208351879)) (node (lf 8486285992611741450374) (lf 14227955796) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8486466157489704943750) (lf 128108608430249)) (node (node (lf 46732801122323) (lf 11275468816) (lf 46732801122323) (lf 46732801122323)) (lf 12282405043) (lf 62127843385361) (lf 2007251)) (node (node (lf 84628054144109948558278664) (lf 123155906297886) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12819341499) (lf 48934106505241) (lf 2056411)) (node (node (lf 35736342749209) (lf 12080472116) (lf 35736342749209) (lf 35736342749209)) (lf 4362592289) (lf 6510338141) (lf 3490073))) (node (node (node (lf 92918464454789) (lf 3277149) (lf 92918464454789) (lf 92918464454789)) (node (lf 1053944579064430754) (lf 15033303136) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 128107668971721) (lf 2056427)) (node (node (lf 117108257235077) (lf 10200834072) (lf 117108257235077) (lf 117108257235077)) (lf 12685058197) (lf 14295916691) (lf 8121131093)) (node (node (lf 120407194837147) (lf 1597603) (lf 120407194837147) (lf 120407194837147)) (lf 95509714830349899919622172) (lf 136904298930391) (lf 1139548161054703804)) (node (node (lf 106113677910169) (lf 12214730806) (lf 106113677910169) (lf 106113677910169)) (lf 1614019) (lf 55531981545509) (lf 3326245)))) (node (node (node (node (lf 873787397950718084) (lf 3506487) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368227) (lf 14362001475) (lf 1368227) (lf 1368227)) (lf 117111747289221) (lf 108203214755541699262988326)) (node (node (lf 113810124972175) (lf 3211625) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879702695) (lf 16912449648) (lf 11879702695) (lf 11879702695)) (lf 6241755205) (lf 131407143362735)) (node (node (lf 47830836371463) (lf 10469269532) (lf 47830836371463) (lf 47830836371463)) (lf 12953510041) (lf 1098995421161226388) (lf 8121147495)) (node (node (lf 103914386186381) (lf 16912449571) (lf 103914386186381) (lf 103914386186381)) (lf 9298023808193998979228) (lf 6376104027) (lf 3162371))) (node (node (node (lf 1105927) (lf 3342661) (lf 1105927) (lf 1105927)) (node (lf 56628540137479) (lf 117661166649416) (lf 56628540137479) (lf 56628540137479)) (lf 118211393167559) (lf 62129454243913)) (node (node (lf 12013707411) (lf 3187075) (lf 12013707411) (lf 12013707411)) (lf 97318524493969) (lf 7449862223) (lf 974947)) (node (node (lf 118209782145159) (lf 138548935098396) (lf 118209782145159) (lf 118209782145159)) (lf 1116998272919437480) (lf 9076770979996205891734) (lf 2039929)) (node (node (lf 87421577519247) (lf 16644374648) (lf 87421577519247) (lf 87421577519247)) (lf 12953575583) (lf 68725718556749) (lf 3178765))) (node (node (node (lf 13356032135) (lf 3391829) (lf 13356032135) (lf 13356032135)) (node (lf 15637815465) (lf 138552693194836) (lf 15637815465) (lf 15637815465)) (lf 57729259986953) (lf 136904835670185)) (node (node (lf 29138736029701) (lf 9664225296) (lf 29138736029701) (lf 29138736029701)) (lf 12550824083) (lf 123709085556881) (lf 2023635)) (node (node (lf 10330573015638421438472) (lf 10604118046) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 16845856923) (lf 66526426865737) (lf 8389615725)) (node (node (lf 18143888220177) (lf 138550545711156) (lf 18143888220177) (lf 18143888220177)) (lf 12953575613) (lf 15101264080) (lf 3326235))) (node (node (node (lf 110512261111941) (lf 3318163) (lf 110512261111941) (lf 110512261111941)) (node (lf 3020201997) (lf 15301697636) (lf 3020201997) (lf 3020201997)) (lf 8560262142083443769480) (lf 68727060930637)) (node (node (lf 117110136348821) (lf 100065759117336) (lf 117110136348821) (lf 117110136348821)) (lf 34638307581975) (lf 8043744303020015894674) (lf 8389566517)) (node (node (lf 120409073901723) (lf 14228414548) (lf 120409073901723) (lf 120409073901723)) (lf 103916399665309) (lf 136903762043033) (lf 137455464202430)) (node (node (lf 123708011454623) (lf 13087801408) (lf 123708011454623) (lf 123708011454623)) (lf 1613893) (lf 107598678076773038304280612) (lf 3162411))))) (node (node (node (node (node (lf 548869) (lf 3326251) (lf 548869) (lf 548869)) (node (lf 123708011454621) (lf 125357211287616) (lf 123708011454621) (lf 123708011454621)) (lf 55530236715013) (lf 9003074085041039229124)) (node (node (lf 7379454317793767399556) (lf 3342691) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12684992677) (lf 15435915366) (lf 12684992677) (lf 12684992677)) (lf 745539) (lf 130307497500845)) (node (node (lf 1237015) (lf 116558433779736) (lf 1237015) (lf 1237015)) (lf 11437512784544503480342) (lf 102762089264516544363790356) (lf 16712114405)) (node (node (lf 1286173) (lf 15301640227) (lf 1286173) (lf 1286173)) (lf 139101174472885) (lf 119311307448473) (lf 8389599345))) (node (node (node (lf 4630618117) (lf 3277119) (lf 4630618117) (lf 4630618117)) (node (lf 55528894275589) (lf 15435874371) (lf 55528894275589) (lf 55528894275589)) (lf 8412670172895966150788) (lf 131407143297191)) (node (node (lf 927837191354310790) (lf 3391859) (lf 927837191354310790) (lf 927837191354310790)) (lf 11745419407) (lf 15906513101) (lf 7584211025)) (node (node (lf 118207768879251) (lf 105563585773596) (lf 118207768879251) (lf 118207768879251)) (lf 12953493673) (lf 103367511432038939215151174) (lf 7986667575)) (node (node (lf 846763051944411276) (lf 1376323) (lf 846763051944411276) (lf 846763051944411276)) (lf 35738356211743) (lf 8255135771) (lf 3260675))) (node (node (node (lf 2617434119) (lf 3375433) (lf 2617434119) (lf 2617434119)) (node (lf 127005338443943) (lf 13422690376) (lf 127005338443943) (lf 127005338443943)) (lf 127007083520135) (lf 66528037642313)) (node (node (lf 14161240211) (lf 3416479) (lf 14161240211) (lf 14161240211)) (lf 106114751733905) (lf 16040714439) (lf 811091)) (node (node (lf 7896026205551489900678) (lf 100066161770526) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 4228358203) (lf 48934106603593) (lf 1121531563521933528)) (node (node (lf 855771900802187414) (lf 13087703092) (lf 855771900802187414) (lf 855771900802187414)) (lf 12819292335) (lf 53332690034775) (lf 3473683))) (node (node (node (lf 40133852209157) (lf 3359063) (lf 40133852209157) (lf 40133852209157)) (node (lf 1433773) (lf 14362214486) (lf 1433773) (lf 1433773)) (lf 99135754527527676485877768) (lf 893035)) (node (node (lf 46732801122309) (lf 125353990062096) (lf 46732801122309) (lf 46732801122309)) (lf 11363464594523139899412) (lf 5839167571) (lf 1859795)) (node (node (lf 7969714099905612644488) (lf 12080021539) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723570860085) (lf 66526963769369) (lf 114852565098911132447113276)) (node (node (lf 53328528744465) (lf 116560447045686) (lf 53328528744465) (lf 53328528744465)) (lf 12953460897) (lf 123709555343520) (lf 3490079)))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 1335429) (lf 1335429)) (node (lf 7084274890716363292816) (lf 12885819456) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 97926681079912863791333380) (lf 9003074083391570215076)) (node (node (lf 95117487743109) (lf 3506533) (lf 95117487743109) (lf 95117487743109)) (node (lf 15906218125) (lf 917611) (lf 15906218125) (lf 15906218125)) (lf 1679555) (lf 1135037413930401964)) (node (node (lf 30238650343447) (lf 126454038577176) (lf 30238650343447) (lf 30238650343447)) (lf 12819292311) (lf 102762974726248130400518164) (lf 16980549845)) (node (node (lf 85837127663781805736280084) (lf 1925155) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 103915996946589) (lf 136904298930329) (lf 8389533761))) (node (node (node (lf 10000343173) (lf 3506497) (lf 10000343173) (lf 10000343173)) (node (lf 125905424130181) (lf 917571) (lf 125905424130181) (lf 125905424130181)) (lf 56630687899719) (lf 9076870068535266164902)) (node (node (lf 7674566190327676371080) (lf 3375481) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040452239) (lf 15906480269) (lf 7584161841)) (node (node (lf 118207768879239) (lf 117658213859356) (lf 118207768879239) (lf 118207768879239)) (lf 16711590057) (lf 103367511432038939215052822) (lf 16712130743)) (node (node (lf 52231030448159) (lf 14362673238) (lf 52231030448159) (lf 52231030448159)) (lf 11732417495893935505438) (lf 53332555817045) (lf 3416479))) (node (node (node (lf 11208302727) (lf 3162443) (lf 11208302727) (lf 11208302727)) (node (lf 127005338427527) (lf 123159530176596) (lf 127005338427527) (lf 127005338427527)) (lf 8486466157489772093634) (lf 128108608659625)) (node (node (lf 46730922074131) (lf 3211649) (lf 46730922074131) (lf 46730922074131)) (lf 3557187603) (lf 62127843434569) (lf 2023669)) (node (node (lf 48930482233367) (lf 109961766567966) (lf 48930482233367) (lf 48930482233367)) (lf 4228341787) (lf 66526963769431) (lf 2072827)) (node (node (lf 18144022470681) (lf 123157382692916) (lf 18144022470681) (lf 18144022470681)) (lf 1581121) (lf 52232641437727) (lf 3375385))) (node (node (node (lf 110510650499207) (lf 3539287) (lf 110510650499207) (lf 110510650499207)) (node (lf 1532079) (lf 126458870415456) (lf 1532079) (lf 1532079)) (lf 128107132035271) (lf 1941739)) (node (node (lf 117110136283283) (lf 138548129792016) (lf 117110136283283) (lf 117110136283283)) (lf 93091568025196665124454420) (lf 5839151123) (lf 2007157)) (node (node (lf 10404369013426501148690) (lf 12885426211) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 33538661785629) (lf 136903762043093) (lf 1139548161054703804)) (node (node (lf 88521357631633) (lf 126456051843126) (lf 88521357631633) (lf 88521357631633)) (lf 581699) (lf 15504023779) (lf 3227941)))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 1597575) (lf 1597575)) (node (lf 417827) (lf 13423370312) (lf 417827) (lf 417827)) (lf 117111478853765) (lf 56631493189671)) (node (node (lf 87420906365063) (lf 3457383) (lf 87420906365063) (lf 87420906365063)) (node (lf 3154436111) (lf 16912449643) (lf 3154436111) (lf 3154436111)) (lf 1794243) (lf 13503521126143666798638)) (node (node (lf 47832447000599) (lf 136349643374616) (lf 47832447000599) (lf 47832447000599)) (lf 12282405017) (lf 972894631594852500) (lf 16443416757)) (node (node (lf 103914654638235) (lf 1335408) (lf 103914654638235) (lf 103914654638235)) (lf 7084401006900703232156) (lf 9150562459341049888920) (lf 8120967233))) (node (node (node (lf 13221666949) (lf 3195205) (lf 13221666949) (lf 13221666949)) (node (lf 8412490009117514285188) (lf 16912449603) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 56630687883271) (lf 66527500755045)) (node (node (lf 82814444134824463330082835) (lf 3506553) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 62126769446957) (lf 6376005711) (lf 958547)) (node (node (lf 100615985488007) (lf 15771861020) (lf 100615985488007) (lf 100615985488007)) (lf 16711688345) (lf 1108004270019068102) (lf 16577781975)) (node (node (lf 88521357615255) (lf 1376363) (lf 88521357615255) (lf 88521357615255)) (lf 12953575607) (lf 68725987057749) (lf 3178761))) (node (node (node (lf 13355835527) (lf 3293515) (lf 13355835527) (lf 13355835527)) (node (lf 11342766217) (lf 15772319828) (lf 11342766217) (lf 11342766217)) (lf 1646665) (lf 136904835899593)) (node (node (lf 15944596496389) (lf 98965710602256) (lf 15944596496389) (lf 15944596496389)) (lf 12550840499) (lf 123709085573321) (lf 2007219)) (node (node (lf 10330573015638421454868) (lf 125354929586206) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12685107355) (lf 66526426882073) (lf 2056379)) (node (node (lf 53328528793625) (lf 15772057652) (lf 53328528793625) (lf 53328528793625)) (lf 35738221944865) (lf 53332690051105) (lf 3522841))) (node (node (node (lf 110510650499205) (lf 3342685) (lf 110510650499205) (lf 110510650499205)) (node (lf 1417261) (lf 136354475212896) (lf 1417261) (lf 1417261)) (lf 8560262142083443769540) (lf 1941613)) (node (node (lf 117110136316053) (lf 10939990040) (lf 117110136316053) (lf 117110136316053)) (lf 16443154581) (lf 14698602707) (lf 8121131061)) (node (node (lf 120407060603027) (lf 13422362659) (lf 120407060603027) (lf 120407060603027)) (lf 106115557187765) (lf 123709622509721) (lf 139104597409980)) (node (node (lf 123705863954585) (lf 136351656640566) (lf 123705863954585) (lf 123705863954585)) (lf 1630403) (lf 57731139018789) (lf 3162407)))) (node (node (node (node (lf 1089541) (lf 3522871) (lf 1089541) (lf 1089541)) (node (lf 1466531) (lf 14362894422) (lf 1466531) (lf 1466531)) (lf 125907840311429) (lf 108203214782563847118569510)) (node (node (lf 96217938911367) (lf 3211631) (lf 96217938911367) (lf 96217938911367)) (node (lf 12819243183) (lf 138555109113976) (lf 12819243183) (lf 12819243183)) (lf 5167947789) (lf 16040714415)) (node (node (lf 47832447049751) (lf 10940022812) (lf 47832447049751) (lf 47832447049751)) (lf 16711688375) (lf 1098997070629994644) (lf 8121147479)) (node (node (lf 103914654638229) (lf 16912769148) (lf 103914654638229) (lf 103914654638229)) (lf 1564735) (lf 8255152219) (lf 3187075))) (node (node (node (lf 1543577607) (lf 3211591) (lf 1543577607) (lf 1543577607)) (node (lf 10846928735012479320070) (lf 123158724870216) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 127007486189767) (lf 66527500755017)) (node (node (lf 14161191059) (lf 3219847) (lf 14161191059) (lf 14161191059)) (lf 106114751783057) (lf 6375989263) (lf 974931)) (node (node (lf 6715326495144419672198) (lf 10603487262) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1116998272919437464) (lf 1108004270018969750) (lf 8121032793)) (node (node (lf 105014032031895) (lf 16912810108) (lf 105014032031895) (lf 105014032031895)) (lf 105015911309471) (lf 51132995575837) (lf 3244301))) (node (node (node (lf 7305658333200028598407) (lf 3424597) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8560081976655523119240) (lf 123159664394326) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 57729259970569) (lf 1117020816129425608)) (node (node (lf 46730922074117) (lf 109960827043856) (lf 46730922074117) (lf 46730922074117)) (lf 6863008549520194945170) (lf 123709085524113) (lf 2023603)) (node (node (lf 10805780631) (lf 136350046027806) (lf 10805780631) (lf 10805780631)) (lf 9224227824150620029082) (lf 48933972287513) (lf 8389615677)) (node (node (lf 35736342732825) (lf 105565330604086) (lf 35736342732825) (lf 35736342732825)) (lf 106115691421857) (lf 123709555343520) (lf 3440925))) (node (node (node (lf 110512261177481) (lf 3342687) (lf 110512261177481) (lf 110512261177481)) (node (lf 7315234829) (lf 15772450916) (lf 7315234829) (lf 7315234829)) (lf 8560262142083443753096) (lf 68726792429645)) (node (node (lf 117110136283269) (lf 105563317338136) (lf 117110136283269) (lf 117110136283269)) (lf 11437260579116744491030) (lf 1744981) (lf 7852564565)) (node (node (lf 837756402579759250) (lf 14362001443) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100906021045) (lf 123709622493385) (lf 16779231422)) (node (node (lf 106113677893785) (lf 109964048269376) (lf 106113677893785) (lf 106113677893785)) (lf 46734412161093) (lf 107598678058756990325784612) (lf 3195179))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3522863) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123705863905425) (lf 126456722931776) (lf 123705863905425) (lf 123705863905425)) (lf 55531042086981) (lf 9003074085041039229092)) (node (node (lf 42333143965709) (lf 3375461) (lf 42333143965709) (lf 42333143965709)) (node (lf 11611185293) (lf 15435956326) (lf 11611185293) (lf 11611185293)) (lf 876635) (lf 139104127393965)) (node (node (lf 17044108140563) (lf 117657945423896) (lf 17044108140563) (lf 17044108140563)) (lf 93696104730988573316399126) (lf 102762974726248130400632852) (lf 16712114389)) (node (node (lf 51131384569883) (lf 15302156388) (lf 51131384569883) (lf 51131384569883)) (lf 106115557073053) (lf 136903762026649) (lf 8389599329))) (node (node (node (lf 2483200005) (lf 3350935) (lf 2483200005) (lf 2483200005)) (node (lf 10773348923200854310916) (lf 15436636262) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1630279) (lf 9076870068535266394310)) (node (node (lf 1187857) (lf 3473779) (lf 1187857) (lf 1187857)) (lf 16040452263) (lf 14027432077) (lf 7584210993)) (node (node (lf 87421443301511) (lf 10469531676) (lf 87421443301511) (lf 87421443301511)) (lf 12953493657) (lf 103366625961301253300994070) (lf 2040055)) (node (node (lf 846764701413179532) (lf 1597608) (lf 846764701413179532) (lf 846764701413179532)) (lf 35738356146207) (lf 14698569883) (lf 3293443))) (node (node (node (lf 4764917767) (lf 3408201) (lf 4764917767) (lf 4764917767)) (node (lf 127005875314855) (lf 136352864600136) (lf 127005875314855) (lf 127005875314855)) (lf 127008023109831) (lf 13282196226605860044872)) (node (node (lf 1220629) (lf 3441021) (lf 1220629) (lf 1220629)) (lf 1466419) (lf 13893165199) (lf 811059)) (node (node (lf 1253401) (lf 105563719991326) (lf 1253401) (lf 1253401)) (lf 4094124083) (lf 66526426882133) (lf 2056315)) (node (node (lf 855771900802187406) (lf 109963242962996) (lf 855771900802187406) (lf 855771900802187406)) (lf 12819292319) (lf 53332690001999) (lf 3490067))) (node (node (node (lf 40133852274697) (lf 3408215) (lf 40133852274697) (lf 40133852274697)) (node (lf 1417379) (lf 136353804124246) (lf 1417379) (lf 1417379)) (lf 99135754527527676485861384) (lf 909419)) (node (node (lf 117108257235091) (lf 9664552976) (lf 117108257235091) (lf 117108257235091)) (lf 11363716799950764785700) (lf 6107603027) (lf 1859763)) (node (node (lf 1269787) (lf 12080930868) (lf 1269787) (lf 1269787)) (lf 35738221977645) (lf 66526426767385) (lf 139105067180221)) (node (node (lf 53330676293657) (lf 117659958689846) (lf 53330676293657) (lf 53330676293657)) (lf 869299194305052832) (lf 1859683) (lf 3522847)))) (node (node (node (node (lf 1597573) (lf 3473717) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 136352327729216) (lf 1335331) (lf 1335331)) (lf 117111747322053) (lf 9003074085041038983332)) (node (node (lf 95118293082253) (lf 3539301) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488437388) (lf 1925232) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1794253) (lf 1957999)) (node (node (lf 47830836387863) (lf 10201423896) (lf 47830836387863) (lf 47830836387863)) (lf 9076653868811560468630) (lf 117112149942421) (lf 16980549813)) (node (node (lf 85837127663780156267462668) (lf 1335403) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 139100905971885) (lf 136903761928345) (lf 8389402689))) (node (node (node (lf 13221568645) (lf 3522881) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 1597552) (lf 125906229502117) (lf 125906229502117)) (lf 47833655336967) (lf 9076870067985174806694)) (node (node (lf 7674638247921714299016) (lf 3408249) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8781505959783715618958) (lf 1062963875027648652) (lf 7583965233)) (node (node (lf 118209782161559) (lf 123155772080156) (lf 118209782161559) (lf 118209782161559)) (lf 16711590041) (lf 103367511432038389123694614) (lf 2023655)) (node (node (lf 52231030431767) (lf 15033761888) (lf 52231030431767) (lf 52231030431767)) (lf 106115691405471) (lf 68725718605909) (lf 3514795))) (node (node (node (lf 13355786375) (lf 3195211) (lf 13355786375) (lf 13355786375)) (node (lf 127005875298439) (lf 125358553464916) (lf 127005875298439) (lf 127005875298439)) (lf 7896134315035445444742) (lf 136904835915977)) (node (node (lf 29139004465171) (lf 85771570872336) (lf 29139004465171) (lf 29139004465171)) (lf 3959873587) (lf 62127843418185) (lf 2056437)) (node (node (lf 48929945346057) (lf 116558836432926) (lf 48929945346057) (lf 48929945346057)) (lf 8254906427) (lf 53332287348761) (lf 16980599003)) (node (node (lf 53328528793629) (lf 125356405981236) (lf 53328528793629) (lf 53328528793629)) (lf 35738356260897) (lf 12913153249393756454942) (lf 3408153))) (node (node (node (lf 110511187370119) (lf 3178845) (lf 110511187370119) (lf 110511187370119)) (node (lf 1925295) (lf 15033262176) (lf 1925295) (lf 1925295)) (lf 114912455614601) (lf 1958123)) (node (node (lf 86321931657349) (lf 85772107743256) (lf 86321931657349) (lf 86321931657349)) (lf 11363716799950764670996) (lf 14430150867) (lf 8389599349)) (node (node (lf 87421711769747) (lf 12886237248) (lf 87421711769747) (lf 87421711769747)) (lf 68723570810925) (lf 119311441764505) (lf 139105000128700)) (node (node (lf 106113677910173) (lf 12214689846) (lf 106113677910173) (lf 106113677910173)) (lf 680003) (lf 8634112179769926238370) (lf 3260709)))) (node (node (node (node (lf 1335443) (lf 3408183) (lf 1335443) (lf 1335443)) (node (lf 811043) (lf 14227767363) (lf 811043) (lf 811043)) (lf 125907571875973) (lf 108203214782563847118798918)) (node (node (lf 96216999387271) (lf 3506535) (lf 96216999387271) (lf 96216999387271)) (node (lf 7449468967) (lf 16913358972) (lf 7449468967) (lf 7449468967)) (lf 1053962173398220994) (lf 16040911055)) (node (node (lf 47830836371475) (lf 138548666662936) (lf 47830836371475) (lf 47830836371475)) (lf 16711606453) (lf 1098997070630109332) (lf 9298276040562678857908)) (node (node (lf 86322065875085) (lf 16643981347) (lf 86322065875085) (lf 86322065875085)) (lf 9298023808194401697948) (lf 9150593986187843141784) (lf 7584096321))) (node (node (node (lf 13221798021) (lf 3227973) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 16913031292) (lf 1368103) (lf 1368103)) (lf 98531217785703672605851654) (lf 57731273498697)) (node (node (lf 10134659219) (lf 3539321) (lf 10134659219) (lf 10134659219)) (lf 62126769446929) (lf 7449747535) (lf 958515)) (node (node (lf 118208171532423) (lf 10469900316) (lf 118208171532423) (lf 118208171532423)) (lf 16711491737) (lf 972895731106496662) (lf 16577781943)) (node (node (lf 105014166282395) (lf 1925288) (lf 105014166282395) (lf 105014166282395)) (lf 106115691307167) (lf 53332555767837) (lf 3227913))) (node (node (node (lf 11208417415) (lf 3342667) (lf 11208417415) (lf 11208417415)) (node (lf 15637749927) (lf 14227996756) (lf 15637749927) (lf 15637749927)) (lf 57729259987013) (lf 136904835899561)) (node (node (lf 29139004497941) (lf 100065222246416) (lf 29139004497941) (lf 29139004497941)) (lf 12550856883) (lf 123709085573265) (lf 2056439)) (node (node (lf 10330573011789929414664) (lf 126454441230366) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12819325083) (lf 53332287332425) (lf 16846119099)) (node (node (lf 35736342749201) (lf 12080513076) (lf 35736342749201) (lf 35736342749201)) (lf 4362575905) (lf 6510338081) (lf 3244315))) (node (node (node (lf 92919001325701) (lf 3211615) (lf 92919001325701) (lf 92919001325701)) (node (lf 4094042157) (lf 138553498501216) (lf 4094042157) (lf 4094042157)) (lf 7969930299079227113608) (lf 68727060930661)) (node (node (lf 99516339626117) (lf 11275534360) (lf 99516339626117) (lf 99516339626117)) (lf 9002857884217955877012) (lf 14430134419) (lf 8389566565)) (node (node (lf 120409073885339) (lf 13423108168) (lf 120409073885339) (lf 120409073885339)) (lf 106115557187741) (lf 136903762043081) (lf 16846282943)) (node (node (lf 106113677910161) (lf 138550679928886) (lf 106113677910161) (lf 106113677910161)) (lf 1728707) (lf 59930162274341) (lf 3211559)))) (node (node (node (node (lf 872488965) (lf 3178813) (lf 872488965) (lf 872488965)) (node (lf 1859747) (lf 15033172035) (lf 1859747) (lf 1859747)) (lf 125908377182341) (lf 128108608643271)) (node (node (lf 113811198828687) (lf 3285391) (lf 113811198828687) (lf 113811198828687)) (lf 11879702671) (lf 7315628109) (lf 1076488969238724782)) (node (node (lf 47832446984199) (lf 11275567132) (lf 47832446984199) (lf 47832446984199)) (lf 12282306713) (lf 1761367) (lf 8121147447)) (node (node (lf 720662262378037388) (lf 12080971828) (lf 720662262378037388) (lf 720662262378037388)) (lf 35738356244535) (lf 6241869851) (lf 3195139))) (node (node (node (lf 2617319431) (lf 3227975) (lf 2617319431) (lf 2617319431)) (node (lf 10847144907794593103878) (lf 125357748158536) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 113812943986823) (lf 66528037642341)) (node (node (lf 10403111059) (lf 3277179) (lf 10403111059) (lf 10403111059)) (lf 106114751766697) (lf 14027448519) (lf 974899)) (node (node (lf 7895918115861830975622) (lf 10940039198) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1116992775226982552) (lf 1108003719927611542) (lf 13872496543863466164312)) (node (node (lf 105014032031887) (lf 100067638165556) (lf 105014032031887) (lf 105014032031887)) (lf 12819325111) (lf 68725718556701) (lf 3522833))) (node (node (node (lf 1122313) (lf 3473749) (lf 1122313) (lf 1122313)) (node (lf 483375) (lf 125358687682646) (lf 483375) (lf 483375)) (lf 99135754527527676485877828) (lf 1117020816129425576)) (node (node (lf 46732801155093) (lf 116557896908816) (lf 46732801155093) (lf 46732801155093)) (lf 1482805) (lf 1008921229322191048) (lf 2056419)) (node (node (lf 14563877015) (lf 138549069316126) (lf 14563877015) (lf 14563877015)) (lf 1548349) (lf 66526426865689) (lf 68727732019293)) (node (node (lf 53328528777241) (lf 12214362166) (lf 53328528777241) (lf 53328528777241)) (lf 12953575585) (lf 15101264032) (lf 3490077))) (node (node (node (lf 110512261243017) (lf 3514795) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879686309) (lf 15301738596) (lf 11879686309) (lf 11879686309)) (lf 647245) (lf 68726792429613)) (node (node (lf 6641530511650192507012) (lf 10201096216) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11437512784544503578662) (lf 51132995625029) (lf 7852564533)) (node (node (lf 981871590655615122) (lf 14362632278) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100906021021) (lf 136904298930389) (lf 16779165886)) (node (node (lf 123705863938201) (lf 116561118134336) (lf 123705863938201) (lf 123705863938201)) (lf 55530505183301) (lf 107598678076771388835266596) (lf 3244331))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14923a5c66b0e95 0x27ca54fc4330b8e 0x14a2550c9ed0c72 0xee41394aa389ca) (w 0x23144444aa58762 0x14b435e85269113 0x1f343d988650a4f 0x1b3c3b8452d82b2)) (q (w 0x153c29347718eea 0x37c17447758b92 0x14d2553c2c90e02 0x232c4324aa98e62) (w 0x2052556c8451557 0xc043e68aaf9196 0x37c558c2c902aa 0x1824368860e9567))) (q (q (w 0x1e743f582268c13 0x282307c0070f36 0x15240aa40a1855a 0x1ccc1e54ab5822a) (w 0x1de255bc7790efe 0x5f255cc6db0dc2 0x1f320c9c1930172 0x2af62948abb9556)) (q (w 0x2afe35f86c90a51 0x145628e86d30a29 0x1dac28ec6e10a2d 0xb241804ac18e1a) (w 0x1daa562c11d1587 0x2b263868ac78e9a 0x2b2e27285450a0d 0x4a4566c7310a71)))) (q (q (q (w 0x151408e852a959f 0x14f2568c4e50e4a 0x10ec29bc5370db6 0x3f420a851895a7) (w 0x2b5e06b82e895ab 0x2b6636486b506d2 0x268a3bac10f0ee9 0x2b1a56dca0f066e)) (q (w 0x1c3c54e4ac78e06 0x1b5c3b54add8e12 0x28440fd895e95bf 0xc9c4d14ae194ee) (w 0xedc1394ae38656 0x17a430b43af875e 0x163c2c68a3c95cb 0x29d42c58a4695cf))) (q (q (w 0x16244844ae795ce 0x2b9e57389151206 0x145a574c74d0edd 0xcdc4cf4aeb81ea) (w 0x232c42c4aed93b2 0x7ec5074aef90ca 0x2b6a578ca7512ba 0xcc44dd4af3866a)) (q (w 0x254a56dcadb15e6 0x2ba20f9c20903e6 0x1422579c3850e1e 0x228c3654af595de) (w 0x1c0c3a248a38f66 0x2be6383874495ef 0x26ea57dc1fb0bbd 0x1dba57ec32b065e))))) (q (q (q (q (w 0x1d1257fc74d071e 0x2032580c7290c9e 0xeec3be480d9162 0x225445088689607) (w 0x2c1e5578808960b 0x216a584c6c50bf9 0x195c5024b0b918a 0x2452586c9a3141e)) (q (w 0x2c3e481890b0caa 0x268c4fe86591409 0x2c4e32c86049623 0x2c564d1831f13b9) (w 0x2c5418d83311341 0x2c5e18c88fc962b 0x2c6658a88fb11ee 0x110439a82470c55))) (q (q (w 0x268c4fe8a0713ba 0x11043154b1b9402 0x16941a8816c963b 0x2c6c3298a0686a3) (w 0x14ea2d2c9a313fa 0xccc48a4b1b8882 0x2c7e56d88f711fa 0x1f7442ec8b110b9)) (q (w 0x23f23eec1910a16 0x22c657188f7064a 0x280a590c40f0a25 0x2bb2591c9fd0b16) (w 0x1d343b64b2595fa 0x1cc4221853c964f 0x2bae38a8aea8a7b 0x1452594c2bf04e5)))) (q (q (q (w 0xb241754b2b881e 0xbbc35b82e4965b 0x1c2438189da85cb 0x1ebe3d787de85df) (w 0x1f7e381870d14b1 0x2b8c4e08331133d 0x1c3c38689c895c7 0x200c43d8854965f)) (q (w 0x6a598c2630912 0x1c343b74b338886 0x2cde1c2876e966b 0x1ad42864b398e1e) (w 0xd7c3b745058a0a 0x98c3d588048a1b 0x2cee369853a900b 0x2cf640588c5115d))) (q (q (w 0x17f259fc3bb0391 0x1c3c3b74b418d8e 0x1d441394b438722 0x2d1e3868516968b) (w 0x2d264cf831f137d 0x2d2419583151341 0x11e4251847a9693 0x2d36462880a9697)) (q (w 0x28ce4cc8a330035 0x2d3e18f833713e9 0x21845a8c87f1021 0x2d5628482eb16a7) (w 0x2d5e44588a110bd 0x242a5acc5fd0a12 0x9ca5adc9130c7e 0x1c9c57b4b5d877e)))))) (q (q (q (q (q (w 0x218643f886095ef 0x27025aac70116a9 0x2cca5afc9cd0412 0x8244ff4b3387ea) (w 0x8245004b61949a 0x7f45014b6394ba 0x7ac4a94b6583fe 0x19d43b841eb83fe)) (q (w 0x2da658588ae96cf 0x22425b5c1f50bbd 0x1d3c2d548919196 0x2dbe364850896db) (w 0x2ba2401c80304c5 0x7d42f14b718e1a 0x26bc19b8a7496e7 0x13e40ba85aa96eb))) (q (q (w 0x2dde3c9891282eb 0x1df259fc1fb167d 0x252c00d4b798d9e 0x16e40c8494b927e) (w 0x203640688c696f7 0x182a5bec3371359 0x1b241744b7f8826 0x2e0e2c187449703)) (q (w 0x1eb4110880b05c9 0x2e1e3a68778970b 0x1ffc5c4c8ab0f41 0xa243464b8b800e) (w 0x9ca5c6c6050c16 0x21421c7c37d071e 0x2e2624480071712 0x21425c7c2c905cd)))) (q (q (q (w 0x5cc2d54b919156 0x2e5634086049727 0x2e5e16d87510dd5 0x9ca5ccc2c905fd) (w 0x1ea25cdc37f0726 0x1b142fc47a98f56 0x2e7616b86ea8f57 0x206c5cfc87f10d5)) (q (w 0x16dc07185069743 0xa8c3c04ba38e02 0x10044fe4ba584a2 0x1c143a24ba7940a) (w 0x277419989a09753 0x2eb619989ac9757 0x28325d7c78f1402 0xccc3c78bb18f16))) (q (q (w 0x1ca43c082a304a2 0x2ece312805b0436 0x1e025dac4e50a0d 0x1e2c4dc4bb78616) (w 0x1ca45db8bb29773 0x15b43a24bb38c4a 0x1c945624bbb8e0e 0x2ef63aa8272958b)) (q (w 0x212a5dfcba10605 0x1ec43ea484b90fe 0x2f0620085028fab 0x231a5e1c0d91241) (w 0x1e84003485d90ba 0x1c1430247a18f46 0xa8c14d83e68f47 0x231e0b881c48537))))) (q (q (q (q (w 0x2f1651f86771489 0x2f1e4e38401139d 0x278a5e4c10502a9 0x20725e5c9eb0802) (w 0x914139481d8f62 0x2f3e0b881a2979b 0x204a5e8c0df1659 0x100c51f47b18f62)) (q (w 0x2e2c13148138812 0x2f4e199899e9717 0x98a5eac4d108bd 0x214424447ff8ffe) (w 0xdd61ba827290a3 0xdee1c6837b04e5 0xe36200864108bd 0x26f25ebc7531725))) (q (q (w 0x1ca45c34bd9865a 0x1e5c54d4bdb8c4a 0xc2c12883331422 0x1ca45ed87810546) (w 0x2f6e312805b0436 0x2e5a5eec6850c0d 0x23143e74b9789ee 0x2224423480b9016)) (q (w 0x1c0406f82ea97bf 0x2126450884897c3 0x37c5e14be38fa2 0x30e06182dc9787) (w 0x181a5f2c06711a5 0x2ecc5ed4be78d06 0x2f6e58587ce9767 0x1e6c0034be98a12)))) (q (q (q (w 0xccc4de479b8f3a 0x216c2834beb9422 0x2aac40447ad8f5a 0x2ad455d852a90b7) (w 0x2fb62728725022a 0xb245f7cbbf0a55 0x2ef25f8c725022a 0x2f6c0aa4bbd8ce6)) (q (w 0x8545f04bf38a0e 0x91c4d14bf58422 0x1ed63da806897ef 0x2fe639283a50609) (w 0x1224426879d0f69 0x1ed63a6877a8f3b 0xbf618286bf05f9 0x1e5c4f94305873a))) (q (q (w 0x2ff6087894497f7 0xa6e1c581ef0535 0x268a5ffc32d1345 0x1e5c5004c018f2e) (w 0x301602f81589807 0x14aa603c41f0c15 0x20541814c098d92 0x5bc0d047b38f66)) (q (w 0x1f4c5a882e8902b 0x302e5f1815896a3 0x146a606c41f0a29 0x2772607c2e9018e) (w 0x1e5c4eb4bf797ee 0x2ac25384de9823 0x163c3a240b18162 0x2fbe3928bee9827))))))) (q (q (q (q (q (q (w 0x14e260ac33704a1 0x2e842954c1789de 0xdd2183c725060e 0x9a41cd43758702) (w 0x161c57c4381872e 0xa8c1918c14872f 0xa8e02d821b0f02 0xe6e02d821b1749)) (q (w 0x2fc25d2c78d1405 0x27fc4e089dd09ca 0x15fc3c688fd1402 0x1d142a08427174a) (w 0x2fc42728a56982b 0x275c4f98a650afe 0x30662a0891314e6 0x15fc5f884e514b5))) (q (q (w 0x29dc4ed89f714d2 0x150460c8c15122e 0x8dc367874d0e8a 0x1e344f94c15884e) (w 0x306e58382e89833 0x3076532878d1401 0xccc1968c150ef1 0x188c3128bb30736)) (q (w 0x1e3453b4c158e52 0x1d142b98a731406 0x30545c387790d9e 0x188c394839b0666) (w 0x1ca45db8bb30c4a 0x189439482a30c4a 0xe6e25486068547 0x7745f646238c16)))) (q (q (q (w 0x221a5dbc54901b2 0xa940524c159196 0x2fb62a48bec983f 0x4fe00b8013027d) (w 0x308629586c50c2d 0x141a611c4d308c9 0x17b43154c258b7e 0x9ca613c7290c92)) (q (w 0x13d429a4c298d32 0x4cc27b853a9857 0xed43be4c2d8e72 0x141a618c739185f) (w 0xdd2619caa315de 0x9ca1bac385152e 0x142261ac377070e 0x28145d38c378dfa))) (q (q (w 0x20d645e88349873 0x30ee2328be302a5 0x118a61ec6c50c35 0x17b43144aad955a) (w 0x2b2c577852a987f 0x1394390842d0a8a 0x21fc44b861a9597 0x14ac183886b0d8e)) (q (w 0x13642f243078e42 0x217642e876490d7 0x225244bcb570bf1 0x1a3c3bc48959142) (w 0x310e5a9850a9883 0x18aa445c8a11115 0x14aa450c237084e 0x2aac4564c3d987a))))) (q (q (q (q (w 0x311e0b8835c988b 0x141a60bc569182d 0x10b45224b6996d2 0x30544324c4994ca) (w 0x10b4200852b0bfa 0x13c31548658bd2 0x312e04e81c8982b 0x18aa626c02f0c15)) (q (w 0x134c2334c4f8e5e 0x314e25285e498a3 0x256a3d4c7a9000d 0x72262ac9f3023a) (w 0xf145ae4c578132 0x31662f4861896bb 0x186a417c831105d 0x316e390842d0bd2))) (q (q (w 0x50262ec553148d 0x30920a0c1450022 0x516377854709ca 0x317e1c4837904e5) (w 0x318638080e31849 0xe66132826d0731 0x181a619c4e51865 0x20c43f34c638506)) (q (w 0x3196300876a8fcf 0xc04633c39d0ef9 0x31ae361874718d3 0x10342448b91106d) (w 0x1e243c98a9a9723 0x257c08e89f698db 0x1dac36f860c98df 0x31ce1e0877c98e3)))) (q (q (q (w 0x1e0263acbbd04e6 0x2a0a3bfc77f0dae 0x8d23c0ca490802 0x1df263bc031050e) (w 0x31e636786cd0772 0x307a050c4c90141 0x86463b4c1f80a6 0xb7610e82dc98ef)) (q (w 0x1a7a229c3f508a5 0xfd4226469f8cde 0x11461fa8450889b 0x113a2f7c3f90bdd) (w 0xfdc27d444f87ea 0x10961f9842489f7 0x108a210c3f30841 0x15c4569442387e6))) (q (q (w 0x94610d825095a7 0x1a22129c21b04a5 0x19b434546898cda 0x1a36336868c8d17) (w 0x8ca11ac2190469 0x1cac5dd42338432 0x30e1ac80c29777 0x8f2120c2130481)) (q (w 0x84c11f423d8426 0xd661f5840c847f 0x10da206c3ed0871 0x199c34a443787da) (w 0x102e1f5840a8873 0x89a2f5c6690bd5 0x1bd459642278422 0x2bfe3878afe8d2b)))))) (q (q (q (q (q (w 0x14f2596c5710a79 0x1c045e8453d826e 0x2dfe3888b7e97a3 0x301a5f3c70b17cd) (w 0x18dc62d4c078e22 0x2a7e3908a9e98b7 0x31c25fcc11d17f1 0x1be46124c718e16)) (q (w 0x1ae635c8c6a984b 0x183a432c72110c9 0x1e9c003460f8422 0x1e7e3cf80068f4f) (w 0x2d2003c7a5000d 0x1f0c05a47a58f82 0x1f0e3e380b48f83 0x2d23e2c7c50169))) (q (q (w 0x1fec13140b58f92 0x1f263fe82628f8f 0xa62131c80104c5 0x21342444299900e) (w 0x1ff642784888ff7 0x1222400c8530911 0x215c244480790aa 0x213644285ea8913)) (q (w 0x17aa427c8830bd5 0x229436545eb9102 0x215645486ca90a7 0x1d2a365c8a70d95) (w 0x230c3a54857917e 0x220e460874a9103 0x1f8a3a5c8b90e95 0x232c3d247e39196)))) (q (q (q (w 0x1f0646287c08f4b 0x1f4a429c8c510a5 0x21fc3f247d390fe 0x1f0e43f87c28fcb) (w 0x1efa3f0c8310fc1 0x20c405a47bf9062 0xa664188298816b 0x1f1a3fac8bb0fe9)) (q (w 0x22ec3fd47c79176 0x17ae45d85ea8ff7 0x1e7a3a5c8bb0e95 0x22f43e4479f917a) (w 0x1ff645e87fc8f93 0x1fb23dbc8ab0f6d 0x22ac41b47ed9156 0x20de455883e9063))) (q (q (w 0x20e23f7c89f0fdd 0x227c0034839913e 0x98e44f8262800f 0x2102400c89f1001) (w 0x21ec3d3483f90f6 0x201e43d88068f4f 0x1f6a3f9c8270fe5 0x209c3dc47db904e)) (q (w 0x208e41388228f73 0x6a3f4c8270fd1 0xfdc00d44918922 0xfce1f9801a87ef) (w 0x6a1f4c3e90035 0xfe400d43f587ea 0x1236246801a87f3 0x6a24ac4950035))))) (q (q (q (q (w 0x285400d4827934e 0x21ee50c801a9083 0x6a43fc9fb0035 0x28bc00d4885946e) (w 0x229650e801a913f 0x6a453c9e10035 0x240400d48a9944e 0x22e6510801a9157)) (q (w 0x125a00dc9c50035 0x25cc24b40198032 0x3e00784969177 0x22ea00ac015092d) (w 0x87c2f744979322 0x30e10e80c28bdf 0xfe21f4c97107d1 0x85c42643f9843e))) (q (q (w 0x213e10b884e909b 0x209a2f5c2170bd5 0x25dc420482792c6 0x21ee4bd887a9083) (w 0x221243fc96f10fd 0x265444f4885933a 0x22964bf88a4913f 0x22a2453c96b114d)) (q (w 0x23d445548a99316 0x22e64c188b89157 0x219200dc9670035 0xdac49d48658c6e) (w 0xb2c5c548bb86d2 0x6451948bd859a 0x22fe549800f002a 0x23061d2811d0601)))) (q (q (q (w 0x91c461c7370c55 0x232e40e8300918b 0x1a2c480c28b0edd 0x145425486e112e7) (w 0x2646560870d0a2e 0x28e24d3cb3d05d1 0x27424e2c5470aa2 0xf2a4f0c9c7085a)) (q (w 0x1d345c3877d0556 0x17342e5880693f7 0x27cc16488c0942b 0x18fc4e74a1993ae) (w 0x18fc4f94a1d93ae 0x190c4a64a2193d6 0x191451f4a2792aa 0x18fc54d4a2f8c7e))) (q (q (w 0x151c5514a379506 0x18fc52b4b8b8e3a 0x18fc5434c6b949e 0x25cc3b54c7b8c6a) (w 0x1bbc3788a8292e7 0x1bc437a89ce98fb 0x144c254897298ff 0x32063868ac90e9a)) (q (w 0x320e4e38643139d 0x1e9616681690f49 0x32161648c1b1589 0x156452c4c87874a) (w 0x13a42738b889913 0x323606c85049917 0x56c647cbdb0a09 0x2c2c5b782e89923)))))))) (q (q (q (q (q (q (q (w 0xa0c5a24c93969a 0x1df25a2c7710ede 0xaf41394c958e9a 0x4243d042c38586) (w 0x3266370853a992f 0x1d3c64dc4f51725 0x2a4c16188ea993b 0x3642834c9f9332)) (q (w 0x25540fb88e49943 0x329616883009947 0x31c2844ca78212 0x2f260e58bc89953) (w 0x2c9a655c7311929 0xfc451185f90cea 0x17cc4294cad87d6 0xed41dd8944995f))) (q (q (w 0x33408381549963 0x32ce1dd895c820f 0x141c36486bd0601 0x1f3c3e68b0b155e) (w 0xc0265ac10d02aa 0x2540e44cb78d92 0x32ee1dd8caa9973 0x32f646c81ed1249)) (q (w 0x21fa65fc43b1551 0x330600780150032 0x2aa661c3bb07cd 0x17ec4c24cc5811e) (w 0x325a663c211042e 0x4e44a34c978222 0x8040f788d09993 0x333608683009997)))) (q (q (q (w 0x17e23f3c7e70361 0x288c51a8ccf8cee 0x2092668c3eb07e2 0xeb61a283ad04c6) (w 0x2b52412c56b0a2d 0x4dc5194ad58e2a 0xfac2814cd38262 0x7bc6614cd587de)) (q (w 0x112622480149987 0x335e39a84410a69 0xa420587a91075 0xf1c64a4cd987d6) (w 0x337633485fa99b7 0x22ca66fc0470c35 0x17a439f85fb1116 0x322a459c6f10e36))) (q (q (w 0x33542838505080e 0x337e0228cde99c3 0x564671c7d5116d 0x17a42fc4ce58e7e) (w 0x33406485c299cf 0x214440087a110e6 0x209627788248b87 0x33a617b86e30edd)) (q (w 0x33ae54a8af31411 0x17e2676c6c70bf1 0x1c3c6744cef893e 0x33c633a876a99d3) (w 0xfca66ec66519b9 0x26741ba4cf3806e 0x7bc0c14375870a 0x33ce10c8cf299eb))))) (q (q (q (q (w 0x17e2660ca0b1981 0xc0a67bc6650cd2 0x641fa4cf9821a 0x3c00a88a499f7) (w 0x14ea531ca630032 0x33f639c84430276 0x33fe3e8884908cd 0x335a680c40508c5)) (q (w 0x145a66bc56b09de 0x546794d0381da 0x341e00784229a0b 0x2262684c6df0c51) (w 0x2c2c2844d0b903a 0x13bc2b685169a1b 0x34463e981509a1f 0x344e33786730ef1))) (q (q (w 0x345608284270a7d 0x345e29f86e50c55 0x33ea68cc8890bf1 0x227a67dc43b0886) (w 0x346e5478019002a 0x2b5268ec0ed07e9 0xb5417b4ad589de 0x2d2c21284789a3f)) (q (w 0x189c15382509a43 0x19c42f742a78c56 0x11ec01784748bdf 0x19c62128474805f) (w 0x348e3cb878f1535 0x2ec66918bb11421 0x2e1c692c2ab0d3d 0x12c23b4d279956)))) (q (q (q (w 0x110c09d85369a53 0x34b627b83f69a57 0x2aa697c7e10319 0x1c9c3a24d31812a) (w 0x34d608689509a67 0x1bdc1ff867d0bf1 0x4341d283008cfb 0x34e625484229a6f)) (q (w 0xc0a69dc05f04b9 0x1e9c64b8d3d8476 0x185a69fc8030ffe 0x21fa259c4b70966) (w 0x10e225bc06b00e6 0x117c5094439913a 0x141244ec3ed07d6 0x34fa6a0c40901ba))) (q (q (w 0x1bcc6194d3f8e46 0xa8e15186289a87 0x11426a2c7270c4e 0x35263108d47898a) (w 0x4826a5c0bf0305 0x178a090c0070f96 0x19544d847cb89aa 0x353e3c689b89a9b)) (q (w 0x26e26a8c7070a31 0x1ccc3da4d538f0a 0x355e3c689bc9aab 0x1d926acc7891379) (w 0x35243bc4d5b8d82 0x357e20084629abb 0x35862ba81290a71 0x209a026c04d1829)))))) (q (q (q (q (q (w 0x358e00c8c15801e 0x26e2097c12f0a71 0x359e4d88d658c7e 0xfda6b4c6210d3d) (w 0x10ac30b406f80de 0x1af42834d6b8d22 0x35be08e8b8a9adb 0x35c63cd883306b1)) (q (w 0x26cc6b9c6391371 0x35de278851a9aeb 0x26e26bcc78b1379 0x1e5c4dc4d7b8c8a) (w 0x189c5d986289afb 0x2f0637e8bc09767 0x1e8a6bfc797135d 0x14ea6c0c6490bda))) (q (q (w 0x3a44134d8389de 0x36163908aa281d3 0x149a646c4011919 0xe2c5744d87885a) (w 0x19242f68bb29b13 0x1bdc6674bb38e52 0x2c1430d4d8b8bd2 0x363e27785129b1b)) (q (w 0x2d626c8c7271929 0x2bcc4de4d938802 0x365e3c289bc9b2b 0x36662be84130a25) (w 0x3082628c06718a1 0x1422610caab1122 0x15746464897912e 0x155c2008504991b)))) (q (q (q (w 0x3a607b80e89b37 0x141a07bc4d50bb5 0xbfa6cec59b0b42 0x14aa6cfc213042a) (w 0x19c46d4da1822a 0x368e0e5820302b2 0x1baa6d2caaf1159 0x36a63828da78bda)) (q (w 0x4f46d5c3371349 0x10542894dad8352 0x2a9c1748a170dda 0x32ac51a4daf8592) (w 0x20443d7818d0b72 0xda406b81dd1b5e 0x4a40de892711fe 0x59c6d6894902e6))) (q (q (w 0x1cac29c80bf07d2 0x4a64ef85770b4e 0x4a609485df143d 0x1c1c68780350a25) (w 0x1f4c0aa855d142e 0x288c37f82e91022 0x4a450984511b52 0x249c1b480d703ba)) (q (w 0x23fc09e81b502e6 0x277c16485a90926 0x14d41f482df0186 0x1cac2d38539020a) (w 0x1dbc51a41299b56 0x2a9c1af836b1b53 0x37c28488630f62 0x1d0c47f8a170e02))))) (q (q (q (q (w 0xfbc2a0857b0ada 0x2fc094474387d6 0x16a44ef87430a72 0x145a094c72b0b4e) (w 0x1c1c3a1c513006a 0x27e419989a49b5b 0x2692094c1291b5f 0x36ce4e18db1865a)) (q (w 0x323c0aa41298252 0x36d610485de991f 0x36de32d865108a1 0x36e62da86f919a9) (w 0x36ee1af8aa71385 0x36f649381731291 0x31a26dfc0d702a9 0x4542d48c698592))) (q (q (w 0xfbc6d0886d103a 0x5526e0c72507da 0x77c6de4dc383ce 0x37046d94dc583aa) (w 0x370650d8a130aa6 0x16246e3c1cb0bbd 0x372e2c485de9b93 0x1c1c28984710e89)) (q (w 0x2d0c3c68a349b9b 0x25241d28ab31386 0x2fb406c892702e6 0x28b46e68a170a92) (w 0x1c942d385a907da 0x176c6e48589022a 0x3645f64dcf8b12 0x37344938a171ba3)))) (q (q (q (w 0x373c4fc82050bb6 0xfb42c48dc91b96 0x160c6d64dcd8b4e 0x3642db85049b9f) (w 0x145c05c83e89ba7 0x169c38385831b9e 0x1dbc5a18dba9b9f 0x374c51a89270e06)) (q (w 0x2c2c6e78a171b72 0x368443688670f62 0x37046e68a1f0a9e 0x16a41f583ef07da) (w 0x28b26ddca1b0e4a 0x18c46e0c45f09a2 0x373642483eb07da 0x36ec6e7cdab11fd))) (q (q (w 0x3682094c9df0252 0x1c941f783ed0a92 0x1be42df8cd49b77 0x4a639381289bab) (w 0x28b26ebcb5305d1 0xab40e44dd98f22 0xcc44d24ddb8efe 0x2bae2c08aea9bbb)) (q (w 0x26926efc3271385 0x15f45094de1864a 0x31c51285170c7a 0x1d7435c82e90e5e) (w 0x219c40e87b110a6 0xfb408a8da110da 0xb2438f83f107de 0x2fc09e4de38dea))))))) (q (q (q (q (q (q (w 0x15a42ef8acd03f6 0x22b439f4de58b4e 0x36846f18de79556 0x1bd438f83ef07da) (w 0x207435c88529bc7 0x378c43688670d9a 0x286c08a85551b42 0xfc41f783ed1bca)) (q (w 0x1bd4164871f0b4e 0x377447f8de11386 0x378e0948a3113be 0x1ec4451875d154d) (w 0x37c284886310b2 0xfbc6f18a170abe 0xb2438f83f107d6 0x23fc6f089c30dea))) (q (q (w 0x4a451889df1bba 0x379631f8a2c9bc7 0xd7c3b7870b1446 0x1ec44578aa70e7e) (w 0x37c28488631616 0x1c7c1f583ef0abe 0xd407f4de98dea 0x169c28b85130172)) (q (w 0x37b66d08a1a9bd7 0x2aac6f585410ad2 0x249c06b82e91012 0x1c343b7835f0716) (w 0x378c51a8de9142e 0x1c7c2d483ef07da 0x37844e186f50592 0x28c44ef8ddd11fe)))) (q (q (q (w 0x105428a4de38252 0x376450f4deb81f2 0x4a45188de31bdf 0x7640f08dbc9bc7) (w 0x37c63c98a2c9b7b 0x37ce08285750a71 0x4a46facdf11461 0xbda094cde313f2)) (q (w 0x10f43134de38462 0x72221ec72f0d2e 0x1f9c436409f813e 0x13bc2b78ace8fcf) (w 0x7fc0fa817e959f 0x14ba6fcc5df1bef 0x14be1f783ed0fce 0x27e23f3c58b0bbd))) (q (q (w 0x1c2c3b54dfb9be2 0x6400783e89bfb 0x380607182e89bff 0x37ea701c2890465) (w 0xe2c3b84e059bba 0x38260b789269c0f 0x146a58dc7351635 0x379c6d04e0b8c06)) (q (w 0x146620985189bcf 0x6041abc3570ef9 0x383636786cd0172 0xd2c1b9874b103d) (w 0x222c2ff82e90446 0x217c33a87b11146 0x1d643b8886310b2 0x285c38b855f0a12))))) (q (q (q (q (w 0xfbc706818501f2 0x1cec24283f107d6 0x1bd416488ff0e3e 0x6640638a231386) (w 0x1d746d445ff9c1a 0x1ec445182e90e8e 0x157c284886310b2 0xfbc0cc80f9142e)) (q (w 0x31c37a83f107d6 0x1d2e3c28a2c8e2f 0x6041aa835b1b52 0xb2447f871f0e2e) (w 0xf342ff80b91386 0x4a405c83e913be 0x28921f4cde11c0a 0x190c31a8a1319ae))) (q (q (w 0x1c5e38687728bff 0x284c50d86431bcd 0x207e2a0857d0ad2 0x1e1c50f82050bbe) (w 0x36a638f83ef07da 0x28d46f3c70d1b11 0x207a6d4ca231b52 0x264438f83ef07da)) (q (w 0x1bd45168791143e 0x17fc6f6481f9446 0x222c3ad85f90e7a 0x20244078aab1146) (w 0x207c51a837105d2 0xfb46d4892701ae 0x1c7c1f883eb07de 0x277c1648e0511fe)))) (q (q (q (w 0x288c6f089c30dea 0xbc33843e987d2 0x22bc6f2873e8bff 0x157c06f85091616) (w 0xfbc51183e9142e 0x381447f871f07d6 0x37844e186f513be 0x1d341c4876c87d3)) (q (w 0x2a94338c6830e16 0x28d43a687310efa 0x28ac4b88a2d0f0a 0x3624493473d87d2) (w 0x143416482e901ae 0x1d1c3a58a350e16 0x21b443387b110a6 0x1cf450d85551b42))) (q (q (w 0x1c7c1f883ef07da 0x277c1648e0511fe 0xfa46f089c30dea 0x1cf61aa876e87d3) (w 0x21b23adc74d1685 0xfa46fd481f9196 0x232e704894887d3 0x6026d4c7b105d1)) (q (w 0x1cf63a687030e7a 0x60c6f0c3c90ef9 0x1cf43b783551736 0x28ac4b887270e9a) (w 0x1724297473d8e06 0xd7c574452f823a 0x218c3d88aa71bcb 0xfbc2ac80df0a12)))))) (q (q (q (q (q (w 0x37b6380870307d6 0x28c2702c7971459 0x4a609483e90e7a 0x1c9c39ec74d1bc1) (w 0x38263818ae89bc3 0x552706c7b1111d 0x23fa707cda11576 0x1c942954e11866a)) (q (w 0x14e2709c3ef07da 0x1dba70ac72b0ada 0x7844654e178e06 0x1c9429741d983b2) (w 0x23fc5db8a1683c3 0x14be1f6858d0afe 0x3332465c5730a71 0x20745624e198592))) (q (q (w 0x387639487449c37 0x1c040718c4305d1 0x343a621c3eb07de 0x31429c4e1f8e06) (w 0x270a710c72b017e 0x218a711c3911bda 0x3646e985b71a5e 0x285c0ec8e23124e)) (q (w 0x15042b9856d143e 0xd7c0b383eb1c42 0xe445db892683b3 0x21b43d88aa71386) (w 0x2ede1af83ed1b76 0x14be381852f0a2d 0x249c2978e05143d 0x287a297cbb7142e)))) (q (q (q (w 0xe940e9857f03c2 0x14bc0b789490a2e 0x76450d8bb7142e 0x31405c870302ce) (w 0x77c2a78e0e83b3 0x45439283ef07da 0x1c0c2bf85168a5f 0x1c046498866976f)) (q (w 0x2edc50b8dbb0a92 0x35c1f5852f143e 0x310e2db8c428a5f 0x287c6218e1f142d) (w 0x14bc50d872b1196 0xe1449389c30592 0x23fc0ec89f90716 0x2fc704835f1b56))) (q (q (w 0x277c09480b9018a 0x28c2094c3e91462 0x26920ecc3e91b56 0x1e3c51a452f8cb6) (w 0x28c46d78a1f0252 0x6f43be4c4387d2 0xeec4fc4d2f827a 0x1e2c51a4daf8f2e)) (q (w 0xd5e1ad83569ba7 0x2d2a1adce1113f1 0x373a5a5c4410c9e 0x36e442c8aab1b76) (w 0x19444d24dcf8a86 0x383e3248e1c9c0b 0x34ba708c2050bc1 0x2bd2697cacd017e))))) (q (q (q (q (w 0x34bc50d8dbb0a92 0x1b4c3838a1701be 0xfac1f787450d9e 0x1c9c0ec88ff13be) (w 0x28d437d83e91462 0x37c57a4d2f8252 0x15fc50d8a171b76 0xfac1f785410ae6)) (q (w 0x185c3a38c409c3f 0xfbc1f688911146 0x195c4d24c4187e2 0x1c8c620888719a2) (w 0x28d437d86310e4e 0x221e4ef89c30592 0x2892687c7071a1d 0x26943288a2d110e))) (q (q (w 0x270c37d8e1f1a5e 0x23fc0948a3513be 0xfa45188c4303b2 0x4a61f48a311b62) (w 0x76629a80590a71 0x7621f4cdcd10bd 0x1cac443c4ef0ada 0x368c2b985e29887)) (q (w 0x132c4938149143e 0x375428484631b72 0x310c50b855d071a 0x22343ea884b10c2) (w 0x28b437b8cd1111e 0x195c32d8a231426 0xfac1f783ed134a 0x52651a86310252)))) (q (q (q (w 0x16d42ab83e919a9 0x37e450f43e98df2 0x13d42218a1307d2 0x1cac00881d90a6e) (w 0x28d450b857b025a 0xfa427781d887d3 0x4a40a488ff0af6 0x221c09441498e56)) (q (w 0x155c5ea43e98e56 0x23fa2abc3eb07da 0xcdc47f48878aba 0x224c4448cac911b) (w 0x9cc0c086170726 0x1de415584930d1e 0x1d3465583571a4e 0xfc4515897107da))) (q (q (w 0x1bf451287030e56 0x38144d286571446 0x18c40a483e9142e 0x23fa0a4c1290022) (w 0x15ec4e1850901be 0xfbc3a2832d0a82 0x28b21f4c72b07d6 0x37b447f488f8c76)) (q (w 0x15cc2bd89c3143e 0x1c0c3958745065a 0x2f566218a17134a 0x27e4656c36b154d) (w 0x1ec419683331386 0x15046dc89a510c6 0x15cc2bd8a1f11fe 0x76436987449a5f))))))))) (q (q (q (q (q (q (q (q (w 0x2f5451a8d2f0e56 0x206a5eacc43142e 0x1cac3a247e58fca 0x4a45ea89de9a5f) (w 0x9244d241498292 0x368e2bb874497ab 0x1b4451186411426 0x112c395862b184e)) (q (w 0x14da6dccbd5145a 0x1d126e6c0570aee 0x37b63958dd58ae6 0x26944238b0b07d1) (w 0x285c50986fd0aae 0x288c368856d0aee 0x1cac50f8a2d0e8a 0x1b446ea85ed0da2))) (q (q (w 0x108430543e98e56 0x18ac6dc83e88aaf 0x3814225872b17aa 0x277c0a48723144a) (w 0x7c42ef41498252 0xd5c008818107d3 0x6dc2ef4bd58e52 0x1ca45ea85a90efa)) (q (w 0x1a6410283ca836f 0x16a43bc877d0bbe 0xd5c0db818302fa 0x6de39481290022) (w 0x2f565168d911ba5 0x2f526dcc79713f1 0xd6a6d7ca2d1b5e 0x60c0f08dc51b7a)))) (q (q (q (w 0x2f546d7839d1292 0x440b389df06ae 0x1ca40a48a1b0252 0x34820dbc1b7143e) (w 0x1b443838705009a 0x2432784450e8a 0x37c28441e18e52 0xd6e1f583ef0e02)) (q (w 0x36e25eac88b19a1 0x28b44d28daf8666 0xd6c50b857f143e 0x23fc6d088671616) (w 0xfb46d889c31b56 0x150450d872507de 0x117c5ef8cd09b57 0xfac1f68a230c82))) (q (q (w 0x5246d581b697bf 0xd6c6d941b793be 0x36ec668c8671616 0x23fc2bf8a171b57) (w 0x36c650f85410b1a 0x145436d86010e89 0x19c0ac4ac19582 0x36e6447845e9b67)) (q (w 0x124c24784e10bb5 0x36e26decdf7040e 0x21a442485db0996 0x36f447f85531b42) (w 0xfbc1f684550bbe 0x287c392801107d6 0x36e650d8a251b62 0x36f63bc8d250ef9))))) (q (q (q (q (w 0x542d48dc58e4e 0x28ac2ed84d909aa 0x36e45098db1143e 0x1f2c6e24db19436) (w 0x5246d881289b73 0x285a6d8c1b713be 0x14bc69987071b9e 0x153c6d04dcf946a)) (q (w 0x374e39283ef07da 0x286c6e7852f15ed 0x14be6d889df0292 0x23fc50b8cd11b41) (w 0x14bc2a0858f0b06 0x286c39283ef07da 0x2232297c9df0292 0xfb46e0458f9ba6))) (q (q (w 0x21a4424888f07d6 0x284c2a589a50b1e 0x277c0a48a1b0a5e 0x5266d881b7144a) (w 0x6de16486fb05d1 0x2c8228cc7110a31 0x13bc2b5852f8e1a 0xebc62582728b1f)) (q (w 0x602446ca2b12e2 0x145a447c7510b52 0x15bc078c70d01e2 0x37744fc4c4b89de) (w 0x5246ec8a3099a3 0x37060a48df49b63 0x23fc43680d71b51 0x41409385411c26)))) (q (q (q (w 0x2740fd81c90bbe 0xb2437a817d076e 0x270c1af835518be 0x37044fc8b370ede) (w 0x277c51589710e1a 0x36c450f81491462 0x4a4008888f124e 0x36457a8dba813b)) (q (w 0x28b259bc3eb07de 0x284c44e8da98c8a 0x17842ef84cb0b16 0x142442f88490412) (w 0x2cdc47f83eb07de 0x373e49386f30a8e 0x23fc6e780e31bbd 0x249c3798547166e))) (q (q (w 0x28c404e8a171bf6 0x36c450f89df0292 0x17b41248c4e813b 0x37046684c4f888a) (w 0x37062c085de99a3 0x270c386835b142d 0x1dba6e7caf315d2 0xe2c6e74dd38dc2)) (q (w 0x219c5858df113f2 0x334447f85551b42 0x1c7c1f783ed013a 0x2764ef81491462) (w 0x178429f84a50891 0x1d442d48183026e 0x112600886d70dc2 0x270c3868de9142d)))))) (q (q (q (q (q (w 0x1dc42248b430ede 0x23fc51582050716 0x16a6385868a8893 0x17843b8876f094a) (w 0x6040fd826906aa 0x270a0bfc88f02fe 0x60650b870f1bd2 0x177c1c485690ede)) (q (w 0x4dc0fd817b111a 0x1dbc3868180911b 0x5fc446817d06aa 0x23fc2248011111e) (w 0x6062d38acc82ff 0x27450d817f1bf5 0x277c09481491462 0x7620bfcdb1143e))) (q (q (w 0xc02224c6d70dc2 0x1dc23f2c1b10fca 0x446fc488d98a6 0x15d409681810aea) (w 0x4a404e8a1b02fe 0x214a04ecdb1143e 0xb2417441298592 0x2743a58a3482ff)) (q (w 0x177a04ec1491462 0xe0c0d04149840a 0x270c6fd8181840a 0x2c2c284835b018e) (w 0x1bcc59b8867124e 0x15f450d8a171b42 0xfac1f783ed0ae2 0x15044ef871f013a)))) (q (q (q (w 0x270c0c089268e97 0x14241ad80c701b2 0x60650b83eb07de 0x22bc447cda90e7d) (w 0x223a59bca131616 0x286c6d08aab115a 0xfb459b81810ad2 0x150438f809d07de)) (q (w 0x27e43a58a1313be 0x2bcc4e141819be2 0x60437786f5146a 0x17820c0cdf113f2) (w 0x22744a484cb03ea 0x22d4555884b15a2 0x1c7c1f6873f115a 0x284c2ba8a1b0a82))) (q (q (w 0x160450b86f30b16 0x36a44ef818111fe 0x60447f858b1426 0xfbc5f481548303) (w 0xc944fc474b87d6 0x22762098514911f 0x13cc1fb494981ea 0x2fa638f873e966f)) (q (w 0x37fa629c4f30a2d 0x1a32668ca2b002a 0x151c39f4da9851a 0x13cc28c4db18de6) (w 0x26943c9888e9b9f 0x17b4305488f945a 0x37663c28a349bab 0x18fc11387ef10ad))))) (q (q (q (q (w 0x28b4002c485000a 0x1cfc1a582790eba 0x228c457869505d2 0x218c42c8b0b0f62) (w 0xfac1f780c70a12 0x1bd4164871f07e2 0x1422242ca171386 0xfac1f787ef9bae)) (q (w 0x377e0ff85de9bbb 0x2740d0838b1bb1 0x28b44ef888f090a 0x1cfa242cdf113f2) (w 0x228c4578695000a 0xdc41b1836d0f62 0x377443188591616 0xfac1f780e30a12))) (q (q (w 0x1bd4164871f07e2 0x249c1028484800b 0x28b46f889f9000a 0x223c4e189df142e) (w 0x12163a985aa800b 0x13043bf488f89e2 0x249c4478cd0924f 0xa2c55285db094a)) (q (w 0x28d43868ac915d2 0x28b43c9878513f2 0x60404e8a2b12e2 0xfd2002c005111f) (w 0x1b843b54a2b83b2 0x128c2528dd98a26 0x13d42424ddd8e1a 0x285c2a38a1b013a)))) (q (q (q (w 0x33426f4c005111e 0x284c0c08de901ee 0x144478a170ab6 0x37c626c85da9bd3) (w 0x285c2ad8a131bd2 0x160c08005111e 0x7620c0c28b0d19 0x1b4c2d5488f89ea)) (q (w 0x37126fac6cf1bd3 0x2f543654df78926 0x1bfc6fb87470e9e 0x195c5128a230e46) (w 0x37d43a286310ca2 0xfbc19689c30592 0x28c4516809d07e2 0x2764d289df000a))) (q (q (w 0x19c2308c411089 0x270c47f82c90dfe 0xfac1f6832d066e 0x1c8c32b8a230c62) (w 0x2f7a230c651144a 0x1c1419b8a17110e 0x1d1437687070e06 0x284c46d846188c2)) (q (w 0x334426a84d7145a 0x1451889df013a 0x1c9c4d285db0996 0x118204ec0051462) (w 0x277c4d28a2d0e4e 0x284c26580051462 0x27426d88db09b2 0x36ac50d409d8bb6))))))) (q (q (q (q (q (q (w 0x163447f89df0ae6 0x2742a0857f142e 0x287a002c0051462 0x2764d280051b5e) (w 0xb9a230c36b05cd 0x373431546cb969a 0x193c220872b054e 0x27604e8a2c910f)) (q (w 0x37ba46dcbdb02ad 0x1604e8a31000a 0x252204ec4510a69 0x18d42fc49498b0a) (w 0x363a4efc3f107d6 0x13d429c4a138826 0x288e18f89a49437 0x1812512c74d1861))) (q (q (w 0x1b4c372860b1c06 0x2f7e0738dce97ab 0xfb439f8c450a55 0x17e2620c71d07de) (w 0xb844294cd199e2 0x363e386851299e3 0x1ed26d5c3530ee1 0xa1c1194daf8d1e)) (q (w 0x288e5118004850f 0x373639983c7061d 0x2924534854514b5 0x27fc3c68a5a9b9f) (w 0x283c3c68a9c9bdf 0x45458f4df59532 0x37c55a4df793ba 0x37ee55f83029bf3)))) (q (q (q (w 0x54007801910f5 0x112c696487b94aa 0x34b639a85370a72 0x114a594c2b91651) (w 0x11d423e84c5009e 0x381639786269bff 0x18b25cec7371739 0x15fc57c462d8e5e)) (q (w 0x24945a189c095f3 0x8ca709c0d901be 0xa5c11e4037806e 0x231211ec6170c36) (w 0x18ec6b54e1f8bda 0x1adc35883009ad7 0x34c07287a89c43 0x2db627a8b6c9c47))) (q (q (w 0x389637086db0ef9 0x389e26a84d90029 0x38a631e8645150d 0x1cfa6aacb5d1aa9) (w 0xd4c1394e2b8dea 0x38b63b7876b0516 0x346e547800f1a35 0xba2717c1cd1b7d)) (q (w 0x1c4450948bd917a 0x38c63988c2a9427 0xb24166802b0241 0x48628082e905ca) (w 0x1a7a70fc64d1c3d 0x14aa719c2ad0992 0x207455583030092 0x38d608f88b7115a))))) (q (q (q (q (w 0x118271bc32d12c1 0x2582230c211042a 0x1bec2304e39866e 0x554671873e88c3) (w 0x219627288649c77 0x17f256ac56b15a9 0x38f610b82110802 0x264a671cce302b5)) (q (w 0x92c61f4e3f8f0a 0x367c1ce8caa987f 0x390630c89889b3f 0x2582721c7931325) (w 0x3916721896d064a 0x38de7228e37132d 0x368a722c1150605 0x8bc5f34da38e56))) (q (q (w 0x39263c889929c8f 0x25f2725c72f0f69 0x84c18181151b3e 0x1a647204e4d842a) (w 0x390610b82130d1e 0x1082727c68f0efd 0x84c7224e518952 0x16d45da4e53842a)) (q (w 0x3956397877c976b 0x258272bc1db02b5 0x396e4b68e598662 0x18a472ec4c5089d) (w 0x331c33b89929cbf 0x1bec3188657130a 0x2592730ce3712ca 0x2312230ce3708c2)))) (q (q (q (w 0xc644b04e639cbe 0x399e19989609ccb 0x25841998e3f132d 0x39a65a6846112da) (w 0x39ae12484450c55 0x39b638385831a65 0x265c737c32112c1 0x39944b687891ce3)) (q (w 0x399472289689ccb 0x39a440b82150426 0x25b43c689929c8b 0x391672288f31cb2) (w 0x394a5bccb791a65 0x25941088bd1160e 0x16243a24e599c6e 0x39a673789689ccb))) (q (q (w 0x19141ac883910ad 0xe13080031326 0x22bc39f863f1325 0x25943808bf5169a) (w 0x1cfc00185471c6e 0x126c2ce8b4d115e 0x37c283850917ea 0x85445185471c8a)) (q (w 0x38dc4b28701042e 0xf445cc400389ca 0xcc418f896d12d2 0x98671b89650426) (w 0x25841988e4312d9 0xe0018e4391e6 0x39be256828d0d15 0x390a001c003132d)))))) (q (q (q (q (q (w 0x2594001880917ea 0x2582001c9971c6e 0x2fd417388f304c2 0x25943808211042a) (w 0x218c40e87b11c6e 0x38f44c240038006 0x38e4479426192ea 0x39a40018e591c73)) (q (w 0x1c9c57c40038006 0x1de271ec00312f2 0x1ad45f8845b1c82 0x1dbc1af8b9b05ce) (w 0x56406b891b0e9a 0x2d3444a87d31b86 0x45440b88191036 0x83c10a82131ca6))) (q (q (w 0x38dc4b28211131a 0x266c00189790e1a 0x25d473481e71c8a 0x1d1447985410b06) (w 0x25e43868727072e 0x2604722899b0006 0xe5e733896d1c7a 0xfec38b86e10a35)) (q (w 0x17f4063835f0cea 0x222417582e7198e 0x316c44c88930f62 0x25d44c289890dfe) (w 0x84c32d86570ca2 0x259410b8211042a 0xc4bc870d1c6e 0xe5c3188e451336)))) (q (q (q (w 0xe5e19b88f2842f 0x143210bc21712c1 0x16045b5450d8e1a 0xc4bc87951302) (w 0x47449e8217132e 0x396c10a82130606 0x59603f81648427 0x145a109c21311e5)) (q (w 0x1c5e38685811ba6 0xd7c38b8e491301 0x2d3434a82e7018e 0x84410a8213102e) (w 0x39144cd800312f2 0x259410b89970dea 0x25b2109c8f31c6e 0x2d7464a47179b6a))) (q (q (w 0x2ba4564828b1133 0x1c344c6820f0e66 0x25e4722899b041f 0x84e10989690006) (w 0x30fa48dc3c30391 0x83c4b4493d8e6e 0xb9c4048aaf1ca6 0x84410a8ae906be)) (q (w 0x266c00189790e1a 0x85c4cb86f51c8a 0xe1098e3712ca 0x83e381878d1335) (w 0x1c9438e8e7112d1 0xccc4b640038006 0xc5dd897c8427 0x11847068e60842f))))) (q (q (q (q (w 0x205c28686ca88c3 0x11844cd8e4d0e9a 0xc844b689690e46 0x262410882150666) (w 0x195c4c286ff0ca2 0x38dc4b28961042e 0x25f210bc961072e 0x264c10780031a5e)) (q (w 0x195c32d8260841f 0x85c4bc87010c62 0x2602130ce3712ca 0x25f410785730f2e) (w 0x258413089930006 0x2584109880f1116 0x38dc5fa8964841f 0x38e4107821712f2))) (q (q (w 0x83c3c88996841f 0x26043c987168427 0x264c10789970426 0x83c72489968427) (w 0x25f410985751302 0x2cd44bc42138006 0x8541738bf506be 0x83c4cb86f50422)) (q (w 0x25b2108ce3712ca 0xc4be87931862 0x1d344c9820f132e 0x367c5838210842b) (w 0x8544b4871f0e9a 0x84c479800312fa 0x2c6a001c20f132e 0x15d42ef42118af2)))) (q (q (q (w 0x38fc001899a8427 0x23fa001c20f132e 0xfc4427420f9446 0x85e1f8884c842b) (w 0x36a2130c3f10bd5 0x36ec1074397895a 0x11862778e1487e3 0x83a286c5710a79)) (q (w 0x15ac509435b86b6 0x15e62c28bde8a7b 0x36622f5c71d1b61 0x15dc5a546cb8e22) (w 0x213639588ca8e2f 0x1cf2427c7270ef9 0x1bc44ef473d8e62 0x1e9606787a49197))) (q (q (w 0x22ca460c7251181 0x1c5468148b38c6a 0x23fe3928da091e7 0x21924b0c57101ed) (w 0x1c0464948658a8a 0x25a63988d2692cb 0x83a4b6c71d1a85 0x1c84610474b8e96)) (q (w 0x25e63928e3492eb 0x2124bec7251bf5 0x23ca041c0830012 0x1bf4432408589e6) (w 0x23ce2a3896c90cb 0x25b623c80351a41 0x26064dd807d11d5 0x1b6074806d11a5)))))))) (q (q (q (q (q (q (q (w 0x26164dd80711465 0x26262d685b30911 0x1dc467486e11c15 0x263607d83910ede) (w 0x1a2a4c9c0191a09 0x1b84144851b0952 0xe445a18ce90ee2 0x277207dc70d01f6)) (q (w 0x33c428449979992 0x277e73781a69337 0x25944574a138ee2 0x269c7154a239c56) (w 0x89417549a78dea 0x2c6e0018d70960f 0x60a59acb5305c9 0x6940d3800b03e2))) (q (q (w 0x2d0a5a5cc77046a 0x12a43b84bdf8e9e 0x2abc555897c97e3 0x2fd626e85e492fb) (w 0x154c276810b0a55 0x17f2610c721085a 0x30fe37f82eb1c1a 0x2a8a63bc73319b5)) (q (w 0x2b2a55dc1551576 0x1c845444c93822a 0x10b430b4cc78e3a 0x55a66dc5e91993) (w 0x1d3472a4cf1822a 0x1d3439986ea9a07 0x1acc36382ea9a0b 0x42c2198b889a4f)))) (q (q (q (w 0x2e260018d850a4a 0x1ff443bc8770b9d 0x1c84216852a9a5f 0xffc33c85f89a87) (w 0x34721ffc6c50d6a 0x11ac28b467981fa 0x14fa235c6790a36 0x17aa33cc73109ea)) (q (w 0x34765c58c45988a 0x2a726b8c7911535 0x367e54c8d998f16 0x28bc53f86431489) (w 0x35c63c38d70945f 0x368638e871f13cd 0x299a6d4c6990f05 0x36c66d089f50e4a))) (q (q (w 0x30a26ddc78b1531 0x19be397862f0cde 0x363a614c7310a7d 0x13542f04dd38ad2) (w 0x15c02d85369bf7 0x12c02785369c17 0x1cd42208c2a9c1b 0x43c2e585289c2b)) (q (w 0x210e42184369c6b 0x38de26d84d7001d 0x25cc71cc6830ed5 0x43c0e981589c7b) (w 0x1e6e001879a9c7f 0x1e7a003c003000d 0xc645479f8006 0x1ea600187a89917))))) (q (q (q (q (w 0x1e9a3d0c0030f41 0xc40147a78006 0x201600188049007 0x1f1a3ffc0030ffd) (w 0xc3e447c78006 0x98e00182628f93 0x2cc2670c00319c1 0xc2e14b318006)) (q (w 0x33660018cd88b87 0x325a1d6c0030759 0xc69f4c978006 0x48600181209a7f) (w 0x388a45ec0031179 0x1fe411f40038006 0x89a720c7a71c47 0x19343144e438fd6))) (q (q (w 0x2e1a722c5ed048e 0x39364fb8e498e4e 0x2aea6c9c5e91b25 0x364729c725022a) (w 0x3c00a88b89cb3 0x122245cca710032 0x1e444894a718f52 0x39861e688b09cb7)) (q (w 0xeec47d8ac511e1 0x14e2733c39d076a 0x39a627b87390266 0x39c60e881db1231) (w 0x39ce4d5855d1351 0x39d62b3855d14b1 0x37c73bc0d71255 0x8242ba85e49cf3)))) (q (q (q (w 0x2f3610d8bcc9cf7 0x183a73ec5491545 0x9e17382e9004e 0x39fe145828307cd) (w 0x10b42178003042d 0x74c0878aba9d03 0x99413683949d07 0x924225862a9d0b)) (q (w 0x2d743c142498e6a 0x1c041b48e009d0f 0x1e4c3c28a109d13 0x28ec2ad8a4a9d17) (w 0xff453849c5938a 0x3a3e2c285149d1b 0x11da748c41501e6 0x3a4e20a8515005a))) (q (q (w 0xb2439281150601 0x391639b8e449d2b 0x20de4288837086d 0x19b4339870f0ed9) (w 0x3a5e0e8815a8edb 0x55a74cc1d102b1 0x1f540ab4e9b81be 0x3a7e3638cc89d3b)) (q (w 0x24d2750c7d31c5d 0x1db249ac9a701ae 0x9be1378a9706ea 0x1dea1bac42d08bd) (w 0x4544be476d8e5e 0x210e3d4884292fb 0x3a8e18186c911fd 0xde30380370c09)))))) (q (q (q (q (q (w 0x3a9601a80b907e9 0x3a9e2d885bd10a1 0x19b4339870d0ed5 0x45465b88fe9d53) (w 0x22b455588b7103a 0x15cc2c4844e996f 0x374e2778dd29d57 0x3ab638684ef0e85)) (q (w 0x1412757c793151d 0x3abc50542e385c6 0x3ac63938d129d5f 0x30f204ec1d90139) (w 0x1ffa61ec435023e 0xad459847ed8fda 0x3ad65558d429d67 0x3ade2ae80df12c9))) (q (q (w 0x114275cc9750f99 0xe2c49a405580aa 0x24d67588a9306be 0xba275dc39d1d29) (w 0x10044b24ebd86be 0x15a42ee4ebf81be 0x209638688248bbb 0x1ea2511c0df1445)) (q (w 0x29f2760c10b0226 0x2cc253ec63f1bfa 0xb2449a4ec38b66 0x9bc2af89f113aa) (w 0x1b3438c8733164e 0x3aa46898a0b14aa 0x3ac4549866d0f26 0x9be54b8a8f1222)))) (q (q (q (w 0x454020803f1d45 0x2a5c53e826e9223 0x3ac4549866d0ce6 0x13742ca426f951e) (w 0x1ea2336c5e10bbe 0xd340b546738092 0x8fc3e487f682d7 0x2a3c3c2826e8f93)) (q (w 0x3032137ceb11526 0x1b4c29c493581f2 0x26dc198826e93ab 0x9be7588a931d5e) (w 0x30f24dbc39f0ffd 0x100458449f18476 0x1d5c1de835c9417 0xdec139801902de))) (q (q (w 0x25404c809b104e 0xef6137896305a6 0x1c740e9810f1c75 0x1ea421a852a8eaf) (w 0xa941294a559d82 0x37341e381c900a6 0x33bc281405383e2 0x1d6c6364253880e)) (q (w 0x21cc2e042a5926e 0x21d42e04a7d9002 0x14ac2928ec11b3a 0x126c1f588ad1556) (w 0x2c2c27285070a12 0x1cbc5c34a8f915e 0x120e24185c09527 0x256a152c7930549))))) (q (q (q (q (w 0x1e4c63689f318ee 0x1bcc2a38757152f 0x247c3ad8d589613 0x2c265848c0d81b2) (w 0x30f624484070a05 0x10240f189110f39 0x33c46ce849b0802 0x1bcc2838509156a)) (q (w 0x139447f84b907e2 0x1c7408a8e7d0a8e 0x22b455589b5181a 0x20743ea88af1616) (w 0xfc658485eb116e 0x1e764ee8c77128d 0x5cc26e8e270141 0x2cfc0e285e10efe))) (q (q (w 0x1fea050c26f03f6 0x1704547886f0972 0x141c284849b1b3a 0x2a3e4578b0b09ca) (w 0x171c71d8ec11311 0x1bcc283871d0baa 0x22bc58584e50a8e 0xc444d04b098bd6)) (q (w 0x344e1f889a3181b 0x76c0e8816b0f85 0x1ea40348ca705a2 0x244424487db0f72) (w 0x367424d84010812 0x141c2848ab519e2 0x139447f84b90de6 0x1c7408a8e7d0a8e)))) (q (q (q (w 0x2ef462382728f73 0x316411c880304ea 0xf9c3bf82a10d1e 0x81416382cf0776) (w 0x168c4d789411146 0x12243d385c51c6a 0x17a452a843504a6 0x22444b189b5134a)) (q (w 0x39f427288ff0972 0x9d61378aab022a 0x340a623c2051425 0x17244a08c598776) (w 0x26f2653cc47135e 0x26cc6538cf19aa6 0x222406e80cd04ea 0x36448f86f30a8e))) (q (q (w 0x22bc58587b9018e 0x22d445b881d0faa 0x45473e89a5136a 0x1c742f588ad1556) (w 0x36448f83830be2 0x2c2c5558d130f72 0x22b445a881d0faa 0x268c2f588b7115e)) (q (w 0x9d61f889a5136a 0x2540e181970159 0x1b646980e900da 0x24413983bd1235) (w 0x6840d3822f02e2 0x378c413409585ee 0x92c0b780e906f6 0x373402981c5049e))))))) (q (q (q (q (q (q (w 0x258c48f81f1078e 0x250413a89b10e26 0x41437985470eae 0x347408a89a105a6) (w 0x2c6a074c26f135e 0x3a20cbc02308b2 0x65c0ad81e703ba 0x3474292810b0226)) (q (w 0x1f544d282750e3a 0x126c4568aab116e 0x151c37985070a12 0x17ac4578b0b09ca) (w 0x5cc0b78c1481d3 0x234c0e2824f09b6 0x19c1e38dcd00a6 0x12d42ca84650bc6))) (q (q (w 0x2c6c24484550962 0x147c27e873b1d82 0x26d44d28275028e 0x142424d88b51096) (w 0x2c2c6ce84e50a0e 0x25040f885eb115e 0x41437985470eae 0x3a429181130216)) (q (w 0x9bc08a89a105a6 0x1c4c4b1809480a7 0x315a04ac26f05a6 0x1b404a837b0786) (w 0x56c0f188d309ba 0x7420180231352 0x41408a89a100a6 0x1f5413a89b112c6)))) (q (q (q (w 0x2c2c2728509116e 0x25040f885eb115e 0x9bc37985470eae 0x8c22c8b9080a7) (w 0x1b629581570972 0x2c242ea802302b5 0x142428388b70faa 0x17ac4578b0b09ca)) (q (w 0x26f204ac6f30a8e 0x14c48f8c2518ee 0x4544d08095135e 0x25040748d9d00da) (w 0x269413a871d0eae 0x2aac45b87d5136a 0x141c284849b115a 0x2c2c27285470de6))) (q (q (w 0x3032029c5eb115e 0x367403640e9822a 0x141c284849b1cfa 0x268c074806d89ca) (w 0x151c38e86f300a6 0x1f5413a89b5134a 0x2aac4578b0b116e 0x173a029c5eb115a)) (q (w 0x21da074c47f0902 0xa920cbc4b90f3e 0x249c27041c381b2 0xdee2ca85de84eb) (w 0x33c21c1c231104d 0x14c06c891f0eb6 0x250c63b89da80a7 0x98c41043bd937e))))) (q (q (q (q (w 0xe2c623426386e6 0x137400780928787 0x1a043a7859509aa 0x17840d385df051a) (w 0x381c1c5870b0ede 0xb92049c26f040a 0xd0a1f8c3670446 0x116639d814700a6)) (q (w 0x178426c8e271ac5 0x51448f82051bf6 0x1df464a8753137a 0x26844d48733076a) (w 0x207445a87b90802 0x22b455588b70faa 0x37c28489b5134a 0x13942a386f3133e))) (q (q (w 0x14c2f588af1616 0x5161378459135e 0x165426c84731719 0x177c2f086cf0dbe) (w 0xecc3998c770efa 0x43c4d0894103f6 0x51403689b1022a 0x147c27e89af08b2)) (q (w 0x2aac45b87d50e3a 0xfec4da89a5115a 0x1bcc4cf80df0a12 0x22bc58584e50a8e) (w 0x1cec0a380530bd6 0x1e444dc405384de 0x245a029c053028b 0x116647c88ef0eb6)))) (q (q (q (w 0x11ce47d8c7711e1 0x29c2240c0a106f5 0x23e2410c4030852 0x93c31548779cc2) (w 0x16c42de8a709237 0x2d0c49140e181c2 0x19a44514b098e9a 0x31dc4aa4c0d8cd6)) (q (w 0x10a41ac4c1593d6 0x21bc43987fb1072 0x8523fdc49b0b82 0x856214842d100e) (w 0x2e44419843304c1 0x1d84451821506b2 0xc3a10ac49b0ff6 0x25bc5ae42618e66))) (q (q (w 0x2142403c26f076a 0x98241cc5bb0b5e 0xe9c3ff4873900e 0x11fc24143a18742) (w 0x142424d8b1a874f 0xd2c440447f8a0e 0x1c2c574434b8b3a 0x23d448b8c5f0907)) (q (w 0x2bcc53b4b1b84de 0xd3c4514b91939a 0x33ac4e942ff85fe 0x1a0c3998898869f) (w 0x1d343b5899513e6 0x208244cc26f0e16 0x254a1fec3fd085e 0x2462410c9e918ee)))))) (q (q (q (q (q (w 0x24c4854c2583ea 0xc41434c4791de 0x3252143c60d0063 0x281462bc733076a) (w 0x311c4844ca793d6 0x33ae08c87c2988f 0x340e3be86cd0edd 0x166c2e04d138e9a)) (q (w 0x30be3998c2e9aa7 0x1734410c82114ed 0x45c3e14d598b8e 0x315c4e0416982d2) (w 0x1b7c30247c3937e 0x34606880e09ac7 0x3863978699170d 0x4646524de3871e))) (q (q (w 0x25bc6f18a06994b 0x9bc3878af315d2 0x38d634b8d1a9bc7 0x9ca552c26f1549) (w 0x9bc1d7427384de 0x2e6e1378b9a875f 0x30d25c6c26f1719 0x9bc5ae4c3584de)) (q (w 0x317e1378c5e96bb 0x31d21c7c26f071d 0x9bc0074c7584de 0x2d161378b44801f) (w 0x52161c26f0585 0x9bc00c401584de 0x341e1378d068033 0x38b267dc26f19f5)))) (q (q (q (w 0x9bc6aa4e2d84de 0x2ca61378b289aab 0x38da713c26f1c4d 0x9bc4c94e3784de) (w 0x39861378e869327 0xbfa137c26f1799 0x31644e842ff859e 0x2e325e6c9431382)) (q (w 0x23c262cc5ed0c96 0x7ce0f9890903f6 0x7f60fe8209125d 0x276a743c00f0035) (w 0x2e445014ea3979a 0x3aa63e189da9723 0x1a2a068c0d10a11 0x2bfc2ed876b09b2))) (q (q (w 0x229a757c70f0e9a 0x1df2758c00f0032 0x16f46974ec196ba 0x3b1e00c88849d8b) (w 0x136426a8e27001e 0x6400a88a89d93 0x14c47b4ecb801e 0x101c52a848880a7)) (q (w 0x141c2818cd5019a 0x1c7437984e51a82 0xc644f94cd58a8e 0x7dc0f788ce9a83) (w 0xc9450841f7997a 0xc945064cbd8f0a 0x244a65ec053197a 0x2aac66a4ecd8f0a))))) (q (q (q (q (w 0x335645788ad1616 0x17aa767c78514ed 0x141c768cb0b115e 0x3b5676689169da7) (w 0x276c76bc78513ad 0x2c2c2838ed981be 0x139476a85eb115e 0x32f665e85470de6)) (q (w 0x2da606f8b691c55 0x3b6e37989c111fa 0x33c24bcc2c912f1 0x117a65eccbd0662) (w 0x283276ec4b9096a 0x32f45088edf8f0a 0x3b864bc8002997b 0x3a1a577caef1a85))) (q (q (w 0x3b52743c019002a 0x2a943be4ed99db2 0x7f607181fc9dc7 0x2212772c78513b5) (w 0x5c00680130f0a 0x3ba670d88b69dcf 0xc942f58cd51799 0x30f25e6c05310ee)) (q (w 0x25e445780031616 0x2f3406f88fb17d2 0x142a386f309ca 0x1714769874d185e) (w 0x1bcc27285c90b8e 0x2f0a5e6ccbd0a8e 0x30f606389cd0786 0x17c40298877064a)))) (q (q (q (w 0x24241e188ee99ab 0x31c66a80df01c6 0x1bcc76943c38be2 0x2f341e184e50a8e) (w 0x1e444eb43c3997a 0x396c06f8325179b 0x1bcc2728ed300a6 0x38c43b4cd58a8e)) (q (w 0x311e06384fd188e 0x273c4e680931785 0xc9406f80c709fa 0x147c66a8ed3188e) (w 0x151c379873b09ca 0xf0e1e18053197a 0x10d4244800315c5 0x140c4d98ae5080e))) (q (q (w 0x2c2c448872f0d1e 0x22bc4568c950efe 0x13944a085eb0776 0x83c2a3871d0de6) (w 0x17142e385c9028e 0x3b4c65e83c30662 0x311e2a386f309ca 0x33560078019104d)) (q (w 0x26a4775c58b1b69 0x17ac4578b0b1782 0xcc42a384e5135e 0x247a623c3c3188e) (w 0xc9c4cf80e31b12 0x1c2c4578b0b0a0e 0x1bcc27289b10bd6 0x32f462383310a8e)))))))))) (q (q (q (q (w 0x36476943c38786 0x23f476d8b43124a 0x151c38e86f309ca 0x311e65e83c30e9a) (w 0xf0c769c7911419 0x1dbc3858a129db7 0x12943b54eed8e9a 0x249c5eb86cd1982)) (q (w 0x1d341e48e25192a 0x22b475a8a069ddf 0x27ec5f4811d0e5e 0x1df275ac94713ba) (w 0x3ad2778c733100e 0x2c8c1bf8b9b1dde 0x2d942f085df1dda 0x141c06380e3124a))) (q (q (w 0xc7c2f588af1616 0x311c76d8a0315c6 0x32f41e189a312de 0xf0e2a386f309ca) (w 0x2c8e4df80df11f5 0x2d9647880df1285 0x311e2a384e51dc1 0x14aa11eccdf0479)) (q (w 0x14a65ec7a90082 0xf0a75ac3150626 0x32f471f4edb8f2a 0x1c7427280cd021e) (w 0x201410b4cbd8a8e 0x3294339852a842f 0x12241d2811d17f2 0x19346ea46739a5e)))) (q (q (q (w 0x3c00a8ec69bab 0x3b8663683c29d8f 0x8fa0b2c58b02c9 0x32f42444eef8c2a) (w 0x37c4e64cbd9a5e 0x1a647164ef39212 0x1cbc77acb87192a 0x3be63a688f51def)) (q (w 0x1df277dcb770785 0x210c3978049060a 0x70c28348439262 0x3bec2f588af1616) (w 0xf0c2a386f309ca 0x3bee217852a8387 0x3bf62e685cb0ce5 0x72277fc79313e5))) (q (w 0x1cbc1e0877f1c66 0x376a780cc7504e6 0x350c53c4ddb8792 0x1e4c19589b89e07) (w 0x275a0e1c1c30786 0x23e2782c91301be 0x3c1e5e188ef01c6 0x3c264e780df1215)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(2,1491011),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,810728206269186100),(19,51177630844841242047513453179290402822),(23,8560262142083443769477),(24,98967322140813),(27,604186074354943536044875022504),(38,9076843046387410083975),(41,6198790622437203173461),(42,1035941177416278159),(54,255945842735248666623579901934277183267507189724659732),(55,63778253305456582278062212),(65,900812294652559497),(66,118761551470739),(73,42041865971324218061066858776661000340),(74,20106723629185687782493006037950603284),(78,74357424381469331744735432),(79,7637807826662960914582),(80,68009493813739714675712150),(88,554659404659050867546205044872),(90,130869245464505973024653331),(97,100067639189659),(104,3791284592382614675654533647004025938885451782),(112,16980435119),(116,1576312652513779742),(120,9335025395928627650713),(123,123709555335369),(125,1139536064345972893),(131,84628054382804577703632915),(144,3434472667045966905915179945552604041633259526),(148,1032478869355459468289500438581),(151,9076770979996205768857),(159,963859941059395735),(160,963870386419859607),(162,11275280481),(164,123709555220637),(178,68009493705636830541693076),(180,1062178850868924119162109984787),(181,10404369016175280226331),(186,137453651599507),(191,11363716799950899027988),(192,138554371571901),(201,837758051981418645),(203,1947346557761475259192859433156612),(219,11363757332347545362452),(225,448170868138529172266666352725),(236,1108004270019068039),(240,1121523315305422983),(245,725165861937872926),(249,869283245211238424),(251,725166955476254736),(254,58336611337101117405700117),(263,548888),(264,8523364151435908554902),(265,123709487841433),(266,169904271838609987593231077813380501655740694078097564099236036612),(267,32040297805993102333558828),(275,1315106069726666756),(281,810742502202318980),(282,1026915284316102788),(286,7261830582517546880698291272990743),(287,1324114368627269638),(288,1324114369164140550),(292,8560329705974398263431),(296,819750800968704134),(297,59157542118927522824365464420080042061),(304,855784546461073558),(305,307041168638452088749129302044),(311,1040433780048076967),(313,102266259734690),(314,941364485729796240),(323,604186074244249544311061151885),(332,130870278536229392593764366),(333,9334921792243591536797),(337,75264709141079201391853767),(338,99513923018780),(339,609136625549358428175966994566),(353,869296994543485073),(366,837769598330101906),(369,841827035254919523731119710245),(370,1387141674136010772),(375,136905640345652),(382,1396149973036613654),(383,8377402724800088585515160926871590),(386,1396220891536605206),(387,17282053251296826546188019068156821526),(421,1837536825943236669),(423,68176902094900),(424,1270082716897075218),(427,16510312603),(428,11953940561512800755716),(429,1531272257522393141),(442,812120101642945084477869203524),(445,74961702814827060042924184),(448,1135012671898681500),(449,8449424029661579591814),(454,812122821652252239999162458182),(455,1139514621721690274),(459,16913375373),(460,1135011022027219100),(461,73753035317191154129739940),(464,14610298723676822274079),(467,12839492374438441771036),(470,32038895686789422668677150),(471,869299742987010207),(478,810716106271916062),(481,299613529878632474078278754368),(500,123709554942109),(504,11363649248705133256724),(505,887298196832829572),(506,896305396087570564),(507,950348591616016516),(508,124804368744580),(510,2150158273491421285300415744196626),(511,107598567378292547061915721),(517,11953868503918762827780),(518,12027736550504854511622),(528,954875284611965060),(529,1026932878649892996),(530,1026937276964839556),(539,12027736546106405347334),(540,1765472634030112814),(542,1044962122311262409),(548,138003206561927),(550,1035945575865450695),(551,963883583378350214),(552,1035941177416278150),(553,1035945575865442438),(556,684615316571127832),(560,136903627808918),(565,604179122219697897050993868934),(569,1139494272232570904),(575,3791284591385592259339281184908107224923029508),(576,337597496863913006610388781924382854545558),(577,16980418748),(578,14698561690),(580,15053020595190753755202),(582,923326993851793540),(584,932334193106534532),(586,986377388634980484),(587,119860593524899),(601,108203214755541699263078479),(603,7084310912915574169664),(637,981902380739747986),(642,12544200349672429617172),(646,1013428127148531847),(650,118761551593620),(652,8449581680390569533588),(654,1130537661385842836),(659,12617996333166656798742),(662,232759326963731751916120752136),(663,9335025395928628043977),(667,118761685827734),(670,125908511531209),(683,4949482416688578056024804088381572),(700,1031441426146336915),(711,1139528917520589001),(722,68311392817365298662866998),(724,1139545411805610156),(737,168797668150216573936684183442075429158916),(750,1013428127954239648),(757,1693419987324821589),(759,15436906723),(767,574473094970082798742581878982),(772,1062977070777794724),(775,30225580658762184805892100),(785,9003056068993060806820),(790,1071984270166769830),(822,74961702814827057358504081),(823,69823804902881143901438114),(824,139103590424749),(825,17176050730796398711935323934736651424855601618838446783520772),(828,120410953269398),(830,107599010100150317097787465),(836,138554371768524),(837,130307430383788),(838,138554371571884),(842,11363739315200122454036),(847,131407076245678),(860,1396251132669911062),(869,1031448024021876937),(907,9187518998432538239112),(926,139102650753183),(929,1098997070630109317),(933,35062095778624023061250068),(939,2454458795566284658307629215588372),(941,16980025501),(950,137454927274174),(952,16980476092),(954,12618009843414641926169),(959,1949886),(960,9298185943824139460677),(973,1751936540138848260),(974,1139516263136411678),(975,1769950938648330244),(976,1787965337157812228),(977,9187541525778134745284),(978,124824616379946375282081811),(979,1823994134176776196),(980,1842008532686258180),(981,107598678076773038304157764),(982,126034796753829742013726740),(983,3514653),(984,3547445),(985,15237542059880044871702),(986,139104731644094),(987,3252489),(988,321047155025504792638101754163446453431111739213291540),(991,3547409),(992,126033542186047456325828627),(993,1139509666066645044),(994,128149162370373057381564435),(995,1751958533056086060),(996,32040297616812779986280454),(997,1013428677307343008),(1001,3514649),(1002,3547417),(1005,3350811),(1006,19275672131039408277628379748389519372),(1007,139104663568468),(1008,3547421),(1009,3383583),(1010,2393557084698662332589892580884502),(1011,123708548317337),(1012,3350817),(1014,1319612968828518444),(1015,2352977417163207235222985291218964),(1017,3350821),(1018,3186983),(1021,1382790498649770401601173323471359296974061572),(1022,14499618272979467206722),(1023,1783483730447679532),(1024,14794766178158820032578),(1025,1819512527466643500),(1026,1842030525603495980),(1027,105015642783808),(1029,2531609),(1030,3121461),(1033,1026930671908069381),(1034,6936696435076882399379),(1038,3547447),(1039,12654997893409333985302),(1040,1008874492694806558),(1041,3350845),(1042,1139528917520556180),(1043,92368775725188),(1047,3547457),(1048,3252549),(1050,3219781),(1051,2150187984958800258232302042628102),(1052,119688268305299409180672066),(1055,3318087),(1056,900800198816596040),(1057,28319382028789206565907178388543247046706609668100),(1060,3481929),(1061,3514697),(1062,1121520016703504534),(1063,16779255998),(1064,14610298737421724516418),(1065,126035018231867610875183154),(1066,129359564235807841105625138),(1067,1801508028924248122),(1069,2810165),(1070,103065538357668497993728060),(1072,3514709),(1074,31133566489239492302766102),(1077,1013428677173125280),(1081,6752310066280509128768),(1083,106113073053720),(1085,981901280825409620),(1087,864771401797632064),(1088,1837536825943212090),(1089,1819522427433730106),(1090,1134987379439861884),(1091,75264155684704446714396840),(1092,3416421),(1093,3481957),(1094,9335065929974206136480),(1095,1108005919353659527),(1096,3383655),(1098,3481959),(1099,19275996696640531701773557191911440404),(1100,139103589761078),(1102,1031443076219478164),(1103,80273342496880),(1104,9076843046387409543207),(1105,124826092412252981700476978),(1106,963850593599782998),(1107,819735405523927094),(1108,1035908187637710950),(1109,684627416702812184),(1112,12147228696),(1113,4464598511229095051300),(1116,1008926177124515936),(1117,1134992872366907445),(1118,419247152002633912475140212974032112369668),(1119,1117012568181407864),(1120,11437373174605322534943),(1121,8560329705973257527462),(1122,8560329705973257527465),(1123,7010605009111549714582),(1125,13134626775416653520963),(1133,12581075788782494711816),(1145,36573474445607390108893204),(1151,103366404595866019574505497),(1152,1139548161054711981),(1160,6937351642939786918192336760545287),(1165,74357498236005667501957255),(1171,14027448510),(1178,1031443076219117701),(1182,8781695141208258961583),(1188,1031441426146566297),(1189,711649014467035166),(1200,123709488226505),(1202,126033763704625420093005844),(1204,139103657713870),(1206,574473094970082794893888102536),(1209,1139548161054638284),(1210,1022571721747150195846537592854),(1212,113944505517494023846535175),(1214,124825059259460919339827225),(1216,1117003217701371920),(1218,9150490364358582894712),(1220,123314344747336099095494722),(1222,9335151505514488570013),(1224,1139536064547561620),(1225,981897982156251301),(1227,7932964725840985636894),(1229,4650168178185767948605416452004964240816775205),(1235,299617156656059775173943246868),(1243,119687567144360528807575596),(1250,963886881912594521),(1258,1108020213004820630),(1263,8744783615018199654548),(1264,8486403092793753395252),(1272,7261949424761318277199185171636231),(1277,9335160492370966266014),(1285,881448370657337257603008897060),(1289,9335079425376905306260),(1290,122407650373614628820762655),(1292,767577837123087588934864609311),(1293,1108005919353659542),(1294,1026919679208005684),(1296,1026920778719633462),(1297,2454463747326441790823180771172377),(1298,139102650900663),(1299,8412616104406569263134),(1301,609131789255712102254938046596),(1303,125357748330601),(1305,1116972980930379896),(1307,1135032458745421929),(1322,556758779173054506858215528194726961496068),(1329,981902380337037398),(1336,262470492037476332790507159556),(1342,2515281263158786803703400460992540),(1351,2311096074221579425601458267853854043257228189877634498564),(1353,16980492519),(1355,66524815999006),(1359,103366958043227526810714191),(1360,1035927977974374454),(1361,103367511432038939215175702),(1362,106115691282594),(1363,11363577188362450542617),(1364,118761685926086),(1365,3383639),(1366,103669226351078687398985736),(1367,3383607),(1368,2393542229418190921537392270819348),(1369,2393542236369772647757286555721750),(1370,84628017489329074735357972),(1371,9224443999131689926814),(1372,1949907),(1373,2393557092557860909331686183059476),(1374,84931392682915844300881942),(1375,12617996333166656643094),(1376,626472924513715980811563065492),(1377,11437512784544503603222),(1378,11437373172956055117855),(1379,16980582636),(1380,16980476117),(1381,287233222348656069942127542292),(1382,118761685926038),(1383,118211795476633),(1384,103366367693365725098336287),(1385,1013428127551529110),(1386,968391031363379333),(1387,93091568025196665124397081),(1388,11363568183911840456729),(1389,10268639296),(1390,134702322122872),(1391,139104798802156),(1392,9297884160865784561694),(1393,10268180532),(1394,108203214782563847118823494),(1395,977347096280104984),(1396,16980541628),(1397,1013427028241064089),(1398,98966315139124),(1399,103064726547790922779271190),(1400,9150310206077084893214),(1401,16980123829),(1402,103669669072943054303297556),(1403,139104932921560),(1404,1121531562716569813),(1405,123709555220639),(1406,12147957880),(1407,16980025517),(1408,1121530463137759433),(1409,137455463833759),(1410,2941271),(1411,93091568209844249846513669),(1412,1139510773430009884),(1413,3416405),(1414,1049444274347475008),(1415,8596867351469420511256),(1416,1049444273005068352),(1417,73753182891143743537709225),(1418,10268180534),(1419,824251650742419480),(1420,4295409688),(1421,8449478076154770325528),(1422,74357498236005668642955430),(1423,8053587992),(1424,9002984002601856114889),(1425,6715425574331791884309),(1426,10268639284),(1427,139104597409980),(1428,869296994543542434),(1429,972894631259349140),(1430,1013428127148458119),(1431,139104663273524),(1432,262470492037476332793191841836),(1433,7933005284632488460420),(1434,1535760461839237140),(1435,959382729979379844),(1436,139104999710901),(1437,9076901584935490994326),(1438,3088693),(1439,1013416029701980302),(1440,107598678058756988312379428),(1441,139104999612573),(1442,9335151482972084224162),(1443,1139529467276443796),(1444,10268098612),(1445,37887561961829607508515083702670434452),(1446,3416373),(1447,92919001186358),(1448,10367592619970448998420),(1449,2793781),(1450,217903139613466041255649902612),(1451,2924885),(1452,19275915559573569796066474858350149652),(1453,1026904286045216792),(1454,105015642783906),(1455,6641553030194527731764),(1456,7822144650911939199040),(1457,7895931627206777421888),(1458,6641539518845151330325),(1459,16980082797),(1460,20106967047813608054895584762044784665),(1461,123709554942105),(1462,139102919516314),(1463,102762974708232081482604564),(1464,16980287676),(1465,1013428677374107801),(1466,123155570950240),(1467,83571004416024),(1468,1121531562716496062),(1469,703187724824897537175839735820),(1470,136903560208470),(1471,8560320698775009566884),(1472,11363716812595618291732),(1473,9187586568371679437001),(1474,1878091758349754388),(1475,16980558062),(1476,2096542207671053905721006649448592403062715895584928088068),(1477,12618117933655130808342),(1478,76171329691790631067287748),(1479,11363716799950899028004),(1480,1008874492694888500),(1481,1126020317460029597),(1482,76473561146694288360972484),(1483,76473634987712128721838227),(1484,11437512784544503603238),(1485,1139514621251829917),(1486,75566866777478066511241399),(1487,3514711),(1488,2810167),(1489,102762273731957281459183645),(1490,1008911878036791392),(1491,8412616123095850721344),(1492,1121531562716602584),(1493,136901411995702),(1494,136903560536150),(1495,1121513963348828246),(1496,16913006689),(1497,1121527164602982497),(1498,841837009926003066741935742996),(1499,9335174021313602404500),(1500,11275313249),(1501,136904768676053),(1502,138000387637410),(1503,12654997889560707645462),(1504,102762421323925919114084425),(1505,810733700538114069),(1506,1026930674592751688),(1507,8412616116498780954676),(1508,10330901843836389236756),(1509,8412616117598292582454),(1510,98964167467060),(1511,6936818032816711508108),(1512,11363577185613537116185),(1513,136902151143476),(1514,70126147096801536703266948),(1515,120410617405597),(1516,138555176689788),(1517,2793753),(1518,73753035317191154129543332),(1519,139102919237789),(1520,11363577184513824161817),(1521,2695449),(1522,756683907134595081),(1523,9335097462319832473764),(1524,13872496542763149099063),(1525,138555176222784),(1526,26297272838392927807021076),(1527,217903744076384856869003640854),(1528,139101979844796),(1529,2352987321590326626475598363672596),(1530,1013428676904353937),(1531,1040437078246555702),(1532,11437373174605322436639),(1533,100062068219958),(1534,6715326459403781218327),(1535,136902084042816),(1536,105564391481441),(1537,963875880957648982),(1538,10330793722806957973526),(1539,8560320698775009263749),(1540,103367511405016790554009622),(1541,12138353934861957513224),(1542,15237542093418975084594),(1543,6247586337046934165909168399491122),(1544,98962556592180),(1545,9187586568371679338649),(1546,1139536056761630750),(1547,1108009217821417622),(1548,100063947268150),(1549,11474397264393022095380),(1550,117660630098006),(1551,113260906135695),(1552,12618036865012607426579),(1553,812122821762932697843678453768),(1554,8301759998481479745564),(1555,1121523316177813670),(1556,118211594469526),(1557,1108005919353659590),(1558,972895730301067411),(1559,16778797239),(1560,137453383458999),(1561,2393611563733162676467502080507924),(1562,869298643609600157),(1563,102762421305909871135719444),(1564,6896583826352857004366684597256212),(1565,17281748995341499459303909360840900616),(1566,5132014188719098807328698655776789),(1567,257522057164172478927826354196),(1568,36574286156390378748010518),(1569,136903627808903),(1570,1544801199621595221),(1571,8296438971256370539775313614118933),(1572,963880278937100359),(1573,1139528917520195737),(1574,73753035317191151377784965),(1575,8560329707622726180999),(1576,812122821762932697843544301585),(1577,1098997070629601427),(1578,819742001116930071),(1579,16980123831),(1580,76171329687287029963497668),(1581,13208332683068834390054),(1582,9150485846462082768921),(1583,1139516821281816738),(1584,102763306749625409194074141),(1585,73753035317191152250495140),(1586,9335178535359932571845),(1587,16779231295),(1588,93700975500120999026139158),(1589,1026937271394050132),(1590,16912425025),(1591,9297978755151536250903),(1592,1139540463466348708),(1593,137455463784607),(1594,1107981177388810399),(1595,16980041887),(1596,16443252911),(1597,126451958227045),(1598,138553766912117),(1599,125356406153333),(1600,1139536064547561682),(1601,8412616116501197168692),(1602,287228385538451353318900097044),(1603,287228385649131817761157406740),(1604,9150539889658148102169),(1605,262468981064678267941168398340),(1606,102762421323924269040902169),(1607,227807566732794247322431307796),(1608,227807566732794247322431291400),(1609,2353014557480190524965911041089556),(1610,16980558014),(1611,14647012062339038109700),(1612,9261373529272213880982),(1613,1126020317795573917),(1614,1139531116677685405),(1615,9150454357554480742416),(1616,841834288957424684241984397337),(1617,8412584580857035210768),(1618,11437512798288868728851),(1619,1139536056761712694),(1620,102764192319443386287931460),(1621,16980304062),(1622,93091900179186579986096153),(1623,8458066897759923977738387414466597),(1624,106115690315806),(1625,1116998823278739486),(1626,19275672138467954986321925487148081172),(1627,933442456179874167462123986969),(1628,7010483411371250819207),(1629,139102650900639),(1630,17175866833576361320212587815433965928232969624762777562423300),(1631,972895731106570441),(1632,981897982156210240),(1633,869298093987979421),(1634,53199119357155448965939336),(1635,136354877857879),(1636,886400735498763035597200875593),(1637,869283249304879120),(1638,93696104730988573316341785),(1639,881451091183207301929778298948),(1640,7221164292126739332841352253423684),(1641,9150553421901131186296),(1642,981897982156013702),(1643,127008023158985),(1644,25390246441303524251942918),(1645,886400735498763035597402202185),(1646,13134604256868827963428),(1647,108203214755541699262603271),(1648,462803294968600701273900144005811613515780),(1649,13909241365938074451976),(1650,2454463750953809558968432324689928),(1651,107598678076773038438522948),(1652,1139514071965794452),(1653,1062178850868946647605405974547),(1654,107598678076773038304034867),(1655,881448370657337264750505599044),(1656,16912810105),(1657,108312969494662),(1658,65893578449967793822720146),(1659,13134604256868827963460),(1660,93696104699460626340372505),(1661,65894390187793823386845316),(1662,7969961829224622252167),(1663,84930876147055783683063816),(1664,812120101569158100485777981445),(1665,139104999686332),(1666,9335151503865019818162),(1667,8412697195593711812805),(1668,9261373541367982907558),(1669,2941239),(1670,126034796735813694035361812),(1671,136903627808916),(1672,15827450544176243048456),(1673,16980099260),(1674,1108003719926571031),(1675,74357498235999620187865238),(1676,126034796825896133218549828),(1677,119860593524848),(1678,4464580491881843695638),(1679,9002857887516692086932),(1680,574473094970082794893887996036),(1681,16912228417),(1682,131407076245695),(1683,1387163114612752404),(1684,65289669010057028514799751),(1685,972895730502393991),(1686,8523368657781697724548),(1687,262472306053458110236139733022),(1688,53198639737299335484866695),(1689,136905574121688),(1690,7895918079571503816727),(1691,93696104744499372198453273),(1692,1067478469435760772),(1693,8560081976655523119113),(1694,93696104915636158038458375),(1695,3456759802610970293228846808983953707041439748),(1696,106114214395958),(1697,103366958002694580072947734),(1698,1121527164670107874),(1699,1076486768202145926),(1700,1076488417469587590),(1701,981886983952621719),(1702,1121524413810147428),(1703,11275313217),(1704,9187451443338951557268),(1705,105181121531400815439872028),(1706,1139541559890772130),(1707,138549740314689),(1708,8264699843608314503222),(1709,114852565071885135562563644),(1710,9224480050469636989062),(1711,812120101569158107083049582600),(1712,9076811512392851906713),(1713,9261364533069216522436),(1714,92367097765989),(1715,125355600846953),(1716,1076488417872240814),(1717,108203214796074095909396553),(1718,102763085514801162939441172),(1719,103367622112502831582208031),(1720,16912425057),(1721,92367097765991),(1722,126455112474729),(1723,1098998719897436308),(1724,138549740314721),(1725,92367097765961),(1726,11275083841),(1727,123156577525825),(1728,1121526065091354820),(1729,9076770979996407218326),(1730,103366958029716727928627222),(1731,103366958029716727928528918),(1732,139104597057693),(1733,107599010140684363347304516),(1734,103669742931986839857840166),(1735,1139529467276443844),(1736,16980582590),(1737,19275915564526236647572706930163220500),(1738,106115020161148),(1739,138549740380273),(1740,1135043453593198689),(1741,102762421346446116274118676),(1742,102762974739760578751537172),(1743,138555109081185),(1744,117659958976631),(1745,1121530463204860105),(1746,3088695),(1747,75566940623003906559590578),(1748,1126035162276544687),(1749,139104060170427),(1750,1121515068766961797),(1751,139104731250799),(1752,136353804632183),(1753,84628054328761381772509201),(1754,123709555220633),(1755,9187528000683587739782),(1756,75567051240414654626341024),(1757,136347831435361),(1758,137455464136910),(1759,84628054238689389493559318),(1760,123709353623705),(1761,84628386437726844896854036),(1762,137455665463502),(1763,15101263905),(1764,136904298799137),(1765,136904298799264),(1766,824256599485046934),(1767,9298122900031526633561),(1768,26297272838392927807053849),(1769,1139534415213011140),(1770,9003051565391419875492),(1771,12581201908815595192340),(1772,9335151509362980856004),(1773,96218006151318),(1774,1139529467276435661),(1775,123709554925721),(1776,139104932454559),(1777,139100368453696),(1778,16980541501),(1779,139102516682909),(1780,137455396937882),(1781,972894630990553221),(1782,1121530463204942039),(1783,1135023667215736916),(1784,123709555318985),(1785,9076811512392851857431),(1786,138555109671032),(1787,7084369445413185912855),(1788,84628017489329076144701465),(1789,123708951306400),(1790,139105000063205),(1791,591805464962424588981524570308),(1792,93091568137790504300855325),(1793,1067452079008948356),(1794,1071984270166999238),(1795,139104060186781),(1796,16980582588),(1797,118761685573767),(1798,118761685328007),(1799,1121530463137865944),(1800,123709018349725),(1801,76473782327400012070461461),(1802,1040451924943102153),(1803,139105000169660),(1804,93696104730988573517668377),(1805,15975272215088604815391),(1806,1121530463204991192),(1807,1040457421293019305),(1808,1396180210076278806),(1809,1819510327638024198),(1810,1728702),(1811,1013429776953188487),(1812,126451958227017),(1813,13872496543862660726837),(1814,9335178535357113548962),(1815,84628054238688839737745430),(1816,120411020517574),(1817,16040902799),(1818,1076487319165960304),(1819,1013429776952729733),(1820,1139548161054646445),(1821,2454463750953809558968432324689940),(1822,1139548161054441645),(1823,84628054391829918900232200),(1824,30830043577577798159613956),(1825,1747451633954234372),(1826,1071983720276615337),(1827,9335097462319832539309),(1828,16980582638),(1829,139104194715838),(1830,1121527161313787958),(1831,1556591),(1832,1067469673342738564),(1833,232759326963799318555384815636),(1834,16779108542),(1835,84628054130599149541924872),(1836,232759326963799318555384848409),(1837,83571004678168),(1838,1076477972109123718),(1839,4990047236500344315685013342699654),(1840,9224480053217274986658),(1841,40878466961410820634091620507504132230),(1842,9187586568371679535305),(1843,93698872323617310477033496),(1844,118761685704851),(1845,74357498236005667703169159),(1846,136904768659657),(1847,15906668685),(1848,711654505246302225),(1849,954873083440341017),(1850,1117009261793714201),(1851,7822122094977765023765),(1852,954848886466486293),(1853,1013428127618572441),(1854,103367511432038389324652566),(1855,1067459227310989472),(1856,2028486098790218399601680219283477),(1857,2393557092557860909349828527595540),(1858,864795044384989340),(1859,981897982156111924),(1860,11363577191111095369757),(1861,138551350993009),(1862,17614096571487847391846150224063021060),(1863,959377234703098004),(1864,117111478493317),(1865,7969952820925856006277),(1866,11437373172956055117849),(1867,84628054139606348796665864),(1868,84628054139606348930883592),(1869,84628054382816122173046792),(1870,15975276698345052209160),(1871,886400735498763035596462563379),(1872,129660541019333776495550486),(1873,6641386368968620933150),(1874,7342691439533838475398),(1875,119687567270473414545522717),(1876,810716106943021108),(1877,9187491977934352736390),(1878,1139529467410686085),(1879,9335079445721628876981),(1880,8043708269823003770934),(1881,18777495598732707710884520403124232238),(1882,6752323549037683466325),(1883,126033652970117782307250201),(1884,695755551375809803273168797718),(1885,11437841561061196996633),(1886,11364045593509888409620),(1887,1032472521387962221729939890201),(1888,1126035159055171746),(1889,17614238568165740802326436309092384812),(1890,17614218290708804186661216965412241437),(1891,1135026966690889852),(1892,9298172442926567202940),(1893,1035947774888738918),(1894,83571273310232),(1895,1135030259520774240),(1896,1535794000366854229),(1897,105561237233728),(1898,138548666638360),(1899,98964436099124),(1900,9297969744653545283605),(1901,299613529878641482927136497749),(1902,99135754559057272326660164),(1903,105561505865792),(1904,623958353717053171302341992533),(1905,1126035159726260386),(1906,1135006070264963124),(1907,138549404835953),(1908,13909236878833135034399),(1909,123708548587673),(1910,1139514070556450964),(1911,10847131410740076142598),(1912,137451235803200),(1913,8264952076524132671509),(1914,9335178536460182413474),(1915,1139548161054662818),(1916,1139544861646716952),(1917,846786653429897554816992985095),(1918,2096685880224169764640542431934736045875092452128250388484),(1919,100063678832694),(1920,6420241645858012258454),(1921,6937153605779404023129619873472534),(1922,810731503327289365),(1923,810733705034899477),(1924,8412526029114077519893)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c2c28387931e09 0xf0c0e185eb115e 0x3c2e27285470de6 0x3c3639783c91b51) (w 0x1f9a787ceff0785 0x27345e38f1183fe 0x12ec572823e9e27 0x34bc12f82ff0972)) (q (w 0x224445185a31106 0xd7c77642ff8ff2 0x1c7417f85f305ce 0x22b43d88ee10eb2) (w 0x311c43e80e9018e 0x140c01489790f4e 0x2c2c28380d3000a 0x13942a386f3115e))) (q (q (w 0x3c3c16488c103d6 0xf0c2f588b7103a 0x3c0a17fcf0b1db6 0x2e6c6ed8f0d020a) (w 0x261c4aa83591dda 0x230407481eb05fe 0x311c164883b10fa 0x22dc40e80051e26)) (q (w 0xa406388ad1556 0x22bc58585070a06 0x1bcc1e181c30bd6 0x1d3478584e50a8e) (w 0x3a67878edb1dc2 0x101c77e8b6b1285 0x27345e389cf0b16 0x1e4c49b42ff89ca)))) (q (q (q (w 0x3a417f80e30b47 0x22dc40e80050e3a 0x140c01488ad1556 0x17ac4578b0b0a0e) (w 0x151c37983c30386 0x3c3c76d8f0b09ca 0x3a66ed8f008053 0x275a17fc11f1df5)) (q (w 0xf0c0e188838f26 0x7ac612892e9dfb 0x30963c989b883d7 0x38944938bd71a35) (w 0x265434082730792 0x1dac4ad837f0726 0x1c2c3a68eed0bc2 0x7ac3c98a73126e))) (q (q (w 0x3bf416480e31182 0x3b8476d8f0f0052 0x141c06388b7103a 0xf0c2f588af1616) (w 0x3c2c27285470de6 0x2c2c78285068053 0x1bcc27285eb115e 0x26e276dc7930a8e)) (q (w 0x70c0148edb063e 0xa61e187930786 0x3740ac89110b85 0xf0e2e980288387) (w 0x23fa2e1c32513b9 0x3b6e2a384e5188a 0x1e2402988b10b86 0x142cd8d2f0972))))) (q (q (q (q (w 0x32f2770c0290b76 0x22b406e87d51556 0x1bcc2f58757116e 0x14014859b0a8e) (w 0x23ec2e18cbd8b9a 0x24443d44efd80a6 0x2ad40ac810701ba 0x3c0608e85470e3a)) (q (w 0x374781c7b900d9 0x329417e80490f42 0x2c2c5558f01035a 0x22b445a881d0faa) (w 0x3b6c2f588b7115e 0x4742a3871d0de6 0x214477e8ecd1e03 0x16ec00285cd0912))) (q (q (w 0x3b8677080290b36 0x3b841928c6d1421 0x2a5c3ce4ee180a6 0x210a77ecee115e6) (w 0x3343d08a5505fe 0x2c2c555850901ba 0x126c43e8879103a 0x173c45b88af115a)) (q (w 0x45425c85eb14fa 0x1bcc27284591db6 0xa42cd85470e3a 0x22c2421c74d0eb2) (w 0x34bc25c8edb16ee 0x3bf43ad88430b7a 0x3b8400280290b36 0x16f465e48438786)))) (q (q (q (w 0x2bcc47d8b0913ba 0x384a458c0291dc2 0x22bc5858509054a 0x116453e849b0bd6) (w 0x166c2a386f309ca 0x2bcc3a687590786 0x142222cc5cd0052 0x2ddc47e4cbd8812)) (q (w 0x21442448f011dfb 0x173445884590b7a 0x166c7708af31086 0x116600283c30052) (w 0x2b8a421c32b135d 0x1e4c53948b18f12 0x36566ca89a29dc3 0x26f44a08aff01d1))) (q (q (w 0x1e245014aff92c6 0x1c4c1158dd49e17 0x3c4e45884589e1f 0x3c4c1958c251b29) (w 0x34ba22cceb508b2 0x16ec41c84891e02 0x12e4014859b0b6a 0x70c04a4d959db6)) (q (w 0x151c38e85d50b66 0x3b6c25c81150b36 0x2aac45b87d5103a 0x270204ac5eb115a) (w 0x3c1c10281c39106 0x22dc3ea81cb156a 0x365404a89cd0bd6 0x3c0601489c311f2)))))) (q (q (q (q (q (w 0x29f4776849b1951 0x3c0a654c1850716 0x1e4c4e08ca91786 0x276c04a8f0113ae) (w 0x1f545858aab1b2a 0x22bc45688b5103a 0x45425c85eb116e 0x1bcc27288f91db6)) (q (w 0xa42cd85470e3a 0x2aa04ac4591386 0x69c0dd8b9b0576 0x27020ddc08b033e) (w 0x2e6c77649c38662 0x267c44189c29953 0x3b5a04ac459012a 0x220c75449c388b2))) (q (q (w 0x25622c80951386 0x1004204804100d1 0x1b4295815703a2 0x34bc3db810f02aa) (w 0x16ec2da859b1072 0x29b2034c4e50a12 0x1b1c6e68617048e 0x280c1b582e9058e)) (q (w 0x14ac4a981050632 0x1a425c84bb0b9a 0x1ec45858aab1122 0x22bc45689e90faa) (w 0x3bcc7158d95116e 0x1c7437984e51212 0x287c04a82df0a8e 0x116601485b5135e)))) (q (q (q (w 0x16d422c8331135d 0xa42da8f0b0052 0x32940b58cea88b3 0xbac284802b0f42) (w 0x13944bc82c9188e 0x22d42a3871d0de6 0x2c2c45b87b1103a 0x1b20b5c7db115e)) (q (w 0x1c7437987b9022a 0x356453e47b78a8e 0x1394284849b0b36 0x22b455587b70de6) (w 0x20743ea88af1616 0x1c7471588b5116e 0x38ba3dcca1f0a8e 0x1ee441087db821e))) (q (q (w 0x1f545858aab0f6e 0x22bc45688b5103a 0x24247798e2b116e 0x151c38e83c3143e) (w 0x116404a82df0052 0x20860b882728f73 0x27a24e1c3311249 0x1ee41e189af063e)) (q (w 0x21f400185089ab3 0x166c69785cf0936 0x21d40b5887090fb 0x166c379887d074e) (w 0x2c2c272854712f2 0xcc4501416b915e 0x83c0b588c11d53 0x22dc40e82c9028e))))) (q (q (q (q (w 0x3b5c7448ea89daf 0x2fa416488b70f62 0x1ee41e189af1ab2 0xa42a386f308b2) (w 0xeec24043c3812a 0x251449189dd03e2 0x7c4102894688b3 0x14c18c8ede8903)) (q (w 0x2aac295810508b2 0x139428f84fd115a 0x12e42a3871d0e76 0xa42cd85bb1a5e) (w 0x1c7471583c30ba2 0x11663c480950a8e 0x83c1f587631445 0xa42a3871d08b2))) (q (q (w 0x9dc1b94459812a 0x1fa40f482cb0152 0x56c17582e51046 0x8c015802510ea) (w 0x142425a84bd074e 0x1ec43df8b0b10fa 0x22dc45780010faa 0x139406f8e2b151e)) (q (w 0xa42a3871d0de6 0x961e185d1012a 0xa62054c473122d 0xd9c3fa87c70482) (w 0xb2c30b83d5079e 0x12e425e84bb10de 0x56c1758d2705ca 0xac0008a7d0b82)))) (q (q (q (w 0x94547849b0046 0x2c2c448835b0a12 0x22bc45687d50f62 0x2a406f8e2b116e) (w 0x1c7437984e508b2 0x254014859b0a8e 0x23ea000c3c30ba2 0x32f45474025962e)) (q (w 0x2c2c555806d00d2 0x22bc4568c410faa 0x37c715810f116e 0x151c38e86f309ca) (w 0xf0c2e880950052 0x2ddc01240a98b9a 0x602980010152 0x32543bf872f1c65))) (q (q (w 0x27dc4ee83bb167e 0xc6450840a9928a 0x7a462b879c83d3 0x41454b80a98152) (w 0xd6c69784b90a56 0x22bc4568b0b1556 0x151c38e84e51c56 0x14c1e185d10b36)) (q (w 0x42de85bf012a 0x315c47e41e98052 0x38ea120c8fb122e 0x9de38e810f039a) (w 0x7a413b8b770481 0x1bcc00080e30b7e 0x604a80290a8e 0x7a610481ff1249))))))) (q (q (q (q (q (q (w 0x214cce1f140d 0x10443e4373962a 0x2c2c76e846708be 0xf5645a884b115e) (w 0x291222cc11b1df5 0x31dc4a044738f1a 0x3bfa25dc9bd1342 0xdcc25ecc25063e)) (q (w 0x1d8c17440018002 0x22dc3d883d50a02 0x350c1d58e2286e7 0x4745628a150606) (w 0x162c26589a906e6 0x174438e85df0bc2 0x207416484e512f2 0x2fa44568aab116e))) (q (q (w 0x7a42dd86f30a8e 0xbe40028d951d9a 0xf0c01480950002 0x170619889fc86e7) (w 0x1a543cd836f1c85 0x140420084030242 0x2fa445b87b107aa 0x1469784b50de6)) (q (w 0x17042dd859b05f2 0x12e429581190fce 0x17442cd871d1a5e 0x22b455584e512f2) (w 0x16ec379854717d2 0x146ca8ecd03d2 0xa404a800105f2 0xba21b9c3730786)))) (q (q (q (w 0x17342448763188e 0xbe400282c90b36 0x151c5f488b70f62 0xdca1eac5bb0de6) (w 0x401483d50f12 0x3bbc4514373812a 0x311c3cf88810fee 0x126c28480e501a6)) (q (w 0xc0c29583ab0752 0x173408e8ac514fa 0x166c38e837302d6 0x25e41e185d10052) (w 0xbe400282c909ca 0x22bc58588b7103a 0x45f488ad1556 0x5ae04a86f30a8e))) (q (q (w 0x1fac45185f3044d 0x33ac3d4879b1102 0xac1b1818706da 0x16fc34a82e90a12) (w 0x1ec4585816b01c6 0x22dc45788ad116a 0x2fa44bc82c9000a 0x139404a800105f2)) (q (w 0x166c2a3871d0de6 0x21dc47e40018052 0x25675a85c28053 0x2544df83191381) (w 0x5ae3ca809580a6 0x2c640c3c6f316d1 0xdce2a3871d09ca 0xf944ad8cc31245))))) (q (q (q (q (w 0x1e44506831907c6 0x284a1e1cb19021e 0x1c2c12d825912da 0x278c1c58ae907ce) (w 0x32c418c892313ee 0x10245c48a0684b3 0x27f42728b110ca6 0x56c0f288d884b7)) (q (w 0x96c23c805f00fa 0x109c1e1825913fa 0x142429283fb07fa 0x1f545858aab06b6) (w 0x22b408781130216 0x347406f88b7115e 0x16dc2d98b190bd6 0x13941b985ad0b6a))) (q (q (w 0x42a3871d0de6 0x1cec28f859300a6 0x1e540b585d109fa 0x96608a8d1c82d7) (w 0x5ae000816b1cb6 0x114c12dc4c50ef1 0x17cc1a588a286e7 0xcc40b5434b8f52)) (q (w 0xd2a0b5ced3028a 0x142417582e9160e 0x5ae3ca816a8697 0xa21e1c6e30ef9) (w 0xa6000809504b2 0x25639786990f69 0xf56387838f0edd 0x27b2014cae30051)))) (q (q (q (w 0xe3c01180e11712 0x7743b7850902b6 0x1c3c2de85b101b2 0x23ec4fb874d1612) (w 0x149402383ed0de6 0xf96272871d0a8e 0xef608787890779 0x27dc1f28ca11611)) (q (w 0x25ac2a386f309ca 0x347475a878911f6 0x22bc58588b70faa 0xf962f588ad1556) (w 0x34741f283bd11f1 0x2dda1dec0290002 0xa400083bd04b2 0x25040fa8afe877b))) (q (q (w 0x4145a4811d0656 0xef43c488431a3a 0x220c000816b0052 0xff406840298052) (w 0x151c37984e50852 0x1a7c55b40d18b62 0x26bc18c8a02877b 0x114e015847e87cb)) (q (w 0x98453582c70695 0x95e50f82570cb2 0x1f40ad81e311c5 0xfec12b847900be) (w 0x387c535407d8a12 0x28f4216840114da 0xf1c1f2878900fa 0x14242928953084e)))))) (q (q (q (q (q (w 0x41408781130216 0x1f543d88b0b1556 0x22bc4568d1d13d2 0x38ac0c38259116e) (w 0x13f42c989091de6 0x1bcc39d84e50a3e 0xb7c00085470e3a 0x1f60b589af0052)) (q (w 0x16bc45185f30429 0x1424292802b0ec2 0x1a541748c610a0e 0x95e75489ae830f) (w 0x141c175834b08a5 0x88c17342618a12 0x3b8412b42e786ce 0x1f60b5807d07cb))) (q (q (w 0x228a229c0df0049 0x269c17587610be6 0x140401582148a03 0xfb438e89a705d6) (w 0x251465880a0842b 0x1dfa050c9dd1246 0x37340e48bf71c66 0x24944a38481078e)) (q (w 0x278a050c0a10632 0xb1c05089fd0632 0x43c08583fd042a 0x5ac63085af004a) (w 0x22b445b87b107da 0x22bc58585090a0e 0x468e81050bd6 0x1f4029845309ca)))) (q (q (q (w 0x28637985470052 0x414012810f0151 0x14c0008d1d0142 0x3114292402580fa) (w 0x151c38e84e5004a 0x2ca41f340258002 0x141a050cc3502e2 0x3c1c630826101a2)) (q (w 0x7146ed80a111de 0x23c40f98e670a4a 0x20743d88b0b1556 0x22b4082811d0232) (w 0x23f468e88b7115e 0x2fa44bc800511ea 0x9417c82590592 0x151c38e86f309ca))) (q (q (w 0xa416f816b0002 0x2d7464a402580a6 0x9406f8b7680a7 0x120c48540a98052) (w 0xd6c174834b06be 0x92068c9170a0e 0x43c54b41f396ee 0x387c54542159a3a)) (q (w 0x8540f942618f02 0x32a20f9c001004a 0xdac06842159bb6 0xb2408c80a905d2) (w 0x149402381f304b2 0x22b43d88b0b1556 0x17ac68e88b7115e 0x1c7437984e5004a))))) (q (q (q (q (w 0x9601480010a8e 0xa040d340a9962a 0x30d40b883e704e6 0x247c1dd8ddb038a) (w 0x3464b189a31282 0xff4740874910a5 0x10a441c85031782 0x149406881650b82)) (q (w 0x1e84082811d1556 0x25e468e88af115a 0x139405482c917d2 0x42a3871d0de6) (w 0x34c0638147041e 0xa407181e901ca 0x5c6768807d004a 0x281c0f9c0e11951))) (q (q (w 0x7a4198896f1422 0x5942e0842d1386 0x47455580d10a4a 0x2fa468e88ad020a) (w 0x38c0f48171162a 0x1c7437984e5018e 0x1f401480010a8e 0x2aac0c340d1804a)) (q (w 0x22bc45687b11616 0x2a41648be9116e 0x151c38e86f309ca 0x83c014816b0002) (w 0x2a60688025028e 0xac13c834b0c1d 0x1a5417485070a12 0x22b408c87b11616)))) (q (q (q (w 0x25e468e88b7115e 0x2a458a82c917d2 0x1c7437984e501a2 0x83c01480010a8e) (w 0x2e6a054c025028e 0x17b4574862b048a 0x346397870b0c9a 0x26f44a08215123d)) (q (w 0x25dc654417192c6 0x284a0c3c94d1bb6 0xe7c5cc41e99736 0x7a2140c23f1006) (w 0x255417382810522 0xb2410a895701a2 0x4c3c9889e83d3 0x10b40f48017001a))) (q (q (w 0x20743798c6d030e 0x1e9c21388b70f62 0x11c072879f0fee 0x5940698147041e) (w 0x31c082878902e2 0x149425e811d03d6 0x151c2f588ad1556 0x347403e84e50e3a)) (q (w 0xa407180010152 0x38c2d1802502d6 0x168a0b5c0290152 0xac4474417183fe) (w 0x200c1d083d90f26 0x1e9c3d0847f07e2 0xb9409083fd0056 0xda42d882cd0596)))))))) (q (q (q (q (q (q (q (w 0x72c10381711d12 0x1ec44178147041e 0x14242838047116e 0x17ac4578b0b09ca) (w 0x3352090c6f30a8e 0x30940544171802a 0x7a600a8eb0830f 0x7ae3f3831f13c5)) (q (w 0x27b2130c26113ed 0x248c4b58bcb01a2 0x11542168261063e 0x1394284842703d6) (w 0xb341fe81ea81a3 0x61c0688e890b62 0x1ec40a3820f0242 0x2aac2928789116e))) (q (q (w 0x468e871d115a 0x1424283807d004a 0x22bc58584e502d6 0x151c01480a90bd6) (w 0xd9c307407d8de6 0xba41a580d18056 0x1f416481190d2a 0x1e240b585070a12)) (q (w 0x2c2c5558525008e 0x22dc45788ad0f62 0x83c05485eb1a3a 0x13940148025028e) (w 0x42a3871d0de6 0x96149823e8003 0x31c78380931879 0xa647c89cd09fa)))) (q (q (q (w 0x3a32023c35d04e5 0x3743d4407d8806 0x10040364093819a 0x17a412940a98a12) (w 0x59208cc8891616 0x9e4113412183fe 0x274c75a89ee82cb 0x8c0cb416b8002)) (q (w 0x14240ab87571222 0x8ac66e8a7a830f 0xe4449941978442 0x1c3c06380d905ee) (w 0x1e243ca8a95030e 0x2aac16382d1032e 0x1f54585888910a6 0x22b408a8edb103a))) (q (q (w 0x243c50488b7115e 0x139419583250bd6 0x19ac2a3871d0de6 0x26d45148669090e) (w 0x61e0b5800113a6 0x61c12c832b121d 0x44da89d302d6 0x2fa460688ac82d7)) (q (w 0x1e4c54641878592 0xdc442e41978002 0x28220f5cc610b7e 0x61c4f78319032e) (w 0x151c00089b502d6 0x627286f30e3a 0x5ae3288e5f0c55 0x61e49c80d91229))))) (q (q (q (q (w 0x1f720cbc49b14f9 0x21e2de8407010e 0x28ca12cc22917cd 0x1422091c123024e) (w 0x136c45f412791b6 0x1a64684426189ae 0x91439786531e1a 0x14245ed8ab48503)) (q (w 0xb1447542b189ca 0xb466c688fe8597 0x1dac173c4a50bc1 0x2fca1a5c74d12e6) (w 0x245449c818703ba 0x13945778bc08743 0x1f4c5cf806c87fb 0x10a640b881b1616))) (q (q (w 0x3512229c68304e5 0x1ea223fc6510d32 0x1c9454f848913e2 0x12f6254868c890f) (w 0x225a280cced0601 0x205c18045258dfa 0x168e74e886c8b27 0x16b606c81dd0561)) (q (w 0x182c30380351ca1 0x10d411d83068b67 0x1be42da8bf2860f 0x1a4c11c86188b87) (w 0x186637e8cd08bd7 0x1a4e284802111b5 0x2ab23a4cbd7117d 0x1d5e39282ff085e)))) (q (q (q (w 0x5623cec03f1c81 0x10845c647b999fe 0x1f761558b9a8f7f 0x31d23f3c84908c9) (w 0xc4c4fa47e988fe 0x1e3453948238002 0x210e3c68912905f 0x19ca411c32d1045)) (q (w 0x16b42d885bd0812 0x1c9427286fd0742 0x12e408a82f9000a 0x2aac5578e591ba2) (w 0x7740c38ab50f9a 0x2a4a339c9151272 0x19342d9485d8d2e 0x291c2168a890bda))) (q (q (w 0xc943ac8df490df 0xb5413948818002 0x19341c78be705ee 0x2a2443780e10bda) (w 0x2fb4540842d0456 0x24e40c3867303ba 0x13f4523874d1686 0x2b7448a85491332)) (q (w 0x1b6464a486f953a 0x38841fd839d0c16 0x7740c383a1191e 0x3aca441c9151272) (w 0x34dc14883d9059e 0x34bc1af838f074a 0x220c2d885bd15d2 0x1964557882d1532)))))) (q (q (q (q (q (w 0x12e43e687d30456 0x394c5f68ab51502 0x24e40c3867303ba 0x2a74437874d1686) (w 0x152408a888115ba 0x2c941928915141e 0xbe4002872509ca 0xb3e00089991046)) (q (w 0x2a62339c325141d 0x416788238f2e 0xb3e19680010ce6 0x2702339c78b1489) (w 0x1b7c3bc486f8666 0x27043c689d69103 0xb3c4ec89db0666 0x3a7c18048838002))) (q (q (w 0x21b4434881d112a 0x27ea44bc7251a86 0xdfc5cd88a39bc2 0x23e42d689210ede) (w 0x15141908b25137e 0x1c0c4b389c7178e 0x1c9c1e689cf0dfa 0x236e3a6800113b2)) (q (w 0x196c4abc5891a65 0x1e5c4e688db12db 0x275c00089d90e06 0x236e00089d910de) (w 0x2e1c1ce868f112d 0x271c2a087271b22 0x4543cb89cd0b12 0x25e67168c94912f)))) (q (q (q (w 0x225c4e885ed08fe 0x1d346998b2511f2 0x26fc4b384e50e4e 0x276438186570642) (w 0x275c46d886f0002 0x416789d91106 0x219c585899a859f 0x1c042728d4310ca)) (q (w 0x21be2f484010a8a 0x214c28482e10bf9 0xb863808b0b1112 0x44c2fec06102ad) (w 0x72471987829107 0x8a4631825c912f 0x135426c88be91b7 0x1f4c430806c9337))) (q (q (w 0x1b640488111556 0x1f3c0ab49c3954e 0x287e015802112ca 0x24e24e1c1151385) (w 0x48606380e30242 0x288e36686d90c15 0x2fba034c4b900d1 0x1d5e2178757007e)) (q (w 0xb245d18b531d11 0x2d341f88b309453 0xc0a53ec39f0746 0x207474a4a8f846e) (w 0x16ec2d78b309527 0x17ce2f98508953f 0x1fac113802b0d25 0xa4c1d646938f8e))))) (q (q (q (q (w 0x2ade74a8303155b 0x21bc1fe875f0bf1 0x222438085e90802 0xff62728d4310ce) (w 0x1d7e000831f1229 0x57e0ff815f0bbd 0x231a3f7c7010fdd 0x46fa48c78782)) (q (w 0x2bfe1e68b1e95c7 0x29d2584c00115c6 0x7444754b118f16 0x2c5e1af8aa6962b) (w 0x2fca5a4c31913e9 0x72c10289390b7e 0x2f5c36d8b0296d3 0x178426c88bf0ea6))) (q (q (w 0x71a5bbc1fb1bf6 0x2a9c5a440a18142 0x31841b888630f62 0x2bec2ca8b771272) (w 0xb3c272851f09fa 0x2c240a38ae3153a 0x6b470d4b498002 0x141c6198bf310c6)) (q (w 0x43c06f870109ca 0x20141b78aa696ef 0x1f3c1d583a9169a 0x23ac0e88df91566) (w 0x17342f0848909ba 0x17825c4c10f1462 0x2aec0e888eb09ba 0x16bc2ef85951712)))) (q (q (q (w 0x27d46d88b770b76 0x51c28f84fd0632 0x2da454e810f01be 0x13945a4895d021e) (w 0x2b8c0008a9d0e02 0x2c441678b0901be 0x2aee0008a9d1532 0x2b8a584cc87169d)) (q (w 0x2aec2a489150662 0x2b8e1908abb8002 0x1b25a4c8931991 0x2da655387ef0802) (w 0x23fc73e80690a0d 0x204455587d310c2 0x13945b440699012 0xb2439280df0e02))) (q (q (w 0x74c0aa4b69822a 0x1c8439289ec9713 0x210c19b8aba9747 0x23025e3c001163e) (w 0x245a61ecad11742 0x2f1e5e38c41866e 0x3aec3be4c459576 0x20243678c47955e)) (q (w 0x196c2c48aa71a66 0x1e3452289f30e4e 0x145b48c1898c7 0x270a60cc2cf06d6) (w 0x318a4e1c0df0e02 0xb3c1b58abb1832 0xc0c45088fe9833 0x194440e8c639556))))))) (q (q (q (q (q (q (w 0x281c43188590bce 0x10041fe8c390a4a 0x1c9406f84e508aa 0xff62f881150592) (w 0x45439284e500d1 0xac465787ce80d3 0x1d842ef81cb1bf2 0x24941f4894716ee)) (q (w 0x1a45538bd106e2 0x1c9c1fe89fd0b12 0x2aec38084e50cee 0x1c94506800501be) (w 0x311460c89dd0592 0x1a4a1fec2cf15c6 0x2f4474a83030526 0x1b4214836506de))) (q (q (w 0xb2408a83fd1386 0x1460c89dd0e4a 0x37c38084e515c6 0x2a4a1fec2cf188a) (w 0x14241588863079e 0x1c04272840116d2 0x311c404469381be 0xe945594a93954e)) (q (w 0xfa445d4c1983a6 0x1c9c69986cf1526 0x30644af865b0b12 0x354a549c725022a) (w 0xac472988750936 0xe8c1e7880517e6 0xd9c1b084291d2a 0x29245b4869306d2)))) (q (q (q (w 0x27dc39281151526 0xff451a8a110642 0x13942e88c4501be 0xff655d82cf0e02) (w 0x2aec3c783371211 0x27a40348aa68d27 0xdac34980df0f1e 0x141fe82cf0e02)) (q (w 0x458f406995c6 0xdbc556469380d2 0x170c2eb8c329527 0x16d434980df022a) (w 0x1a44ee8a030e4a 0xb3c38084e515c6 0x310455d406987fa 0xc844fb45c380d2))) (q (q (w 0x31162e48e828d27 0x101c25c85c514f9 0x2fb47298ab30f9e 0x1c9408a8df90562) (w 0x28d43808ae313ee 0x170c0f382cf01be 0xff40348a771422 0xd841d18ec294fb)) (q (w 0x2fcc25c85c506ce 0x2fb472989c31566 0xc844fb8725022a 0x170c06f81e714fa) (w 0x1a453b8a351422 0xb3c38084e507fa 0x1ca40b540699576 0x2aec199806882d7))))) (q (q (q (q (w 0x10d42198a7080d3 0x170e2608dc487fb 0x2aec0348549178d 0x29f601f846480d3) (w 0xd84183800305d1 0x12244008857073e 0x13945a6811910a6 0xb2403487590e02)) (q (w 0x2a8a08cc5e9059e 0xc1e2e488c11742 0xb3c16481190b25 0xc1e08e83068233) (w 0x29f21b0c659189d 0x10bc4348bef1092 0xac3fd42ff85fe 0xbac28485070a56))) (q (q (w 0x2d345858b9f1d12 0x139418088171036 0x9ca2c9c2c90e02 0x2a8a400c2c10576) (w 0x387c544481f903e 0x215e2958d43084e 0x29f628481970a0d 0x1c0417480d117c1)) (q (w 0xe9408c40d181be 0x2f042cd83a710fa 0x1d64167870109ca 0x7cc5448aef00d2) (w 0x2664518806909ca 0xbb208cc0011272 0xbb63808b590d8e 0x2074180839d1a25)))) (q (q (q (w 0x14243f7886306be 0x7fc2ef8ae70802 0x21f6164870109ca 0x7d455dcae70bbd) (w 0x1fbc4ae840115c7 0xc43a811895df 0x132c57382c905fe 0x17842ef89f51b62)) (q (w 0x38c49c81ff063e 0xb3c272851f018e 0x453a89151462 0xda46438aee8007) (w 0x36c4164887d1272 0x147c001875f13ea 0x1a4167870109ca 0xe0008a75122a))) (q (q (w 0x27d408e821512b9 0x24e40ff8119863e 0x44cc80c701c6 0x2d4c17642ff820a) (w 0x1ea420482250a12 0x173408d81170912 0x25741b480870b96 0x81c0fa893911d6)) (q (w 0x1c0427281cb03fe 0x117a043c0011462 0xfa42f08ae70996 0x217c1b488491272) (w 0x29d438085090fde 0x46e2008aba822f 0xb2408e895d022e 0xbfc043875f13ea)))))) (q (q (q (q (q (w 0x29d458f80030a46 0x245403482cf09ca 0x10d45f740038002 0x441140878476) (w 0xbb61e88300822f 0xc08bc117163d 0x88c4db40038002 0x1d5c432881f0f42)) (q (w 0x36c41488a890592 0xc7c65481f313ea 0x147c2ef8ae70802 0xc4cc8a3109ca) (w 0x1a407280d3018e 0xb3c071893903fe 0x34e000891514ea 0x3a2417fc87d1271))) (q (q (w 0xb24551886d0f62 0x34c3af89f51b62 0x245403482cf0a3e 0x2c7c0008a750006) (w 0x266408c40038002 0x24e4069c1ff020a 0x1a416780c701c6 0xc0008a75122a)) (q (w 0x34c0b183e88233 0xda408d87ee81a7 0x25740fa80d31272 0x1d7c4fa82c9023a) (w 0x245403482cf09ca 0x464001800114ea 0x1ed2001c001163e 0x34e39786990792)))) (q (q (q (w 0xa08cc001169d 0x30f2001c001022e 0x854544895d085a 0x2b9c164815f03e6) (w 0x7fc18f85df13ea 0xb3c06380e31272 0x29d448a899900d2 0xf2413a41178002)) (q (w 0x32a40dd858b0d02 0x3bc1f485e10ed6 0x1de03b874d0e16 0x367428384b91d89) (w 0x204455588610a56 0x3be49c8e891012 0x13940d4812300ee 0x29d44cc8a310e02))) (q (q (w 0x46e5a782c90e4a 0x1c942e583a50b25 0x25740fa811a82bf 0x28c43ac8b4f02be) (w 0x245208dca751502 0x2ba20b1c001169e 0x376c07781bb9736 0xb240af895d03ea)) (q (w 0x45c08d81630e4a 0x1d64167870109ca 0x1c2c48a89991462 0x29d403480031502) (w 0x2b8c48a40ef8002 0x1d3471c411794ea 0x4744ae81f501d2 0x266407781050232))))) (q (q (q (q (w 0xc540870b122a 0x3be0008a7500d2 0x7d409180771271 0xe943d8895d1d12) (w 0x414551881f10da 0x1de16487251332 0x7d449c8ddb0375 0xe943d8895d1d12)) (q (w 0x2664551881f10da 0x1fba08cc2c90e4a 0xa2c074411b87f6 0x7d43a68ae90ed6) (w 0x1dc08c811d12ba 0x266416780ef02c6 0xc540870b122a 0x1de0008a7500d2))) (q (q (w 0x2c7a074c2b91689 0x1d2203bc00100ee 0x1df43bf86db0d3a 0x1dbc3408b9b0792) (w 0x1d3438589990ed6 0x4663418b2681df 0xc1c49c80ef12b9 0x58c39282c91452)) (q (w 0x2a0403482cf09ca 0x2c7c03b80010006 0x31dc03440038002 0x172c2e6819680ef) (w 0x58e3688ae88247 0xba432988c506be 0x149c55f8cc7084e 0x100452381231d06)))) (q (q (q (w 0x2d345858aab0a12 0x5545f987cf0f9a 0x1dc4ae810f03a6 0x1d6438084e5030a) (w 0xc06f8a3100d2 0x231210ac001059e 0xf1471686530da2 0x109c1fe8c951512)) (q (w 0x291c20486bf0a56 0x259455587a51d12 0x1d343998b4d1d7e 0x1f3c3e685bd0b62) (w 0x25740878e2f0742 0x85449c836900ee 0x28c4034870109ca 0x37c0a380011332))) (q (q (w 0x27d210ac2cf0006 0x85203bc00100ee 0x85600089f51046 0xba42848123157d) (w 0x2d345858aab06be 0x2fcc3e787cd15d2 0x257408781d302aa 0x1c04272818500ee)) (q (w 0xc06f8a310eb2 0x854540870b059e 0xd6203bc00100d2 0x2aac50f883110ae) (w 0x1f34172885112ca 0x55403685bd0f9e 0x28c438084e50742 0xda454080df028e))))))))) (q (q (q (q (q (q (q (q (w 0x1daa036c93903ba 0x1c2c34084111ac6 0x2ba4742897884eb 0x1dc3a6873307fb) (w 0xb3c1e6899905be 0x854540870b13ea 0x441180690002 0x85625c819680ef)) (q (w 0xac45f68bf30b32 0x136426a81e3117e 0x19b42f0859511d6 0x139428f84fd07d2) (w 0x4540a38a310eb2 0x10d653a81f1030a 0xf3c43687b1154d 0x37c7298e7d103e))) (q (q (w 0xf3e08a82c90e4a 0x774744880b1bf1 0x1c0421a45938592 0x1c9460c895d01be) (w 0x164c49c83cf022a 0x20141b38aa6886b 0x26241cf83a3169a 0x171c5598bf30f9e)) (q (w 0x1d260f38dc30b63 0x1c9408a83cf086a 0x1a438084e500ee 0xc06f80011462) (w 0xc645074077859e 0x1dba3abc00100ee 0x1d3c1c581731bd2 0x1e961b68aa68ebf)))) (q (q (q (w 0x2fcc24d84b91a5d 0x24e40ed82b117da 0x135445f85990ebe 0x17842ca88eb09b2) (w 0x147c27e85df0cda 0x51c518870109ca 0x7ec0d4811501be 0x2c54158475f94ea)) (q (w 0x61410281230cda 0x51c518851f09fa 0x1e94401412394ea 0x28541d483ab169a) (w 0x38bc2de8ab30f9e 0x2ddc0918939039a 0x1d64380875f12ba 0x48e08a80df1462))) (q (q (w 0xd142dec27904c5 0x2f4414981890ebf 0x20743d88303154e 0x39f4619881f10da) (w 0xb2408a81231ca6 0x147c3ab89f51b62 0x37c03487590e02 0x1dc50782cf0006)) (q (w 0xae405041898002 0x7bc1c583e71c66 0xeec64a872f0efe 0x16dc0ef8bf28143) (w 0x1724050895c8eaf 0xb2c1f347a59332 0x207c0e581e5073a 0x24e41c587a51ca6))))) (q (q (q (q (w 0x36c416481150eae 0x283c0c4831913ea 0x147c00180df00ee 0xb3c380800109ca) (w 0x65c686400380d2 0x6260aa8bf30f9e 0x23ea165c7ad102d 0x7740cb47ad866e)) (q (w 0x2c2c0aa835b0a12 0x2b2c43688670faa 0xd6e38084e51a86 0x16423dac3210009) (w 0xc843d647ef866e 0x1d1c44486188f5b 0x13946a1886f10ce 0x20162f484010e42))) (q (q (w 0x222417087470c31 0xe343518ae485c3 0x149417088471126 0x27ca292c4010bd2) (w 0x38471646a38642 0x215e3a68ef49063 0x1c9c381896b13da 0x1fe411e48658642)) (q (w 0x42c08987a71126 0x17a4402822505c2 0x1c042728d930802 0x44e216872101be) (w 0x44c190889913d5 0x8f63d687030f6a 0x43c2e585cd06b5 0x25945a4435b81be)))) (q (q (q (w 0x181c1b483fb0bce 0x1a0c11489230c12 0x1a3c6f08c750376 0x25ac72689450e4e) (w 0xd6c60a86570642 0x1c84216823d0a4a 0x1c0c3ac84e510ca 0x1a400187ad01be)) (q (w 0x43c5c4423d859e 0x3442cf87c08a4b 0x100c200842f0ff6 0x2aac74485090a4e) (w 0x1f3c3e68b4d1616 0x14943a58bf30d7e 0x139408781d31d06 0x25e2068c0df0e02))) (q (q (w 0x10be393874d1bc2 0x344190896b128a 0x1d6416787ad047a 0x8f603480030e06) (w 0x1d14190865113d9 0x1c9c3d681470b22 0x1154381851f09fa 0x195c3a2459f8ba2)) (q (w 0x14089872713d6 0x1eb40a385910642 0x115411e85d10b3e 0x1c0c167851f09fa) (w 0x278a089c0690006 0x1c0c19089e912da 0x167e5cd876e847b 0x8f2351c7970d45)))))) (q (q (q (q (q (w 0xc089832117f6 0xf24716411380d2 0x6ea3d6cc950e97 0x1f0678387b591ea) (w 0x1c0c19b8ef91219 0x20163478b868ff7 0x1004170889319b6 0x1c9438184e50bd2)) (q (w 0x37845b242e18e4e 0x10b461e83370f82 0x1f06164870305be 0x1d1419b865b1205) (w 0xda408d486f95ce 0x1a0c11488ef0c12 0x378463a81bb0cae 0xcdc47888f51216))) (q (q (w 0x10b417087c1187a 0x13943fd872710de 0x46e16487030002 0x23bc47880d30b3d) (w 0x1f063cb891285c3 0x1ed63818de10f69 0x1a408d83370f81 0x46e16781130006)) (q (w 0x1c9438084e50e91 0xf3c06f82f9000a 0x85447f4749822a 0x2e7c28485071b3a) (w 0x3a5440b881b1616 0x1d243938c95073a 0x46c06f83cf0b26 0x139408982f9000a)))) (q (q (q (w 0x1a43ac82cf0e02 0x1ec458b40698006 0x1394294886d0ede 0x175416541138e4a) (w 0x1df41ce8ab31d2a 0x13943a687270226 0x1c9406f87010e06 0x1df41558e2c8237)) (q (w 0x1d3439382158ef2 0x1c0c199896f0597 0x17565df8528879f 0x304a043c11f010d) (w 0x23da08fc7290c9e 0xc8c4d04875866a 0x25163388aa490fb 0x397415349658efa))) (q (q (w 0x168e2d18aa292db 0x1f24bcc64f1cc9 0xf6c64a407d87d6 0xf6e393870315d2) (w 0x31d24c4c6551cc9 0x32541e4838f0232 0x26de1c78ae88233 0xf3e1e783db1345)) (q (w 0x4a21edc7211991 0x17d428441298e02 0x1ec450acb0b17a2 0x454551886d10ce) (w 0x287e06f870109ca 0x2a8e4f4858913c5 0x250255dc80b02ad 0xa141194ae383f6))))) (q (q (q (q (w 0x1a6462f8ae8850b 0x26643388aa51c96 0xc4dd4ae58e16 0x2a62577c3cf0002) (w 0x2d265408b458c82 0x2d6620b82310c15 0x26ea5b2c0570c55 0x3a41f34b77864a)) (q (w 0x1a6458d40e98e16 0x242c3388aa51c96 0x23d448689130c7e 0x19c658f8aef0eb2) (w 0x359a5c4c3311365 0x25462f4bbf8906 0x2efc6b38963128a 0x29cc31f8a6a977f))) (q (q (w 0x2f1e34c86289783 0x19c45c48331177d 0x23d2338cb1f15de 0xcc44894aef8662) (w 0x2fee19289d69713 0x304e20b822d1ba9 0x19c448783311369 0x30f619889b88ce3)) (q (w 0x431c8c479226 0x2572338c671163e 0x1d5c49c4c4f822e 0x454091c1230f4a) (w 0x2a044fa8db1143e 0x26ec0018ae50632 0x139428f870101be 0xf3c5448a910ce2)))) (q (q (q (w 0x1e945bb89d88f4b 0x2a9404a47a5879e 0x2a0204acc5f0712 0xc944ec4ae58e16) (w 0x44c50f8ae496ef 0x1c0406f8123022a 0x454548800309ca 0x1d3418c89f516ee)) (q (w 0x1c841e786711376 0x251464a41238f4a 0x26ca5bbc72f0f4b 0xc944dc4bbf977e) (w 0x44c3858a7e98eb 0x454000871d143e 0x1d3418c89f317f6 0x81407441139372))) (q (q (w 0x2f0c7848ef3128a 0x59455340e9828e 0x120c50e416597a2 0xd6441d87f302ca) (w 0x23cc28480230936 0x1ec458580e90b46 0x2e2c3c8886d10ce 0x1bcc38e84e5022a)) (q (w 0x44c31c8bbf0c7e 0x120c51040e98002 0x2efc07485a38632 0x2bcc00081130c72) (w 0x1fce385876e81d3 0x18fc0748483130d 0xa2074c0010226 0x592014c14701be))))))) (q (q (q (q (q (q (w 0x4a44e941138fd6 0x287e18c896a91e7 0x19c40a38c57067d 0x175c5f94bfb879e) (w 0x172475180df0ba6 0x175e08a86f309ca 0x72c0e8866d11d1 0x2c0c1ce895b1566)) (q (w 0x28743a6872f192a 0x4542eb8a7318f6 0x51c3ac851f09fa 0xf3c33880e90e3a) (w 0x431f86350be2 0xc645104ca18246 0x48c00085f11942 0x1d5c49b4ca197f6))) (q (q (w 0x18e4782895b0142 0x1d6427285c90bae 0x3a400086f3028e 0x19c408a812317f6) (w 0x2a145bb8a7a8143 0x3a541ce8d0281d3 0x251472a45d78e9a 0x1d342eb8a1d13a2)) (q (w 0x438e80e90852 0x1433881150de6 0x10a42eb475785f2 0x18e454689d71953) (w 0x1405080290eae 0x1c7428f82f9022a 0x19c409186f30002 0x42d18ca1079e)))) (q (q (q (w 0x2652014cbfb0246 0x25ac08a8ca90c7e 0x263c4b38c5701be 0x438e802912e2) (w 0xa633881230de6 0x28600083251ac9 0x18e44a28e551365 0xc944dc89b10e9a)) (q (w 0x258a050c0010142 0x48c01480a1064a 0x29ec4e189ce8053 0x1eda050c2f9000a) (w 0x2aac60687d310c2 0x2a9c4048811155e 0x1bcc38e84e50592 0x274431c89d68eaf))) (q (q (w 0x143ab80950f6f 0xe2c5e1800105f2 0x2efa5fdc35f070a 0x2545504bbf9ae6) (w 0x45fd8bbf0632 0x2efe33881230052 0x258c4b38757143d 0xe145e18bbf12e2)) (q (w 0x19c4014835f0716 0x18e453c40298246 0x3a4654438594fe 0x1c7417c8115000a) (w 0x275c06f89950de6 0x432286430c7a 0x168c33880290246 0x401486451372))))) (q (q (q (q (w 0x143ab40e98246 0x35042d1c0df05f2 0x19c44eb80e906be 0x401486451372) (w 0x19144dc83250246 0xa601481230002 0x2832074c5f505c9 0x9bc5e341238c8a)) (q (w 0x2e52338c72f04e6 0x13e466084118822 0x10f433882db0dd6 0x17b4609887f04b2) (w 0x281c38583610e5e 0x283431f8639140a 0x268c09189fd0e9a 0x283c000863112de))) (q (q (w 0x181a014c3cf0052 0x1dca13fc03704fe 0x1c0c4ab42db8e9e 0x355434c8b9a86c3) (w 0xe4c4ca89f3079f 0xe4e1c983ce89f3 0xf3e4dc87970051 0x1dac4b984a50bb5)) (q (w 0x1624381874d0eaf 0x255e39489788ee7 0x26ba0fac1f51b71 0x1dce4d483cf0ee6) (w 0x1daa229c75108a5 0x26246bf49718d02 0x1c0c4d489b90e4e 0x29f23b9c7730052)))) (q (q (q (w 0x79c72949799616 0x7d62c481f494f3 0x25ca4b6c00912d9 0x7fc2f24a7d894a) (w 0x114c3b84b958b1a 0x27ea229cb9b0ede 0x1c9c2c6832307d2 0x1c0c3a6876f06fe)) (q (w 0x2f1e1a98394977f 0x2fee3a68ae91c7a 0x170e5b985c3170d 0x258c38188311b21) (w 0xd6c06848318e9a 0x378447b894101a3 0xf343ac81bb177e 0x258c4da87030052))) (q (q (w 0x34425d435b935e 0x26d401487590b26 0x321c2e1894081a3 0x23dc2c683231342) (w 0xd6c48f836901a2 0x1c0401488311366 0x1c9c3a683cf135e 0xd6e53e876a81a3)) (q (w 0x38c47b8bbf123d 0xf3c4d780d101be 0x1dc2068c029079a 0x170e5cd82730d0e) (w 0x3463b980d1133d 0x27d23b9c6991279 0xa408b8c77086a 0x2fd447548319522)))))) (q (q (q (q (q (w 0x72c0e981d715ce 0x26ea0ebca75148e 0x26641fe4b7381a2 0x13ea1fec74d0e16) (w 0xd74062c0c50b4e 0x38522d3c2d7173a 0x15a47564b9d8ae2 0x32a63828e0e9943)) (q (w 0x26321ffc64107fd 0x1bd45f4498d8e26 0x32963928ca497d3 0x2d624c4c7051311) (w 0x1bd40bf4b598e26 0x25c6385897082ff 0x2c1a1f7c3ef1915 0x1c8466d4b078dfe))) (q (q (w 0x32be3998e609917 0x5a265ec7351a2d 0x1c8c2f5416989da 0x114e38584528bd7) (w 0x394a235c71508d5 0x1c9465b4cc38a92 0x27c639289f0996f 0x3afa1f6c3ed106d)) (q (w 0x1bec0f548378aba 0x21be39d886e83d7 0x30620cbc3eb032d 0x15247414c19821a) (w 0x244639289109993 0x9da129c6fd04a5 0x1524158427781ae 0xc1e2a183068563)))) (q (q (q (w 0x207a2eac7250ba9 0x1bf4670481f8e4a 0x29563908a5499a3 0x322a07dc98d01f5) (w 0x155413b498d8c6e 0xc1e392830684ef 0x255a645c31701a1 0x34c7164cd58e06)) (q (w 0x23dc6228941192a 0xcbc392874d135e 0x26a44d0896319aa 0x336e39480290e06) (w 0x247a61bc401186d 0xa42d68cdd9686 0x33ae19788f699c3 0x1d3420086fd19c2))) (q (q (w 0x351434c89b699c3 0x33844d886490bda 0x322c66d89a112c6 0xc1266dc0d10e06) (w 0x370c3e68c95155e 0x3aba670c1150052 0x10242434ced8b12 0x26c430c8253194a)) (q (w 0x2abc5558891073a 0x325408c8b0b1112 0x185430987cf0f9a 0x370c2e28bed1282) (w 0x29e40f38c4519c2 0x26d43a6802909ca 0x33b2129c11512c6 0x23dc12989af1312))))) (q (q (q (q (w 0x1c0c4d489b31342 0x322c3938ba3000a 0x34419780d119b6 0x2fb40ee8cdc84a7) (w 0x10b4675874d0052 0x322c12989b31342 0x27a2129c0d119b6 0x121e01483210d46)) (q (w 0x8f230aca4300d1 0x8f612984870ba2 0x226c5e889d30ff9 0xbe400286470bea) (w 0x2a340344407880e 0x184437e82b1080e 0x79c53c85c50b8e 0xa46e187cf169a))) (q (q (w 0x46c4e74407822a 0x30343a4411b822a 0x46c3cb8406890f 0x46e11e82530052) (w 0x254c64a82811c59 0x27344c18c190e9a 0x1ca439280290e06 0x18ac11b8ce08503)) (q (w 0x46c5f685ed084e 0x38742c8828103ce 0xa4381851f09fa 0x19443948337047a) (w 0xc1c170411b84a6 0x24241648a290e9a 0x139408d88f911ea 0xcdc11e80290e06)))) (q (q (q (w 0x1c04243411b84a6 0xa0639284e50592 0x1c9c6708613059d 0x1f3414089d313a2) (w 0xa40f38dc317da 0x1eb44a94281822a 0x260c60c87270e9a 0xa43818281139a)) (q (w 0x1ed447842818e4a 0xb24514830711de 0x46c14088f91212 0x94c01484e5066e) (w 0x196c30a411b847a 0x37840dd42818c62 0x3064494894d05c3 0x16244e389770b26))) (q (q (w 0xa414087031a66 0x1c9c43742818e4a 0x1c0c08d85d10502 0x94c196823d04a6) (w 0x27cc31d88648237 0xc8401489ef00d2 0x116c67b8068847b 0x217c555888b11fe)) (q (w 0x1bf461b812710b2 0x49e08a84e50802 0x2863928de50141 0x145b4835f1c2d) (w 0x38b46c8430785f2 0x18ec4e885ed08fe 0x1a4183896713ae 0x49c38180a10e9a)))))))) (q (q (q (q (q (w 0x24ca050c23d0052 0x30642c9895905c2 0x1c94050898f13a6 0x2860148703047a) (w 0xcdc3fd863b1225 0x2840148069024f 0x243a11ec2530236 0x46c050823d066e)) (q (w 0x19c0ad40a184a6 0xcb4050411b83c6 0x152447b40a184a6 0x25046f28c86847b) (w 0x1d340fa899f0dfa 0x26a443e870319aa 0x34ca129c545047a 0x35344d442e1961e))) (q (q (w 0x15044d7825315ee 0x94e05085430a8a 0x268a11ec23d0141 0x94e129823d066a) (w 0x8f6129832f0479 0x94e481865b1a65 0x15242a285410e06 0x8f419b823d0142)) (q (w 0x8f64118a748143 0x24542a483078052 0xa2c02944078142 0x10d44fa8ae90ed6) (w 0x2664548874d0e5e 0x152420385d10052 0x116e05089d9122a 0x121e36b86e3061d)))) (q (q (q (w 0x325403683c508a5 0x332439985cb0b9a 0x10d44ae89f5021e 0x331c3198a811062) (w 0x1dc4cc845b1512 0x174422a8a910052 0x24542a48b73080e 0x1b60508a9913b2)) (q (w 0xf1605085491061 0x2f8421386bf0a55 0x14244fa85f5118a 0x2d345858aab086a) (w 0x43c29287cf0f9a 0x18cc54483c512ba 0x1b4368870b1502 0x115420385d11532))) (q (q (w 0x18c44ec870109ca 0x15240148b7300ee 0x1b60508a91122a 0x28454887490869) (w 0xff21e2c5490052 0x2a0454487730376 0x2c2c5558c371a86 0x14943e787cd0e66)) (q (w 0x139463b895d021e 0x1dc31883cd1332 0x2a442a4802916e6 0xf144fa806d148e) (w 0xf1605089d9122a 0x291c1e2870b1691 0xa45b9807700da 0x28454889150a92))))) (q (q (q (q (w 0xa4050823c80db 0x27645a28830847b 0x2a440148b7300ee 0xf1611e85d10142) (w 0x3bc544872f07f9 0x2a0454c88310c76 0x276411e85d1078a 0xa45b98077079a)) (q (w 0x1b211ec0a11522 0x207a1e2cb73169e 0x101e16483a5023a 0x257453a85c9078a) (w 0x28401489d9047a 0xda417f815e878b 0x321c08e8725080e 0x25741e285d1169e))) (q (q (w 0x1b411e8701028e 0x2a443ac89d916e6 0x1b601480a11462 0x3a11ec0a11375) (w 0x186a17fc4d909aa 0x45462743c59a16 0x2bf448a4435823a 0x17160508a9888b7)) (q (w 0xf0416a817b06b9 0x10441c78273117e 0x17b4786843d1c8e 0x1d3438789990c96) (w 0x7740aa42d59512 0x367424d8d2e86bb 0x2a4427282b10742 0x374425c81471462)))) (q (q (q (w 0xd743e78b0b03ba 0x1e5c21a42b19272 0x1b4014831313ea 0x1e5c2e243a18142) (w 0x1ecc3e644358052 0x1f541ae845a8b8f 0x36c4272852910da 0xe8428f80290626)) (q (w 0x2d0c49c85c5047a 0x116e050806d0e9a 0xc0c540861305a9 0x1f3435b86fd155e) (w 0x7741ae82b117da 0x27d452381a9022e 0xa403b83131b62 0x8f41d0851f1522))) (w 0x1d345a189390b8a 0x116c050806d086a 0x563 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,74959636293042663672438869),(2,1491011),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,810728206269186100),(18,1324114369768120326),(19,51177630844841242047513453179290402822),(20,1139459090075525184),(23,8560262142083443769477),(24,98967322140813),(27,604186074354943536044875022504),(35,619027450555899340452879679642),(38,9076843046387410083975),(41,1139545957937283234),(42,1035941177416278159),(52,51081027056884454653599809),(54,76471199458972170373996564),(55,63778253305456582278062212),(59,614069340512605500804619214913),(62,262470492295739760873408970758),(65,900812294652559497),(66,118761551470739),(67,31133086873891925379137543),(73,15089819494548301324294),(74,1139537712271302818),(78,74357424381469331744735432),(79,7637807826662960914582),(80,9335173963580785205268),(84,2096708343687157076980366313254206956855244326288335486996),(88,554659404659050867546205044872),(90,130869245464505973024653331),(97,100067639189659),(98,117661972979867),(104,76473745379914300466585685),(105,139103724495007),(112,16980435119),(116,93091162381483425000759316),(119,9335169519909373976696),(120,9335025395928627650713),(123,123709555335369),(125,139102516584605),(131,84628054382804577703632915),(137,960734561463297070718536327172),(139,9150301198877830217752),(140,76473634987713775707373727),(141,84628054328779523714351121),(143,1121530463137636505),(144,41210631909196192239844288067940032533),(145,864757655955644480),(147,9335173990520027947032),(148,1032478869355378396349382189109),(151,9076770979996205768857),(159,963859941059395735),(160,963870386419859607),(162,11275280481),(164,123709555220637),(175,760197116021797894918512287223973916873275695536890101780),(177,16980402364),(178,762659319474357768217977626628),(180,129660504112334830194294803),(181,616563963369094323334083297414),(184,119860593524904),(186,137453651599507),(191,11363739317949035880468),(192,138554371571901),(195,9150287705672744869909),(196,760204599458244136334894705425686746518645923602438995988),(201,837758051981418645),(203,307041169819187842248950194204),(219,11363757332347545362452),(221,1139544857821593757),(225,105565196853300),(235,74957828467069850132684831),(236,1108004270019068039),(240,1121523315305422983),(244,981897982156128310),(245,309521886043736398337828888605),(249,9335092921882136256660),(250,75567051240414653619363993),(251,725166955476254736),(254,58336611337101117405700117),(263,548888),(264,8523364151435908554902),(265,123709487841433),(266,1139548161188987042),(267,32040297805993102333558828),(275,1315106069726666756),(281,810742502202318980),(282,1026915284316102788),(286,9334809172010968195092),(287,1324114368627269638),(288,684615317376647192),(292,8560329705974398263431),(296,819750800968704134),(297,75264635254989074832359448),(299,123155570753600),(300,9335097462319832473769),(301,137455463948487),(304,9150598490336890331256),(305,307041168638452088749129302044),(311,1040433780048076967),(313,102266259734690),(314,1139538264443166921),(315,299616552193145460409961259033),(319,604186074354943536044875063464),(320,344407132109346400847610713537753049915417),(322,851279296895164548),(323,604186074244249544311061151885),(332,69218308948382454345678912),(333,9334921792243591536797),(337,75264709141079201391853767),(338,99513923018780),(339,609136625549358428175966994566),(344,626445719107347042900613070868),(353,869296994543485073),(357,139104933019810),(359,6235476935654773530676),(360,160630559239959010684460686724348699263001),(365,1139544861982810300),(366,837769598330101906),(368,616567892008793922242716696600),(369,841827035254919523731119710245),(370,1387141674136010772),(371,130307229065376),(374,93696104744502671069036566),(375,136905640345652),(382,1396149973036613654),(383,1013429776953188485),(386,1396220891536605206),(387,76473708684558148372717653),(421,1139544861445988512),(423,68176902094900),(424,1270082716897075218),(427,16510312603),(428,11953940561512800755716),(429,1139548161054638289),(430,84628054292730935486103572),(432,1139547610493493449),(441,9224480048821309071494),(442,812120101642945084477869203524),(445,74961702814827060042924184),(448,1135012671898681500),(449,8449424029661579591814),(450,1035953266741813348),(454,812122821652252239999162458182),(455,1139514621721690274),(457,9335092936727086776477),(459,16913375373),(460,1135011022027219100),(461,73753035317191154129739940),(467,12839492374438441771036),(470,32038895686789422668677150),(471,869299742987010207),(478,75566350156035318651142302),(481,16510337203),(482,93998336375069806460190758),(487,9334809159366651600981),(490,1139548156826337442),(493,108202919607636519910301769),(498,123155570958432),(500,123709554942109),(502,262474119257666047147497807878),(503,32039670540121858879045636),(504,11363649248705133256724),(505,887298196832829572),(506,896305396087570564),(507,950348591616016516),(508,124804368744580),(510,626472622356048040252753019000),(511,13134590742770001485897),(515,232759326963799324054486687775),(517,11953868503918762827780),(518,12027736550504854511622),(520,76473561146694288360972489),(528,954875284611965060),(529,1026932878649892996),(530,1026937276964839556),(532,3467926510924654703377433573605556692495548436),(535,1139547611298283679),(538,76468985746100533798281236),(539,12027736546106405347334),(540,1765472634030112814),(542,1044962122311262409),(548,138003206561927),(550,1035945575865450695),(551,963883583378350214),(552,1035941177416278150),(553,1139536611484385437),(556,846786653429897554816993058823),(560,136903627808918),(565,64383048432322900221247622),(569,109959551975489),(575,1121523315976298665),(576,1013398437381013534),(577,16980418748),(578,14698561690),(579,1130507972356915350),(580,15053020595190753755202),(582,923326993851793540),(584,932334193106534532),(586,986377388634980484),(587,119860593524899),(601,108203214755541699263078479),(603,7084310912915574169664),(605,92367298674718),(606,138554371514540),(636,9335092936725341536310),(637,981902380739747986),(640,484613600473864605426766289019245269803030),(642,12544200349672429617172),(646,1013428127148531847),(650,118761551593620),(652,8449581680390569533588),(654,1130537661385842836),(658,84628054391829918900232212),(659,12617996333166656798742),(662,232759326963731751916120752136),(663,9335025395928628043977),(667,118761685827734),(670,125908511531209),(683,4949482416688578056024804088381572),(700,1031441426146336915),(711,1139528917520589001),(713,26297272815874931079487513),(719,9335178535355972599965),(721,36573216159650315363590169),(722,68311392817365298662866998),(723,41543324348218522390642658449754120375),(724,1139545411805610156),(726,2352977417767780825497491048996889),(728,947016674893907459506785325962842382618946807322051372594948506566676),(729,604184865318429938479321612437),(734,307041168638452088749129244700),(736,900812844474892352),(737,9334975841486903722141),(738,9334592994830807900180),(739,10367601624420723245078),(746,232759326963785807757710770198),(747,93701085919359620465729561),(750,1013428127954239648),(757,108203030288100962167349295),(759,15436906723),(761,6896306497859711949325325142630420),(766,84628054328757533280468999),(767,574473094970082798742581878982),(772,1062977070777794724),(775,30225580658762184805892100),(785,9003056068993060806820),(790,1071984270166769830),(822,74961702814827057358504081),(823,69823804902881143901438114),(824,70126220951326327857029282),(825,109959552180296),(828,120410953269398),(830,107599010100150317097787465),(836,138554371768524),(837,130307430383788),(838,138554371571884),(841,1135044006637436982),(842,11363739315200122454036),(847,131407076245678),(860,1396251132669911062),(869,1031448024021876937),(907,9187518998432538239112),(926,139102650753183),(929,1098997070630109317),(933,9335178535357113450655),(939,9335178535359596994776),(941,16980025501),(943,307041168638461097597651427356),(950,137454927274174),(952,16980476092),(953,1044962122512392367),(954,12618009843414641926169),(959,1949886),(960,9298185943824139460677),(973,1751936540138848260),(974,30830043577577798159638532),(975,1769950938648330244),(976,1787965337157812228),(977,9187541525778134745284),(978,1139545961024463010),(979,1823994134176776196),(980,1842008532686258180),(981,107598678076773038304157764),(983,3514653),(984,3547445),(985,15237542059880044871702),(987,1035926878462746676),(988,2109588500407897874208609993408520),(991,5111771404985539376773186914418820),(992,83569393803288),(993,1139509666066645044),(994,128149162370373057381564435),(995,1751958533056086060),(996,32040297616812779986280454),(997,1013428677307343008),(1001,3514649),(1002,3547417),(1005,84628054391823321830498329),(1006,9335128966624020021405),(1007,139104663568468),(1008,3547421),(1009,3383583),(1010,2393557084698662332589892580884502),(1011,128452205653182433972502536),(1012,616568497025439346732949586079),(1014,1319612968828518444),(1015,75263897389754469116870825),(1017,139105000005820),(1018,3186983),(1022,14499618272979467206722),(1023,1783483730447679532),(1024,837766848812695697),(1025,1819512527466643500),(1026,16980557935),(1027,105015642783808),(1029,2531609),(1030,3121461),(1033,1026930671908069381),(1034,6936696435076882399379),(1038,3547447),(1040,6420241645857945133211),(1041,136347495702593),(1042,1139528917520556180),(1043,92368775725188),(1047,123153691705409),(1050,3219781),(1051,126034243319974085320417305),(1052,119688268305299409180672066),(1055,3318087),(1056,900800198816596040),(1057,83571272851480),(1060,3481929),(1061,3514697),(1062,1121520016703504534),(1063,16779255998),(1064,14610298737421724516418),(1065,126035018231867610875183154),(1066,129359564235807841105625138),(1067,1139545962031407266),(1069,2810165),(1070,16980435151),(1072,3514709),(1077,1013428677173125280),(1081,6752310066280509128768),(1082,136902151045144),(1083,106113073053720),(1085,981901280825409620),(1087,864771401797632064),(1088,16510730467),(1089,84628054391834316544049159),(1090,1134987379439861884),(1091,75264155684704446714396840),(1092,3416421),(1093,3481957),(1094,9335065929974206136480),(1095,1108005919353659527),(1096,3383655),(1098,3481959),(1099,75566940559930967157104790),(1100,139103589761078),(1102,1031443076219478164),(1103,80273342496880),(1104,9076843046387409543207),(1105,76473745677165076590018735),(1106,963850593599782998),(1107,819735405523927094),(1108,1035908187637710950),(1109,684627416702812184),(1112,84121029124148),(1113,4464598511229095051300),(1116,1008926177124515936),(1117,1134992872366907445),(1118,419247152002633912475140212974032112369668),(1119,1117012568181407864),(1120,11437373174605322534943),(1121,8560329705973257527462),(1123,842261101920100502),(1125,13134626775416653520963),(1133,604184865318429917036764512392),(1145,8458210500013480715471594657038391),(1151,103366404595866019574505497),(1152,1139548161054711981),(1160,846844681869239042170750574599),(1165,74357498236005667501957255),(1171,14027448510),(1178,1031443076219117701),(1182,8781695141208258961583),(1186,1139536612759691426),(1188,1031441426146566297),(1189,711649014467035166),(1195,1121530463137833161),(1200,123709488226505),(1202,9335178536459175469218),(1204,139103657713870),(1206,40878608940755437874414784485063458949),(1208,139105000005837),(1209,1139548161054638284),(1210,1022571721747150195846537592854),(1212,38091769227047598673912086106658900190930537775124),(1214,124825059259460919339827225),(1216,1117003217701371920),(1218,9150490364358582894712),(1220,1121531562515243209),(1222,13208364209366677250121),(1224,1139536064547561620),(1225,981897982156251301),(1227,7932964725840985636894),(1229,9150598490336890790008),(1235,299617156656059775173943246868),(1243,1139544858291454114),(1249,160630891486085968999382879855730305179673),(1250,963886881912594521),(1258,1108020213004820630),(1263,8744783615018199654548),(1264,8486403092793753395252),(1272,886468435123296014099766763527),(1277,9335160492370966266014),(1285,881448370657337257603008897060),(1289,9335079425376905306260),(1290,4650124621045617363177335159857411459544981524),(1292,767577837123087588934864609311),(1293,1108005919353659542),(1294,1026919679208005684),(1295,106114214813750),(1296,1026920778719633462),(1297,1112516666678870180),(1298,139102650900663),(1299,8412616104406569263134),(1301,609131789255712102254938046596),(1303,125357748330601),(1305,1116972980930379896),(1307,1135032458745421929),(1322,67963718123630520544414784668303507460),(1329,981902380337037398),(1336,262470492037476332790507159556),(1342,9335178535360200999121),(1351,11437733491712570310678),(1353,309517048717031858147919454238),(1355,66524815999006),(1359,2535563671855448907461402672087084),(1360,1035927977974374454),(1361,9187455929888497270838),(1362,106115691282594),(1363,11363577188362450542617),(1364,118761685926086),(1365,3383639),(1366,32038895686789422534418462),(1367,3383607),(1368,2393542229418190921537392270819348),(1369,2393542236369772647757286555721750),(1370,84628017489329074735357972),(1371,28317910111547137574119073653030055515311594217494),(1372,1949907),(1373,11400484168065083408392),(1374,84931392682915844300881942),(1375,12617996333166656643094),(1376,626472924513715980811563065492),(1377,11437512784544503603222),(1378,11437373172956055117855),(1379,16980582636),(1380,16980476117),(1381,287233222348656069942127542292),(1382,118761685926038),(1383,118211795476633),(1384,103366367693365725098336287),(1385,1013428127551529110),(1386,968391031363379333),(1387,93091568025196665124397081),(1388,11363568183911840456729),(1389,10268639296),(1390,134702322122872),(1391,139104798802156),(1392,9297884160865784561694),(1393,1013416030306050078),(1394,1139547061609234532),(1395,977347096280104984),(1396,16980541628),(1397,1013427028241064089),(1398,98966315139124),(1399,106114214813720),(1400,9150310206077084893214),(1401,16980123829),(1402,103669669072943054303297556),(1403,139104932921560),(1404,1121531562716569813),(1405,123709555220639),(1406,12147957880),(1407,12952993816),(1408,1121530463137759433),(1409,137455463833759),(1410,2941271),(1411,11363649242107861958661),(1412,28083044916766378007954114089872252948),(1413,3416405),(1414,1049444274347475008),(1416,1117015861279785073),(1417,73753182891143743537709225),(1418,9150233644879191466009),(1419,11364045576467592421401),(1420,4295409688),(1421,8449478076154770325528),(1422,74357498236005668642955430),(1423,8053587992),(1424,9002984002601856114889),(1425,6715425574331791884309),(1426,10268639284),(1427,139104597409980),(1428,869296994543542434),(1429,972894631259349140),(1430,1013428127148458119),(1431,139104663273524),(1432,262470492037476332793191841836),(1433,7933005284632488460420),(1434,1535760461839237140),(1435,959382729979379844),(1436,139104999710901),(1437,9076901584935490994326),(1438,3088693),(1439,1013416029701980302),(1440,107598678058756988312379428),(1441,139104999612573),(1443,1139529467276443796),(1444,1117018059967373385),(1445,37887561961829607508515083702670434452),(1446,3416373),(1448,10367592619970448998420),(1449,2793781),(1450,217903139613466041255649902612),(1451,2924885),(1452,8560320698774204096645),(1453,1026904286045216792),(1454,105015642783906),(1455,6641553030194527731764),(1456,7822144650911939199040),(1457,7895931627206777421888),(1458,74357498236005667501695111),(1459,16980082797),(1461,123709554942105),(1462,139102919516314),(1463,102762974708232081482604564),(1464,16980287676),(1466,123155570950240),(1467,1139537714687254690),(1468,1121531562716496062),(1469,703187724824897537175839735820),(1470,136903560208470),(1471,8560320698775009566884),(1472,11363716812595618291732),(1473,9187586568371679437001),(1474,1878091758349754388),(1475,16980558062),(1476,106114214395928),(1477,12618117933655130808342),(1478,76171329691790631067287748),(1479,11363716799950899028004),(1480,1008874492694888500),(1481,1126020317460029597),(1482,1121520016233308313),(1483,76473634987712128721838227),(1484,11437512784544503603238),(1485,1139514621251829917),(1486,1040455223679312073),(1487,3514711),(1488,2810167),(1489,126456051982423),(1490,1008911878036791392),(1491,8412616123095850721344),(1492,1121531562716602584),(1493,136901411995702),(1494,136903560536150),(1495,1121513963348828246),(1496,16913006689),(1497,1121527164602982497),(1498,841837009926003066741935742996),(1499,9335174021313602404500),(1500,11275313249),(1501,136904768676053),(1502,138000387637410),(1503,9335174021312192684185),(1504,1026943868463816800),(1505,810733700538114069),(1506,1026930674592751688),(1507,7084410015749225414812),(1508,10330901843836389236756),(1509,8412616117598292582454),(1510,98964167467060),(1511,6936818032816711508108),(1512,11363577185613537116185),(1513,136902151143476),(1514,70126147096801536703266948),(1515,120410617405597),(1516,138555176689788),(1517,2793753),(1518,73753035317191154129543332),(1519,139102919237789),(1520,11363577184513824161817),(1521,2695449),(1522,756683907134595081),(1523,9335097462319832473764),(1524,13872496536165005320245),(1525,138555176222784),(1526,26297272838392927807021076),(1527,217903744076384856869003640854),(1528,139101979844796),(1529,2352987321590326626475598363672596),(1530,1013428676904353937),(1531,1040437078246555702),(1532,11437373174605322436639),(1533,76473561020573155480469660),(1534,6715326459403781218327),(1535,136902084042816),(1536,105564391481441),(1537,963875880957648982),(1538,10330793722806957973526),(1539,8560320698775009263749),(1540,103367511405016790554009622),(1541,12138353934861957513224),(1542,15237542093418975084594),(1543,6247586337046934165909168399491122),(1544,98962556592180),(1545,9003051565391755419781),(1546,1139536056761630750),(1547,1108009217821417622),(1548,292180448775620523464566497305),(1549,11474397264393022095380),(1550,117660630098006),(1551,113260906135695),(1552,12618036865012607426579),(1553,812122821762932697843678453768),(1554,11275280449),(1555,1121523316177813670),(1556,118211594469526),(1557,1108005919353659590),(1558,972895730301067411),(1559,16778797239),(1560,137453383458999),(1561,2393611563733162676467502080507924),(1562,869298643609600157),(1563,102762421305909871135760404),(1564,6896583826352857004366684597256212),(1565,17281748995341499459303909360840900616),(1566,12953264240),(1567,257522057164172478927826354196),(1568,1135044006637436952),(1569,136903627808903),(1571,12952928280),(1572,963880278937100359),(1573,1139528917520195737),(1574,73753035317191151377784965),(1576,812122821762932697843544301585),(1577,1098997070629601427),(1578,819742001116930071),(1579,16980123831),(1580,76171329687287029963497668),(1581,13208332683068834390054),(1582,9150485846462082768921),(1583,1139516821281816738),(1584,102763306749625409194074141),(1585,309071609560974173557530348723795536456617748890591254),(1586,9335178535359932571845),(1587,16779231295),(1588,93700975500120999026139158),(1589,1026937271394050132),(1590,16912425025),(1591,9297978755151536250903),(1592,1139540463466348708),(1593,137455463784607),(1594,12953493616),(1595,16980041887),(1596,16443252911),(1597,126451958227045),(1598,138553766912117),(1599,125356406153333),(1600,1139536064547561682),(1601,8412616116501197168692),(1602,287228385538451353318900097044),(1603,287228385649131817761157406740),(1604,9150539889658148102169),(1606,102762421323924269040902169),(1607,227807566732794247322431307796),(1608,227807566732794247322431291400),(1609,2353014557480190524965911041089556),(1610,16980558014),(1611,14647012062339038109700),(1612,9261373529272213880982),(1613,1126020317795573917),(1614,1139531116677685405),(1615,9150454357554480742416),(1616,1139534415213011077),(1617,8412584580857035210768),(1619,1139536056761712694),(1620,136904701681880),(1621,16980304062),(1622,93091900179186579986096153),(1623,1126030761008660642),(1624,106115690315806),(1625,1116998823278739486),(1626,19275672138467954986321925487148081172),(1627,113944505517487427246546969),(1628,7010483411371250819207),(1629,139102650900639),(1630,8560329699925943435414),(1631,972895731106570441),(1632,981897982156210240),(1633,28412966877248818111520788),(1634,53199119357155448965939336),(1635,136354877857879),(1636,292182262238226999191795867668),(1637,869283249304879120),(1638,93696104730988573316341785),(1639,881451091183207301929778298948),(1640,56494340006368608151984496294695583748),(1641,9150553421901131186296),(1642,1139547610426384585),(1643,127008023158985),(1644,25390246441303524251942918),(1647,108203214755541699262603271),(1649,13909241365938074451976),(1650,2454463750953809558968432324689928),(1651,107598678076773038438522948),(1652,1139514071965794452),(1653,136901345738776),(1655,881448370657337264750505599044),(1656,16912810105),(1657,108312969494662),(1658,65893578449967793822720146),(1659,13134604256868827963460),(1660,93696104699460626340372505),(1661,65894390187793823386845316),(1662,7969961829224622252167),(1664,812120101569158100485777981445),(1666,9335151503865019818162),(1667,8412697195593711812805),(1669,2941239),(1671,136903627808916),(1672,15827450544176243048456),(1674,1108003719926571031),(1676,126034796825896133218549828),(1677,119860593524848),(1679,9002857887516692086932),(1680,574473094970082794893887996036),(1681,16912228417),(1682,131407076245695),(1684,65289669010057028514799751),(1685,972895730502393991),(1686,8523368657781697724548),(1687,262472306053458110236139733022),(1688,53198639737299335484866695),(1689,136905574121688),(1690,7895918079571503816727),(1692,1067478469435760772),(1693,8560081976655523119113),(1694,93696104915636158038458375),(1695,3456759802610970293228846808983953707041439748),(1696,106114214395958),(1697,103366958002694580072947734),(1698,1121527164670107874),(1699,1076486768202145926),(1700,1076488417469587590),(1701,981886983952621719),(1703,11275313217),(1704,9187451443338951557268),(1707,138549740314689),(1709,114852565071885135562563644),(1710,9224480050469636989062),(1711,812120101569158107083049582600),(1712,9076811512392851906713),(1715,125355600846953),(1716,1076488417872240814),(1717,108203214796074095909396553),(1718,102763085514801162939441172),(1719,103367622112502831582208031),(1720,16912425057),(1721,92367097765991),(1722,126455112474729),(1723,1098998719897436308),(1724,138549740314721),(1725,92367097765961),(1726,11275083841),(1728,1121526065091354820),(1729,9076770979996407218326),(1730,103366958029716727928627222),(1731,103366958029716727928528918),(1732,139104597057693),(1733,107599010140684363347304516),(1735,1139529467276443844),(1736,16980582590),(1739,138549740380273),(1740,1135043453593198689),(1741,102762421346446116274118676),(1742,102762974739760578751537172),(1743,138555109081185),(1744,117659958976631),(1745,1121530463204860105),(1746,3088695),(1747,75566940623003906559590578),(1748,1126035162276544687),(1749,139104060170427),(1750,1121515068766961797),(1751,139104731250799),(1752,136353804632183),(1753,84628054328761381772509201),(1754,123709555220633),(1755,9187528000683587739782),(1757,136347831435361),(1758,137455464136910),(1759,84628054238689389493559318),(1760,123709353623705),(1761,84628386437726844896854036),(1762,137455665463502),(1763,15101263905),(1764,136904298799137),(1765,136904298799264),(1766,824256599485046934),(1767,9298122900031526633561),(1769,1139534415213011140),(1770,9003051565391419875492),(1771,12581201908815595192340),(1772,9335151509362980856004),(1774,1139529467276435661),(1775,123709554925721),(1777,139100368453696),(1778,16980541501),(1779,139102516682909),(1781,972894630990553221),(1782,1121530463204942039),(1783,1135023667215736916),(1784,123709555318985),(1785,9076811512392851857431),(1786,138555109671032),(1787,7084369445413185912855),(1789,123708951306400),(1790,139105000063205),(1791,591805464962424588981524570308),(1792,93091568137790504300855325),(1793,1067452079008948356),(1794,1071984270166999238),(1795,139104060186781),(1796,16980582588),(1797,118761685573767),(1798,118761685328007),(1800,123709018349725),(1801,76473782327400012070461461),(1804,93696104730988573517668377),(1806,1121530463204991192),(1807,1040457421293019305),(1808,1396180210076278806),(1810,1728702),(1811,1013429776953188487),(1812,126451958227017),(1813,13872496543862660726837),(1814,9335178535357113548962),(1815,84628054238688839737745430),(1816,120411020517574),(1817,16040902799),(1818,1076487319165960304),(1819,1013429776952729733),(1821,2454463750953809558968432324689940),(1822,1139548161054441645),(1823,84628054391829918900232200),(1824,30830043577577798159613956),(1826,1071983720276615337),(1827,9335097462319832539309),(1828,16980582638),(1831,1556591),(1834,16779108542),(1835,84628054130599149541924872),(1841,40878466961410820634091620507504132230),(1844,118761685704851),(1845,74357498236005667703169159),(1846,136904768659657),(1847,15906668685),(1848,711654505246302225),(1849,954873083440341017),(1850,1117009261793714201),(1851,7822122094977765023765),(1852,954848886466486293),(1853,1013428127618572441),(1854,103367511432038389324652566),(1855,1067459227310989472),(1858,864795044384989340),(1859,981897982156111924),(1860,11363577191111095369757),(1861,138551350993009),(1863,959377234703098004),(1864,117111478493317),(1865,7969952820925856006277),(1866,11437373172956055117849),(1867,84628054139606348796665864),(1868,84628054139606348930883592),(1869,84628054382816122173046792),(1872,129660541019333776495550486),(1874,7342691439533838475398),(1875,119687567270473414545522717),(1877,9187491977934352736390),(1883,126033652970117782307250201),(1884,695755551375809803273168797718),(1886,11364045593509888409620),(1888,1126035159055171746),(1891,1135026966690889852),(1892,9298172442926567202940),(1893,1035947774888738918),(1895,1135030259520774240),(1897,105561237233728),(1898,138548666638360),(1900,9297969744653545283605),(1905,1126035159726260386),(1906,1135006070264963124),(1907,138549404835953),(1908,13909236878833135034399),(1909,123708548587673),(1910,1139514070556450964),(1912,137451235803200),(1913,8264952076524132671509),(1915,1139548161054662818),(1916,1139544861646716952),(1918,105563317805080),(1919,100063678832694),(1922,810731503327289365),(1923,810733705034899477),(1924,8412526029114077519893),(1926,137454457053343),(1927,1040457421158785193),(1928,123708548292761)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20b41af86ad07b1 0x245429287d315d2 0xc4c4fa83a50e1e 0x171411e8a9100ee) (w 0xac44ae81d700da 0x2bf401480a1086a 0xdf468f41d780da 0x17b45f385b30ce2)) (q (w 0x18ec5408a890456 0x8f403b86310c82 0x13f42e281d708aa 0xa405089991522) (w 0x29d2036c06d0e1e 0xda458440778bbe 0x257411e89d90e02 0x283c0ff8939022e))) (q (q (w 0x15042a280770412 0x150c53a8549122a 0x245457e80a100da 0x1b6050806d0a92) (w 0x2fba050c0d9123d 0x45439282d10d8e 0x15242a18908822f 0x8f62a183ce83af)) (q (w 0x169c1398699195d 0x3512158cb5d0bda 0xb462f686490d2e 0x2d2a11ec23d135d) (w 0x1dc467487510512 0xb565a1839117be 0xcbc050c0a111ed 0x17821d0c2d5065f)))) (q (q (q (w 0x2d0c19743cf89ae 0x34603680d10e9a 0xcbe49480e3138d 0x1dac47b8a7d1729) (w 0xf2a21ac7030e9a 0x116e7428c9506a6 0xcd408f81f51c12 0x10d4783832f0646)) (q (w 0x1c0c11e874d0e4e 0x1b406885450a92 0x1b411e80c70742 0xcd45df832e823f) (w 0x1b439382e11312 0x15242a08703047a 0x47c2f880d10a8a 0x346068854919d6))) (q (q (w 0x26ea08fc0e1071d 0x1e5c78240d181a2 0x7d6014806d1de6 0x274c16786411e09) (w 0xa0211ec0d100da 0x1b41908b2308aa 0x3c22140c1f501a2 0x37c14089c7047a)) (q (w 0x1c9c451423d80da 0xc8411e845304da 0xf3406880df12ce 0x8f60368f070052) (w 0x18c41b081271205 0x344014890f00d2 0x94a093c23d03ea 0x49c2a085490a8a))))) (q (q (q (q (w 0x34419b870301a2 0xc1c093c0d1065a 0x2bf43ad818683eb 0x1da0c3c12700da) (w 0x7fc2e8823d95ce 0x24540fa80e31272 0x7d6093806d01be 0x17b471e826d0ce1)) (q (w 0x2a24385897108a6 0x2a64320863b1502 0x18c44cc81f50e9a 0x24e454880d10006) (w 0x2764093806d01c6 0x1da001c187024e 0x1b4592812102ba 0x291c2a18a750a82))) (q (q (w 0xc2a489150a8a 0xac2001c0d1024e 0x1d344b18773071e 0x26cc2f68e470e1e) (w 0x147c3188d671ae6 0xd041a1800109fa 0x1cec2a38029079a 0x35ec4d4406d8006)) (q (w 0x11a4251842080ef 0x181416d899281a3 0x2e6c158868317ce 0x1dcc3a685ed0e16) (w 0x4845fd8c948243 0xf3427e851f087a 0x10444b185470052 0x1c2c31880770bda)))) (q (q (q (w 0x35cc4d987371ace 0x1b418a80030002 0x151c3ca802880db 0x3844db41218006) (w 0x1c2c6b989b312c6 0xf3439d833b1ace 0x403685470052 0xf5c559406d8006)) (q (w 0x1422093c5a307a2 0x2d34585836901d2 0x14940e987cf0312 0x2742074c4e5021e) (w 0xbb20c3c9cf0c6a 0x149454b41898852 0xe120fac8630faa 0x172c074425398f6))) (q (q (w 0x2a344ad8cc90b9a 0x438e85470c7e 0x1e4c53f40e98de6 0x4843ac8c7701d2) (w 0xbe40fa850907d6 0x151c014800116b6 0x3a600186f309ca 0x1b407483131439)) (q (w 0x2872074c0030002 0x438e8547024e 0x265442b4121822a 0x151c014872f0f26) (w 0x2884090870f0006 0x151c0148b5b01d2 0x3a6001800104a6 0x37c06c82a51439)))))) (q (q (q (q (q (w 0x151c0148b5b01d2 0x1b2074c0030002 0x2daa090c0e9063e 0xda44bc41278b16) (w 0x321c2e685cb102e 0x49c4ad8a19080e 0x1e545e08793151a 0x1c742728759143a)) (q (w 0x51c1078a2f0de6 0x40908a2101d2 0xcac00185470052 0x19c2090c06d01d2) (w 0x261a0fac6e705ae 0x2f02107c9950c7e 0x151c00080290f2a 0x377c49b42818006))) (q (q (w 0x38c140858b0f26 0x28bc2a38029143a 0x48407480030002 0x3a603680e90656) (w 0x4863c9879514e5 0xa0600185470052 0x3a4158c2f91131 0xc2a380290f26)) (q (w 0x321c639895a859f 0x114c49b80e306d2 0x1cbc12c867104da 0x431886f30bda) (w 0x26543a680e900da 0xa43c989f313ae 0xb6e16780030a8e 0xb244e181150311)))) (q (q (q (w 0x256c0af84068313 0x624489812718aa 0x17c4379871d0eb2 0x1414085d101d2) (w 0xb3c4f989d7151a 0x416d8e29148a 0xc2a380290f26 0x3c147888936824f)) (q (w 0x38a4522812701c6 0xa043c989d705b6 0xc2a380290002 0x291431c8a40824f) (w 0x16b4195891282bf 0x3c3c15883fb13e6 0xa94074806d0de6 0x151c0148793024e))) (q (q (w 0x2fe469741898006 0x184c219849b0b36 0x330c5f6842917e6 0xb3c55081150b5a) (w 0xcac48980d903ba 0x28b45468189150e 0x49c3c98795054a 0xa403680e90be2)) (q (w 0x151c38e80010de6 0x26ac014c4e50006 0x42c55e815480db 0x89445e40e989da) (w 0x42e37f83f105ca 0x22fa093c74f12e5 0x13cc5a3418989e2 0x254574428181d6))))) (q (q (q (q (w 0x1d344808ac8854b 0x265415242b18e1a 0xb6e2be8bf4859f 0xb8604580f9034d) (w 0x398a085c2b30215 0x1f42159c2470e6e 0x46c03384d30fce 0x11f4278899a85db)) (q (w 0xc1e20a807b0e86 0xc56394865115f1 0xcae2f6822d180d 0xcbe1b1836d1005) (w 0x89458384051681 0xd0625184228677 0xc3a1b1c74d1ded 0x6a1c2cb5d05ae))) (q (q (w 0x3ac40a43a181d6 0xf5e3948af887a3 0xd8a1f5c64d0695 0x25ec1b143f19332) (w 0x1f7c1f583f107ae 0xd8e0aa81cb0052 0x325218ac31507e1 0xe7418a8a590e52)) (q (w 0xd8c3e68aaf1d2a 0xc5601487df022a 0x71a1b1cebd1c11 0xf5e26082af1042) (w 0x2abc74a839d1b21 0x193c5c143eb8f9a 0x1c342cf43f18e52 0x101e2408924880b)))) (q (q (q (w 0x3172219c57d1139 0x35c48f44358aaa 0x5400c83f28903 0x126e20f8419092e) (w 0x13b63a784f11725 0x166e386891d0549 0x167e2be84331321 0x10122d6c92f1252)) (q (w 0x62069c74d01a6 0x4545fe45c582ea 0x24bc4c180d28beb 0x9bc009816a81a7) (w 0x2ecc34c8339080a 0xac46f383f10bda 0x1d34381876f06fe 0x18661aa83948c2b))) (q (q (w 0x2aa197c7a7065d 0x130400a461b812e 0x108c6c746358946 0x2a643cb8b1e8c8f) (w 0x1ab63cb89fc8d47 0x1a8a35bc6db1929 0x26e2351c54d0a9e 0x1e5c373c913066e)) (q (w 0x1a8c2a6854f163e 0x1e4461e8a0c8a9b 0x1c3427885128d47 0x1d6e3ca88228e93) (w 0x117c1fd86b70a25 0x1eb638688691092 0x1d6c351875b15b5 0x27c42f5832e8d47))))))) (q (q (q (q (q (q (w 0x2aac4488b0705d2 0x3a43e787cd169a 0x17a44fa82c90fb6 0x2a0462b86ff0c66) (w 0x35c54c8a911462 0x331c5448de71272 0x37fc3bf40e992ba 0x1b6420888bf124e)) (q (w 0x104c32c8749192a 0x17240748945065f 0x2664386851f12ba 0x10466f3893903be) (w 0x3a542f5836d0759 0x2d34557889105d2 0xb240aa87cf0f9a 0x18cc37f80d7022a))) (q (q (w 0xcbc54043ad8bd2 0xeec18c89f5075a 0x1c3428f84110352 0x24e40ef8a991522) (w 0xcbe5448a0f1bce 0x1dd407489450f59 0x77c4cc895d0b92 0x18ec2688de71272)) (q (w 0x3a6544842d1532 0x10463e68e4f12e9 0xc644fa811502aa 0x18ec21680e90776) (w 0x2a64544832f148e 0x379c49c81df01ae 0x2545b840e9941e 0x283c4cc80e9065f)))) (q (q (q (w 0x1d6c2a689bb122a 0x33e46a040e98d46 0x2aac3ba8abf0c26 0x9dc3e68d73155e) (w 0x1c7408785c90fb6 0x134654389130dea 0x3a54181836d1559 0x1f345a68aaf02fe)) (q (w 0x45416481550f9e 0x26e23bac0d70e3a 0x1dd43d6c9f30632 0x24dc0ef8a8d09a2) (w 0x13464898a0d1bce 0x1e444ca8a0d054a 0x1c343ad86a301d2 0x1d3471640e98a9a))) (q (q (w 0x554405817e8d47 0x1ed657789628eeb 0x86c4b5813f10e5 0xba209fc267043a) (w 0x2aac2948abf0d6a 0x1f463e787cd169a 0x5523f3c3191375 0x1f9c4fa47d18fa2)) (q (w 0x43c06b87d08fcf 0x1fee7748be88fa3 0x73c2e487d11229 0xd7c6f3893912ba) (w 0x73e2a68b710662 0x47474a8ea11035 0x73c62b8db08fa3 0x2e1451141cf8a3e))))) (q (q (q (q (w 0x19642098c950f9e 0xeb408a8a8102aa 0x254544831913ea 0x2a644cc8a9106be) (w 0x77c06b83bb0352 0x379c49c83cd163e 0x73c198859716e2 0x3a42a685d10a3e)) (q (w 0xf3426840e99376 0x1c3416789b90662 0x3a62a680e90f22 0x73e07487951da5) (w 0x73c167c75b141d 0x31c71d40e981d2 0xeb663a89d6839f 0x1e5450680e90f22))) (q (q (w 0x19c52344d18f22 0x13444dd480391d6 0x27643ad8a0f064a 0x1baa074c4d101d2) (w 0x87410f849709e2 0x20561bf89fa89a3 0x247409f87d111e9 0x1a8a09fc51f127e)) (q (w 0xee41e6813f0e1a 0x379c19a8d91073a 0x1f0447e413f97a6 0x10b43568c488d47) (w 0x2a1c3cb8a068d5b 0x251c3cb895a8f83 0x207e6c880e88fa3 0x1c343b7835313f5)))) (q (q (q (w 0x9a41e548218e9a 0x1e5c4ee482384ca 0xc8c410482d93e6 0x1534074813f0e4e) (w 0x1e5c27c4821903e 0x27ec6e282f9100e 0xd4c393874d0916 0x4fc410833889f3)) (q (w 0x2652418c0e90a9a 0x201c5ae88578f2e 0x201e40f82b11062 0x3302418cbc71c11) (w 0x149a432cd1b0f2e 0x1f0440d8b9f0d5a 0x2e0c41686151d2a 0x13e44b986570642))) (q (q (w 0x147c158876f178e 0x1724393874d0e1a 0x1a8c087881f073a 0x3a409f87d11042) (w 0x270227cc8070a9a 0x153409f84f91822 0x3fc28d413f81d2 0x64007801507ee)) (q (w 0x1c34340849b092e 0x146c05d82dc89f3 0xeec6c840bb8dd6 0x185642b896e8a9b) (w 0x268a356c74d0e95 0x1c34217474b9afa 0x3a409f854d0c2a 0x36b469c8512827f)))))) (q (q (q (q (q (w 0x235a2a6c70d0ed6 0x302c232461580ce 0x35c5a88dc28f83 0xf123e8c2c906d2) (w 0xf165f783030d8a 0x2832403ca8f0c55 0x1b241e2481f8666 0xca43a54117822e)) (q (w 0x4fc196813f01d2 0x8246e040e981d2 0xf1607489ae827f 0x177a410c8831179) (w 0x1b84289485787c6 0x14e399805290df 0x1dfa0e7c1cb039d 0x35c0bf487d8772))) (q (q (w 0x88c19d88209107 0x1544481433b85ca 0x390418148218aaa 0xfec2fc86c70bd2) (w 0x35406489110a36 0x45471d8159018e 0x222445b87d5103a 0x1cfc4568aab115e)) (q (w 0x191a064c6f10e3a 0x269a06ac70d0e86 0x226e06b86478592 0xc6448489e90aaa) (w 0x45a44ec71d0662 0x18e444e4117822a 0xa945748a6d06be 0x260c38687591722)))) (q (q (q (w 0x280c6f3892f14e6 0x3a453a8121135e 0x228e10485e4913b 0x12040bf48c58b02) (w 0x247c13b84ba8903 0x1d6447b84810977 0x1cfc45b87b106be 0x379c3868ae90e3a)) (q (w 0x267c5798c7f1ace 0x1d341ad88c515e6 0x155447b48d78e1a 0x1d341ad88c511ae) (w 0x1e4c4d148c58e1a 0x3d44c848d79372 0x231446b40f58b02 0x1d6425d48c5913a))) (q (q (w 0x1ec447b84810dea 0x1c7437a873f116e 0x379c3868ae906be 0x13c43658077133e) (w 0x379c564813f09f2 0x13c4365882115e6 0x379c579813f09f2 0x3c430c44819592)) (q (w 0x2ba4278848515d6 0x3302078c5810e1a 0x235a25dcd1b0f26 0x120644e88c50902) (w 0x317a30cc69d10f9 0x1c34574861912c6 0x2ae45758bc690fb 0x176c0ff84c1124e))))) (q (q (q (q (w 0x235a462c5810bbe 0x2632240c48110fa 0x146c66c86db1b5e 0x5fc4f880c7019e) (w 0x2c62067c70d0052 0x33c2fc487d879a 0x1ec44448aab1122 0x2fa445b88af115a)) (q (w 0xf8c2f240cf8bd2 0x21f4067854111af 0x2d6c1528aa5121a 0x242c47a887711de) (w 0xd7c33a8de70562 0x2bcc63f835b15d2 0x1d344b984a90932 0x275a067cac90e1a))) (q (q (w 0x350a43ec9371106 0x16b42cd893109c6 0x5fc06380d70a36 0x240608a85550e1a) (w 0x30846b584eb14e1 0x73c4c849119a86 0x24444e3857d10d6 0x22cc4f885f90056)) (q (w 0x259c15289d10bd2 0x21f448089cf069e 0x1ec44448aab1122 0x1cfc45b88af115a) (w 0x1d6417c8115000a 0x19d46f383cd0e3a 0x2bcc63f8ae906be 0x1d344b984a90932)))) (q (q (q (w 0x73e2aa8ac90e1a 0x102c4c686670675 0x232c2fc8a551076 0x1b1c36482cd044a) (w 0x9dc4d382e5182a 0x1ec43ea802901ae 0x2aac4578889116e 0x155471588ad1122)) (q (w 0xc644f689230e3a 0x379c1528c5f0522 0x2ba41af8ac90cea 0x25cc24c8af318fe) (w 0x33c0e7870d0e9a 0x73c50f8319137e 0x94a067c0cf15e6 0x1c34067820f054a))) (q (q (w 0x47459f88f0819f 0x38cc4568975020a 0x10b43bf873f0d1e 0xee437a890d0c8a) (w 0x21dc77c82411206 0x1c743ac8b1b1226 0x118a0e7c821079a 0x10b459482371a76)) (q (w 0xc0c1fd86010c06 0x16b448e859b1262 0x35c40e884b0a36 0x269c45b88b5018e) (w 0x1c7438682c91c56 0x2c1447f4241822a 0x1cfc35986b50c2e 0x1dfc3478975115a)))))))) (q (q (q (q (q (q (q (w 0xa9455289d113c2 0x1c3408a824112ce 0x2bcc6f382b10e3a 0x224436383da8483) (w 0x1dfc45689a70d1e 0x2a9471580d713da 0x1f0c4f18923054a 0x1c743868241143e)) (q (w 0x2bcc6f382b1079a 0x38a40af424198ae 0x1cbc26882a482bf 0x20840e7824102be) (w 0x1a0427c84f10d96 0xd7c1bc813f019e 0x2b245748de715e6 0x2274074870d0e9a))) (q (q (w 0x18e444d41cf8902 0x259c50f891d0aaa 0x317c58d898b132a 0x1864067835f10ba) (w 0x1d645748de715e6 0x73c09f871d0e1a 0x33e240889d01d2 0x16044c881610bc9)) (q (w 0x73e386874d06b6 0xe7406386b70a35 0x20743868e9502fe 0x70c120c8b70f62) (w 0xd7c38e8c7f0e7e 0x1d344b984a915d2 0x3bf42aa8ac90e1a 0xb36067889d039e)))) (q (q (q (w 0x15f462480e1150d 0x138c555899111fe 0x38ec06488ad018e 0x24dc37881dd0e7e) (w 0x1c3428f8a0d14fe 0x155456486750e3a 0xa4417c8005022a 0x27f46a18de28193)) (q (w 0x264428d857d09c6 0x1c343a689730952 0x72c1a5433b9592 0x2aac19d80c71c76) (w 0x2814378873f115a 0xcee2aa871d0e1a 0x1e4c4ca80c9071d 0x45416680fb0676))) (q (q (w 0x73c77e870d15d2 0x27ca064c0cf113a 0x73e06482b100a6 0xac43a68ef113b9) (w 0x1e4c4ca81ce859b 0x32606480cf059a 0x1720e7ceff13b9 0x1254121806b012e)) (q (w 0x9ac1de409784e6 0x107c270844d012e 0x27ec28d85e10e5e 0x5d40cc81950282) (w 0x2b24340874d09da 0xd5436582b101e2 0x1c3457484f1090a 0x5061ce8e4e812f))))) (q (q (q (q (w 0x4544568cb712ea 0x38840a083da8487 0x21b4434881d112a 0x1cfc35986b511fe) (w 0x2a1c62482cd8486 0x45438e851f148a 0x27f421682cc8677 0xb3608a871d1bc6)) (q (w 0x1e4c4ca811f0675 0xbe404b8395059a 0x12141aa84810a3e 0x208477e870d15d2) (w 0x12ec07884f10d96 0xac456480c90d02 0x3bc204bc89d019e 0x47e44c81cf0f26))) (q (q (w 0x324158874d012e 0x104c1204097819e 0x1c744eb833b1c56 0x10b44fe41cf8aaa) (w 0x38ac12082430826 0x73c3c989c1140e 0x2174064835f0e3a 0x25c4628efd0aaa)) (q (w 0x2274158870d15d2 0x15f407b41cf819e 0xcec3c982cc8483 0x3bf42aa885d039e) (w 0xac43868ae9118a 0x227404b80cf0482 0xac43a680c9023e 0x1ec59b4097819e)))) (q (q (q (w 0x15f423e8c8100e2 0x28bc1ad820f0952 0x2b243a6870d12e6 0x9040af40718c62) (w 0xd54338407b90ba 0x57c39785ed09a2 0x12ec27884850d96 0x18c4038868100f6)) (q (w 0x2b2457482b1012e 0x1c3424080cf0e9a 0x30842054071913a 0x17e411d82250f3e) (w 0x2aac44583030bf6 0xba4404880f155e 0x17a441a81150592 0x2a0424c87e70dfe))) (q (q (w 0x1d34518802912e6 0x331c1af8ac90cea 0x245406b82a51512 0x1c345748999027e) (w 0x379c49c8af313b2 0xf6c44a87c480f7 0x19435986b50f3e 0x1f34404815705d2)) (q (w 0xb2408b89750476 0x27d4347842d022a 0x1dfc0b38a47086a 0x13c424286cb18ae) (w 0x2b24518807b09f2 0x331c1588aa506be 0x245406b82a51512 0x266462f8619027e)))))) (q (q (q (q (q (w 0x2bcc4ec870d15d2 0x1b2a03dcde71272 0x291c27c809789e2 0x1ec319863b1502) (w 0x2a2430c88cd027e 0x317c6f38af30f32 0x3a43ac83cd054a 0x2b240388a991332)) (q (w 0x1ee44e870d15d2 0x3a145e3869f0efd 0x27ec36d851a8193 0x2ba40f8837f033a) (w 0x395406440cf8e1a 0xac42f080cf178e 0x122c1ad807b15d2 0x1c343a689730952))) (q (q (w 0x32617c889d1592 0x1b6c067c2f30a35 0x47e1be870d13f6 0x23ac28d80c705d9) (w 0x47c35681f91c4a 0x15f45448a47085a 0x17842ed80e10a82 0x32407a838f122a)) (q (w 0x2ba454c899905f2 0xd6c038807b141e 0x1c343a689730952 0x3fa064c89d1592) (w 0x1ccc76040f5816e 0x1c44cc80c913ea 0x22fa064c2b10e9a 0x1c3457480f1118a)))) (q (q (q (w 0x10441ae40f18562 0x2a245238435085a 0x35c36d872f0d96 0x1c3449c8bfb07fa) (w 0x3c448a8115141e 0x47e4ec8ac90d02 0x2a242f6864d0ce1 0x18401386b307b6)) (q (w 0x291c29281590196 0x80c2ef82db0a82 0xadc15a88eb1376 0x1f4c41483d90d4e) (w 0x206c5578b4d112a 0x74c46088171032 0x3bc1bf895d074a 0x28c44ec82c9023e))) (q (q (w 0xd7c1588a991332 0x283c2f8870d15d2 0x1a040788915022a 0x227403d8ac90192) (w 0x9040c4402780e2 0x1f3460240ef8d96 0x1a3c150897504ba 0x5645f18462823f)) (q (w 0x1dfc14e825d00be 0x10b41fd8601023e 0x1c340678ae8823f 0x1b6c08c89fa819f) (w 0x8ac11b811f019e 0x2a2421689bb022e 0xe3c49c81dd01c2 0x45401380fb06fa))))) (q (q (q (q (w 0x2ba44cc82f90e4a 0x10d45238a0f0e1a 0x1a04078891501de 0x227403d8ac90192) (w 0x14c4fa402780e2 0xac40388999004e 0xc1c2798984804f 0x291c2be852f08fa)) (q (w 0x2a0425486411376 0x2a64386897306b6 0x3bdc54440538c62 0x1a040778a470c76) (w 0x1d34564802700a6 0x2a644cc889d0e1a 0x15f46f8402780e2 0x1c660d8e9480a7))) (q (q (w 0x9c03dc333135d 0x33d40d240c981d2 0x3be3a68972819f 0x3c64f48321135d) (w 0x371207dc70d01dd 0x4663a6848b0c22 0x77406b83eb02a9 0x34c40a411f822a)) (q (w 0x47c4e640d3925e 0x46453680d3065a 0x38243938a0305f2 0xc844f440d38aa6) (w 0x26bc19b890901a6 0x28f401380c901f6 0x1ec50140c981d2 0x34e074802700f7)))) (q (q (q (w 0x9b44fd8983085d 0x150408f892f08a6 0x2bdc4f48909139a 0x195c1908337065a) (w 0x34c1e68727078a 0x260c013870d0192 0x196c57b40c981d2 0x3242c183c501a7)) (q (w 0xccc50140c9804e 0x3ee37080d481d3 0x4663b7835b11ad 0x144c6ee88d717e1) (w 0x1c3408c86e101aa 0x6263708d8e823f 0x3f43b8876f1a72 0x264407ec70d05e6))) (q (q (w 0xd6c6ee80fa834b 0x15fc2ed80fb8e1a 0x2be20e7c0270192 0x2b045db420f8dae) (w 0x177a14ec57f0e1a 0x73c14e857f02c2 0x34ca0b0c0270192 0x1d22150c70d0afe)) (q (w 0xad6386874f18ca 0x1dc43b786010311 0xa8442b82b78e1a 0x13e46ec42a18afe) (w 0x268a166c70d0936 0x125c1fb42a18542 0x1b844b8801505b7 0xb346c78281126a))))))) (q (q (q (q (q (q (w 0x130472442818936 0x1d1415a82810bb6 0xa841e683390e5a 0x73c2bf870d02c2) (w 0x83a0b0c0270192 0x15fc386876f056e 0x58432b8d32841f 0x73c14e820f05e6)) (q (w 0x9c064857f0e1a 0x26a431d89b282c3 0x18ec50341cf9372 0x25ca150ca0d13fa) (w 0x1c3436b86db0a5e 0x11c40c442b58afe 0x1c3443585e512e6 0x1c343a681188313))) (q (q (w 0x2f1c64a41198afe 0x1c3457482b1033a 0xad44c88b830312 0x58408c857f0e1a) (w 0x176a08cc0270192 0x1dbc370851308e2 0x26445c1811905e6 0x15fc3868161056a)) (q (w 0x262208cc0270192 0x58408c86cb0db6 0x1b4013c0270192 0x3263c88a5680db) (w 0x279208cc0270052 0x20144c641618632 0x190c5f488ad1122 0xad63f78af68313)))) (q (q (q (w 0x295c3cb833313fd 0x293408c8a5900da 0x350a08cc029004e 0xf8457442cd8d92) (w 0x22cc02f822104ba 0x1a94350823708ca 0x2244425898d18b6 0x62445688b50d9a)) (q (w 0x1e4c4ff864317d2 0x9c0148a4f14ae 0x2724308865d085a 0x295c3c989ff064a) (w 0x28e4036851f138a 0x626014802714b2 0x2c0c4a78c670ff5 0x27240c48a510e5e))) (q (q (w 0x1e4c4ff8643064a 0x27140368a570e9a 0x296451c8a4f0a3e 0x27fc0b080270052) (w 0x29640368a570f26 0x38b20c4c029004e 0x37147248c950d3a 0x1c9c3a6870312f6)) (q (w 0x3712183c0270052 0x1d3438189730916 0x24ac07081ba8677 0xc844f2831501ae) (w 0x25ec19b89050676 0x1c0c39d8029004e 0x154c19b89048677 0xcee01480270676))))) (q (q (q (q (w 0x9c19d832d1391 0x4640c4806d0052 0x62601480271472 0x32452c86570569) (w 0xa428f8a4d00da 0xa92064c189004e 0x90c0b042b592f6 0x241419289c91c56)) (q (w 0xad4528842d0662 0xa451c8a570c8a 0x1c7403681890e16 0xcee013851f138a) (w 0x27fc1a5c79314ad 0x9c014833b069f 0x296430883068677 0xc1e01380290676))) (q (q (w 0x11fc06b84531255 0xc1c52885ed062a 0xcdc482855312f6 0xcb44e4832113ca) (w 0x324036833b14b2 0x9c0148a390312 0xe2c73b89a68193 0x175c482418986be)) (q (w 0xa4013806d0662 0x22dc40e82c90312 0xcc448285551c56 0x9c036879313fe) (w 0x27fc0b0871d0052 0xa4013806d0f26 0xc56192806c860f 0x27fc18a83071391)))) (q (q (q (w 0xa452b8c6b0f26 0x196c1b04307804e 0x9c014830714b2 0xc1e03681190192) (w 0x2ba218ac36114b1 0x294431c82c90312 0x27242aa870b056a 0x27fc1988905064a)) (q (w 0x1b41838a570696 0x58438e8029004e 0xa4036834b13fe 0xc1c32c8315004e) (w 0x9c064811900da 0x39fc34540278052 0x104c2c2851280db 0x1c34437876e8193))) (q (q (w 0x5862098e8e8233 0x27720c4c2370609 0x196423e42998532 0x1fe209858500fe) (w 0xad6333898d1509 0x316c3fe82970871 0x201a14bc2b5131a 0x90a15ac4270a46)) (q (w 0x4546df4243885a 0x36c06587a8860b 0xc5641f87f8860f 0x278a19dc65916fd) (w 0x18121b0c9f30c8a 0x24da1bfc4a50946 0xfda1dec9290c8a 0x18f44e343c5801e)))))) (q (q (q (q (q (w 0x2e407f43db93a2 0xf8657189a28173 0x38921f5c0f317a9 0x13c45eb43fd8d5a) (w 0x104609a830e8817 0x3402217c0d71c75 0xbec30e443980ca 0x118a17dc89112ea)) (q (w 0x16c227444d80ca 0x39aa238c6270c52 0x11fe37286db0ca6 0x1042077c86b01dd) (w 0xc944b74411849e 0x12ee1fd8d768903 0x14d2268cbf10d15 0x30c437084ed8ae2))) (q (q (w 0x194c31544f98e72 0xc343be45238882 0xfc2297c7390a4b 0x15a429a43f18e0e) (w 0x338c39f459b89de 0x175e36985348b5b 0x6be0d681af02a9 0x141a301c4e30a7d)) (q (w 0x37c0aa46179702 0x193c313465d8ab2 0x14541f585128ccf 0x226250808887d7) (w 0x18a4313805b04a1 0xba4406876480b7 0xdc437d80e30b7e 0x21845cf80a884a3)))) (q (q (q (w 0x2a62a284e50fa6 0x1be40718dd718c1 0x1b3436c8b8c8943 0xd540ca817c8d3b) (w 0xe2350c1b5017e 0x9a414682890326 0x1a2c234846f07ea 0x1b34385853503b2)) (q (w 0x6d4350876f0ee2 0x2d645194039817e 0x11be286846d06b6 0x1a96247849309c1) (w 0x1d3c35286cb06b5 0x38f423783948d4b 0x14dc36686d90ede 0xe40bc817b1436))) (q (q (w 0x1d3c24784f516da 0x26642ef81fb03e2 0x13c4352446f8bb6 0x1a9e52c87df0d4b) (w 0xa4533846f09c1 0x176c24784930d4e 0x2622237c5df03f2 0x1a9e381835b0e4e)) (q (w 0x1d3c247849309c2 0x177c0fc85db08de 0x1a9638686a488df 0x1252356c79314c9) (w 0x286c51182190462 0x143429b846908da 0x1ad638c877c8d67 0x1acc35bc6ad1401))))) (q (q (q (q (w 0x176c237802706b6 0x5ec1ca81b502f2 0xa2c2ef81fb03e2 0x13843a7876f0ed6) (w 0x177c0fc848f0926 0x25fc1fe41f98bb6 0x1d3c0fc8b6d0b56 0x14e435b41f9804e)) (q (w 0x1b3436985ab036a 0x7ec237802703f2 0x286a0fcc5df0e9e 0x1a2c13386ad0072) (w 0x1b4c2d581950ee2 0xa424789730d9a 0x2db435643fd8e9e 0xff4385876f032a))) (q (q (w 0x137410680290e9e 0x7e42ef83cd0bb6 0xe4138817c87fb 0xbc41ca4039817e) (w 0xd6c71e83550c16 0x1b64234846d0ede 0xe429c85370d9a 0x1d3c24784f516da)) (q (w 0x177c0ff85db03f2 0xe401486ac8073 0x2d8a1adc3cd07fa 0x177c2e88db50072) (w 0xff60868e3a8073 0x11b639d8db113ce 0x1c2c52f863f185e 0x1d3c53289510ede)))) (q (q (q (w 0x8142af8bc307c6 0x1d3c50089071672 0xa40fc85df0396 0x2e744b4446f8de6) (w 0xd6c01c846f0d67 0x114201cc0290926 0x1a840be85370022 0x764228435b86aa)) (q (w 0x1dbc366809c88df 0x156c481435b86b6 0xa435b46d98abe 0x1dc413485a88e67) (w 0x2fc350817d0ede 0xd6e1ad87351436 0x80c39984f516da 0x124c01c84e10416))) (q (q (w 0x177c2ed874f091e 0x124c1ad403983f2 0x7e42ef874f091e 0x13821adcb6d09ea) (w 0x123c249835b0406 0x37121adc5db0bbe 0xa2c34587339952 0x299c381876f0ed6)) (q (w 0x1d3c247849306b6 0x1dba3a4c0390052 0x1acc533479987c6 0x1d3c24987490d4e) (w 0xe601c80290bb6 0x292a353cb7d14cd 0x1d2635286b3804e 0xe42ed85df040e))))))))) (q (q (q (q (q (q (q (q (w 0x9c500420786b6 0x16ac1be81928f53 0x9c2788b471396 0x2cbc3b786b30e9e) (w 0xd6c2ef81f90e9e 0x191421747c38072 0x295c495810f0e3a 0x24145258a39138a)) (q (w 0x16aa087c6f5129e 0x13c45a387430172 0x1f0c16f810f0e1a 0x1d3c10387490406) (w 0x7e42ef81cb0bb6 0x64a05cc35b0072 0x13c45a385ab06aa 0x1f7c3b786b30e9e))) (q (q (w 0x177c3a7835b0172 0x292a05cc03903f2 0x16ac3508027159a 0xe426e86a50bbe) (w 0x1d3c3b785db0172 0x64c27a86b28327 0x176c05c84dd0d4a 0x286c35941938072)) (q (w 0x16ac36685df0d42 0x1a940c9874f0da6 0xe42ed80b909ba 0x17443c98b60840f) (w 0x64c3ef8a570bbe 0x176c05c84dd0d4a 0x286c525435b8072 0x24ac0be8277017e)))) (q (q (q (w 0x1e4c4ff46a1929e 0xd6c48286a1040a 0x81c3b8868b04d2 0x1f7c59785ab18d6) (w 0x1b3436986ed0e16 0x13743528a570326 0x176c0fc80390172 0xe63a7848f0bbe)) (q (w 0x124c27085710d65 0xd3a05cc039091e 0x2e605c85e1040a 0x25ec0cc81f312d1) (w 0xb405280aa8327 0xa0c14681030012 0x1c2c3458a1304ca 0x2db40c9876f0ee2))) (q (q (w 0x124c05c82030cda 0x2d0c0ba873b091e 0x327435940b98e9e 0x191452b40b98172) (w 0x12520fcca390327 0x107c47088010c36 0x297c02f8067135a 0x22244258ce708ce)) (q (w 0x1c6c71588af116a 0xfec0f98a610c7a 0x19d42f0851b0996 0xd540ca81990336) (w 0x1dac2d584050dea 0x28ec48389cb0ede 0x15f4278856912fe 0x2d0c05c80270e1a))))) (q (q (q (q (w 0xe42a0874f02ea 0x65618c89ac8173 0x734532864508da 0x66651d892d12a2) (w 0x279a0f9c64514c9 0x7cc4d382c9032a 0xe540cc83b70d6a 0xd7c1aa828b04e6)) (q (w 0x1dbc3b58a3b0b56 0x15f427880d70dea 0x24b448389cb0e1a 0x15043a7897f1496) (w 0x65601380b90072 0x2ce43d480270d59 0x10ba0cac74f032a 0x27944a7871f021a))) (q (q (w 0x66637a8c311606 0x2ce44e4876f0d9a 0xb9413d818a83e7 0x1943d887e1117a) (w 0x10bc2d688b7007a 0x62e06b86f50e7e 0xa440c587190331 0x27240f9835f18be)) (q (w 0x28e41a589ff1672 0x7e450b897b14a6 0x6663988b028317 0x7340ee894f13fe) (w 0x59c482892b0316 0x6542b88b6d0ad2 0xe42a0874f0172 0x16042ba86b28173)))) (q (q (q (w 0x1baa05cc0390172 0x23420c5c21d043e 0x23620cac1e303a6 0x6560ca894703a2) (w 0x272a0f1c3890ee1 0x1f7a0f9c9c90052 0x26b2001ca670006 0x19c51c41f9804e)) (q (w 0x1bd413b420791be 0x9de21d8534843b 0x15a465080ff168d 0x25ec2b4814909de) (w 0x28aa13dc01712fe 0x15a4650859b1cd2 0x26ac4d6873909de 0xc64013831104f6))) (q (q (w 0x157c73a8a4684f7 0xa4630f85ee851b 0x339a146c4fd0519 0x19c2d6434b8802) (w 0xa44d6434f8c8a 0x9ee18c827b06ab 0xfda13bc57104ed 0x9dc6958e69005e)) (q (w 0x1ce42b884d50876 0x142433a87aa86b7 0xe2658588890ee2 0x234213dca2504f5) (w 0x38ec73888cf1c5e 0x101639f88b70faa 0x1f2a20fcbe51351 0xd544d5446d8ae2)))))) (q (q (q (q (q (w 0x298c014887a86ab 0x9ee18d827a8c37 0x2e1a30fc6e50a69 0x54228468b8e62) (w 0x82410946a1897e 0x1ab63668ade8d4b 0x13b22ebc6cd0bad 0x157c71d44ed8e62)) (q (w 0x1c6636b8c988d6b 0x1c643568b3b0ed5 0x1c662af85ac8d5b 0x2b4a3a4c55f0e7d) (w 0x14da3b5c46d1792 0x1d340cc8cfb027a 0x125c00a8019001e 0x1ea62b8803904f6))) (q (q (w 0x1ea23e1c0090279 0x18ec1ba47a992c2 0x1a5c2238e0486eb 0x1f861b888828f8b) (w 0x189a3f7c5651911 0x1ff639485ed0c92 0x2016388849b0a25 0x1b7636e86e90a69)) (q (w 0x201e1fa83f70a69 0x209a406c55b1abd 0xcdc41348158666 0x279c01489e49033) (w 0x20d6324860a9053 0x19f46a185a1052d 0x12d44448aab1122 0x5643e087cf0f9a)))) (q (q (q (w 0x17a430885530a5a 0x1c214bc42d0c6e 0x2b646a140718592 0x1f3c3e68b4d1556) (w 0x12d62a980d706ba 0x14b610d821f0c55 0x26722d0c0271395 0x5c40c467d8f1a)) (q (w 0x209a40cc013001a 0x2bdc25e483b8ca2 0x864133860b0c0e 0x23d241fc705043e) (w 0x62a40cc9991032 0x26720c5c4ef0e1a 0x62a42bc0270f12 0xc7c413418b8e9a))) (q (q (w 0x5c42b887e90df 0x215e40c8013001a 0x12ce259842b08bd 0x4c006801710dd) (w 0x1e24655899c90df 0x260c2ba8b6a90ef 0x9c413583cb0f2a 0x3400b887f114a)) (q (w 0x206442b886f0026 0x21fc452887711ea 0x4c006881910ae 0x10c430e426b802e) (w 0x3b9a218c7230476 0x11420c5c7310316 0x1ed4135461d897e 0x87c10c86228f6b))))) (q (q (q (q (w 0x206619688268c47 0x258a42bc0271339 0x1e5c4b7886f8666 0x229243bc7911332) (w 0x2dfc4bd80291b46 0x864009800d002e 0x21f632a8703043e 0x178a42dc85b11fd)) (q (w 0x2bdc33e488383f6 0x4c006801710fe 0x21dc4c1857310de 0x4c00680171076) (w 0x21bc3c6887e9077 0x215c009800d002e 0x21fa41dc83b12fe 0x3400b886f0cfa))) (q (q (w 0x6742ef467d8026 0x198415b829d072a 0x15fc396831715f2 0xa74179820e856f) (w 0x20fa0d2c57f034a 0x21dc4c1857f0cae 0x1dc469c8118862f 0x3ec07f85e5033a)) (q (w 0xadc19c483f9322 0x11540d2883f062e 0x9c4006801704ce 0x20ec437826b028e) (w 0x21dc4c1857f0cfa 0x1dc42688118834b 0xe540ce80ee8233 0x21f44c8811905e6)))) (q (q (q (w 0x99c2bf81a512ee 0x19f4381886f04e2 0x3822077c8771306 0x306449f83e9072a) (w 0x229c42087230aba 0x99c4b183210cb6 0x21bc135887f04e2 0x1cac3a2883b1152)) (q (w 0x25ec01488a50ae6 0x1c0c43b898301de 0x34009801b0cfa 0x3400b8819002e) (w 0x1e4c51940ef8026 0x5c00980ef0233 0x120441341a5801a 0x4c00b800d034a))) (q (q (w 0x99e26683ee834b 0x258c138c7350a45 0x18e4322898b12ee 0x3bc519821f0436) (w 0x87e0098017001a 0x3bc51980271dcd 0xade00b800d0026 0xb245f48da51999)) (q (w 0x252c2af871f062f 0x32ec45588a7073a 0x3b9c3528a251956 0x3bc51988771306) (w 0x229410f81a50036 0x4c00b800d056e 0x6943c9887e834b 0x340778a3312f6))))))) (q (q (q (q (q (q (w 0x22940c58013002e 0x340778a33056e 0x17e2009c013002e 0xd7c077c6c516ce) (w 0x14d20d2cc370317 0x22e210fc72b0ae6 0x87c08c42b790ca 0x46600983f707ea)) (q (w 0xada069c57701a5 0x123424883cd0232 0x354208cc013092a 0x15a428942b78ada) (w 0x120638a8512872b 0x2212268c1d50cb9 0xec43be467d8f16 0x1cc4194831d05ba))) (q (q (w 0x33041fb83f90dd6 0x123424a84910232 0x19f216ec7310026 0x19f216ec2dd0e9a) (w 0x87c45c82dd0e06 0x125424883f707ea 0x4f216ec013091a 0x22142ba8cbb18ae)) (q (w 0x14fc3c887851172 0x1cc416e8a330a6a 0xfd424a81191982 0x4c1fb848d0922) (w 0x1e3440a8cc08233 0x9c4428785117e 0x1234248811914c6 0x2e3208cc013092a)))) (q (q (q (w 0x1a216ec6550e0a 0x144a1fcc5490c66 0x2f6c61b448d8b06 0xa437c8a9c8cfb) (w 0x20660138a9c902b 0x37d241dcba105f9 0x37c52c483f804e 0x29a2420c91513b2)) (q (w 0x38c5b748578f0a 0x21965858b4d1d12 0x462065c0cb0f3d 0x64437cd1b001e) (w 0x2a9a43bc4d91c4e 0x216e2a484e510b6 0x2642250c3710941 0x140a14ec57f053a))) (q (q (w 0x1bf458588891416 0x2cc26180aa90fb 0x56244ac201110b 0x8ee030823b0b8e) (w 0x14da15bc4ef056d 0x2d9415345c7898a 0x1cd422385349133 0x22762b38e2a9137)) (q (w 0xb9606b837105c9 0x14221f6c4b907d9 0x2c2c4448eb70316 0x17b441a418b8e02) (w 0x1b240f548358e0a 0x1b0412841eb8d86 0x7ae2af81eb0942 0x1ff2361c70315c9))))) (q (q (q (q (w 0xa8e2f687270546 0x1de418686210a6d 0xc343bf47fd8efa 0x1124566821f1a92) (w 0x1cb44ab87fd0dc2 0x3a396c7410ae6 0x9ba3feccfb0876 0x964291801b172e)) (q (w 0x17b460982490e6a 0x28744cf87b70e16 0x2284293426f8c62 0x148e08a8aab12fa) (w 0x267a3dbc4190a29 0xab405248a18cae 0x4b4092801a855b 0x229e32d8b82914b))) (q (q (w 0x20c2450c8a11775 0xc8c5678c4b1046 0x34c2a6483193b6 0x15b44ed874d0672) (w 0x34e41888a109de 0xc3437582910a75 0xac455242918612 0xbbc4b3829101a6)) (q (w 0x276c5dd874d0e4e 0x364445084ef0ada 0x34e4ed85a113b6 0x27ea148c1b90bc5) (w 0x34c0f9826d0e7a 0x259c71689db0e4e 0xc844ed874d05de 0x7cc6558bd3133e)))) (q (q (q (w 0x201a069c0d313b6 0x7ce69681370262 0x145a158c00901fd 0x18742f1454d81ea) (w 0x15cc39581d9043e 0x134c0e887b88c3b 0x10ec2208dbc8e7b 0x15c46f685d70d9e)) (q (w 0x352410f443b8e56 0x178a418c6e10892 0x4e460b48a187be 0x3dc74348a98e72) (w 0x22ce3198ce69157 0x71a45ecbd313b1 0x5cc74348c182e6 0x145c05b853882e7))) (q (q (w 0x6c39a871109de 0x17b44cf82490656 0x92629e863107b6 0x9246418cd7030d) (w 0x271c32289d6830f 0x61e0c3856b0493 0x1142195c7911399 0x132415643db911e)) (q (w 0x19403087a0855b 0x4be39c812e8993 0x223e26a8b9d1d0d 0x12fc462cab91551) (w 0x13bc29a48cb8982 0xb72466c72b0ada 0x160c28c84130dca 0x34c3c989d885bb)))))) (q (q (q (q (q (w 0x23c666f8d3c919f 0x34c4ec826f0b41 0x4c400d426f8eb2 0xe413a88aa8263) (w 0x1e9213ac5a10ae2 0x9d419548ab8e62 0x275c3ac80d313b2 0x2406398896484eb)) (q (w 0x9d613a8659133d 0x1ba467c759119d 0x21ac743406f80f2 0x15c401c820501ee) (w 0xff44a140798b42 0x2724441855f1e0e 0x31fc137858f09b2 0x1c7c2b88dc704ea))) (q (q (w 0x1a9447c827b137e 0x1d6406989d90b42 0x168435287a900f2 0x276419588cf1382) (w 0x1e64eb875901a6 0x117c23380410819 0x9be2d08ee481ef 0x9d606e83ef0a05)) (q (w 0x235409b83bb1971 0x72c0ea81e51286 0x10364588aec8657 0x10344ed870d0e85) (w 0x2b34452856f09de 0xe82206c4ef0ade 0x2dc1fa43a181f2 0x15be4668c4308c2)))) (q (q (q (w 0xac2098c1370261 0x3a942d541378022 0x1b3c2d542b18a26 0x22960f28db28f53) (w 0x7240e2809b02e5 0x23c1c381a68137 0x250c490809b075e 0x79c0ea81df1382)) (q (w 0x2f3a04dc9670396 0x5ce15e82c3186a 0x6c0558073133d 0x67c61a816f0132) (w 0x6e1d08967034e 0x6a0b7c5690bbd 0x250c195896702e6 0x72c0b789cd03aa))) (q (q (w 0x26a00dc40d11f2 0x6c048808b0262 0xcac1d081d51286 0x23e40e5816f139a) (w 0x23540ef8921081a 0x72c0b789cd03ca 0x1f0200dc40d11f2 0x271c2b3809b80ce)) (q (w 0x2354265842711f2 0x5ce3a98dbc8263 0x4c426c888f1d0e 0x4142ed84bf0416) (w 0x15a4566859b0bbe 0x61c398840d09de 0x123200dc01b117a 0x1d3410a41318e0e))))) (q (q (q (q (w 0x343a0e2c70d030f 0x13bc2b68dad0ade 0x85668a846283cb 0x2142154c2a90149) (w 0x193412c42bd8992 0x12ac21042598bda 0x1eac61b40338066 0x222458584010cee)) (q (w 0xe8662089bc8657 0x2412065c0db0195 0x13dc09e43af9cea 0x103639885350a6e) (w 0x55a143c287095d 0x35c496441f883e 0x30fa246c9cb120e 0x111448d47ab8d8a))) (q (q (w 0x2d742d348518e6e 0x24f4155830e911f 0x223a458c7370496 0x17b439b830f06a6) (w 0x9a400b871305a6 0x30427b84f30dc2 0x182c25e86068183 0x17b42d3837d05e2)) (q (w 0x13cc37082690e26 0xc2c06042f189ee 0x2ef437540c185e2 0x1cdc2f682d30182) (w 0x9a413680170e26 0x10f43a980188183 0x3b405e85b30dd6 0x181c254828b05ee)))) (q (q (q (w 0x92c139822f0c16 0x1c4c16985ed0e6e 0x1baa076c0c1002e 0x2f4178c30f0eee) (w 0x18a438982d3016e 0x3b639b85ed01da 0x8bc303828b05ed 0x1dcc139428b8e26)) (q (w 0x5c06080ed0516 0x26ba060c2d30bda 0xdf413940ed8f0e 0x107414582f70d1a) (w 0x2d6430586070b66 0x86c12783f50462 0x1cdc3148627127a 0x30438982d30bda))) (q (q (w 0x3141c780468437 0x34143a6869916ba 0x1c4c16985ed1c8e 0x214421040478436) (w 0x2e34303823119e6 0x1bac27d848f0d1a 0xb4c2f68737177a 0x11e02380c10e26)) (q (w 0xd42d9885107e5 0x17b4117828b0c16 0x316060871305a6 0x2d642274047808e) (w 0x22c4461805907ea 0x17b4023824b0d36 0x11e10d80c105a6 0x11c009c0131329)))))))) (q (q (q (q (q (q (w 0x182c60383f2808f 0x93c1fa82310437 0x1c4c2f686290c4e 0x1cdc02380130182) (w 0x12f608c889e887b 0x1c4c10dc21b0462 0xa2c287860a8b4f 0x1ddc5ae86eb045e)) (q (w 0x93c4618059061e 0x1c4c16985ed0b4e 0x1cdc02380130182 0x30410d4047887a) (w 0x209a10dc7130bda 0x30410d800d0626 0x1cdc225891a8437 0x181c1be868c845f))) (q (q (w 0xd4679841d05ee 0xd638985ed07e6 0x9cc01a83830c15 0x387c296824b018a) (w 0x1c4c16987370c56 0x11c117821b0182 0x1d9c34640358bda 0xbdc00784f50dd6)) (q (w 0x182c30385b3083a 0x1cdc06283f50462 0x86c060871305a6 0x111c22085ed045e) (w 0x155a060c047006a 0x30400682190c46 0x8bc10d80350882 0x3638985ed008e)))) (q (q (q (w 0xd6006864d1371 0x193432487931375 0xc444d18035001a 0x28ea006c00d0c9a) (w 0x10d453388210ace 0x11e3aa866e806b 0x1042060c83f14cd 0x31b450640c58e6e)) (q (w 0x1adc53342199d16 0x8be10c8df48437 0x92e4828029120d 0x1cdc145c70b030d) (w 0x1a043a68dfc85a7 0x30bc1174311802a 0x68c07a851b0dc2 0x12bc13485d91a96))) (q (q (w 0x183414280310466 0x16542cb87110936 0x34095813b026a 0x192c6138e1f002a) (w 0x93c2f687370c56 0x37341e383c2826b 0x136c041805d0146 0x3b3c539405d895e)) (q (w 0x2c4454e40839ae2 0x309c02e80831532 0x18bc34c862b0c96 0x1834018824f0e6e) (w 0x387c00687110bda 0x17618d822e8063 0x309c00a849b0062 0x12f41888135049e))))) (q (q (q (q (w 0xc6c61485948063 0x8bc1da830f0dd2 0x17b439b862b0c96 0xc425e824f184e) (w 0xc625e8311026a 0x4ac1a183cd1de1 0x2d7402382d7061e 0x1a64018868504e6)) (q (w 0x1cdc70f8c270c5e 0x54127800d0bda 0x1812018c013097a 0x9cc2ca86850936) (w 0xb5c18e86210d32 0x121c187877b0daa 0x11e2f68737076a 0x1dcc114838504e5))) (q (q (w 0x20e39b864d1baa 0x1654388849b0686 0x111402c8047001a 0x11e12780150896) (w 0x2994051c4e50941 0x4ae52b8a9b126e 0xbc437183090ef9 0x15fc3248d4509f6)) (q (w 0x17b439b80470e0a 0x1642258013049e 0x3602023c4bd0062 0xc8424d88351c06) (w 0x3402385970b22 0x12f401884450896 0xc442c3805c808f 0x26ea02ec047097a)))) (q (q (q (w 0x44d5413580ee 0x17409a89bb135a 0x11c19184450896 0x11c18f84bd0062) (w 0x276400089ca8063 0xa453340479392 0xb4c117405d94b2 0xb4e18d83230026)) (q (w 0xc40068ca90685 0x129c143430985a6 0x1db2188c4ad0956 0x17b413f831b8c42) (w 0x4ac000885684ff 0x2d52087c9c5021e 0x245453384e51cea 0xc7e52c8a471082))) (q (q (w 0x4ac0d4878515c1 0x35c44e281cb021e 0xa141f3831f019e 0x1db431086070442) (w 0xb1c1e681030bda 0x111409a804705ae 0x121c13f844b063a 0x1b5400982a5001a)) (q (w 0x1cdc12783b5061e 0xa1c1fd84bd00b2 0x17b400686d50622 0x121c6d482730d0a) (w 0x93c1da830f05ae 0x4c25e80590e6e 0x33e06f89aa808f 0x11c068831b0c09)))))) (q (q (q (q (w 0xb5c6d482730d0a 0xed4243830f0daa 0x4c2f687370612 0x12f402c8015049e) (w 0x1ba4289404785a6 0xd0c3428d8081a3 0x34418783b516ba 0x1cdc02387110936)) (q (w 0x541278013001a 0xb4c25e80590062 0x1c4424d80828063 0x181c1148670808f) (w 0x20c17884a905ae 0x391432685ed0e6e 0x20c385822e8107 0xc8418c804709f6))) (q (q (w 0x4c22580590062 0xc625e8015049e 0x11e07380f30921 0x16621b83150049) (w 0x78a041c0d71cad 0x1d5433840d18d0e 0x192415140f38dbe 0x4ae0098aa4821f)) (q (w 0x305a0d4c7111b4d 0x9418141e38e62 0x9d428240258602 0x9d659a8508849f) (w 0x2052001c7030005 0x9f4044427f8de6 0xd60a380348113 0x32213ec7071705)))) (q (q (q (w 0x15f459040c98e22 0xb4e3a98c2e8547 0x229a16bc7290ccd 0x190c40642f18e0e) (w 0xc3e37e834a8613 0x7ca188c6f30e91 0x158c45241f38e6a 0x1660248058862b)) (q (w 0x21f218dc55f1d35 0x1c8408b431f8802 0xc8e37a842e822f 0xfaa17dc72305f5) (w 0x1bcc38c43438e22 0xdf637986b48697 0x9d21c1c72311e1 0x130c1eb42758e02))) (w 0xd3e2b3834e870b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,139104664338552),(2,1491011),(3,1805979735667294212),(6,127008962437301),(7,119860593524869),(9,163),(10,119860593524871),(12,119860593524883),(13,8302003224200124727348),(18,767611684758568444479169282054),(19,2072663),(20,16979255381),(23,8560262142083443769477),(24,571997517196726891597939228804),(25,116561655931021),(26,1117010368754556953),(27,604186074354943536044875022504),(28,139103322202328),(35,7859245309593845407878),(38,9076843046387410083975),(41,123709353992393),(42,1035941177416278159),(44,3763487111394867273767),(45,609138438975003871658447847592),(46,1139547059529613432),(52,51081027056884454653599809),(54,8744783623816507539616),(55,7785431311701242953865),(56,287228385538451353318900047892),(59,109962438058089),(60,139101711269940),(61,136904230830144),(62,262470492295739760873408970758),(63,8449568166842304110745),(65,84628054238687739957616648),(66,118761551470739),(67,31133086873891925379137543),(68,1207024624592855044),(73,15089819494548301324294),(74,1139537712271302818),(75,1031448024424554697),(77,2109588500407897883215809248149521),(78,74357424381469331744735432),(79,7637807826662960914582),(80,756690509506453525),(81,37782178881774034973245469),(84,583944150102290214421471279212986682753044),(88,554659404659050867546205044872),(90,130869245464505973024653331),(92,1139534415480692820),(93,41543364945224170678500901443360702644),(96,136353804714104),(97,100067639189659),(98,8523251546600273862791),(100,1031441426750709913),(101,14499438108649850052614),(103,954855483536252949),(104,139101979812013),(105,136901278269492),(106,76472970778817538450620616),(112,16980435119),(116,1121519463859748928),(118,123156577624185),(119,881489779465779627476426317892),(120,136904230830134),(121,9261310487120881983650),(122,6641530511650326749316),(123,54504960150234700260387877024921362500),(125,9335079440773625290952),(126,76472970778817537779343509),(131,84628054382804577703632915),(133,419246653542222150748269365000684769017862),(135,136905171460325),(137,960734561463297070718536327172),(139,257522661258232982507327111193),(140,80273342496881),(141,84628054328779523714351121),(143,76472970819351584565690561),(144,15033376833),(145,864757655955644480),(147,1139544861445939404),(148,1032478869355378396349382189109),(149,12953575596),(151,972895731106373785),(152,1121513419298119876),(154,136352864993385),(155,810733705035423879),(159,123709353894041),(160,909375),(162,11275280481),(164,123709555220637),(175,126457259958377),(176,1031441426146336916),(177,16980402364),(178,762659319474357768217977626628),(180,129660504112334830194294803),(181,616563963369094323334083297414),(183,123709488275616),(184,119860593524904),(185,135255367049422),(186,137453651599507),(191,11363739317949035880468),(192,138554371571901),(195,139104731693218),(196,1396220899052937238),(197,567633026969112744288603105815046717120532),(201,954829648503144521),(202,864777999537676313),(203,307041169819187842248950194204),(204,137453383458975),(210,3969995471396651779237712911663761358972231700),(212,75566940564456010818404530),(215,84628312650749450949697556),(219,11363757332347545362452),(221,1139544857821593757),(225,105565196853300),(226,139104731439266),(231,126457260343401),(235,1008889885388103765),(236,1108004270019068039),(240,1121523315305422983),(241,123709488275606),(242,136903627808930),(244,981897982156128310),(245,37783396461458491978260505),(249,8523368657781697798276),(250,70126220757667695589400738),(251,725166955476254736),(252,16980295848),(254,58336611337101117405700117),(259,7822320286348798533641),(263,9335174023513430991036),(264,8523364151435908554902),(265,123709487841433),(266,54503337832321738435542790969139322888),(267,32040297805993102333558828),(268,16913006713),(269,136353804714070),(270,36573843357952170841579545),(271,1121520016703504582),(275,1315106069726666756),(279,16913465536),(281,810742502202318980),(282,1026915284316102788),(285,19608202243916197087186761753984942087),(286,9150305702477457588248),(287,1324114368627269638),(288,123709354008777),(289,933438225492912351417513467929),(292,900818889641631796),(293,1139528367697231896),(295,462803294968578417144156475555498315423750),(296,37783433354946639397535773),(297,126459139006569),(299,123155570753600),(300,1139537714687090857),(301,137455463948487),(304,9150598490336890331256),(305,307041168638452088749129302044),(307,2292174754193703449684779915591684),(309,12886237208),(311,963869284424884276),(312,8523413693780588830886),(313,102266259734690),(314,217903139613466045104141926420),(315,9076811512392852299977),(317,139103321989303),(318,1121531562716471497),(319,136347294294101),(320,626466878925328667387899576472),(322,851279296895164548),(323,4949492320208892321053154259402920),(325,139104731570338),(326,1117002664724045849),(328,8302007725050838638743),(331,170159794741748499914795756004939950899208),(332,69218308948374753267679286),(333,9334921792243591536797),(334,1139547610023633044),(336,1035937878343753792),(337,9003024534998502449353),(338,1139544861647052962),(339,609136625549358428175966994566),(340,927846537203146886),(342,131402243891334),(344,41543324318504939096342004878621712518),(345,574474002033391393988452622470),(346,421991013448925105511676357043003842814002),(347,1121514519011033236),(350,2150158270771006149771421596925961),(353,869296994543485073),(357,139104933019810),(358,103366958002694579468787734),(359,136352327729249),(360,136904701681871),(361,14698422455),(362,76472970819332340091953300),(363,9187550532427432140998),(365,65894242622850078675615876),(366,76171514145711771711250580),(368,7859159740101682143365),(369,841827035254919523731119710245),(370,11363757328497979400217),(371,130307229065376),(374,2292169803339871688447531572953105),(375,136905640345652),(376,1121531561441304745),(381,8376907544552654404374835960995895),(382,1396149973036613654),(383,1013429776953188485),(386,693273021577825671729526317081),(387,15089733919008555704326),(388,99136381775375726545518600),(391,107598382910852910686052425),(392,13872496543862660702233),(394,10330613570575056158737),(395,2454463747326441687233242046128153),(397,84629271867924987003453448),(399,1032473428561973812063675949092),(401,2454463747326441646688199405412374),(405,69288544868725441439903952752473612308),(407,1139537713613512866),(413,8449626716386238996644),(416,1026935627428962436),(417,574473397201542199400822276249),(421,299617156656046248980019052552),(423,2454463750954141532807764686045201),(424,1270082716897075218),(426,139102583947432),(427,16510312603),(428,11953940561512800755716),(429,70125999540869394259697826),(430,84628054292730935486103572),(432,900819989153259574),(433,93096623284287825932337172),(441,9224480048821309071494),(442,812122821726039217393512292420),(445,74961702814827060042924184),(446,299617156656046248980019068948),(447,9003056068993060839629),(448,1135012671898681500),(449,886458763716739102561779728391),(450,34730280319139297086324912641604313245),(452,69291141195418981205177688557993099284),(454,812122821652252239999162458182),(455,1139514621721690274),(457,9335092936727086776477),(458,9003024536098215444676),(459,16913375373),(460,1135011022027219100),(461,73753035317191154129739940),(464,138555176222744),(467,12839492374438441771036),(470,12952928308),(471,9150539907249797234761),(478,900805695502098460),(482,65894242622850079749456006),(487,123708950970513),(488,7859159740101816459411),(490,1139548156826337442),(493,609136020643681736443536408775),(496,1013402285940146206),(498,123155570958432),(500,123709554942109),(502,262474119442187531080121769990),(503,32039670540121858879045636),(504,136904701550793),(505,887298196832829572),(506,896305396087570564),(507,950348591616016516),(508,3428007029506345501567466791772185),(510,20106967047813607907172984244184227860),(511,13134590742770001485897),(514,1761971230809436281661962411121765044579385364),(515,8301899612812734611484),(517,120410818732189),(518,65289927250954462923260038),(527,693306874489548260895185092628),(528,954875284611965060),(529,1026932878649892996),(530,1026937276964839556),(532,3467926510924654703377433573605556692495548436),(536,108202919607636518232317959),(537,1031448024021803156),(539,12027736546106405347334),(540,812120101569158100485778120709),(541,1121523865665331401),(548,138003206561927),(550,812120101089475198925517561861),(551,963883583378350214),(552,1035941177416278150),(553,1139536611484385437),(556,846786653429897554816993058823),(557,626472015900709723494881149084),(560,136903627808918),(565,64383048432322900221247622),(566,1013428127551529120),(567,609136020532996765652872659143),(568,609138438975003871660595593416),(569,109959551975489),(575,1040447525889581191),(576,972894631594852533),(577,16980418748),(578,14698561690),(580,15053020595190753755202),(582,7896017197252722999317),(586,986377388634980484),(587,119860593524899),(589,1031444175731146949),(592,37782178872765186451062813),(601,59489605733910268203474826212166672452),(602,255041944922882352690147565590),(603,7084310912915574169664),(605,1098998719897043013),(606,9798992004),(612,14647043593583743614985),(616,84628386424209449347653654),(630,1013428127752855750),(636,8302003217603390611639),(640,484613600473864605426766289019245269803030),(642,12544200349672429617172),(646,1013428127148531847),(650,118761551593620),(652,8449581680390569533588),(654,1130537661385842836),(657,68626385329632782282434230964862771225),(658,137455463751831),(659,12617996333166656798742),(663,137453383377047),(667,118761685827734),(670,125908511531209),(678,4949442797771027205445552335675524),(695,9187446939736102576260),(700,1031441426146336915),(711,1139528917520589001),(713,26297272815874931079487513),(717,1108009217821417670),(719,1139534415078695060),(720,139102583685172),(721,36573216159650315363590169),(722,68311392817365298662866998),(724,1139545411805610156),(726,2454463750953809558968432324673544),(728,947016674893907459506785325962842382618946807322051372594948506566676),(734,307041168638452088749129244700),(736,900812844474892352),(737,9334975841486903722141),(738,1126013170231779475),(739,1076479072627450006),(746,232759326963785807757710770198),(747,134704671678662),(750,1013428127954239648),(757,108203030288100962167349295),(759,15436906723),(761,6896306497859711949325325142630420),(762,819741999438700567),(766,84628054328757533280468999),(767,574473094970082798742581878982),(769,1108003719121911891),(772,1062977070777794724),(775,30225580658762184805892100),(778,6715263401312416636937),(779,6896781871368011104488712401494036),(780,13893116079),(781,9335034403677772824780),(782,75264118786712700272050336),(783,1108010317400170694),(785,1099005867796832419),(790,1071984270166769830),(794,1076480171736342663),(803,299617156656059775174077489172),(814,84628386424209449414762518),(822,74961702814827057358504081),(825,109959552180296),(828,120410953269398),(830,84930765466594090808844308),(836,138554371768524),(837,16980492503),(838,138554371571884),(841,1135044006637436982),(842,11363739315200122454036),(846,9298271529816292950212),(847,131407076245678),(848,8486484173537817460935),(849,105563317608472),(850,123709488111769),(851,117658012811350),(854,9335115469570778382486),(857,139102583947348),(860,1396251132669911062),(865,139104663568484),(869,1031448024021876937),(876,900803496478711893),(878,118761685827763),(883,16711024664),(907,9187518998432538239112),(918,9187528014429228294327),(921,1126036811409981646),(926,18777455028960228797822079963597250568),(929,1098997070630109317),(933,12886278241),(939,9335178535359596994776),(941,16643792961),(943,307041168638461097597651427356),(949,693314432010198584159384051732),(952,16980476092),(953,1044962122512392367),(954,2454389457624683023001919437324308),(959,1949886),(960,9298185943824139460677),(972,1139548161054351521),(973,1751936540138848260),(974,30830043577577798159638532),(975,1769950938648330244),(976,1787965337157812228),(977,9187541525778134745284),(978,1139545961024463010),(979,1823994134176776196),(980,134704872964250),(981,257522056610770156716539805716),(982,12952928310),(983,3514653),(984,3547445),(985,15237542059880044871702),(986,1335320),(987,1031443076219510932),(988,2109588500407897874208609993408520),(991,5111771404985539376773186914418820),(992,2109588500407897883215809248149512),(993,6715326495144419672197),(994,1044962122311327951),(995,1751958533056086060),(996,32040297616812779986280454),(997,1013428677307343008),(1000,2352999700989981488929754174398486),(1001,3514649),(1002,3547417),(1005,84628054391823321830498329),(1006,9335128966624020021405),(1007,139104663568468),(1008,93091900341310668878880793),(1009,3383583),(1010,2393557084698662332589892580884502),(1011,136352394838070),(1012,616568497025439346732949586079),(1014,1319612968828518444),(1015,1117009262330716185),(1017,139105000005820),(1018,3186983),(1021,299612924825390811113144623135),(1022,8043748802220925706402),(1023,1783483730447679532),(1024,837766848812695697),(1025,9150485859658302169097),(1026,8449590689239293116622),(1027,74356907868102526896226436),(1029,2531609),(1033,1026930671908069381),(1036,136347764326487),(1038,3547447),(1039,136900539973696),(1041,864796144030818462),(1042,1139528917520556180),(1044,1139528367697477686),(1046,105565330874422),(1047,123153691705409),(1048,621521164172125038321384218824),(1050,1121523316177797284),(1051,126034243319974085320417305),(1052,119688268305299409180672066),(1053,1544768760739840022),(1057,83571272851480),(1060,3481929),(1061,3514697),(1062,1121520016703504534),(1063,16779255998),(1065,126035018231867610875183154),(1066,129359564235807841105625138),(1069,26297272838395678129823769),(1070,16980435151),(1072,3514709),(1074,1032477054859785773840901513245),(1077,1013428677173125280),(1079,981897982155833478),(1081,6752310066280509128768),(1082,136902151045144),(1083,1013429776953229513),(1085,981901280825409620),(1087,864771401797632064),(1088,16510730467),(1089,1013428677374386335),(1090,7637744768020833730696),(1091,75264155684704446714396840),(1092,3416421),(1093,3481957),(1094,9335065929974206136480),(1096,3383655),(1098,62569032400989367489888392),(1099,75566940559930967157104790),(1100,609136625549358428175966994583),(1101,1040450275608510671),(1102,113643491687322915667615769),(1104,1013428677374386367),(1105,1013428677374386329),(1108,1013428127954034847),(1109,1139536614236102818),(1113,107598678099293235598630980),(1116,1008926177124515936),(1117,1134992872366907445),(1118,106114952658996),(1119,1117012568181407864),(1120,8080529676185585819790),(1122,130856380981446),(1123,842261101920100502),(1125,118761685917903),(1126,136903627808966),(1131,1013428677374386365),(1133,604184865318429917036764512392),(1145,8458210500013480715471594657038391),(1151,103366404595866019574505497),(1152,9335178527112387109026),(1171,14027448510),(1188,1031441426146566297),(1195,1121530463137833161),(1200,123709488226505),(1204,139103657713870),(1206,40878608940755437874414784485063458949),(1209,1139548161054638284),(1210,1022571721747150195846537592854),(1216,1117003217701371920),(1218,9150490364358582894712),(1220,1121531562515243209),(1224,1139536064547561620),(1227,7932964725840985636894),(1235,299617156656059775173943246868),(1258,1108020213004820630),(1263,8744783615018199654548),(1277,9335160492370966266014),(1289,9335079425376905306260),(1290,4650124621045617363177335159857411459544981524),(1293,1108005919353659542),(1299,8412616104406569263134),(1303,125357748330601),(1307,1135032458745421929),(1329,981902380337037398),(1353,309517048717031858147919454238),(1355,66524815999006),(1359,2535563671855448907461402672087084),(1361,9187455929888497270838),(1362,106115691282594),(1363,11363577188362450542617),(1364,118761685926086),(1365,3383639),(1366,32038895686789422534418462),(1367,3383607),(1368,2393542229418190921537392270819348),(1369,2393542236369772647757286555721750),(1370,84628017489329074735357972),(1371,28317910111547137574119073653030055515311594217494),(1372,1949907),(1373,11400484168065083408392),(1377,11437512784544503603222),(1378,11437373172956055117855),(1379,16980582636),(1380,16980476117),(1381,287233222348656069942127542292),(1382,118761685926038),(1384,103366367693365725098336287),(1385,1013428127551529110),(1386,968391031363379333),(1387,93091568025196665124397081),(1389,10268639296),(1390,134702322122872),(1392,9297884160865784561694),(1396,16980541628),(1400,9150310206077084893214),(1401,16980123829),(1402,103669669072943054303297556),(1403,139104932921560),(1404,1121531562716569813),(1405,123709555220639),(1407,12952993816),(1408,1121530463137759433),(1409,137455463833759),(1411,11363649242107861958661),(1413,3416405),(1414,1049444274347475008),(1417,73753182891143743537709225),(1418,9150233644879191466009),(1419,11364045576467592421401),(1420,4295409688),(1422,74357498236005668642955430),(1423,8053587992),(1427,139104597409980),(1428,869296994543542434),(1429,972894631259349140),(1430,1013428127148458119),(1431,139104663273524),(1432,262470492037476332793191841836),(1433,7933005284632488460420),(1436,139104999710901),(1438,3088693),(1439,1013416029701980302),(1443,1139529467276443796),(1444,1117018059967373385),(1446,3416373),(1448,10367592619970448998420),(1449,2793781),(1450,217903139613466041255649902612),(1451,2924885),(1454,105015642783906),(1455,6641553030194527731764),(1457,7895931627206777421888),(1462,139102919516314),(1463,102762974708232081482604564),(1464,16980287676),(1466,123155570950240),(1467,1139537714687254690),(1468,1121531562716496062),(1469,703187724824897537175839735820),(1475,16980558062),(1476,106114214395928),(1477,12618117933655130808342),(1478,76171329691790631067287748),(1479,11363716799950899028004),(1484,11437512784544503603238),(1485,1139514621251829917),(1486,1040455223679312073),(1487,3514711),(1489,126456051982423),(1490,1008911878036791392),(1491,8412616123095850721344),(1492,1121531562716602584),(1493,136901411995702),(1494,136903560536150),(1495,1121513963348828246),(1496,16913006689),(1498,841837009926003066741935742996),(1500,11275313249),(1501,136904768676053),(1502,138000387637410),(1504,1026943868463816800),(1506,1026930674592751688),(1509,8412616117598292582454),(1510,98964167467060),(1512,11363577185613537116185),(1515,120410617405597),(1516,138555176689788),(1518,73753035317191154129543332),(1520,11363577184513824161817),(1521,2695449),(1524,13872496536165005320245),(1525,138555176222784),(1527,217903744076384856869003640854),(1529,2352987321590326626475598363672596),(1531,1040437078246555702),(1535,136902084042816),(1536,105564391481441),(1537,963875880957648982),(1540,103367511405016790554009622),(1542,15237542093418975084594),(1543,6247586337046934165909168399491122),(1547,1108009217821417622),(1548,292180448775620523464566497305),(1550,117660630098006),(1551,113260906135695),(1552,12618036865012607426579),(1553,812122821762932697843678453768),(1554,11275280449),(1556,118211594469526),(1557,1108005919353659590),(1558,972895730301067411),(1560,137453383458999),(1561,2393611563733162676467502080507924),(1562,869298643609600157),(1563,102762421305909871135760404),(1564,6896583826352857004366684597256212),(1565,17281748995341499459303909360840900616),(1571,12952928280),(1572,963880278937100359),(1574,73753035317191151377784965),(1576,812122821762932697843544301585),(1577,1098997070629601427),(1578,819742001116930071),(1579,16980123831),(1580,76171329687287029963497668),(1583,1139516821281816738),(1585,309071609560974173557530348723795536456617748890591254),(1587,16779231295),(1588,93700975500120999026139158),(1591,9297978755151536250903),(1592,1139540463466348708),(1596,16443252911),(1598,138553766912117),(1599,125356406153333),(1600,1139536064547561682),(1602,287228385538451353318900097044),(1606,102762421323924269040902169),(1607,227807566732794247322431307796),(1608,227807566732794247322431291400),(1609,2353014557480190524965911041089556),(1610,16980558014),(1611,14647012062339038109700),(1613,1126020317795573917),(1615,9150454357554480742416),(1616,1139534415213011077),(1617,8412584580857035210768),(1619,1139536056761712694),(1620,136904701681880),(1621,16980304062),(1622,93091900179186579986096153),(1624,106115690315806),(1625,1116998823278739486),(1626,19275672138467954986321925487148081172),(1629,139102650900639),(1630,8560329699925943435414),(1631,972895731106570441),(1632,981897982156210240),(1633,28412966877248818111520788),(1634,53199119357155448965939336),(1637,869283249304879120),(1638,93696104730988573316341785),(1639,881451091183207301929778298948),(1640,56494340006368608151984496294695583748),(1641,9150553421901131186296),(1642,1139547610426384585),(1643,127008023158985),(1650,2454463750953809558968432324689928),(1655,881448370657337264750505599044),(1656,16912810105),(1659,13134604256868827963460),(1660,93696104699460626340372505),(1662,7969961829224622252167),(1667,8412697195593711812805),(1669,2941239),(1672,15827450544176243048456),(1676,126034796825896133218549828),(1677,119860593524848),(1680,574473094970082794893887996036),(1681,16912228417),(1682,131407076245695),(1684,65289669010057028514799751),(1686,8523368657781697724548),(1688,53198639737299335484866695),(1689,136905574121688),(1690,7895918079571503816727),(1692,1067478469435760772),(1695,3456759802610970293228846808983953707041439748),(1697,103366958002694580072947734),(1698,1121527164670107874),(1699,1076486768202145926),(1700,1076488417469587590),(1703,11275313217),(1707,138549740314689),(1709,114852565071885135562563644),(1710,9224480050469636989062),(1712,9076811512392851906713),(1715,125355600846953),(1716,1076488417872240814),(1717,108203214796074095909396553),(1718,102763085514801162939441172),(1719,103367622112502831582208031),(1720,16912425057),(1722,126455112474729),(1724,138549740314721),(1726,11275083841),(1728,1121526065091354820),(1729,9076770979996407218326),(1730,103366958029716727928627222),(1731,103366958029716727928528918),(1732,139104597057693),(1733,107599010140684363347304516),(1735,1139529467276443844),(1736,16980582590),(1739,138549740380273),(1740,1135043453593198689),(1741,102762421346446116274118676),(1742,102762974739760578751537172),(1743,138555109081185),(1744,117659958976631),(1746,3088695),(1749,139104060170427),(1752,136353804632183),(1755,9187528000683587739782),(1757,136347831435361),(1758,137455464136910),(1762,137455665463502),(1763,15101263905),(1764,136904298799137),(1765,136904298799264),(1767,9298122900031526633561),(1769,1139534415213011140),(1774,1139529467276435661),(1778,16980541501),(1779,139102516682909),(1781,972894630990553221),(1782,1121530463204942039),(1783,1135023667215736916),(1785,9076811512392851857431),(1787,7084369445413185912855),(1789,123708951306400),(1791,591805464962424588981524570308),(1792,93091568137790504300855325),(1794,1071984270166999238),(1795,139104060186781),(1796,16980582588),(1797,118761685573767),(1798,118761685328007),(1800,123709018349725),(1801,76473782327400012070461461),(1804,93696104730988573517668377),(1806,1121530463204991192),(1807,1040457421293019305),(1808,1396180210076278806),(1811,1013429776953188487),(1813,13872496543862660726837),(1815,84628054238688839737745430),(1816,120411020517574),(1817,16040902799),(1818,1076487319165960304),(1819,1013429776952729733),(1821,2454463750953809558968432324689940),(1823,84628054391829918900232200),(1824,30830043577577798159613956),(1846,136904768659657),(1847,15906668685),(1848,711654505246302225),(1849,954873083440341017),(1850,1117009261793714201),(1852,954848886466486293),(1853,1013428127618572441),(1854,103367511432038389324652566),(1860,11363577191111095369757),(1861,138551350993009),(1864,117111478493317),(1865,7969952820925856006277),(1866,11437373172956055117849),(1867,84628054139606348796665864),(1868,84628054139606348930883592),(1875,119687567270473414545522717),(1877,9187491977934352736390),(1884,695755551375809803273168797718),(1891,1135026966690889852),(1892,9298172442926567202940),(1893,1035947774888738918),(1898,138548666638360),(1900,9297969744653545283605),(1905,1126035159726260386),(1909,123708548587673),(1910,1139514070556450964),(1912,137451235803200),(1918,105563317805080),(1922,810731503327289365),(1923,810733705034899477),(1926,137454457053343),(1927,1040457421158785193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ea1e1c0670e79 0x116c1c0423b8222 0xad629082b48703 0x62a1e3c5490851) (w 0xa7c052418b81be 0x27ba056c0b3015a 0xa7e335866911e6 0x1d8c4f9817f13ad)) (q (w 0xd143f6417f8f0a 0xac18182270526 0x2f441e382790602 0x27dc08a85a30592) (w 0x1424283817f13b6 0x1c745a68b0b053e 0x139439d827f0052 0x162113c0050a8e))) (q (q (w 0x23fc5c583d78972 0xb2474a830307d7 0x2a6c4fb8639022a 0xa4000871d13b6) (w 0x219c40b854709ca 0x2e2c30983d68823 0xb2474a830311fe 0x1e144f989d7022a)) (q (w 0x1c7440b88670822 0xf5e2a384e50002 0x245c51b85f1044d 0x2d34014800102fe) (w 0x9fc2728b0b0a0e 0xc9477585470e76 0x245c06f89da82ff 0xa476c817e844f)))) (q (q (q (w 0x5fe18c83251dd6 0x5fc18c83d71da9 0x3bac22a8029064a 0x139443383ea82ff) (w 0x141a1ebc1150a8e 0x2d345858aa70ec6 0xf1c181830107ae 0x9fc38e80df0592)) (q (w 0x4542a384e50e76 0x5fc0148cf087af 0x5fe39d8029045e 0x16521f5c01316b9) (w 0x2401844118412 0x17b470f82b30022 0x2a6a159c48f0916 0x2832214ca490c8a))) (q (q (w 0x1b3c217c7891dc6 0x10d630486050452 0x10d434280f3085d 0x10a439785ed0026) (w 0x4d4517815f0c62 0x4014817f0e76 0x240c3c485c081e7 0x3cc3228a4307ae)) (q (w 0x18442f88f0f0492 0xd8400280290852 0x4d4517815f0566 0x5fc28f86310e76) (w 0x1e1452240f38002 0x178420885da8567 0x13f407984a3045e 0x147c0bf873b0052))))) (q (q (q (q (w 0xf5e192824881e7 0x10464a6864512b5 0x1cbc3bf81890c51 0xf5e56283d68313) (w 0x346c3a9877d073a 0x8bc3c281890d2e 0x4746b7886d103a 0x17b439d81350c62)) (q (w 0x10a40af872f145e 0x3cc000802902fe 0x1cec18c822e823b 0x1dfc3a98e348313) (w 0x8bc3c283bb1606 0x6241b0811d0822 0x57c397873b026a 0x4014817f0852))) (q (q (w 0x24c5c4411d81e6 0x140c28485bb0912 0x8dc17e88171616 0x116421384570c56) (w 0x139413f871d15a2 0x17b409a86310a8e 0x8bc0af872f145e 0x2a345168a450e76)) (q (w 0x401484290f0a 0x21b440e83d68313 0x31541ce85cd0312 0x1d4c581877d0822) (w 0x57c39781350b32 0x1e1439d822f023a 0x4014817f0852 0x20ec568411d85f2)))) (q (q (q (w 0x109c11b841118aa 0x3814314839d0776 0x47468d86970efe 0x28bc2f6863105f2) (w 0x8bc079815f0e5e 0x10a43c28a450e76 0x3ce0bf80010052 0x8bc079831906c1)) (q (w 0x439d81350052 0xecc062400182fe 0x220c17f81f2818b 0x61a079cb9d0ae2) (w 0xe440d3411d8bae 0x1bec1b88ad68313 0xd1c1a2830084ff 0x17b43258b1c868b))) (q (q (w 0x156c39f43478e6a 0x15fc1f443918de6 0x68e04781a28767 0x14a21ebc0eb18a5) (w 0x45439288ff07da 0x43c38a3c87db 0x27f2208c0291492 0x18ac520442f8666)) (q (w 0xdac42d84270c26 0x1df419686df138e 0x290c03486310e4e 0xe742a480291492) (w 0x1044523842f046e 0x1c9418083031352 0xcb44e34411822a 0x10441648001148e)))))) (q (q (q (q (q (w 0x10d610185de8823 0x112429a84d908a1 0x1b8436b848b0bb6 0x115e46585da887b) (w 0xd2c08d86bd0cf9 0x196c19c434b80ce 0x110469244599bda 0x175c3bc877d04ee)) (q (w 0xf3422c86cf0da6 0xb7c395814705f2 0x1af461b44598ae6 0x205c4088ac310c2) (w 0x37c41b855d154e 0x2a0c52d839d020a 0x1c14383877d159a 0x15cc39386cf0da6))) (q (q (w 0x108c15b8a5a88b7 0x205c00580b7106e 0xe740dc8301027a 0x36dc3bf848b0c3a) (w 0x87c0ec81051a92 0x1c9c16482f9159a 0x195c54181470ae6 0x37b43288a8b0e46)) (q (w 0x55215bca4908b6 0x178c08287cf0396 0x171c06f88370aba 0x2ae46e28a5b0982) (w 0x2a0c15b86e109de 0x37b419c86510cae 0xb7c52482f908b6 0x2aca15bc1470ae6)))) (q (q (q (w 0x1c8c2f181050396 0x1a7c54584c10b8e 0xaac19c855d0ca2 0x1df46f68a5b073a) (w 0x1b8436984ef1572 0x15cc39382df05f2 0xe745594423828e 0x2a2c3bf81cb0e46)) (q (w 0x12fc22384c50bc6 0xbb421a88ec88b7 0x32a454d8a830c82 0x37c2ae845b08a2) (w 0x1c9c0ec82b71176 0x109c2b98acd020a 0xf345248423043e 0xadc0f28a5a856f))) (q (q (w 0x204215bc459133a 0xadc5f544239a22 0x116646585e2856f 0x34a22dc8cb1141) (w 0x14bc411448797b2 0xaac0be82730292 0x1df40da8357017e 0x13d43a984850ef2)) (q (w 0x1cac4ce8ec71436 0xd5e2b985db1196 0x1d1456e822705d9 0x36f454186210c82) (w 0x2a6c39d87790e66 0xbb621389170aba 0x18c408287810785 0x10f46f68acd1952))))) (q (q (q (q (w 0x23b454d86cf0dc2 0x79452d855d09b6 0x176c26c8a49133a 0x4143dc44918ae6) (w 0x2a0c3c085370c82 0x19c248873305da 0x245c508895f0aba 0x1cac0ff814903e2)) (q (w 0x26740f28a5b0396 0x136452488cb0996 0xd5c26d88ed1536 0xbdc08085730bb6) (w 0xd4c069832d046a 0x208c1e582b70012 0xc341ef89f7027a 0x1ccc48b82ab0372))) (q (q (w 0x13dc55c815d0efa 0x14dc10f86dd0dc2 0x15cc39585d7119a 0x37b43108dc48203) (w 0x57639587790916 0x2b3429782b713ed 0x15cc0ae86d305de 0x5761d0848b0202)) (q (w 0x87e1d082b7090d 0x15cc2478ec90bb5 0x1cb410f89f6846b 0x11246f6823508a2) (w 0x122c080815d0d9e 0xd5c2ef41018ae6 0x4042ef415d8ae6 0x350a080c57302ba)))) (q (q (q (w 0x175a0aec4e515ea 0xccc508421f88de 0x13942a28c36846b 0x1a43198a9a856f) (w 0xe8419985491422 0x1c1454189bd152a 0x404534870714b6 0xbde15a852a85db)) (q (w 0xadc40d8c6310b1 0xcdc48b82270152 0x28d454a8a491b9e 0x2b7437686d10d9a) (w 0x1d043828a830e76 0xb243838a5b09ca 0xade534872505de 0x24ec60c83e912bd))) (q (q (w 0x8d41d085930a92 0x27dc39282b70b12 0x29a41768a8b0642 0x296c17789bd0202) (w 0x213453442b78e0e 0xe8419089f7022a 0xadc08286d3137a 0x57422e8156856f)) (q (w 0xcb44ed82270e02 0x350c43687d5122e 0xbb65248a5b09ca 0x85a177c0df186d) (w 0xe7c1d1885506ce 0x204474a86b9154e 0xbb405486411036 0x18c43a285891492))))))) (q (q (q (q (q (q (w 0x1524113870100d2 0x28d454a84fd09ca 0xccc5088337056e 0x45419689db0592) (w 0x40453487250742 0x1c9c4de832113ee 0x80c03388ec842f 0x206c3e985df1c7e)) (q (w 0xecc4af83a51c32 0x154c54584b51276 0xbc457c8a490ca2 0x1c9c10b8a5b0afe) (w 0xcb44ed83331422 0x29a439283a1022a 0x26f419089f70202 0x454e41019536))) (q (q (w 0x35c453b42178202 0xa9a176ca9d042e 0x1d4c3be42f1889e 0xd9e1d082ec86af) (w 0x45455a85b11985 0x1c042a184e50e4a 0x2a5434981e701be 0xbb410b8a77146a)) (q (w 0xbb411a8367137a 0xcb406941e7937a 0x85e17689bd03ce 0x141c27384e900f9) (w 0x10fc23d42358a0a 0x30dc24f83ee85db 0xcfa1b3c4010a0a 0x27021cfc3e7076a)))) (q (q (q (w 0xe863c68785117a 0x2abc5558c090601 0x106c28a43a38e4a 0x87e369821e874b) (w 0x34c1d0c3a113ad 0xf2e252860881a7 0x106e277856f0a2d 0x70a237c7931381)) (q (w 0x267c06989d90632 0x183411686628387 0x2f344ec44878c0a 0x180a248c9cd01a6) (w 0x2c2c1c68c37084e 0x127e45a884b115e 0x30a2256c68b0b41 0x19423344af884e))) (q (q (w 0x6e00d849088cf 0x17f227dc10d1285 0x74467245038222 0x9bc4ec450f80ce) (w 0x5ca137c9d701a6 0x3c1c1be41738926 0x250c00d81cd1392 0x1c7c3528cbb11f2)) (q (w 0x124413781c3137e 0xe844ed80790492 0x11bc49080d313b2 0x6e06989d913ae) (w 0x22bc40e88890a01 0x19d42008391116e 0x1dc44e78c7f165e 0x6c22981bb1736))))) (q (q (q (q (w 0x271c124839d0556 0x276c03c8cab095a 0x26fc38f89670742 0x9bc06989d90386) (w 0x1e627d88f88037 0x11ba124c5df0921 0x250c1d089db1976 0x9242ba88f9021a)) (q (w 0x6c4eb81c3137e 0x34c4ec849104de 0x2d7c0fd80788493 0x17440e189bf1382) (w 0x276412487930922 0x6e00d89d701a6 0x1ff202ac4c700a9 0xcc44d64079892e))) (q (q (w 0xe43e5861a81a7 0x86a124c86b0387 0x2972137c73b01a6 0x9bc48385650bbe) (w 0x15f42ef426f8a82 0x269c3668de48743 0x11be308863902e6 0x4340e8863f1c75)) (q (w 0x2c0c385895114be 0x11bc530872f054a 0x238400d82c901be 0x37ec531866d15e6) (w 0x25fc0e1858b120e 0x279c3a68a650e76 0x292c379827b1b42 0x13642f041c38742)))) (q (q (q (w 0xdea0e1ca5d0386 0x191a1bdc73b09fa 0x2ba4246801b06be 0x292c3868de715e6) (w 0x9ec6d089e706f6 0x70c51d864501a6 0x29a439d821b04de 0x29943c88a5d0f0a)) (q (w 0x70e193801a81a7 0x38ec31f87f314bd 0x292c379855f01b2 0x1d3406981cb16e2) (w 0x9bc1f180d284df 0x25444f38da1021a 0x7ec13d8907125a 0x1e4452e8b63040a))) (q (q (w 0x34e1e680d314ca 0x2992137c3250035 0xc960698a690f0a 0x1cfa10dc73b0436) (w 0x1f4c55788b51c42 0xd5a193c71f0f9a 0x4541e3437b8e5e 0x21fa237c7011d2a)) (q (w 0x123638a80850e86 0x296a248c3331371 0x6a24bca69042e 0xc7415344ad8652) (w 0x7844ab84410da2 0x1cac2c483330c9e 0x30340d78aac898f 0x3a541b783030a52)))))) (q (q (q (q (q (w 0xb240db81150e4a 0x1ec43ea881d09ca 0x2ed442c8aab10c6 0x26a227dc70101be) (w 0x202c04145018666 0x13ec4d5452184fe 0x14b64d789ad1342 0x14b42508205123d)) (q (w 0xf344d684e50a92 0x14be4d082c91356 0xe42c789611a35 0x1dac12983268a87) (w 0x32ac4b48901073a 0x94a193c74d0026 0x1dd471d835f0906 0x1c7c1938a7303aa))) (q (q (w 0x32ec4ad810d0dea 0x295a193c02714ca 0x120e06380df104a 0x157c539854314ad) (w 0x120c19385410aca 0x346a193c02714ca 0x13bc0b98053197e 0x29945398a570e62)) (q (w 0x15042aa85650abe 0x5cc02987fc8a87 0x1cc40098a7309da 0x5d4599454589de) (w 0x35c42a245478ea6 0x155e2b881488a8b 0xfec36786df1625 0x94c13b85051b7a)))) (q (q (q (w 0x269c33a84e310c2 0x16fc0f584a11022 0x155c49b87e106e2 0x295c06f8d7114e6) (w 0xb2438f87310a8a 0x7ae2a183271536 0x76c2f184dd11d1 0x35c1b887750396)) (q (w 0x24da2a2c11504a7 0x295c2be85450292 0x29946b88a7302fe 0xc9c54d854303d6) (w 0x124454c8a451372 0x8dc0b1862a82ff 0x1f343188aaf19f2 0x4340ea81551c76))) (q (q (w 0x32ec241844112b6 0x35c4013809514ca 0x1c7c52280130aca 0xb242488a990dea) (w 0x4720b1c17f0e5e 0x29940f5c4410ae2 0xc9e3978013004e 0x295c1be83471acd)) (q (w 0x35c0e6847f1c16 0x256c2068cd7020a 0x15c42768537126e 0x4c220855701e6) (w 0x3ce0a3871f05f2 0x15f40a48253126d 0x4542aa800114ae 0xc9c54d80f314ca))))) (q (q (q (q (w 0x124454c816314e6 0x16f2079c17f148a 0xc0c18083450526 0x5fe2e388c482c7) (w 0x311a129c7311435 0x3ce3d683ad01e6 0xc9e09d81330979 0xd1648b855f14b5)) (q (w 0xd1e38e871b14c1 0x4cc6168a1b0ff9 0x2b321d6c7390ae2 0x11fe09984f70ae2) (w 0x34a241c57d1655 0x9c52e40d3804e 0x205c5a68a148a87 0x240c4f185490822))) (q (q (w 0x28ec27283370642 0x125c37c8641148e 0x1c14152441189fa 0x20a22a2c82d12d6) (w 0x15144f4857f0ae6 0x8c401b45459952 0x2e3434684210c0e 0x994126844f0916)) (q (w 0x17b402d86290c4e 0x16e3c689dc806f 0x15144fb89f30666 0xc844d142319342) (w 0x26e2126c231063a 0x8c412687970642 0x32a42b989ae849b 0x10862b9803884cb)))) (q (q (q (w 0x99220ec41d001d 0x40453b4265849a 0x15162628eaa889f 0x243df848f0061) (w 0xb4438285450022 0x15fc32485ed1a8a 0x3c3df40318b12 0xdac27282748a8b)) (q (w 0x6c5068a571e0a 0x9d43c689a284eb 0x1e8c30383fb0442 0x1c143be8bbd0d0a) (w 0x9d62bf85410026 0x15122abc78d11f9 0x18ac185837b04ea 0x26bc2bf85890062))) (q (q (w 0x1c1439482d10ee6 0x113c65486490bda 0x8c4006824d063a 0x26ba006c265135a) (w 0x934654800d0b1a 0x8c4190826503f2 0xb841e88118801b 0x27cc3c589f68063)) (q (w 0x27a4199882c8463 0xccc4ee424d8642 0x27944f3864100d2 0x17442bf85731546) (w 0x27ac4f78541049a 0x3619089f3001a 0x3874381878d056d 0x3419989dd049a)))))))) (q (q (q (q (q (q (q (w 0x36328832113e6 0x1f3a126c4db0bc9 0x99637e815b0712 0x268a13ac00d1341) (w 0x3413a878d063a 0x15cc3968e1c856f 0x9d4381800d06aa 0x2be2170c2b70202)) (q (w 0x9c4d687290e5a 0x9d415b810105c2 0xade00689b9001a 0x3002170c00d1371) (w 0x9d418e82e1001a 0x3600682b7135e 0x6a13ac78f09f5 0x1c0c70e42b7865a))) (q (q (w 0xc2e3c6810085c3 0xfb21c4c10d0785 0x9c5d840418082 0xc0c54982e887a3) (w 0x1c9440d88111d2a 0xfb637d82c9022a 0x1e721d2c3a5001d 0xccc1e844fb8526)) (q (w 0x18b431a847a87a3 0xccc351447b88f2 0x2be44844545866e 0x1ca419b89050a8a) (w 0xcdc48945458ca2 0xcdc47e456f8f1a 0x92a2b7c3330ade 0x13f42b7844f066e)))) (q (q (q (w 0x1e3c48b456f8a8a 0x15bc19b88fd0496 0x15162a284fd0666 0x15be3818729030d) (w 0x37b43818843122d 0x1514328878f1212 0xb862b982e08b0f 0x245c17087971211)) (q (w 0x244c32885450b0e 0x1e2c48b42e1866e 0x1cec1708b1e8a8b 0x161e09684bc85c3) (w 0xce22c6c2e110e9 0x335414e8ca901fa 0x3f62bf800d05f2 0x1d5a14ec6970efd))) (q (q (w 0x17922c8c5390dc2 0x1c0c0c340fb81f6 0x165617089b88b27 0x16522c3c5871a59) (w 0x9ac2b7844f0f1a 0xb842c689a30b1a 0x161c0928d2c84d7 0xcd417089a2824b)) (q (w 0x20d22b7c2e111ee 0x10044d5439b8736 0x35f413545879352 0xba135c2e10ade) (w 0x1c24580402f85fe 0x45469a42e18036 0x135471383c485ff 0x13423c43c589b2))))) (q (q (q (q (w 0x3c16d404d888a 0x111619689ae85b7 0x15e025805708f5 0x26bc23dcbb91379) (w 0xcb428b82f31c12 0x7e423d42f38e12 0xcb417984ef088a 0x3f44dc830b05e7)) (q (w 0xbcc196826b028e 0x3f600d832917fe 0x26ba179c01510dd 0x11ee00d832d0e96) (w 0x932179c01905e5 0x61c227424d8406 0x4c38487290656 0x26a423d85d10c62))) (q (q (w 0xb844dc826b1ce6 0x26ac32489b10dfa 0x15be07e801b065a 0x113c42382d5018e) (w 0x1744318878d18a2 0x39cc4d489a308f6 0x3f42c389b904d6 0xcb432489b105c2)) (q (w 0x10d446942d58036 0x6c196847b05aa 0x4142c8844e85ab 0x15bc3e7835d0f1a) (w 0x1ca416a80a1123e 0x11ec2e88709028e 0x9ac73989ab1346 0x192417080fd1372)))) (q (q (q (w 0x355a16ac01b065a 0x268c4dc82d506aa 0x3f600d832d01fa 0x17b401b896d0f7d) (w 0xb5644c8536806f 0xb864dc86411361 0x6c38480fd1c39 0xb5207ec01b0652)) (q (w 0x158c51c42d58c3e 0x17b41cd447b8ab2 0xcb44d5439b8c92 0x15cc500456f8036) (w 0x1a5c5c3458d9406 0x1116222801a8b23 0x3f422285731359 0x268a2cac01b065a))) (q (q (w 0xa422785a19a9e 0x6c196856f0b2a 0x16564178a028adf 0x3f42b7857f0889) (w 0x29a207ec01b0652 0xb6a222ca650f16 0x12b43a54015802a 0x3f600d832d01fa)) (q (w 0xb6e24b85771491 0xb6e16d85831491 0x26aa256c0271759 0x1eac5aa456f8666) (w 0x1ca400985928b47 0x16c600982a48b4f 0xa9a2d9c4911419 0x3417c833303c2)))))) (q (q (q (q (q (w 0x1322dec64f0e52 0x18aa026c009084a 0x13415385c184aa 0xbe46548b010e0e) (w 0x1363278729001a 0x38c45d88595092d 0x348400785bd0b4e 0xb5c2ff84c1009a)) (q (w 0x193c6548b010e0e 0x169c5d88594809b 0x1f2216bc5a7092e 0x2b0c0ab8293007e) (w 0xd94436881d0faa 0x216c2958bef06de 0x45406f84e50a92 0x29745378a4d0e4a))) (q (q (w 0xf3416b403f8592 0x14b6199852c8b7b 0x153c13a85bd13fe 0x169c24b803f05f2) (w 0x9ac07e84270882 0x28022a7c611001a 0x292c3c785590a5a 0x110424b803f0a9e)) (q (w 0x2c04383804d084e 0x3407e82f90c22 0x2c02026c5a704d6 0x1c5a026c04d0da2) (w 0x1c1c16b827104aa 0x13458082558da2 0x51c00682f90672 0xb5e07e82df04d6)))) (q (q (q (w 0x14b619985a71379 0x95402642d785ae 0x26bc026cb010666 0xb5c3c5849084ab) (w 0x3417c833904aa 0x51c02680fd05be 0xe745bc404d84d6 0x299406f80710e52)) (q (w 0x341b5878d14ae 0x169c08086fb04d6 0xad4291425581fa 0x216c5538809155e) (w 0xbda15ac5490592 0x218c42c881d1556 0xad43b185071866 0x13942a48725022a))) (q (q (w 0x9544ff8a0101be 0xb243948b010da2 0x1bec327826b001a 0x3f42d3804d0202) (w 0x1c1c580425587e2 0x1b442e0888685af 0xbc16b8d211602 0x9542208ca9173a)) (q (w 0x193c00682f90e52 0x8146e54255809a 0x26ac42d89ac85af 0x3f4135837105ef) (w 0xfc426385a70202 0xbe40f082a7084e 0x1b443948333001a 0x193c02682551602))))) (q (q (q (q (w 0x95419982d7123e 0x1d74038404d809a 0x20f440b80cb10a6 0x16421b85e70602) (w 0x14a421384b90c56 0x1439486110a56 0x150432782c905f2 0x169c02682db0df6)) (q (w 0x1c9411b80fd08aa 0x166006826b022a 0x6dc11183650f91 0xa4c3fb80cb05d6) (w 0x20743d88e95004a 0x14308805910da 0xb6c37d82c905f2 0x3f422a85a7009a))) (q (q (w 0x3413581150e4a 0x7861e889aa8197 0x9ac308803f04ea 0x15dc2c185890a82) (w 0x11542d3804d05b6 0x294a01fc00d01fa 0x1640658867053e 0xbe4392803f0092)) (q (w 0x160c07e82df001a 0x2ebc52e4059809a 0x13416d85770b12 0x102065c4550b4e) (w 0x367414f81570b76 0xb7c17c80df0a0e 0x2c2c08a87250df6 0x7860f08a4c8083)))) (q (q (q (w 0x206c3e98b9f0082 0x16418185d5102e 0x32c3928115007e 0x3407e82c90c22) (w 0x160c2c4854104d6 0x11542d3804d05b6 0x32c27281e0807f 0x1342c18589007e)) (q (w 0x160c2c481e0807f 0xdac0744041809a 0x26bc53585ed056a 0x34394804104ea) (w 0x16242a0864f04d6 0x11542d3804d05b6 0xfe065803f01fa 0x224033849113f9))) (q (q (w 0xd443b2878b0f1e 0x1c3cd87d90f76 0x4340848111003e 0x56c0aa8b7b031a) (w 0x1ec43e987af1192 0x9fc1b885b91022 0xb2417c80050df6 0x3f406b803f001a)) (q (w 0x1fa2003c26b03be 0x17b46c088350512 0x2a0c1fd89bd12be 0x5546cd8505021a) (w 0x3439487d310c2 0xfc524899d04d6 0x14b4508401f8b4e 0x16dc00f88111d12))))))) (q (q (q (q (q (q (w 0x77c23d800714b6 0xfc2d3800d0592 0x7e07e826b01ae 0x292c020c5730bbd) (w 0x8fc5cc404d949a 0x63c0b6825f069a 0x1ef43eb87f70112 0x36044098c970f3e)) (q (w 0x139c1fd82510cea 0x128428286bd0d82 0x4440e5804d0b7e 0x55c0ad810d0212) (w 0xbe400286110a42 0x2abc1b880d7007e 0x21843d787d31012 0x7c227827f1022))) (q (q (w 0x3407e82c90b4e 0x39045cc404d84d6 0x1f5c0b6825f069a 0x4440a58c97031a) (w 0x35c17c8005021a 0x1ebc4048aaf06e2 0x166164827f1022 0x16418184fb1585)) (q (w 0x1af427384e90046 0x18442df84a10a0a 0x2abc06b82f9000a 0x9fc40888611012) (w 0x9ac00680fd0592 0x21343698d3280b3 0xccc4ff835d020a 0x292c2b989ab0ca2)))) (q (q (q (w 0x35c0268059149a 0x113c13f88110fa6 0x3f416485a7003e 0x295a026c26b001a) (w 0x39cc19989ff0f1a 0x9ac2d3844f007e 0x1ae45e2825080b3 0x1ca43288d330e0a)) (q (w 0x9fc4048aaf007e 0x9ac00680fd0592 0x1642ae80899352 0x7c227803f029e) (w 0x1342a0826b0b4e 0x22601f808880b3 0xd441ac867704a1 0x1f5c4198a45093a))) (q (q (w 0x138c64b879b0a16 0x6440f9884d003a 0x4440a6894d031a 0x224082810d0212) (w 0x157451d8a3d12ee 0xfc17c80050b7e 0x1ebc1b886fb01ae 0x113c13f881110c2)) (q (w 0x3f416485a7003e 0x1342a0826b001a 0x1ca46ae8d32803b 0x2437086d3007e) (w 0x253c0f9884d0a6e 0x341358105021a 0x15bc4ff408992f6 0x292c044815103ba))))) (q (q (q (q (w 0x150402c801d149a 0x9fc40887d3009a 0x34164801f089e 0x3f413580d70b4e) (w 0x7e00981e4803b 0x7c69986511359 0x2972026c01d0e0e 0x74026857f0ada)) (q (w 0x29a42b18006809b 0xfc2d3826b1476 0x158c3394059809a 0x1e01f826b000e) (w 0x1182044c56d1951 0xccc50887d1020a 0x22454186ff137a 0x29242b180fd001a))) (q (q (w 0x9ac2d3803f000e 0x1e00e804d00b2 0xccc00ec5a71761 0x1e2c2d3804d937a) (w 0x7dc48c40598922 0x56c08680671996 0x2261e681cb02aa 0x52200ec0590039)) (q (w 0xccc4d7891f0ae6 0x32e2b98ca880b3 0x3a6492878d126d 0x157420086410711) (w 0x27fc506894711b2 0x46a0a5c9fd140a 0x157441b80df0f9e 0x291453f8a5711d2)))) (q (q (q (w 0x10d40a5836b0f1a 0x9ac00680fd07d2 0x1640748573007e 0x7e00f85a7089e) (w 0x169c074c82f089d 0x7e02c801f1406 0x169c22780590b29 0x1c00e801f0196)) (q (w 0x29a460e8bad000f 0x1eca003c5a7000e 0x5643e087cd0092 0x6da00fc11100c2) (w 0x9fa024c1551016 0x5aa02cc0d71576 0xeac11b87c90076 0xfb4181836f06ca))) (q (q (w 0x2a41e382b508de 0x184457c89ff01be 0xb2417c80050e52 0x454392851f007e) (w 0x1bec006826b000e 0xbca01dc9a301fa 0x14044fe40cb8946 0xc0a0a5c78d007e)) (q (w 0xeac1b78aaf0f92 0x2ac402487cd0752 0x134c0e8841f003e 0x7e4da82c9014e) (w 0x234a0a6c20b0bbd 0x154c3928941003e 0x32c2ed401f822a 0x31c28a851709e2)))))) (q (q (q (q (q (w 0x7e57d814d003e 0x7c2ef83df0539 0xb7c17c83390c22 0x2be43188651028e) (w 0x3f439487070afe 0x1c0a5803f001a 0x6bc73e401f84d6 0x1f3c43383ed1d2a)) (q (w 0x32e19580a9102e 0x144d589b1136a 0x1bec08a872505f2 0x1e3417080cf0aa6) (w 0x18d429785e0819f 0x2411982891b02 0xbc419c848f0736 0x192408782d1006e))) (q (q (w 0x1ca406787050bda 0x3416f814705f2 0x147c01f85a704d6 0x7c0a580fd000e) (w 0xccc504803a806f 0xee32885f10bda 0x282406f84110195 0xbe40028def140a)) (q (w 0x1bec08a87250a3e 0x122065c5530f1a 0xccc06540cf839a 0x1cec00f80370076) (w 0x3401f85a701fa 0x9ac003814b0f1a 0x7e3c5878d00f6 0x7c01bc04d089d)))) (q (q (q (w 0x169c01b401f8b4e 0x7c32889b8806f 0x2a9c1b5881e8077 0x37c05489b91022) (w 0x2a345398af914ae 0x14394803b003a 0x1c08a872505f2 0x1bec00f800d04d6)) (q (w 0x7c52280fd006e 0xe740384007807e 0x1c41e98048801b 0x1c0406f811506d6) (w 0x762a48029042e 0x28e42b98a3b085e 0x240c19089e315f2 0x1c9c196801b066e))) (q (q (w 0x175c12d8dbc803f 0xccc4fe801d1476 0x278c00f8d330d9e 0x1c4818a390642) (w 0xcb400d8af9066e 0x74421401f8e4e 0xcdc199843b183a 0x2bdc080832d0036)) (q (w 0x295a00ec01f0b12 0x162457b801d1bde 0x7c3938af90666 0x37c6e48048803b) (w 0xeac2e68a9e806f 0x101c6618ab117e6 0xdbc1b28dcb0396 0x37c27284a1006e))))) (q (q (q (q (w 0x27fc5048df70a92 0x30745d1801d11fa 0xcdc003873b0592 0xccc196801b15f2) (w 0xc84002843b0e4e 0x34cc3768af70202 0x279a00ec01f0b12 0x27cc4ee89eb07f2)) (q (w 0x27b447d89e513de 0x262421d8321003a 0xcdc57c801f0666 0x373a00ec727000e) (w 0x13f403480290f1a 0x196c5228a430c62 0x6745b8401f8a3e 0x1e34227899101f6))) (q (q (w 0xde2bf8a450ba2 0x1c41ce8d910615 0xdc49480d706d2 0x240c196801b0dfe) (w 0x291400f8a39066e 0xc844f18657147e 0x1dfa00fc01d0cb6 0x15cc393877d1062)) (q (w 0x232c14885c6806f 0x40201dc9690d16 0xdc003803b08e6 0x196c00f8a3b0ae6) (w 0x96c10f403f803a 0x3822026c6cf0bae 0x1e3422789fb06a6 0x7c51d8037007e)))) (q (q (q (w 0x1c9c2e883cd0642 0x10bc00e865b148a 0xf1200ec01d0cb6 0x25c365847d09e6) (w 0x389c176401f8826 0x1cac615403f85e6 0x32e2b885de80d3 0x32a07dc73102e5)) (q (w 0x1dba07ec9a907be 0x37b2087c7710b52 0x1c9c0038573009a 0x20443e381128297) (w 0x2a411c85870806 0xd941b78bef02ba 0x13940f386f901be 0x26944d5835505ee))) (q (q (w 0xb243918455136a 0x44e4d6842d022a 0x53639589d50e89 0x6c089857f0bbd) (w 0x2c7c19489a10aa6 0x1cec1e6851f063a 0x53e0fd80071366 0x7ec0a780411359)) (q (w 0x1046e589a88083 0xdcc749404183f6 0xca407f8137029f 0x13bc05e8209040a) (w 0x21ac24186db0dc2 0x1c0b884d90546 0x176a0a8c57f0e0e 0x49a0acc4d50afe))))))))) (q (q (q (q (q (q (q (q (w 0x1c9c0b94127891e 0x5640a8815d800e 0x38641ce803682a3 0x20242a98aaf135a) (w 0x35c1b8827f0092 0x1c4d98723039a 0x566164810d1352 0x26f40ac8149123d)) (q (w 0xca4330801b0f4a 0x5443938d33163e 0x1c1c18e857f1342 0x1c39d83cd12c6) (w 0x177a020c0411282 0x15cc0a5803707be 0x2684739801b0226 0xf3418e8b1f0652))) (q (q (w 0x10400389b30e76 0x14bc6e540379352 0x3212089c041006e 0x32fc6de414b873a) (w 0x247a0a8c6d30d9e 0x213c3a3825105ae 0x6c164811301fa 0xc7458f83291342)) (q (w 0x11544c489b10cee 0x26e439d83cd006e 0xde39380411356 0x15cc4b4845b1955) (w 0x1c01b89bd06aa 0x15b40fc40378082 0x26bc4dc89ab1af2 0xa46bc4041806e)))) (q (q (q (w 0x10401b89af1372 0xdc5dc89ae81fb 0x1f3c5a683628227 0x25040ea810d0cba) (w 0x1c0401b89af1976 0x26b42bd88f701be 0x6c164804101fa 0x10618e89a10652)) (q (w 0x3f63d387f102c9 0x26bc4dc80411af1 0x342c67c4041806e 0x56639182390bd6) (w 0x38220b5c6331b15 0x19743e78b4d162e 0x32ec4a081d5021a 0xdc4d7831d1342))) (q (q (w 0xcd447b83290036 0x5c201bc113137a 0x13bc2c78127197e 0x1c33080371356) (w 0x1c0c020872b0e8a 0x22aa01bc113137a 0xdc08989bd12c6 0xde08989bd03f2)) (q (w 0x1cc455484c5170d 0x44e39881868083 0x258c013870d135a 0xdc0a289ba82db) (w 0x63615680aa828b 0x365a0c7ccbb03f1 0xdc4dd819184f6 0x26ba0cec145135e))))) (q (q (q (q (w 0x365a0f0c1451c22 0x79e01b89bb1bce 0x30dc37585ed1361 0xb1c36480c705ea) (w 0x333404781a7073e 0xe7455282c3186a 0x1df43bc81770d32 0x13d43a985ab02e6)) (q (w 0x234c26d84d702e2 0x22bc287881d1616 0x23dc188810d116e 0x15c42ba89a900ee) (w 0x1c7c10289630a82 0x44d687310de6 0xdc4dd8145135e 0x7840f389ab0bbe))) (q (q (w 0x26840a289af040a 0x63c6cb4171833a 0x26ec0b881739282 0x1c7c1fe4171806e) (w 0x5dc0c889a082ef 0x247c01b89bb039a 0x63e0a289af02e2 0x1dc47b80a102e6)) (q (w 0x177c06585410aea 0x26ec00086f3135a 0x5c40a289af006e 0x5b60b68d9680ef) (w 0xdc4dd80771356 0x110427c82d480ef 0x18c409a8d750ae2 0x157c4d68731031e)))) (q (q (q (w 0x26ec00086f30142 0xf341f08171006e 0x26bc03b820911ee 0x5b44dd4077828a) (w 0x1de03b89ab006e 0x28638f810d0a1d 0x2f8203bc0771371 0x1ec436386c50be6)) (q (w 0x37c4578b0b116e 0x16142098342826b 0x5b601b85a0828b 0x1c0c3958963030d) (w 0x5c40b689bc82e3 0x9c2d089bc82db 0xde0b68037135a 0xde01b8c251375))) (q (q (w 0xde01b80771345 0x2b3203bc8cb1cf5 0x26ea05ec0bd016e 0xb7c07f416d8cb2) (w 0x40e16f810281ff 0x6a0b8c70f0035 0x1c4c00d41738e2a 0x646189801a831f)) (q (w 0xcfa0cec22b0035 0xb7c19e41e185be 0x7de56e801a83cf 0x6a061c2df0185) (w 0xb7c1cc4217871e 0x216042801a843f 0x6a115caf30035 0x2ce400d42339292)))))) (q (q (q (q (q (w 0x94656a801a847f 0x3c1a12ac46b0035 0x3c3c00d425b85be 0x9ae16f8f0484bf) (w 0x2ea148c2df0701 0xb7c14040bb85be 0xa4e1ea801a8503 0x6a07ac2df01e9)) (q (w 0xb7c142429f8902 0xa9e16f854c850b 0xa1a113c2df044d 0xb7c09b428785be) (w 0x6260c4801a826f 0x51200dc48d0035 0x2dbc583414585be 0x1b245f042b58812))) (q (q (w 0x8e01180210a12 0x38020e0c1c10551 0x14440d342a98592 0x245400e88f6858f) (w 0xc3456942d188aa 0x40216accab12d2 0x40600987270b26 0x85a0f5c73103d5)) (q (w 0x18044558b270522 0x383401f8477084a 0xec01c840d0012 0x25a426284d50916) (w 0x1cc42b881510376 0x32ac34582ab0026 0x105c400865e807f 0x1d40468477015e)))) (q (q (q (w 0xd6c1df8b5d041a 0x6ec01f832718ae 0x135423684c515a6 0x25a401d81511c66) (w 0x1cc434582ab03d6 0x4c02e8cab0ae2 0xee0808a9d0b3e 0xb74372816d1719)) (q (w 0x1d6420987110a32 0x1d6241857d0076 0x23601d8759045d 0x1df41b880d70295) (w 0x27d4366817314ce 0xb4c234851709da 0x14542ed875309e2 0x15f40a48939117e))) (q (q (w 0x2bec4ae82410906 0xb4454086f7011a 0xee03a857d0076 0x120c0ae824105e5) (w 0x135443b403b8076 0x115400e803680eb 0x110437284ec811b 0x76440340af84e2)) (q (w 0x13bc6508b47016e 0x4062b481e30e62 0x266454e80950ee1 0x13bc2b58cbe8297) (w 0x4dc01683f482a3 0x10cc27983c508ea 0x25c3658413003e 0xa8c3678c30803f))))) (q (q (q (q (w 0x1b3c3a1417389de 0x3cc08c8c310377 0x15c42778cfd08aa 0x5c0b983ac8233) (w 0x8342ef41198232 0x37ac74885db09ba 0x12f408c85711152 0x11fc2b884ef19fa)) (q (w 0x110c6948d828233 0x17740fd81e682e7 0x2dc25e8e91027a 0xa7c09884830232) (w 0x13bc15186cd02e6 0x78c2b884d9081e 0x1d0c3d4800e8263 0x9dc60b80f5036a))) (q (q (w 0x5ce09884ef0ae2 0x14dc00b82b10031 0x1d0c07a80ff15a6 0x13bc2b886cd0dae) (w 0x5cc2ef40178262 0x286c03c853a81ff 0x15c413b81d9027a 0x4c408c84ef0e62)) (q (w 0x6400b8a1a80f3 0x4404280b715a6 0x12f200bc1310ae2 0x13bc2b886cd0e86) (w 0x21600b80790a1a 0x3fc28682510979 0x15c400b8079010a 0x1e60ec84bc802f)))) (q (q (q (w 0x39c74884ef0ae2 0xfcc0968b2c810b 0x1ed404286cd0a26 0x15c40a38e9101ce) (w 0x1cc403c408589de 0x21400b8deb01d6 0x12f200bc4ef0ae2 0x1b340ec8515082a)) (q (w 0x15c427780170a2e 0x286c05f85aa80f3 0x1b3c13b80790032 0x4c400b85170d9a) (w 0x283200bc4ef0ae2 0xb24181401981e6 0x8bc1868caa80f3 0x1c507871f13ba))) (q (q (w 0x384c12c8c38810b 0x27f42b3874d1de2 0x333a05bc007141e 0x2c62073ca05174e) (w 0x3ae0038a0f0e3e 0x3aa079c007045d 0x2fdc05786bd016e 0x1c507871f13ba)) (q (w 0x380449240b781e6 0x19d43b8835f0726 0x217c3d8888b0bf2 0x28145d380b710c6) (w 0x384778829304b2 0x1afc4b780f30e9a 0x19144ee86bb0d62 0x1c7c5fb80af13fa))))))) (q (q (q (q (q (q (w 0x2be0038a0f141a 0x2bc4ff8085182d 0x328411740858e6a 0x1c39a8c17064e) (w 0x4f45eb83a4815f 0x341a05bc00b01f2 0x121438888d9049a 0x2fc1eb850f0a2a)) (q (w 0x7cc4038947017a 0x28443f08925016e 0x2774561839d1956 0x22dc40e87b1015e) (w 0x25bc50686450e7e 0x13bc0ec889b010a 0x1cd460b81050ad2 0x27f42b381470dea))) (q (q (w 0x2be0038a0f002e 0x2de0038123141d 0x76400d80af1345 0x6e39a84ef0ad2) (w 0xdf2057c0851345 0x1c50780af1b8e 0x41400d89ff01be 0x283c09187350a72)) (q (w 0x1b942d240bd800e 0x147c4fe844109da 0x1492075c2f90c22 0x22c0568e370ea6) (w 0x4ec0e581cd124a 0x12dc17c89970272 0x37c0c8408b8266 0x143c46c808b1c76)))) (q (q (q (w 0x27fc2af86f30e6a 0x4140038a0f0036 0x22e05782f9132e 0x18bc50885e701cd) (w 0x22bc34b885d1112 0x2fdc14c83910116 0x1bcc39a86111346 0x191422a801b13fe)) (q (w 0x28340038a0f01d6 0x22e05782f9064e 0x14c407580bd0321 0x22e4d1808b0a66) (w 0xfd41148c4d11b5 0x17b436a82d903ea 0x2be26682bc815b 0x2b443982591d15))) (q (q (w 0x2b60038a0f12de 0x13a427383ff015d 0x281461c849f0612 0x32f4213844b015a) (w 0x115439a8a0913f2 0x22bc4448b0b01be 0x21471588b51096 0x27fc2af86450322)) (q (w 0x2b60038a0f0036 0x284429f86210d15 0x281461c832b09c6 0x22bc58580ad0c9a) (w 0x2140c88e2b01be 0x191404589a317ee 0x1cd417c80eb08aa 0x6c4ff855f0de6))))) (q (q (q (q (w 0x2165068007141e 0x10e41c683ff04cd 0x27f45048a051872 0xfbc03e844c8117) (w 0x139c27484cd099e 0x100c07e825e80fb 0x13a403e845f07f6 0x424012407d8be2)) (q (w 0x5943f587f50f36 0xfec201825f0592 0x27e44d1807d0a12 0x207437986111412) (w 0x212c4578b0b0f62 0x1f542b38503116a 0x191438f8391116e 0x22c2f88007141e))) (q (q (w 0x22dc3ea85670a06 0x212c45788891616 0x191438f8391116a 0x1f64fe8007141e) (w 0x2e9c045c25f1345 0x2b606f844107f6 0x284466080910311 0x93c24488390b32)) (q (w 0x236426684cf0406 0x1e840568c5108be 0x111c50489f90126 0x22bc58586f30ace) (w 0x1c7c1c888b51096 0x37c06389fd0c8a 0x36449280cd01ba 0x28340038a0f00fa)))) (q (q (q (w 0x27fc4ee84270882 0xfec04540918036 0x1841848463140a 0x212c03e80df0122) (w 0x159c4ff8391116a 0x109c4ee871f0036 0x1c5078a0d0c8a 0x331200dc44113fa)) (q (w 0x1f613488eb193e 0x185a045cb5102a9 0x2463808b4d1616 0x21844648d5b0a0d) (w 0xbba049c8110f62 0x2eb453340ad87de 0x10fc0238160815f 0x4c037858508ee))) (q (q (w 0x8ba023c4130af2 0x228c53b40bd879a 0x16146b8822f0f0a 0x2f44dd84550032) (w 0x5411982870d02 0x1fc23e8655008e 0x1b942c284130e22 0x15e4009806f09e2)) (q (w 0x51432a89ba808f 0x8a4252868c80ff 0x104c388833b1626 0x1fe03f80470dca) (w 0x4c1e280ed1379 0x1fc023857909e2 0x129425f801480ff 0x1c4432c8b1308f2)))))) (q (q (q (q (q (w 0x13c437285850826 0x11c2bc801300de 0x1fc27781f8802b 0x560648233002a) (w 0x11e2fa82ff13cd 0x299a037c1150091 0x35c037407f804e 0x2062037c1df06e2)) (q (w 0x33653380c98f16 0x299a06cc0c91531 0x261206ec0d90a7a 0x15f42098515005a) (w 0x2202016c0dd14ea 0x19646ff8b8d0d3a 0x25c03a80a70102 0xa8c008800b002e))) (q (q (w 0x13cc6c78711002a 0x29d42be8413005a 0x564c0861101ba 0x363c00a8c591511) (w 0x15f401684f30546 0x104c38880dd14ea 0x1d40b6847c802b 0x104c53a857d012e)) (q (w 0x2a746dd8015802a 0x5429e80cc805b 0x1d42ed40159532 0x25e06f811a8103) (w 0x1a2066c575025d 0x1a6395857307b6 0x14d42ed843d0d41 0x124c03440dd8dc2)))) (q (q (q (w 0x1145614069800e 0x1f743b840459732 0xad2073c68b1956 0xb8c18f40e581ca) (w 0x1c0c16540eb9616 0x15c401c808081db 0x1cec13d81e081e7 0x2fa459e869481ff)) (q (w 0x73440e81628233 0x4640bb89a7116e 0x46e164810d17d2 0x157c379863902ed) (w 0x26ac46b8b708247 0x742c4803900ea 0x53c1fb412d88aa 0xa8c09b86db09e6))) (q (q (w 0x186445f8ddd0906 0x8ac1528c5f0072 0x26645b8857d1bce 0xe001874d00ba) (w 0xc09680291759 0xa41924003828e 0x3cc0698002825b 0x162c10482488007)) (q (w 0x2d8c1d0412f920a 0x4b40978027120e 0xb44097c3cd0ba2 0x82419a823c8263) (w 0x1744079812f0262 0x1a9a001c00308aa 0x1f0a097c029025a 0xae401b400b8016))))) (q (q (q (q (w 0xc0c11b82af0263 0x2ac43e6839d155e 0x36c401a827302aa 0x1dbc10786830ea2) (w 0xb2400182f90ee2 0x11c1f180130e1a 0x11e0fd81cb05f2 0x3284099c0f50a6d)) (q (w 0x130c26084bf008e 0x177c102813f0bb6 0x1b843cc4047818e 0xc02380d5026f) (w 0x11e2ef870d0916 0x177c02381370a2d 0x15a403f40478e1a 0x15a406980470afe))) (q (q (w 0x361c5334047808e 0x12fc099407f948e 0x15a40a485db0a2e 0x9c4838ca109de) (w 0x11e386813f008e 0x177c10484570495 0xcc401b40d5808e 0x4de35280d28267)) (q (w 0x19d41b38e0704b5 0x100445980e5008a 0x2434489890b073a 0x12c442e88ab1956) (w 0xc48186f50e3e 0x92c48288f5121e 0x11c06a8541026e 0x2c2c45b87b1103a)))) (q (q (q (w 0xaa2022c8af1112 0x1004477825b034a 0x1c7c022839081ab 0x4dc48280031206) (w 0x19144894045808e 0xc09b8903008a 0xccc01b404595fe 0x11c256805c8273)) (q (w 0x114c1db809e8277 0x4e44cc88aa813f 0x4e4540413b8276 0xffc54c413b8276) (w 0x394284850307de 0x2d3458588890fa6 0x1bfc25888171036 0x39620080df1522))) (q (q (w 0x11c02e8cbb12b9 0x1c8c0728ccc827b 0x21746558a89073a 0x2964523828d027a) (w 0x11c164800300ba 0x17609c813b008a 0x34a072c01d1351 0x164209dc05d1976)) (q (w 0x4ec4a7413d8e6a 0xe2c776413b808e 0x46c0638e79040a 0xf343ac86430276) (w 0x1142b386f50e3e 0x4ee0238a5300ba 0x4ec527870b1b11 0x64c08d413f808e)))))))) (q (q (q (q (q (w 0xf343ac813f1cf2 0x1142b386f50e3e 0x4fe0238a5300ba 0x24aa0a2c1fb079d) (w 0x55c0418105013e 0x25ec0a2820711be 0x2ca41c2408383f6 0x9b41db829b03c2)) (q (w 0x381c22985e10d06 0x1f540418e79013f 0x295c322889d116e 0x293c09f894f03f6) (w 0xc17c897b0276 0x1c7c39d8147008e 0x20e02e80450ace 0x4b409dc0131155))) (q (q (w 0xd9a09fc05d0106 0x2c2c44485f90a06 0x22bc09a82250faa 0x10041888119116e) (w 0x1c7c4ac8955144e 0x53e06f85670dea 0x3ac67b8cef0159 0x2c2c2008135044a)) (q (w 0x53a056c8af1112 0x12c4022813f1976 0x174041812d0006 0xc09d8a2e81d7) (w 0x4ee02e8083025a 0x5dc47381cb079d 0x3ac09d811b0142 0x1d642b3808301be)))) (q (q (q (w 0x1bd438f8045079a 0x1674094408380ba 0x33442fc84ff032e 0x19d451f8135044a) (w 0x58c703809f0222 0x12c42e882f91252 0x269c4bb873b028e 0x22dc40e81190592)) (q (w 0xc4445788891616 0x157c08d894d03f6 0x17437a871f1486 0x1140238a3901be) (w 0xc0418759079a 0x76c0a288dc813f 0x290c2af811b129a 0x11406f86f50e3e))) (q (q (w 0x11c51c8759079a 0x27c041800300ba 0x183c7538cd081d7 0xf40118109192e) (w 0x27c07585ad0646 0x22bc13c87b11616 0xc444d38119116e 0x12c416482f9000a)) (q (w 0x157c52186f50e3e 0x20c51c80df00ba 0x8e02280470006 0x8c01ec8ab145d) (w 0x20c51c8977025a 0x8e001804700ba 0xa451d89770079 0x1c0c6f6403d8006))))) (q (q (q (q (w 0xf452340458c62 0xc0148a3b008a 0xe44028a2e807b 0x9c51d84ef0ad2) (w 0x1c00e81ce808b 0x28e200ec045148e 0x8c001801d007a 0xf638585b0803b)) (q (w 0x1160018a2f02be 0x11e45f80071d95 0x2a6431d803d1511 0x73a01ec01d008a) (w 0x2a0202ec0070666 0x17454c803d0c82 0x76022801d0006 0x32aa01ec027015d))) (q (q (w 0x156c1d74045954a 0x1b6451c405d8e76 0x2e443d405d80ba 0x100409a85f88107) (w 0x22bc444894d12aa 0xe41408c80813f 0x34c01184ef0ad2 0xa0408f403d807a)) (q (w 0xc01e85690072 0x344022403d8046 0x2a02075c0130173 0x43448083c30802) (w 0x23ac5788a590a82 0xe43a78a471532 0x82c07582f300d2 0x8c00183cd0ba2)))) (q (q (w 0x3462034c013003a 0x55455887cf0d76 0x1cc156807c8213 0x3bb40ba81030012) (w 0x29c08481cd1272 0x19d4270840103c2 0x2540688a81008e 0x17841ce86110296)) (q (w 0x1a2c4b480451202 0x1d6417c874d1956 0x8c0348013003a 0x1c040018a471cea) (w 0x43401e8a5901be 0x4792ba 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,123703179010133),(1,139103322054849),(2,1491011),(3,2040039),(5,819742003801809029),(6,472928157065787804300762882068),(7,119860593524869),(9,163),(10,1117018615965098104),(11,123709488275657),(12,7516782656),(13,571996308160195283480757141529),(14,9335065917323110441013),(15,38552257106700104078636090344997060661),(17,9335065925025597415477),(18,767611684758568444479169282054),(19,2072663),(20,16979255381),(22,9298276031765579112568),(23,70125999554385140944257157),(24,527419282152768146927441199217),(25,116561655931021),(26,1117010368754556953),(27,168),(28,139103322202328),(29,8301994210401048494200),(30,76472860084831298301386805),(31,626467181415033483927408263320),(32,1139529467410661583),(34,1139528916178141346),(35,344406965955933590792014331792423930732569),(36,2535519096039289704697708442468372),(38,9076901592632139636936),(41,123709353992393),(42,126457260597391),(43,574474001738252496559116836999),(44,309511608144956658305802092552),(45,864791192402796598),(46,954873082366861401),(52,42041399441237083188749737932070756377),(54,8744783623816507539616),(55,309514329519489523862856769561),(56,287228385538451353318900047892),(58,123709689569481),(59,8302007728900203356313),(60,11437512780696078565398),(61,136904230830144),(62,5030515478852723785504544193970192),(63,6937198167393267421107041015103510),(64,123709689626825),(65,76472860080334848989798484),(66,69823768085957489419878425),(67,31133086873891925379137543),(68,5679552582540143070730149832106004),(69,2352977409606350870395089460576276),(70,16711950537),(72,126033911292098154500366356),(73,6267574087601021185992142692515860),(74,1139537712271302818),(75,693273021504119766826459799569),(77,2109588500407897883215809248149521),(78,74357424381469331744735432),(79,4204000840675559160633169227215303685108383769),(80,2454458795566284595251736874262545),(81,37782178881774034973245469),(84,583944150102290214421471279212986682753044),(86,34437925914405162713936236810968973334200149286918),(87,117660697165910),(88,554659404659050867546205044872),(90,130869245464505973024653331),(91,1040437074085879872),(92,1139528916983619746),(93,41543364945224170678500901443360702517),(94,16913465409),(96,136353804714104),(97,100067571884085),(98,8523265057399155974279),(100,1116958685869645911),(101,123709488177312),(102,1013428127752708249),(103,20770972434753861260879126160298131476),(104,139101979812013),(105,139102583791737),(106,2182528096534780073131237006968607509291095079926330990616),(108,136347495702615),(110,621520257145682901377421598920),(112,16980435119),(114,136904298790984),(115,1139540462526546077),(116,1135044010328195137),(117,139102650998977),(118,16980582562),(119,881489779465779627476426317892),(120,136904230830134),(121,139103322169545),(122,5756068781163868618805),(123,54504960150234700260387877024921362500),(125,15436832983),(126,51177306289149382257757807293560307716),(127,76472859994745561859170357),(128,1139534415213011106),(129,7822104116319625445429),(131,84628054382804577703632915),(133,419246653542222150748269365000684769017862),(135,1139548158369956012),(137,139104597237922),(139,257522661258232982507327111193),(141,11327987045031561861593392513354495064356214218772),(142,9335160505567052087458),(144,15033376833),(145,2454451367623706666524550252142612),(146,8523368657781697749124),(147,139104597344475),(148,1032478869355378396349382189109),(149,12953575596),(150,1139528366421909589),(151,1139528366422171733),(152,12953460911),(153,1581209),(154,933441852196633759156661559321),(155,1139534413736124537),(156,2040001),(158,139103724822735),(160,909375),(164,123709555220637),(166,1121523865061351574),(168,118211795869897),(172,2292169807874265781643837184401433),(174,2040027),(175,126457259958377),(177,421970740409485156754903997205410333556758),(180,129660504112334830194294803),(181,13134644792563942072388),(183,123709488275616),(184,16980549684),(186,137453651599507),(187,2454458795566284514174299197874196),(191,972895730905170070),(192,138554371571901),(195,139104731693218),(197,69291140987440520543042371315313319961),(198,591788537418144567137638875270),(199,16443547700),(202,864777999537676313),(204,137453383458975),(206,125905424130100),(209,6936754982421794078865),(212,75566940564456010818404530),(215,84628312650749450949697556),(219,11363757332347545362452),(221,1130522268021702789),(224,927846536733384838),(225,12953264180),(226,139104731439266),(235,1008889885388103765),(240,1116992774421545013),(241,123709488275606),(242,136903627808930),(244,981897982156128310),(251,134698496884788),(254,58336611337101117405700117),(264,8523364151435908554902),(265,123709487841433),(266,54503337832321738435542790969139322888),(267,1139514621251829812),(268,16913006713),(269,14362288214),(270,36573843357952170841579545),(271,1135011021691519029),(275,9297843628468399939605),(277,16980123700),(279,16913465536),(280,138550679707702),(282,56494542842844045061542538519756570630),(285,2393579375478051402244477753171975),(287,139104999710772),(289,933438225492912351417513467929),(297,120411020517526),(298,64383048432322898945949748),(299,123155570753600),(304,9150598490336890331256),(305,307041168638452088749129302044),(306,344396994291511359815161997369650767364104),(309,684608721716158485),(311,12953395252),(313,102266259734690),(314,309514329519489540355665600537),(317,139103321989303),(318,1121531562716471497),(319,11363757328498918924313),(322,851272699623800885),(325,139104731570338),(326,1117002664724045849),(329,1139548156356476980),(331,170159794741748499914795756004939950899208),(334,15503843518),(335,972894631594852404),(336,1035937878343753792),(338,1139544861647052962),(339,4949442797771027097356962188263477),(340,93091568137790504435097629),(342,131402243891334),(345,109959552376904),(347,16711491636),(353,869296994543485073),(355,65592084914381524420501644),(357,139104933019810),(358,103366958002694579468787734),(359,136352327729249),(362,9335088452920816509111),(370,11363757328497979400217),(371,130307229065376),(377,14631420108),(381,8376907544552654404374835960995895),(382,1396149973036613654),(386,693273021577825671729526317081),(387,15089733919008555704326),(391,107598382910852910686052425),(392,13872496543862660702233),(394,10330613570575056158737),(395,2454463747326441687233242046128153),(397,84629271867924987003453448),(403,118209782145156),(405,69288544868725441439903952752473612308),(407,1139537713613512866),(416,1026935627428962436),(418,9298113859841822761049),(419,126458199482487),(421,164713947602420693330721183433015284629521),(423,2454463750954141532807764686045201),(427,16510574782),(430,84628054292730935486103572),(432,900819989153259574),(442,812122821726039217393512292420),(445,15503941822),(447,9003056068993060839629),(449,886458763716739102561779728391),(454,812122821652252239999162458182),(456,13872496543862660702281),(458,9003024536098215444676),(459,16913375373),(464,123709353959584),(465,124824837894019089818902550),(467,12839492374438441771036),(473,1121520016568869021),(478,900805695502098460),(485,8560320689428623818916),(498,123155570958432),(501,12819292332),(502,71116233338163040485664876147972972564),(507,950348591616016516),(514,1761971230809436281661962411121765044579385364),(517,120410818732189),(525,75264635255014367694176388),(526,1031444175261311109),(528,1139547610023682263),(529,11400231966485950660616),(532,1135017065582633065),(536,108202919607636518232317959),(538,123709554925713),(541,1121523865665331401),(546,138552827191382),(548,138003206561927),(551,138555176222816),(552,1035941177416278150),(556,1013428677844263072),(563,812120101089506725772176596997),(567,160630891486083492514140404995917533618196),(568,609138438975003871660595593416),(579,5030641767779895421698669698121861),(580,15053020595190753755202),(586,986377388634980484),(587,138552828133500),(589,1031444175731146949),(592,37782178872765186451062813),(599,118211594076231),(601,59489605733910268203474826212166672452),(602,255041944922882352690147565590),(605,1098998719897043013),(606,9798992004),(612,14647043593583743614985),(616,84628386424209449347653654),(630,1013428127752855750),(641,84628054328774026156212231),(642,12544200349672429617172),(650,118761551593620),(654,1130537661385842836),(659,12617996333166656798742),(667,118761685827734),(673,139103255052384),(674,1134990676565172248),(675,66196621629185579803713668),(683,864774699728379928),(710,9187455935386055524416),(711,1139528917520589001),(714,123158188236896),(717,1108009217821417670),(721,2109620689267213655194331299217428),(728,139104597369025),(729,16711024704),(737,9334975841486903722141),(738,1126013170231779475),(739,1076479072627450006),(759,15436906723),(778,6715263401312416636937),(785,1099005867796832419),(822,74961702814827057358504081),(828,120410953269398),(836,138554371768524),(837,16980492503),(842,11363739315200122454036),(847,131407076245678),(850,123709488111769),(854,9335115469570778382486),(857,139102583947348),(865,139104663568484),(876,900803496478711893),(883,16711024664),(929,1098997070630109317),(941,16643792961),(943,307041168638461097597651427356),(952,16980476092),(954,2454389457624683023001919437324308),(959,1949886),(975,1769950938648330244),(979,1823994134176776196),(982,12952928310),(984,3547445),(987,1031443076219510932),(994,1044962122311327951),(996,32040297616812779986280454),(1001,3514649),(1002,3547417),(1005,84628054391823321830498329),(1007,139104663568468),(1008,93091900341310668878880793),(1009,3383583),(1010,2393557084698662332589892580884502),(1011,136352394838070),(1015,1117009262330716185),(1021,299612924825390811113144623135),(1022,8043748802220925706402),(1023,1783483730447679532),(1025,9150485859658302169097),(1036,136347764326487),(1038,3547447),(1042,1139528917520556180),(1047,123153691705409),(1051,126034243319974085320417305),(1060,3481929),(1061,3514697),(1069,26297272838395678129823769),(1070,16980435151),(1072,3514709),(1074,1032477054859785773840901513245),(1090,7637744768020833730696),(1092,3416421),(1093,3481957),(1094,9335065929974206136480),(1096,3383655),(1098,62569032400989367489888392),(1099,75566940559930967157104790),(1101,1040450275608510671),(1102,113643491687322915667615769),(1109,1139536614236102818),(1116,1008926177124515936),(1119,1117012568181407864),(1120,8080529676185585819790),(1123,842261101920100502),(1125,118761685917903),(1171,14027448510),(1200,123709488226505),(1204,139103657713870),(1209,1139548161054638284),(1210,1022571721747150195846537592854),(1235,299617156656059775173943246868),(1263,8744783615018199654548),(1277,9335160492370966266014),(1289,9335079425376905306260),(1303,125357748330601),(1307,1135032458745421929),(1355,66524815999006),(1362,106115691282594),(1363,11363577188362450542617),(1365,3383639),(1367,3383607),(1368,2393542229418190921537392270819348),(1369,2393542236369772647757286555721750),(1371,28317910111547137574119073653030055515311594217494),(1372,1949907),(1377,11437512784544503603222),(1379,16980582636),(1380,16980476117),(1381,287233222348656069942127542292),(1382,118761685926038),(1389,10268639296),(1392,9297884160865784561694),(1396,16980541628),(1400,9150310206077084893214),(1403,139104932921560),(1405,123709555220639),(1413,3416405),(1414,1049444274347475008),(1418,9150233644879191466009),(1423,8053587992),(1427,139104597409980),(1428,869296994543542434),(1432,262470492037476332793191841836),(1439,1013416029701980302),(1443,1139529467276443796),(1444,1117018059967373385),(1446,3416373),(1449,2793781),(1451,2924885),(1462,139102919516314),(1466,123155570950240),(1467,1139537714687254690),(1475,16980558062),(1479,11363716799950899028004),(1486,1040455223679312073),(1487,3514711),(1489,126456051982423),(1490,1008911878036791392),(1492,1121531562716602584),(1493,136901411995702),(1494,136903560536150),(1496,16913006689),(1501,136904768676053),(1502,138000387637410),(1504,1026943868463816800),(1509,8412616117598292582454),(1512,11363577185613537116185),(1518,73753035317191154129543332),(1521,2695449),(1524,13872496536165005320245),(1529,2352987321590326626475598363672596),(1537,963875880957648982),(1543,6247586337046934165909168399491122),(1551,113260906135695),(1552,12618036865012607426579),(1553,812122821762932697843678453768),(1556,118211594469526),(1560,137453383458999),(1561,2393611563733162676467502080507924),(1562,869298643609600157),(1563,102762421305909871135760404),(1565,17281748995341499459303909360840900616),(1572,963880278937100359),(1576,812122821762932697843544301585),(1578,819742001116930071),(1579,16980123831),(1583,1139516821281816738),(1587,16779231295),(1588,93700975500120999026139158),(1591,9297978755151536250903),(1592,1139540463466348708),(1596,16443252911),(1598,138553766912117),(1606,102762421323924269040902169),(1607,227807566732794247322431307796),(1608,227807566732794247322431291400),(1609,2353014557480190524965911041089556),(1610,16980558014),(1613,1126020317795573917),(1616,1139534415213011077),(1617,8412584580857035210768),(1619,1139536056761712694),(1621,16980304062),(1622,93091900179186579986096153),(1624,106115690315806),(1625,1116998823278739486),(1626,19275672138467954986321925487148081172),(1629,139102650900639),(1633,28412966877248818111520788),(1641,9150553421901131186296),(1681,16912228417),(1682,131407076245695),(1688,53198639737299335484866695),(1689,136905574121688),(1692,1067478469435760772),(1695,3456759802610970293228846808983953707041439748),(1697,103366958002694580072947734),(1699,1076486768202145926),(1712,9076811512392851906713),(1716,1076488417872240814),(1717,108203214796074095909396553),(1718,102763085514801162939441172),(1720,16912425057),(1730,103366958029716727928627222),(1732,139104597057693),(1740,1135043453593198689),(1743,138555109081185),(1746,3088695),(1749,139104060170427),(1752,136353804632183),(1758,137455464136910),(1762,137455665463502),(1769,1139534415213011140),(1779,139102516682909),(1781,972894630990553221),(1785,9076811512392851857431),(1800,123709018349725),(1804,93696104730988573517668377),(1808,1396180210076278806),(1813,13872496543862660726837),(1815,84628054238688839737745430),(1816,120411020517574),(1817,16040902799),(1821,2454463750953809558968432324689940),(1846,136904768659657),(1847,15906668685),(1848,711654505246302225),(1850,1117009261793714201),(1852,954848886466486293),(1866,11437373172956055117849),(1867,84628054139606348796665864),(1868,84628054139606348930883592),(1884,695755551375809803273168797718),(1898,138548666638360),(1918,105563317805080),(1926,137454457053343)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722931 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2400584510d59 0x17942518c71050a 0xbcc330888d0d02 0x15cc21083330e8a) (w 0x11c00387030e56 0x1a4011800305f2 0x1cc24a4047807a 0x6fc29f80ab009e)) (q (w 0x13d4737806d037a 0x5e4009817b0586 0x2c7c65d8046809f 0xaa44774047879a) (w 0x30da034c35f0716 0x1b1410289df018e 0x242c20080d50bf2 0x1dc433a868100db))) (q (q (w 0x240c45788891616 0x22dc3d8890500d2 0xc01e805d0e7e 0x29e37a801d0e3e) (w 0x43c33a868300d9 0x29c179874f0ee2 0x8c481890500d2 0x222458588b70f62)) (q (w 0xf402e873f115e 0x7437a871f0006 0x328c02780fe80d3 0x46c628895511ca) (w 0x1a0c3668a7b14fe 0x2db43a7810f0ede 0x19d42fc80eb05e6 0x1d6428486c50ee2)))) (q (q (q (w 0x22245858023079a 0xd7c45a884b115e 0x1a406f87b1154e 0xf402e873f116e) (w 0x7437a871f0006 0x13c0f0406d808e 0x25540fd85e109c2 0x1a0c3668a7b0236)) (q (w 0x1d3c3b8810f0ede 0x1d6417c82f316da 0x37c39d8023079a 0x1ec40348aa706be) (w 0xf402e873f116e 0x7437a871f0006 0x29e00980b9008e 0x138206ac2e70ee1))) (q (q (w 0x1dc42f086cd009e 0x3541798b6d024e 0x290c08d404f83f6 0x22242fc809f0802) (w 0x4d42f880df115e 0x27e37a871f0e7e 0x17dc08d806d1299 0xdc027809f0cca)) (q (w 0x2a9c1af80a70be2 0xf343ac80df17a2 0x1cfc45b87b10046 0x1c7c001803d00ba) (w 0x11c034801d0dea 0xc05c80828007 0xf40098023008e 0xa409680ae8007))))) (q (q (q (q (w 0xf400186b30006 0x177c2c08a588007 0x1a940978209066a 0xda001c003026e) (w 0xe001801d84de 0x8e36c828d1229 0x25344ad834f11a1 0x2b2014c71f02ee)) (q (w 0x100441b8bd10966 0x22d442587b1115e 0x17a445b881d0706 0xf645688910592) (w 0xda023c229006d 0x2ae4566404f848e 0x3492034c573061a 0x15cc034830d0b8e))) (q (q (w 0x18dc1874069800e 0x1c2c1528a0c80db 0x6e00d8a028107 0xda04fc44109d9) (w 0xadc01b40a78642 0x1c0c4bf82ca815b 0x2e65d68c02815f 0x22e38080df0115)) (q (w 0xda06ac73106ad 0x67401b40eb8cae 0x426122803681ff 0xda087c78b0031) (w 0x5454041199652 0x46e19b8036802b 0x242208fc65b006d 0xc6401b41278266)))) (q (q (q (w 0x1de2ba8076825b 0x4be31d86451511 0x4d64ae81d31229 0x4de49c81dd1229) (w 0x4ee70c8da51139 0xda09fc1fb0bc1 0x1440e0414584ba 0x2be01380ae828f)) (q (w 0x70a064c7910191 0x1c7c561414b83fa 0x1e638f8078829f 0xaa20b0c0071b89) (w 0x4c09241658e02 0x5b63808864824b 0x9d208ec7310239 0x7b401841738a92))) (q (q (w 0x136398804c8063 0x35204bc55d012d 0x1c8c11d40d5954a 0x5ee37e832a82f3) (w 0x2820c4c70d0b61 0x15741a540a18ace 0x64e06f846e8323 0x37200fc57d003d)) (q (w 0x1bd420240dd8dae 0x67615f8036832f 0xda0d2c2c1006d 0x193401b41b5858a) (w 0x6fe3298036837b 0xda0e0c2bb006d 0x1ac01b407380e6 0xde116803680d7)))))) (q (q (q (q (q (w 0x182a0c5c55d0315 0xbaa0c7c18f01fe 0x8606d81570042 0x36e0038139140d) (w 0x70e7108d6d0601 0x29220e7c4ef0729 0x73c51d80270566 0x7662be84190e22)) (q (w 0x38444ad87db0779 0x76e40887d3027e 0x77634a812d06c1 0x60c1fb80c506c1) (w 0xddc37484f3171e 0x67c0d3851b06be 0x24dc10281dd018e 0x1e2405b81db05ca))) (q (q (w 0x1bbc1cb8221006e 0x1814305837f031e 0x244c01385ed1536 0x18f43228a65150e) (w 0x10640e7848f03b2 0x188c2be85810a82 0x30d201bc7110c62 0x8140d384710d32)) (q (w 0x35c28d89390db6 0x73c311848b018e 0x1a041cb8581122a 0x17b430580ff0c0a) (w 0xdc31884190e22 0x2ca05bc57f0afa 0x72c02f8803036a 0x20443e9815502ae)))) (q (q (q (w 0x2dc164811505d6 0x299c2a0812d13ea 0xdfc2c08915039e 0x3fc37d8221072e) (w 0x1a0454e857d0c16 0x1c4431885ed0c0a 0x8bc01b857f0832 0x18c42f686050d02)) (q (w 0x2de2bf84190e22 0x291c05b812f1531 0xde2bf857d006e 0x291c47588031845) (w 0x3061e680c0816f 0x3162e88ae10bc1 0x29ca07fc12d13d1 0x63e2b281838f0a))) (q (q (w 0x67e6f585471c61 0x22e40c7858f14ed 0x297451e8151033e 0x157c2aa8567149a) (w 0x95a0c7c5411306 0x67e2a18a770f12 0x63e0c783e51211 0x2abc63441cf96ea)) (q (w 0x1b3c5268cad1012 0x27a439187451776 0x4e405380ad1406 0x150408f8af714ee) (w 0x29d40038a6d0e4e 0x4140e78909031e 0x1ff40bf88b883b3 0x5320bfc2531306))))) (q (q (q (q (w 0x29d42a081d9023e 0x4e42ca414d831e 0x180469c41d994ea 0x2d1c56380f90a26) (w 0x13bc0ec844f15ee 0x28f42ae8a4d0e0e 0x15040e78909029a 0x9f207cc18f14ea)) (q (w 0x28f20a6c727023e 0x293448485531cda 0x29d407c8a5d03ae 0x154c51e811f031e) (w 0x29d407c8a5d1212 0x63c53a811b031e 0x3b40908a7481f3 0x95c4c1882f14ee))) (q (q (w 0x163c07d88b8831f 0x280c3c28a770312 0x103c14f41cf82a2 0x5442778e311172) (w 0x544221825482a3 0x29d20a8c4ef1306 0x28f45018139039e 0x4e453a856714e6)) (q (w 0x73e501818f1212 0x159c53a898303c9 0x75e0c78909147a 0x7660eb811f1775) (w 0x76453a8789039d 0x7663a180f4839f 0x1c342c7817f104a 0x3e42a081cf14ee)))) (q (q (q (w 0x5440eb84ef031e 0x1d1207cc1d70a82 0x1c1c3938151823e 0x154c53a8a3d02ff) (w 0x150407c8a5d0aaa 0x28f207cc18f1212 0x29da0a8c72702a2 0x1ec0a88703105e)) (q (w 0x29342af855d14ea 0x15040c7890901f2 0x546110814481f3 0x29d20c7c0af14ed) (w 0x34c20cfc11b033e 0x3084264406b80d6 0x19fc11185fa839f 0xa9450141d78df6))) (q (q (w 0x29dc5e081210e16 0x18e453689830306 0x260c5bb418394e6 0x53c6d28be883c3) (w 0x6fc31541e7820a 0x11043988079046e 0x84448440798a86 0x207403c8105021a)) (q (w 0x254c07c8be9116e 0x1b4c368822b1976 0x260c04a854315d2 0x1e1453b818301fe) (w 0x1e60908a0314e6 0x38c0a58a13125d 0x3bc61b40e3818e 0x29ac07c840101c6))))))) (q (q (q (q (q (q (w 0x38c0c48a4c81c7 0x38e0f08983012a 0x24bc10081b507cd 0x2b0c71788e3073a) (w 0x38c484810d0142 0x20743ea8b0b1112 0x3e45f488b7115e 0x260c04a8cbb12a6)) (q (w 0x150c0f08a6b0de2 0x8fc09689e90e3e 0x1d340c18079147a 0x1e1453b81211406) (w 0x3864093407994e6 0x27a45f488b7103a 0x3e464a8c57073a 0x1c6c65d89530e62))) (q (q (w 0x1e45368543003a 0x280c539878514ee 0x71203cc1830242 0x5dc3d640958e62) (w 0x4c0418a2f0143 0x1bcc00c856108aa 0x34c65d895b03aa 0x1e443ca8a0d1ae2)) (q (w 0x282041c0df00f2 0x115406f808302be 0x75437980190ac2 0x35c40698cbb12b6) (w 0x1e43c88795141a 0x1e545068913003a 0x283409980790f22 0x20e03c87910f2a)))) (q (q (q (w 0x1dbc25483790175 0x1d3411589731592 0x13bc39880a18e1a 0x22ac19785ef025a) (w 0x35c4069808314ae 0x1e543c88013141a 0x4c145407980f2 0x9c10d80838e62)) (q (w 0x5c410b8b268177 0x19d4073893702da 0xe44457888900da 0x1a2c15580130e36) (w 0x9c10d87931956 0x3bf2036c4010ab6 0x20740c5814f1be6 0xf345f488b7115e))) (q (q (w 0xa4c200855b073a 0x1d34655868b0556 0x4c39881870da6 0x34e03c80270436) (w 0x14fc2d18d6902a1 0x41402f86bf034a 0x5540ad8e2b11d2 0x74c3e788af0322)) (q (w 0x33477e826b0316 0x27cc54b83eb009e 0x61c14986d301a6 0x10040368a87027a) (w 0x4c5228a2f0ab6 0xaac398874d079a 0x9c10d8cab0d16 0x1e4c05d8a7f00f2))))) (q (q (q (q (w 0x86c3c98a5701e6 0x329a027c079004e 0x23ea036ca050006 0x1e477e83b50006) (w 0x281c13d89ec8177 0x27fa069c71b0e3e 0x38ec06f8e791c22 0x72c29f81050176)) (q (w 0x1b4c37685410aea 0x61c2ed85e10526 0x1cc43a6804f0026 0x86c655868b0556) (w 0x34c071c079004e 0x25a426084c5009e 0x9c10d815f0d16 0x9ec4f240d380f2))) (q (q (w 0x36aa077c9ff0006 0x176c00789fb094a 0x4946b080cd0072 0x1b4c65585750d4a) (w 0x4c398813d030e 0x277438f80e2801f 0x28bc2e880850036 0x4c39881870e16)) (q (w 0x13c069800f0176 0x1e4013821b1956 0x2f2c30a8264819b 0x9ec62f820b13c6) (w 0x17840e580cd0006 0x61c385806d145e 0x2ec06f805d0e62 0x3bc0698293001e)))) (q (q (q (w 0x1a2c1558013009e 0x1e4013821b1956 0x79c29f40cd8e9a 0x1744042801b13ba) (w 0x24039818c8037 0x5d40818a12810b 0xab402f80aa81c7 0x5f40e6801104ca)) (q (w 0x82c04280e31246 0x13845b68e6f0506 0x3440f48bcb0ee2 0x32ec1d88c5f1962) (w 0x6c001804504f6 0x17405d80df019a 0x1c2c517806d001e 0x4f40c382930da6))) (q (q (w 0x13c077801301a6 0xaac1ce87310e9a 0x9c10d8cab0d16 0x9c10d80f300f2) (w 0x1044b4401180f2 0x86c008856909de 0x2b2200dc079004e 0x6c44d849b1a72)) (q (w 0x328400b803909de 0x86c00885691ba6 0x272008c079004e 0x4410c401b8e62) (w 0x1061a085148073 0xf9c0e5817715c1 0x89c16489a706be 0x296c48b89f70e36)))))) (q (q (q (q (q (w 0x4403c85d11516 0x11637a8039079a 0xdc43ea808907cd 0x2fa44d388b706be) (w 0x244c135871b0592 0x1e1452b8a8713e6 0x4c400e8039008a 0x57c01c87770d3e)) (q (w 0xf742f0404580ba 0x183401984a3051e 0x4ac0ce8685008e 0x2922019c03900f2) (w 0xf3400880190f0a 0x1e1452b404f8072 0x1e410d84970002 0x1143bf40018022))) (q (q (w 0xe4352804f0066 0x1b7c36780fb05e6 0x1e400087311b7a 0x1c6c01e83108067) (w 0x245c4fb8a83007b 0x11663e8a8b14b6 0x27cc489803d14fd 0x1143c28a57150e)) (q (w 0xcc00e801118fa 0x1a9402e815f009e 0x4b403c80010072 0x4340cb40338072) (w 0x178470880c50416 0xe41e68227027e 0x74008891700f2 0x2a2c52d89f70e36)))) (q (q (q (w 0x8d201ec0390022 0x7406f81b70ec6 0x1ec458588910862 0x1cfc45b88af115a) (w 0x2a1c4f989130e36 0x1e143778a8d14ae 0x12c434784c1007a 0xe403c800100ee)) (q (w 0x257c38d813a807b 0x116545891713ee 0x244c4ad871b062d 0x1143c28a8713e6) (w 0x1dfc1ce83bb003a 0x1e40088077007a 0x1dc02e80390002 0xcc01c800100f2))) (q (q (w 0xe4096804f02be 0x7ec10580288067 0xa601c80790396 0x1d5434c819d04e5) (w 0xf63be877f07ce 0xe741dd8e1912bd 0x2a9c1af8029007a 0x20743988013044e)) (q (w 0x1c7c39f88b70f62 0x296c37989170852 0x4019813300ba 0x27dc00e80390022) (w 0x256a022c0390022 0xf41ce83bb1c32 0x269c45b835f103a 0x1cc4009873f0052))))) (q (q (q (q (w 0x37c38f86ef00ba 0xcc099891314ae 0x27cc16480390002 0x2f72036c0450f0a) (w 0xbcc34c8273008e 0xdec3bf86cf0eaa 0x1de2f680130efa 0xc6c3b1845d0a09)) (q (w 0x2d3458587d3154e 0x43470c88171036 0x1dc1ce83bb12b6 0x37c0368631145e) (w 0x295c02e8731009e 0x401981331226 0x1e144f9871f0072 0x7401c4045808a))) (q (q (w 0x28bc2f687c480bb 0x17403680450c62 0xe409680010066 0x1160088ed48067) (w 0x1dfa02ec1330071 0x6c26285df07be 0x1cc427785690b36 0x1b6019803900f2)) (q (w 0x216545824313ed 0x1e14543824313e5 0x86c1a38e2b010a 0x174022856700da) (w 0x740af804f0022 0x4b401c406d8072 0xa40b7406d80da 0x10a44fb893b01ae)))) (q (q (q (w 0x159c01985690292 0xe40088133008a 0xa637a804f00f2 0x35c3ba81cb02dd) (w 0x1e144f9893706e2 0x4142b481490052 0x1142b3803303c6 0x13c03c80390266)) (q (w 0x53a014c039003a 0xe41ce83bb18de 0x303a042c01113ee 0x1b3c37084a306be) (w 0x1cbc3be85e1007a 0x814182893a8113 0x4cc02280890396 0x21414e837b05e6))) (q (q (w 0x22dc40e87d50f62 0x10a44fb8be90592 0x44009803900f2 0x86c2a8806d0066) (w 0x21637a804f0052 0x1f8449b82050111 0x4c01c88b70f62 0xbcc16487850dea)) (q (w 0x22603c829d06f6 0x88406381db03b9 0x126c30587b706fe 0x28bc01b87110bda) (w 0x1140448e2b0c62 0xa741bd82f300ba 0x1b4019803900f2 0x86c2a8873b1b62)))))))) (q (q (q (q (q (q (q (w 0x1e144f9804f0052 0xb1c0a44037810a 0x1143ed83bd040a 0x10641cb81810266) (w 0x17b4023860b0c0e 0x18c451787d30e22 0x256c0a787fb1036 0xe7409583bb18aa)) (q (w 0x2143c289f3006e 0xcc008803900f2 0xa410d855100da 0xa601c801d009e) (w 0xce14e837b05e5 0x78c61881bb064d 0xa201bc4ef0ad2 0x2014c039025a))) (q (q (w 0xe8401480790196 0x1da027c02900f2 0x2a2c3188a37073a 0x48c0bb810d1566) (w 0xd1409689f70e3e 0x258473c8a5b12be 0x402287850e62 0x11541e680110032)) (q (w 0x8140e586f50052 0xe4027820903f6 0x7c51b400180f2 0x257c49d821d0c62) (w 0x4400c80450f0a 0x8140098455079a 0xe4027820903f6 0x1e401480170436)))) (q (q (q (w 0x601c801d0002 0x461d483ab04c5 0x1b842248d470a69 0x66398877d0efe) (w 0x25a434584c10bc1 0x1b8402a8c28803f 0xa639888970392 0x46201cc7531935)) (q (w 0x1163be83e70eaa 0x34fa027c10d09a1 0x129426f405583ae 0x23c0598885051e) (w 0x18ac22582ac80bb 0x2422036cc1f0c52 0x170c1794079833e 0x10040c540858782))) (q (q (w 0x13dc02b83f68113 0x110404f8537005e 0x40a017c571173a 0x69c039875302ea) (w 0x136c04780ab05e6 0xbe0df802e80af 0xf2404c81c1055d 0x12f2039c6990212)) (q (w 0xbcc2e286790896 0x2c204cc2f30ea6 0x244a025c0510096 0x402028c9090a8a) (w 0x17bc050409d8026 0x13bc39881891156 0xbaa04fc12d0026 0x3b2050c2e90ebe))))) (q (q (q (q (w 0x29c4f940ab8026 0x2ee055875a8163 0x291a04ac0130129 0x2a240978633002a) (w 0x2ee05d8d22802b 0x1d446580dd02c1 0x3a2062c15d0bb6 0xbca066c0bb0156)) (q (w 0x312068c4d709b6 0x334062c573000e 0x29d404e8a58819b 0xf3411780cd0176) (w 0x2f8c62840d3819a 0x3840424097812e 0xe400f8cab10ba 0x8bc01cc01303e2))) (q (q (w 0x2ec0668a75079a 0x132c30880f6810b 0x178400f883d074e 0x1324101879f10e2) (w 0x41c475806500c2 0x1f3c423809704ca 0x2d243b480890802 0x61c52380231502)) (q (w 0x1d6407980e70516 0x37c0c28a310a3e 0x4d454c8731122a 0x29d4069808512ba) (w 0x8bc00980cd0176 0x84a011c0cd079a 0x33453a802303fe 0x76428b40238176)))) (q (q (q (w 0x414257838c80cb 0x211c1ec835d0d5e 0x1b0c41b882b0f9e 0x291c146839d0da6) (w 0x3cc655818714b2 0x2a6406b8369013a 0x4dc11780130e62 0x2ec53a83cd122a)) (q (w 0x8e06680231272 0x47400784c51a49 0x15d43988b871956 0x29d4011822f0026) (w 0x8e1e680bb019a 0x27fc50185b51421 0x211c10a8152810b 0x79404240bb8f9e))) (q (q (w 0x2d3405040858026 0x2ac09c80848143 0xa543e440858046 0x6c417e80430692) (w 0x88c39180110366 0x1f8c5578bd102c6 0x22c3e787cd169a 0x754164810d009e)) (q (w 0x2a4409689f50ba6 0x24e46c486c30eb2 0x32ec4ae8a0f0b6e 0x29d404a8a590fde) (w 0x21448a8023141e 0x10e33b8a808023 0x2561c382010345 0x21453a80111b3d)))))) (q (q (q (q (q (w 0xd941d58b308023 0x122418380491562 0xdbc0244085821a 0x4342448085060e) (w 0xc13d89f4810b 0x33620184668007 0x2c38880f50081 0xdc57d85db00ca)) (q (w 0x13bc00b856903c6 0x2a7449c85bf14b2 0x440118a0f0006 0x10742528486806f) (w 0x1b3c36f892709c2 0x10607d81990776 0x5e461d842b0109 0x1c8c16481d1021a))) (q (q (w 0x104669802880cb 0x3ec13080cb0776 0x23ac40180648053 0x4bc014826112ba) (w 0x28c45488a8901f6 0x132c54c8003153a 0xf2a014c0cb148e 0x1b402b84e10946)) (q (w 0xeec0ce8387008e 0x6f43e28077154a 0x81406580290bda 0x27d448a8a5901be) (w 0xa60098731025a 0x3540a3838700ad 0x135c07d837b0cf2 0x23ac21381b504c2)))) (q (q (q (w 0x5ec4238c5108be 0xa45408b490802 0x296406f85af0b76 0x132c52385410ad2) (w 0x81470880cb0bbe 0xc54e8915006e 0x2a640088023141e 0x4600880c50026)) (q (w 0x46008802315b5 0x1fbc3768c671969 0x624152895d14b2 0x77c0088cbb0e9a) (w 0x24e4009873501ae 0x2a646cc891514ea 0x2962011c7e714ea 0xac5e84037813e))) (q (q (w 0xdb45a68aaf1a7e 0x323c3e787cd09d2 0xeac1d48bf30116 0x257465a810d1c5e) (w 0xdc38085591976 0x28c454880110592 0x1f9c54480d703be 0x8c49c8a75122a)) (q (w 0x8e53a8a991b32 0x32d43e783ab0141 0x32ec4ae81d5009e 0xf3454880110592) (w 0x29d43f78759030a 0x379c52c80df0e02 0x36643f389150046 0x1ffa011ca751532))))) (q (q (q (q (w 0xb3a015c36506de 0x5ba011ca750046 0x108c0db40378416 0x1f9c020c37101ae) (w 0x78c57d8e71020a 0x15a401b88eb1006 0x8c0018a9d122a 0x32cc03b40379272)) (q (w 0x2a2401281bd021a 0x1e9c2588d6b0ff2 0x1aac28180cd046a 0x211c44988610d52) (w 0x1b1427488170f9e 0x24440880930d7a 0x2a4416481650942 0xdc406b86fb1462))) (q (q (w 0x10c04940259532 0x4b44fa8165004a 0xdc52c8e750e62 0x4449c80d706e2) (w 0xc54e86fb122a 0x965238a990046 0xde47588031d2d 0x1f345858aaf0385)) (q (w 0x2404c40438f9e 0x136c0a380a501f6 0x2cc03e889504c2 0x15a40a4400980be) (w 0xe740888042808f 0x1004201804501fa 0x141c282835f09d2 0x1f3c5a68b0b0122)))) (q (q (q (w 0x10e00980df0592 0x2a0427380291c21 0x218433d86770a0e 0x440db88110126) (w 0x2a640018a9d0df6 0x39d4011812d13ea 0xa648a8a5901be 0x55c0e8808f0011)) (q (w 0x25740868cb5006e 0x2a941dc83bb033a 0xa41af8045073a 0x296473a80df0086) (w 0x1cc409689f5008e 0x28c40088025040a 0xc54e86fb122a 0x4c5238023141e))) (q (q (w 0xbc07d80808007 0x4c01180030ae2 0x2600982728007 0x30d2012c0131779) (w 0x4c10b40298026 0x10e0098186806f 0x39a022c0130835 0x4c01e40478026)) (q (w 0xbe009802e807b 0x8ba009c0130225 0x13e00183cd0106 0x15a465082a70a71) (w 0x8c52c87df09de 0x18408583d880af 0x218c648882b0f62 0xe746468401106e))))))) (q (q (q (q (q (q (w 0x27465580571cea 0x28c454880110e62 0x35c09b8a470046 0xc49c8369122a) (w 0xf34027822f1502 0x512027ca990006 0x69414486250c42 0x80c1f5853f003e)) (q (w 0x23ac02f89f5020a 0x1b4c05d8cb5191e 0x4d406f8401012e 0x10c044839d12ba) (w 0xe40238a591cea 0x1cc404e8b871956 0x20c5408b490dfe 0x245400180230022))) (q (q (w 0x8bc0278a99148e 0xfa00fc003079a 0x8c00f8017005e 0x5c01782d4802f) (w 0xf341178023003e 0x5e56d80038006 0x4a00fca750eb6 0xc2ba822f009a)) (q (w 0x4e00f8017079a 0x4c1e6800f045d 0x3e00f80170006 0xc50782090195) (w 0xf34079822e8007 0xe00f800f0006 0x4e45d8400f8156 0x2922009c00f0006)))) (q (q (q (w 0x2d5c0b540178f16 0x163200fc4010a0a 0x2ac53b81390f1a 0x15cc28f801314e6) (w 0x3ac5d440238006 0x6e40058044805f 0x6c005c4590032 0x1c17c8ba503c6)) (q (w 0xc09c870709de 0xe4053805a8073 0x4c0078139089e 0x2a01cc0030046) (w 0x29cc0f1801b014e 0x1c27787070072 0x2e00980230006 0x6e06f855d003d))) (q (q (w 0x281200fc78d140d 0x7c3c689ff0036 0x1cac003802f0272 0x6c09c85568037) (w 0x27cc5a98cac8037 0x10040348a0d0a0a 0x157453f80190272 0x29cc52b802f01be)) (q (w 0x113c005801b1226 0x1cac0038011001e 0x2e00980230006 0xc00580e51479) (w 0xcd45d8400b8026 0x2c08d8002801f 0x1e34691844e8017 0x10ec5d88a028023))))) (q (q (q (q (w 0x4e42bb811f15ee 0x2bdc00880030016 0xc0058577023e 0x28346918a728023) (w 0x10ec57b81390022 0xc0058577023e 0xc40c8a668007 0x1dfc34c80288017)) (q (w 0x463978205007a 0x23c47588031d31 0x206c06381a70fa6 0x3a54038895d070e) (w 0x4e1ce83bb0256 0x6608a82c9156d 0xe742f0837b01a1 0x12403888030396))) (q (q (w 0x1bec01a80d700b2 0xc53381150592 0x45401a80128037 0x44009c00314ce) (w 0x1bec00d8939040a 0x7e06b80ce8037 0x2a24011c01b13e9 0x1d8c48a812d14ea)) (q (w 0x2a640018a670192 0x147201cc00b141e 0x12ac45f403d8d9e 0x1e0c0148697034e) (w 0x1cbc28a803d1e1a 0xa60f7840b0776 0x231c34b804b0061 0x17401280090f06)))) (q (q (q (w 0x8840da807300be 0xb2439782eb02ae 0x260f783bb022a 0x23ac00480c70051) (w 0x206c5a687d3062a 0x17244ae8019102e 0x2a645488a750b2e 0x1bec01a8a47141e)) (q (w 0x24544fa81151b62 0xdbc1af800314ce 0x2600583711272 0x30c14781a90d11) (w 0x254110875309e2 0xbac06884db011e 0x205c0e88b4d11d6 0x3a54558895d033a))) (q (q (w 0x441ce83bb0256 0x4541648db10e5e 0x38440018a6713ea 0x3a62008c6fb0eb2) (w 0x206c47588030fa6 0x4ac74a895d011e 0x129c019839d0776 0x384400880c7034e)) (q (w 0xd45078009040a 0x299c48a89f5022a 0xdc449c835f0006 0x2c543f240098016) (w 0xeec095895d011e 0x59c2538033073a 0x384406381a1034e 0x6a008c2050022)))))) (q (q (q (q (q (w 0x2c50789150012 0x299c0648a751512 0x264fa8a990006 0x24e200cc0231229) (w 0x641af83710022 0x2c01a8a0f0012 0x2a640648a751512 0x27d408a82c91b62)) (q (w 0x260018a67122a 0x206c1f681ad1d29 0x13940548c3317e6 0x4540048a5901be) (w 0x2a4451889f51b62 0xc01a8a4714ce 0xe400586fb122a 0x87a004ca0f025a))) (q (q (w 0xf9c05b806b0336 0x4c442280bf0286 0x1a7c4ba8b3f038e 0x1dfc493868f1c66) (w 0x257457883bb027e 0x18440058759006a 0x45454c863b085a 0x24523891513ea)) (q (w 0x283c53a800314ce 0xf9c0da84e08023 0x3240084019924e 0x4654c800314ce) (w 0xdd406384bb04c1 0x202442281b7016e 0x1a3c34f897518f2 0x4c26589270efe)))) (q (q (q (w 0x7c49c82050bc2 0x10b430886fb006a 0x4545238a990c76 0x1192009c00314ce) (w 0x206c4228b9f039e 0x641ce8e950746 0x8142f08499099e 0xdbc01589391662)) (q (w 0x4c1af837106ca 0x28c400885cb0b9a 0x4540058a0f1522 0x10b401a81170472) (w 0x24523863b122a 0x299c0648a7513ea 0x4200cca990006 0x8041f3835f0026))) (q (q (w 0x2dc1ce8939036a 0x1ec44248e9504fe 0x1fc4368869103a 0x283c0648a750032) (w 0xd408a82c90016 0x24540018a67085a 0x245238a990c76 0x1d8c565401193ea)) (q (w 0x4452c80df10b6 0x1bec48a89f5022a 0xc533842d0016 0x283a004ca470012) (w 0x260048011825a 0x4e00180d914cd 0x24e401983710019 0x15f40a48053018e))))) (q (q (q (q (w 0x1bec00489150076 0xc5338027153a 0x7444ae400d941e 0xcc1ce83bb1566) (w 0x384433684d911d6 0x24e410281150012 0x15240138a9d0942 0x3452c84e50592)) (q (w 0x283c48a800314ce 0x27d46d8801314ea 0x3600880031512 0x2abc445816900a9) (w 0x202440788110752 0x10413f807100c6 0x56449c88eb06e2 0x2bc4102820b018e))) (q (q (w 0x29d41d0803b0396 0x5454085e90192 0x2a645488a31005a 0x4541648611141e) (w 0x3400586fb0eb2 0x2454004800314ce 0x38cc46080748027 0x56102877f027e)) (q (w 0x662e681ad0109 0x1f543d8802101f9 0x36140d5886d016a 0x544ae80191986) (w 0x2a445188193073a 0x1bec08a87210c22 0x21c0b98a7501be 0xb24051893909ca)))) (q (q (q (w 0x660018a670a92 0x21200ac3bb0029 0x28c42e6866d162a 0x5cc53a85491522) (w 0x24540018a6714b2 0x4a43b08aa68037 0x361443688670f62 0x17a400a895d0036)) (q (w 0x21c49c82050032 0x28c2dd85af14ea 0x29640b984e50a92 0xb243088a0f0026) (w 0x34390800b022a 0x2454004800314ce 0xfb40d78e948013 0x218c430881d0faa))) (q (q (w 0x13942a485071866 0x240098a5901be 0x2a4408a800b0df6 0x299c0068721122a) (w 0x444fa40098006 0xc06040098012 0x7a004c0090017 0xb34174400d86e2)) (q (w 0x1f3c3e68b4d1556 0x2b6c004401182ae 0xc05740098016 0x12d2009c0090017) (w 0x45475c4015822a 0xc2224019860a 0x24340378a8a8037 0x640a08ab0803f))))))))) (q (q (q (q (q (w 0x10b402880d7022a 0x1c2a5801f0c76 0x151200cc009001e 0x2e8c00c81df001e) (w 0x2400380130036 0x1bc00789128033 0x6c2a580191536 0x4c11880090026)) (q (w 0x2418e8bb0801f 0x24ea007c013001e 0x4c00789370f16 0x29140098016801f) (w 0x12d403d400f801e 0x3c40038a6d022a 0x1e451e8a5d125e 0x3e00780090006))) (q (q (w 0x2400180b914c9 0x9c0a68496802f 0x5c00780090006 0x1e3c22a810e802f) (w 0x63a007c017001e 0x1ec3c680090006 0x3e004800f14e6 0x280400480031759)) (q (w 0x2c22740178006 0x2e004800f0ba2 0x21e427586910b9d 0x350c17d800d0a4e) (w 0x154c2168011039e 0x4544fe82a1140e 0x202455586fb00e2 0x4e41b880d7036e)))) (q (q (q (w 0x145d585d1000e 0x5c004800b0b66 0x29c0044005801e 0x240538004801b) (w 0x1e340054005963e 0x27ca008c0050017 0x2a1c5328a45002a 0x2400380030022)) (q (w 0x22002c00d000a 0x1400889130236 0x160078009011a 0x1bec649876310b5) (w 0x4e4004400f885a 0x4400589248023 0x2842002c005126e 0xc0048139015e))) (q (q (w 0x4c5d8844e8017 0x2e0058009079a 0x1e34004807b0f16 0x1e3c2d940138016) (w 0x4c53980090016 0x4e45868d328027 0x24009857f0e0e 0x654269809a802b)) (q (w 0x10b41d9843511b2 0x54319813913fa 0x4c004857f01b6 0x277400b8115000a) (w 0xc5008553001a 0x2c7c004813913fa 0x2a006c00b0f1a 0x15fc0bf40158f1a))))) (q (q (q (w 0x3400480130033 0x29fc0338296801b 0x10d4017819511d2 0x15fc08a87270766) (w 0xf340038a87145a 0x16cc08d8913148a 0x340018a650162 0x2c00480050026)) (q (w 0x1600480130032 0x36002801113fd 0x36c5d580df001d 0x2c00680170012) (w 0x3940048b1f014e 0x4c04680130012 0x2c2006c0150012 0x1c5438c4910b6))) (q (q (w 0x1452b85b306d6 0x34005800314ca 0x4c004808d0012 0x4004800d0dce) (w 0x2b2002c01d0007 0x1450740078006 0x2600181f6800b 0x12001c003006d)) (q (w 0xc3b740058002 0x299c655868b0556 0x454e874d0012 0x60008a9d004e) (w 0x1c00087590179 0x7000a 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  intro h20 h64 h92 h110 h111 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3522,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z817,Z4069,Z817,Z817⟩,Z1726,Z2579⟩,⟨⟨Z188,Z3765,Z188,Z188⟩,⟨(R u85 Z1105 85),Z4145,(R u85 Z1105 85),(R u85 Z1105 85)⟩,(R u37 Z1875 37),Z2796⟩,⟨⟨Z507,Z3927,Z507,Z507⟩,(R Z1364 u28 28),Z2135,(R u57 Z2956 57)⟩,⟨⟨(R Z669 u69 69),Z3999,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1537,Z2262,(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3602,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z883,Z4086,Z883,Z883⟩,Z1760,Z2626⟩,⟨⟨(R Z349 u69 69),Z3830,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1159 85),(R u37 Z1915 37),(R u64 Z2861 64)⟩,⟨⟨Z533,Z3944,Z533,Z533⟩,(R u92 Z1429 92),Z2187,(R u57 Z3013 57)⟩,⟨⟨(R Z720 u110 110),(R Z4018 u20 20),(R Z720 u110 110),(R Z720 u110 110)⟩,Z1556,(R u37 Z2287 37),Z3321⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z960 u20 20),Z4107,(R Z960 u20 20),(R Z960 u20 20)⟩,Z1799,Z2659⟩,⟨⟨(R u65 Z447 65),Z3871,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1220,(R u101 Z1987 101),(R u57 Z2924 57)⟩,⟨⟨Z561,(R Z3963 u20 20),Z561,Z561⟩,(R u92 Z1445 92),Z2223,(R u92 Z3093 92)⟩,⟨⟨Z767,Z4035,Z767,Z767⟩,(R u127 Z1595 127),Z2353,Z3401⟩⟩,⟨⟨⟨Z150,Z3713,Z150,Z150⟩,⟨(R u21 Z1053 21),Z4126,(R u21 Z1053 21),(R u21 Z1053 21)⟩,Z1841,(R Z2696 u120 120)⟩,⟨⟨Z477,Z3908,Z477,Z477⟩,Z1296,(R Z2060 u120 120),(R u121 Z2940 121)⟩,⟨⟨(R u92 Z603 92),(R Z3981 u20 20),(R u92 Z603 92),(R u92 Z603 92)⟩,Z1501,Z2240,Z3168⟩,⟨⟨Z793,Z4052,Z793,Z793⟩,(R u92 Z1643 92),(R (R (R Z2485 u110 110) u111 111) u128 128),Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3563,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z822,Z4073,Z822,Z822⟩,Z1732,Z2590⟩,⟨⟨(R Z270 u5 5),Z3776,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u85 Z1109 85),Z4151,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u37 (R Z1888 u5 5) 37),(R Z2800 u120 120)⟩,⟨⟨Z515,Z3931,Z515,Z515⟩,(R u92 Z1368 92),Z2141,(R u121 Z2976 121)⟩,⟨⟨Z687,Z4003,Z687,Z687⟩,Z1541,Z2266,(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z922,Z4091,Z922,Z922⟩,Z1770,Z2642⟩,⟨⟨Z376,Z3840,Z376,Z376⟩,(R u85 Z1169 85),(R u101 Z1937 101),(R u64 Z2870 64)⟩,⟨⟨Z545,Z3949,Z545,Z545⟩,(R u92 Z1433 92),Z2193,(R u121 Z3027 121)⟩,⟨⟨Z724,(R Z4022 u20 20),Z724,Z724⟩,Z1565,(R u101 Z2322 101),Z3327⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3656,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z972,Z4112,Z972,Z972⟩,Z1809,Z2675⟩,⟨⟨Z460,Z3879,Z460,Z460⟩,(R u57 Z1239 57),(R u101 Z2000 101),(R u57 Z2928 57)⟩,⟨⟨Z567,Z3967,Z567,Z567⟩,(R u21 Z1455 21),Z2227,(R u57 Z3111 57)⟩,⟨⟨(R Z775 u111 111),Z4039,(R Z775 u111 111),(R Z775 u111 111)⟩,(R u127 Z1599 127),Z2389,Z3410⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3721,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u85 Z1062 85),Z4131,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1845,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z491,(R Z3914 u120 120),Z491,Z491⟩,(R Z1311 u28 28),(R u57 Z2074 57),(R u121 Z2944 121)⟩,⟨⟨Z619,Z3985,Z619,Z619⟩,Z1512,Z2250,Z3202⟩,⟨⟨Z801,Z4056,Z801,Z801⟩,Z1659,(R u57 Z2490 57),Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3569,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4077,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1750,Z2594⟩,⟨⟨Z288,Z3784,Z288,Z288⟩,⟨Z1129,Z4156,Z1129,Z1129⟩,(R u101 Z1894 101),Z2812⟩,⟨⟨Z520,Z3935,Z520,Z520⟩,(R u92 Z1421 92),Z2158,(R u121 Z2980 121)⟩,⟨⟨Z697,Z4008,Z697,Z697⟩,Z1545,Z2271,(R u64 Z3281 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z929,Z4097,Z929,Z929⟩,Z1775,Z2647⟩,⟨⟨Z404,Z3861,Z404,Z404⟩,Z1190,Z1958,(R u57 Z2914 57)⟩,⟨⟨Z551,Z3954,Z551,Z551⟩,(R u92 Z1437 92),Z2205,(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z747,(R Z4026 u20 20),Z747,Z747⟩,(R u127 Z1583 127),Z2336,Z3339⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3665,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z983,Z4117,Z983,Z983⟩,Z1814,Z2682⟩,⟨⟨Z466,Z3897,Z466,Z466⟩,(R u57 Z1251 57),Z2028,(R u121 Z2932 121)⟩,⟨⟨(R Z586 u28 28),Z3971,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u21 Z1467 21),Z2231,(R u121 Z3138 121)⟩,⟨⟨Z782,Z4043,Z782,Z782⟩,(R u64 Z1610 64),Z2435,Z3436⟩⟩,⟨⟨⟨Z177,Z3745,Z177,Z177⟩,⟨(R u85 Z1069 85),Z4136,(R u85 Z1069 85),(R u85 Z1069 85)⟩,Z1856,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z498,Z3919,Z498,Z498⟩,(R u92 Z1325 92),(R u121 Z2096 121),(R u57 Z2948 57)⟩,⟨⟨Z647,Z3991,Z647,Z647⟩,Z1519,Z2254,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨Z807,Z4060,Z807,Z807⟩,(R u37 (R u1 Z1678 1) 37),Z2541,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3577,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4082,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1755,Z2616⟩,⟨⟨Z334,Z3792,Z334,Z334⟩,⟨Z1154,(R Z4162 u120 120),Z1154,Z1154⟩,Z1905,(R u127 Z2850 127)⟩,⟨⟨Z528,Z3940,Z528,Z528⟩,(R u92 Z1425 92),Z2167,Z2999⟩,⟨⟨Z703,Z4012,Z703,Z703⟩,Z1551,Z2276,(R u64 (R Z3287 u63 63) 64)⟩⟩,⟨⟨⟨Z87,Z3637,Z87,Z87⟩,⟨Z954,Z4103,Z954,Z954⟩,Z1791,Z2652⟩,⟨⟨(R u65 Z437 65),Z3865,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1213,(R u37 Z1969 37),(R u57 Z2919 57)⟩,⟨⟨Z557,Z3958,Z557,Z557⟩,(R u92 Z1441 92),(R Z2219 u111 111),(R u121 Z3041 121)⟩,⟨⟨Z756,(R (R Z4030 u20 20) u120 120),Z756,Z756⟩,(R u127 Z1588 127),Z2345,Z3359⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3707,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u92 Z1032 92),Z4121,(R u92 Z1032 92),(R u92 Z1032 92)⟩,Z1822,Z2689⟩,⟨⟨Z472,Z3903,Z472,Z472⟩,(R u121 Z1277 121),Z2048,(R u121 Z2936 121)⟩,⟨⟨(R Z590 u28 28),Z3975,(R Z590 u28 28),(R Z590 u28 28)⟩,(R u85 Z1490 85),Z2236,Z3158⟩,⟨⟨Z787,Z4047,Z787,Z787⟩,(R Z1627 u28 28),Z2479,Z3446⟩⟩,⟨⟨⟨Z182,Z3753,Z182,Z182⟩,⟨(R u21 Z1081 21),Z4141,(R u21 Z1081 21),(R u21 Z1081 21)⟩,Z1868,Z2765⟩,⟨⟨Z503,Z3923,Z503,Z503⟩,Z1341,(R u121 Z2109 121),(R u57 Z2952 57)⟩,⟨⟨Z657,Z3995,Z657,Z657⟩,Z1530,Z2258,(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩,⟨⟨Z812,Z4065,Z812,Z812⟩,(R u101 (R u65 Z1704 65) 101),Z2562,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3524,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z818,Z4070,Z818,Z818⟩,Z1727,Z2586⟩,⟨⟨Z192,Z3773,Z192,Z192⟩,⟨(R u85 Z1106 85),Z4146,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u37 Z1879 37),Z2797⟩,⟨⟨Z509,Z3928,Z509,Z509⟩,(R Z1365 u28 28),Z2138,(R u121 Z2973 121)⟩,⟨⟨(R Z670 u69 69),Z4000,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1538,Z2263,(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3604,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z901,Z4087,Z901,Z901⟩,Z1761,Z2630⟩,⟨⟨(R Z350 u69 69),Z3833,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1166 85),(R u101 Z1932 101),Z2862⟩,⟨⟨Z539,Z3945,Z539,Z539⟩,(R u92 Z1430 92),Z2188,(R u57 Z3014 57)⟩,⟨⟨(R Z721 u110 110),(R Z4019 u20 20),(R Z721 u110 110),(R Z721 u110 110)⟩,Z1558,(R u37 Z2290 37),Z3322⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3651,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z968,Z4108,Z968,Z968⟩,Z1800,Z2661⟩,⟨⟨(R u65 Z449 65),Z3872,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1222,(R u101 Z1988 101),(R u57 Z2925 57)⟩,⟨⟨Z562,Z3964,Z562,Z562⟩,(R u92 Z1446 92),Z2224,(R u92 Z3094 92)⟩,⟨⟨(R Z772 u111 111),Z4036,(R Z772 u111 111),(R Z772 u111 111)⟩,Z1596,Z2354,Z3403⟩⟩,⟨⟨⟨Z152,Z3715,Z152,Z152⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4128,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1842,(R Z2698 u120 120)⟩,⟨⟨Z478,Z3909,Z478,Z478⟩,Z1305,Z2064,(R u121 Z2941 121)⟩,⟨⟨(R u92 Z607 92),(R Z3982 u20 20),(R u92 Z607 92),(R u92 Z607 92)⟩,Z1506,Z2241,(R u64 Z3174 64)⟩,⟨⟨Z794,Z4053,Z794,Z794⟩,(R u92 Z1644 92),(R (R Z2486 u111 111) u128 128),Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z823,Z4074,Z823,Z823⟩,Z1734,Z2591⟩,⟨⟨Z284,Z3780,Z284,Z284⟩,⟨(R u85 Z1111 85),Z4152,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u101 Z1889 101),(R Z2802 u120 120)⟩,⟨⟨Z516,Z3932,Z516,Z516⟩,(R u92 Z1372 92),Z2142,(R u121 Z2977 121)⟩,⟨⟨Z692,Z4004,Z692,Z692⟩,Z1542,Z2267,(R u64 Z3278 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z924,Z4092,Z924,Z924⟩,Z1771,Z2644⟩,⟨⟨Z400,Z3854,Z400,Z400⟩,(R u85 Z1170 85),(R u101 Z1938 101),(R u64 Z2873 64)⟩,⟨⟨Z546,Z3950,Z546,Z546⟩,(R u92 Z1434 92),Z2194,(R u121 Z3028 121)⟩,⟨⟨Z727,(R Z4023 u20 20),Z727,Z727⟩,Z1570,(R (R Z2325 u110 110) u111 111),Z3328⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3658,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z980,Z4114,Z980,Z980⟩,Z1811,Z2676⟩,⟨⟨Z462,Z3881,Z462,Z462⟩,(R u57 Z1242 57),Z2011,(R u57 Z2929 57)⟩,⟨⟨Z570,Z3968,Z570,Z570⟩,(R u21 Z1456 21),Z2228,(R Z3129 u63 63)⟩,⟨⟨Z777,Z4040,Z777,Z777⟩,Z1600,Z2395,Z3427⟩⟩,⟨⟨⟨Z173,Z3722,Z173,Z173⟩,⟨(R u85 Z1065 85),Z4133,(R u85 Z1065 85),(R u85 Z1065 85)⟩,Z1846,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z492,Z3915,Z492,Z492⟩,(R Z1312 u28 28),(R u57 Z2076 57),(R u121 Z2945 121)⟩,⟨⟨(R Z642 u5 5),Z3986,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1513,Z2251,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z804,Z4057,Z804,Z804⟩,(R u37 (R u1 Z1666 1) 37),Z2511,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3570,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4079,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1752,Z2604⟩,⟨⟨(R Z296 u69 69),Z3786,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u21 Z1140 21),Z4157,(R u21 Z1140 21),(R u21 Z1140 21)⟩,(R u101 Z1895 101),Z2813⟩,⟨⟨Z521,(R Z3936 u120 120),Z521,Z521⟩,(R u92 Z1422 92),(R Z2164 u110 110),(R u121 Z2981 121)⟩,⟨⟨Z698,(R Z4009 u120 120),Z698,Z698⟩,Z1546,Z2272,(R u64 Z3282 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z930,Z4098,Z930,Z930⟩,Z1782,Z2648⟩,⟨⟨Z405,Z3862,Z405,Z405⟩,Z1191,(R u37 Z1959 37),(R u57 Z2916 57)⟩,⟨⟨Z554,Z3955,Z554,Z554⟩,(R u92 Z1438 92),Z2211,(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨Z749,(R Z4027 u20 20),Z749,Z749⟩,Z1585,Z2340,Z3341⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3666,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z985,Z4118,Z985,Z985⟩,Z1817,Z2683⟩,⟨⟨Z469,(R Z3900 u20 20),Z469,Z469⟩,(R u121 Z1265 121),Z2030,(R u121 Z2933 121)⟩,⟨⟨Z587,Z3972,Z587,Z587⟩,(R u85 Z1475 85),Z2232,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z783,Z4044,Z783,Z783⟩,(R u64 Z1616 64),(R u64 Z2438 64),Z3437⟩⟩,⟨⟨⟨Z179,Z3746,Z179,Z179⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z4137 u120 120),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,Z1861,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z500,Z3920,Z500,Z500⟩,(R u92 Z1326 92),(R u121 Z2100 121),(R u57 Z2949 57)⟩,⟨⟨Z648,Z3992,Z648,Z648⟩,Z1524,Z2255,(R Z3209 u110 110)⟩,⟨⟨Z809,(R Z4061 u120 120),Z809,Z809⟩,(R u101 (R u65 Z1692 65) 101),Z2551,Z3496⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3578,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4083,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1756,Z2618⟩,⟨⟨Z335,Z3794,Z335,Z335⟩,⟨(R u85 Z1156 85),(R Z4163 u120 120),(R u85 Z1156 85),(R u85 Z1156 85)⟩,(R u37 Z1910 37),Z2851⟩,⟨⟨Z530,Z3941,Z530,Z530⟩,(R u92 Z1426 92),(R Z2168 u110 110),(R u57 Z3001 57)⟩,⟨⟨Z705,Z4013,Z705,Z705⟩,Z1552,(R u37 Z2278 37),Z3317⟩⟩,⟨⟨⟨Z88,Z3641,Z88,Z88⟩,⟨Z956,Z4104,Z956,Z956⟩,Z1796,Z2653⟩,⟨⟨(R u65 Z440 65),Z3866,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1214,(R u37 Z1972 37),(R u57 Z2920 57)⟩,⟨⟨Z558,Z3959,Z558,Z558⟩,(R u92 Z1442 92),Z2220,Z3052⟩,⟨⟨Z761,(R Z4031 u20 20),Z761,Z761⟩,(R u127 Z1589 127),Z2346,Z3372⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3708,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 Z1033 92),Z4122,(R u92 Z1033 92),(R u92 Z1033 92)⟩,Z1828,Z2693⟩,⟨⟨Z473,Z3904,Z473,Z473⟩,(R u121 Z1280 121),Z2052,(R u121 Z2937 121)⟩,⟨⟨(R Z591 u28 28),(R Z3977 u120 120),(R Z591 u28 28),(R Z591 u28 28)⟩,(R u85 Z1493 85),Z2237,(R u64 Z3160 64)⟩,⟨⟨Z788,Z4048,Z788,Z788⟩,(R u92 Z1633 92),(R (R (R Z2482 u110 110) u111 111) u128 128),Z3449⟩⟩,⟨⟨⟨Z183,Z3756,Z183,Z183⟩,⟨(R u21 Z1082 21),Z4142,(R u21 Z1082 21),(R u21 Z1082 21)⟩,Z1869,Z2767⟩,⟨⟨Z504,Z3924,Z504,Z504⟩,Z1358,Z2112,(R u57 Z2953 57)⟩,⟨⟨Z660,Z3996,Z660,Z660⟩,Z1532,Z2259,(R (R u127 Z3259 127) u128 128)⟩,⟨⟨Z813,Z4066,Z813,Z813⟩,Z1712,Z2563,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3525,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z819,Z4071,Z819,Z819⟩,Z1728,Z2588⟩,⟨⟨Z193,Z3774,Z193,Z193⟩,⟨(R u85 Z1107 85),Z4148,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u37 Z1882 37),Z2798⟩,⟨⟨Z512,Z3929,Z512,Z512⟩,(R Z1366 u28 28),Z2139,(R u121 Z2974 121)⟩,⟨⟨Z671,Z4001,Z671,Z671⟩,Z1539,Z2264,(R u64 Z3275 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3610,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z903,Z4089,Z903,Z903⟩,Z1763,Z2639⟩,⟨⟨(R Z352 u69 69),Z3835,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1167 85),(R u101 Z1934 101),(R u64 Z2867 64)⟩,⟨⟨Z542,Z3946,Z542,Z542⟩,(R u92 Z1431 92),Z2191,(R u57 Z3015 57)⟩,⟨⟨(R Z722 u110 110),(R Z4020 u20 20),(R Z722 u110 110),(R Z722 u110 110)⟩,Z1559,(R u37 Z2296 37),Z3323⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3652,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z969,(R Z4110 u120 120),Z969,Z969⟩,Z1801,Z2664⟩,⟨⟨(R u65 Z450 65),Z3875,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1225,(R u101 Z1996 101),(R u57 Z2926 57)⟩,⟨⟨Z563,Z3965,Z563,Z563⟩,(R u21 Z1449 21),Z2225,(R Z3099 u128 128)⟩,⟨⟨(R Z773 u111 111),Z4037,(R Z773 u111 111),(R Z773 u111 111)⟩,(R u127 Z1597 127),Z2383,Z3407⟩⟩,⟨⟨⟨Z156,Z3716,Z156,Z156⟩,⟨(R u85 Z1060 85),(R Z4129 u120 120),(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1843,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z479,Z3910,Z479,Z479⟩,(R Z1309 u28 28),(R u57 Z2067 57),(R u121 Z2942 121)⟩,⟨⟨Z613,Z3983,Z613,Z613⟩,Z1507,Z2242,Z3183⟩,⟨⟨Z795,Z4054,Z795,Z795⟩,(R u92 Z1649 92),(R (R Z2487 u110 110) u128 128),Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z824,(R Z4075 u120 120),Z824,Z824⟩,Z1735,Z2592⟩,⟨⟨Z285,Z3782,Z285,Z285⟩,⟨(R u85 Z1112 85),(R Z4154 u120 120),(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u101 Z1890 101),(R Z2803 u120 120)⟩,⟨⟨Z518,Z3933,Z518,Z518⟩,(R u92 Z1373 92),Z2143,(R u121 Z2978 121)⟩,⟨⟨Z694,Z4006,Z694,Z694⟩,Z1543,Z2268,(R u64 Z3279 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3618,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z925,(R Z4095 u120 120),Z925,Z925⟩,Z1773,Z2645⟩,⟨⟨Z401,Z3858,Z401,Z401⟩,(R u85 Z1171 85),(R u101 Z1941 101),(R u64 Z2877 64)⟩,⟨⟨Z547,Z3951,Z547,Z547⟩,(R u92 Z1435 92),Z2195,(R u121 Z3029 121)⟩,⟨⟨Z734,(R Z4024 u20 20),Z734,Z734⟩,(R Z1577 u63 63),Z2330,Z3331⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3661,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z981,Z4115,Z981,Z981⟩,Z1812,Z2677⟩,⟨⟨Z463,Z3888,Z463,Z463⟩,(R u57 Z1245 57),Z2017,(R u121 Z2930 121)⟩,⟨⟨Z572,Z3969,Z572,Z572⟩,(R u21 Z1461 21),Z2229,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z778,Z4041,Z778,Z778⟩,Z1606,Z2400,Z3432⟩⟩,⟨⟨⟨Z174,Z3724,Z174,Z174⟩,⟨(R u85 Z1066 85),Z4134,(R u85 Z1066 85),(R u85 Z1066 85)⟩,Z1850,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z495,Z3916,Z495,Z495⟩,Z1313,(R u57 Z2080 57),Z2946⟩,⟨⟨(R Z644 u5 5),Z3987,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1517,Z2252,(R Z3206 u128 128)⟩,⟨⟨Z805,Z4058,Z805,Z805⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2516 121),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4080,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1753,Z2610⟩,⟨⟨Z331,Z3789,Z331,Z331⟩,⟨(R u21 Z1141 21),Z4158,(R u21 Z1141 21),(R u21 Z1141 21)⟩,(R u101 Z1898 101),(R Z2830 u63 63)⟩,⟨⟨Z522,Z3937,Z522,Z522⟩,(R u92 Z1423 92),(R Z2165 u110 110),(R u121 Z2982 121)⟩,⟨⟨Z700,(R Z4010 u120 120),Z700,Z700⟩,Z1547,Z2273,(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z932,Z4099,Z932,Z932⟩,Z1785,Z2649⟩,⟨⟨Z429,Z3863,Z429,Z429⟩,Z1197,(R u37 Z1960 37),(R u57 Z2917 57)⟩,⟨⟨Z555,Z3956,Z555,Z555⟩,(R u92 Z1439 92),(R Z2217 u111 111),(R u121 Z3039 121)⟩,⟨⟨Z751,(R Z4028 u20 20),Z751,Z751⟩,(R u127 Z1586 127),Z2341,Z3351⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3668,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u92 Z1023 92),Z4119,(R u92 Z1023 92),(R u92 Z1023 92)⟩,Z1818,Z2687⟩,⟨⟨Z470,Z3901,Z470,Z470⟩,(R u121 Z1268 121),Z2042,(R u121 Z2934 121)⟩,⟨⟨(R Z588 u28 28),Z3973,(R Z588 u28 28),(R Z588 u28 28)⟩,(R u85 Z1481 85),Z2233,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z784,Z4045,Z784,Z784⟩,Z1620,Z2439,Z3439⟩⟩,⟨⟨⟨Z180,Z3749,Z180,Z180⟩,⟨Z1076,Z4138,Z1076,Z1076⟩,Z1865,Z2753⟩,⟨⟨Z501,Z3921,Z501,Z501⟩,(R u92 Z1330 92),(R u121 Z2102 121),(R u57 Z2950 57)⟩,⟨⟨Z651,Z3993,Z651,Z651⟩,Z1527,Z2256,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨Z810,Z4062,Z810,Z810⟩,(R u101 (R u65 Z1698 65) 101),Z2557,Z3498⟩⟩⟩,⟨⟨⟨⟨Z35,Z3579,Z35,Z35⟩,⟨(R u85 (R u65 Z873 65) 85),Z4084,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1757,Z2619⟩,⟨⟨Z343,Z3820,Z343,Z343⟩,⟨(R u85 Z1157 85),Z4165,(R u85 Z1157 85),(R u85 Z1157 85)⟩,(R u37 Z1912 37),(R u127 Z2852 127)⟩,⟨⟨Z531,Z3942,Z531,Z531⟩,(R u92 Z1427 92),(R Z2169 u110 110),(R u57 Z3002 57)⟩,⟨⟨Z709,Z4014,Z709,Z709⟩,Z1553,(R u37 Z2284 37),Z3318⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3644,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z957 u20 20),Z4105,(R Z957 u20 20),(R Z957 u20 20)⟩,Z1797,Z2655⟩,⟨⟨(R u65 Z441 65),Z3868,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1216,(R u37 Z1973 37),(R u57 Z2921 57)⟩,⟨⟨Z559,Z3961,Z559,Z559⟩,(R u92 Z1443 92),(R Z2221 u111 111),(R u64 Z3069 64)⟩,⟨⟨Z762,(R Z4032 u20 20),Z762,Z762⟩,Z1591,Z2347,Z3375⟩⟩,⟨⟨⟨Z139,Z3710,Z139,Z139⟩,⟨Z1038,Z4124,Z1038,Z1038⟩,Z1834,(R Z2694 u120 120)⟩,⟨⟨Z474,Z3906,Z474,Z474⟩,Z1282,Z2055,(R u121 Z2938 121)⟩,⟨⟨(R u92 Z597 92),Z3978,(R u92 Z597 92),(R u92 Z597 92)⟩,Z1496,Z2238,(R u64 Z3162 64)⟩,⟨⟨Z789,Z4050,Z789,Z789⟩,Z1635,(R (R Z2483 u110 110) u111 111),Z3454⟩⟩,⟨⟨⟨Z186,Z3757,Z186,Z186⟩,⟨(R u21 Z1086 21),Z4143,(R u21 Z1086 21),(R u21 Z1086 21)⟩,Z1870,Z2770⟩,⟨⟨Z505,Z3925,Z505,Z505⟩,(R Z1362 u28 28),Z2117,(R u57 Z2954 57)⟩,⟨⟨(R Z665 u69 69),Z3997,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1533,Z2260,(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩,⟨⟨Z815,Z4067,Z815,Z815⟩,Z1723,Z2565,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3543,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z821,Z4072,Z821,Z821⟩,Z1729,Z2589⟩,⟨⟨Z262,Z3775,Z262,Z262⟩,⟨(R u85 Z1108 85),(R Z4150 u120 120),(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u37 Z1885 37),Z2799⟩,⟨⟨Z513,Z3930,Z513,Z513⟩,Z1367,Z2140,(R u121 Z2975 121)⟩,⟨⟨Z681,Z4002,Z681,Z681⟩,Z1540,Z2265,(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z906 u20 20),Z4090,(R Z906 u20 20),(R Z906 u20 20)⟩,Z1765,Z2641⟩,⟨⟨Z353,Z3839,Z353,Z353⟩,(R u85 Z1168 85),(R u101 Z1935 101),(R u64 Z2868 64)⟩,⟨⟨Z543,Z3947,Z543,Z543⟩,(R u92 Z1432 92),Z2192,(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨(R Z723 u110 110),(R Z4021 u20 20),(R Z723 u110 110),(R Z723 u110 110)⟩,Z1561,(R u101 Z2320 101),Z3325⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3653,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z971,Z4111,Z971,Z971⟩,Z1808,(R Z2672 u20 20)⟩,⟨⟨Z459,Z3876,Z459,Z459⟩,Z1235,(R u101 Z1997 101),(R u57 Z2927 57)⟩,⟨⟨Z565,Z3966,Z565,Z565⟩,(R u21 Z1452 21),Z2226,Z3105⟩,⟨⟨(R Z774 u111 111),Z4038,(R Z774 u111 111),(R Z774 u111 111)⟩,(R u127 Z1598 127),Z2387,Z3408⟩⟩,⟨⟨⟨Z159,Z3718,Z159,Z159⟩,⟨(R u85 Z1061 85),Z4130,(R u85 Z1061 85),(R u85 Z1061 85)⟩,Z1844,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z489,Z3912,Z489,Z489⟩,(R Z1310 u28 28),(R u57 Z2070 57),(R u121 Z2943 121)⟩,⟨⟨Z618,Z3984,Z618,Z618⟩,Z1511,Z2243,Z3193⟩,⟨⟨Z796,Z4055,Z796,Z796⟩,(R Z1656 u128 128),Z2488,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3568,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z830,Z4076,Z830,Z830⟩,Z1749,Z2593⟩,⟨⟨Z287,Z3783,Z287,Z287⟩,⟨Z1128,(R Z4155 u120 120),Z1128,Z1128⟩,(R u101 Z1891 101),Z2806⟩,⟨⟨Z519,Z3934,Z519,Z519⟩,Z1393,Z2152,(R u121 Z2979 121)⟩,⟨⟨Z696,Z4007,Z696,Z696⟩,Z1544,Z2269,(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z927,(R Z4096 u120 120),Z927,Z927⟩,Z1774,Z2646⟩,⟨⟨Z402,Z3859,Z402,Z402⟩,Z1180,(R Z1957 u110 110),(R u64 Z2879 64)⟩,⟨⟨Z548,Z3952,Z548,Z548⟩,(R u92 Z1436 92),Z2196,(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z743,(R Z4025 u20 20),Z743,Z743⟩,Z1582,Z2335,Z3337⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3663,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z982,Z4116,Z982,Z982⟩,Z1813,Z2681⟩,⟨⟨Z465,Z3896,Z465,Z465⟩,(R u57 Z1248 57),Z2023,(R u121 Z2931 121)⟩,⟨⟨Z574,Z3970,Z574,Z574⟩,(R u21 Z1462 21),Z2230,(R u121 Z3137 121)⟩,⟨⟨Z781,Z4042,Z781,Z781⟩,Z1609,(R Z2406 u63 63),Z3433⟩⟩,⟨⟨⟨Z176,Z3742,Z176,Z176⟩,⟨(R u85 Z1068 85),Z4135,(R u85 Z1068 85),(R u85 Z1068 85)⟩,Z1851,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z496,Z3918,Z496,Z496⟩,(R Z1314 u28 28),(R u121 Z2093 121),(R u57 Z2947 57)⟩,⟨⟨Z645,Z3988,Z645,Z645⟩,Z1518,Z2253,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨Z806,Z4059,Z806,Z806⟩,(R u37 (R u1 Z1677 1) 37),Z2537,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3574,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4081,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1754,Z2615⟩,⟨⟨Z332,Z3791,Z332,Z332⟩,⟨(R u21 Z1142 21),Z4159,(R u21 Z1142 21),(R u21 Z1142 21)⟩,(R u101 (R Z1904 u69 69) 101),(R u127 Z2849 127)⟩,⟨⟨Z525,Z3938,Z525,Z525⟩,(R u92 Z1424 92),(R Z2166 u110 110),Z2998⟩,⟨⟨Z702,Z4011,Z702,Z702⟩,Z1549,Z2274,(R u64 Z3284 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z936,Z4100,Z936,Z936⟩,Z1788,Z2650⟩,⟨⟨(R u65 Z434 65),Z3864,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1202,(R u37 Z1961 37),(R u57 Z2918 57)⟩,⟨⟨Z556,(R Z3957 u120 120),Z556,Z556⟩,(R u92 Z1440 92),(R Z2218 u111 111),(R u121 Z3040 121)⟩,⟨⟨Z753,(R Z4029 u20 20),Z753,Z753⟩,Z1587,Z2342,Z3353⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3670,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u92 Z1024 92),(R Z4120 u120 120),(R u92 Z1024 92),(R u92 Z1024 92)⟩,Z1821,Z2688⟩,⟨⟨Z471,Z3902,Z471,Z471⟩,(R u121 Z1274 121),Z2046,(R u121 Z2935 121)⟩,⟨⟨(R Z589 u28 28),Z3974,(R Z589 u28 28),(R Z589 u28 28)⟩,(R u85 Z1487 85),Z2234,(R u121 Z3150 121)⟩,⟨⟨Z785,(R Z4046 u120 120),Z785,Z785⟩,(R u64 Z1622 64),(R u64 Z2445 64),Z3445⟩⟩,⟨⟨⟨Z181,Z3752,Z181,Z181⟩,⟨(R u21 Z1078 21),Z4139,(R u21 Z1078 21),(R u21 Z1078 21)⟩,Z1866,Z2764⟩,⟨⟨Z502,(R Z3922 u20 20),Z502,Z502⟩,Z1339,(R u121 Z2106 121),(R u57 Z2951 57)⟩,⟨⟨Z654,Z3994,Z654,Z654⟩,Z1529,Z2257,(R u127 Z3252 127)⟩,⟨⟨Z811,Z4063,Z811,Z811⟩,(R u101 (R u65 Z1703 65) 101),Z2560,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3598,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4085,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1758,Z2623⟩,⟨⟨Z346,Z3823,Z346,Z346⟩,(R u85 Z1158 85),(R u37 Z1913 37),(R Z2855 u120 120)⟩,⟨⟨Z532,(R Z3943 u20 20),Z532,Z532⟩,(R u92 Z1428 92),Z2170,(R u57 Z3003 57)⟩,⟨⟨(R Z719 u110 110),(R Z4017 u20 20),(R Z719 u110 110),(R Z719 u110 110)⟩,Z1554,(R u37 Z2285 37),Z3319⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3645,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z959 u20 20),Z4106,(R Z959 u20 20),(R Z959 u20 20)⟩,Z1798,Z2658⟩,⟨⟨(R u65 Z443 65),Z3870,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1219,(R u101 Z1985 101),(R u57 Z2922 57)⟩,⟨⟨Z560,Z3962,Z560,Z560⟩,(R u92 Z1444 92),(R Z2222 u111 111),(R Z3076 u28 28)⟩,⟨⟨Z764,Z4034,Z764,Z764⟩,(R u127 Z1592 127),Z2348,Z3399⟩⟩,⟨⟨⟨Z141,Z3712,Z141,Z141⟩,⟨(R u21 Z1050 21),Z4125,(R u21 Z1050 21),(R u21 Z1050 21)⟩,Z1839,(R Z2695 u120 120)⟩,⟨⟨Z475,Z3907,Z475,Z475⟩,Z1288,(R Z2058 u120 120),(R u121 Z2939 121)⟩,⟨⟨(R u92 Z601 92),Z3979,(R u92 Z601 92),(R u92 Z601 92)⟩,Z1500,Z2239,Z3166⟩,⟨⟨Z790,Z4051,Z790,Z790⟩,(R u92 Z1638 92),(R (R (R Z2484 u110 110) u111 111) u128 128),Z3456⟩⟩,⟨⟨⟨Z187,Z3763,Z187,Z187⟩,⟨(R u85 Z1103 85),(R Z4144 u120 120),(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u37 Z1873 37),Z2771⟩,⟨⟨Z506,Z3926,Z506,Z506⟩,(R Z1363 u28 28),Z2122,(R u57 Z2955 57)⟩,⟨⟨(R Z666 u69 69),Z3998,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1536,Z2261,(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩,⟨⟨Z816,Z4068,Z816,Z816⟩,Z1724,Z2566,Z3521⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
