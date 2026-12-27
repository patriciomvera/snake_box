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
private def s2722931 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 68723839311925) (lf 9224480056518695862450) (lf 123159664394326)) (node (lf 117108525670547) (lf 8486430125394151096454) (lf 8120967233) (lf 117108525670547)) (node (lf 1318945) (lf 8120885333) (lf 136349106503696) (lf 1318945)) (node (lf 15906250925) (lf 15638257893) (lf 12886278208) (lf 15906250925))) (node (node (lf 13221666949) (lf 34638576148511) (lf 16443547861) (lf 16913358972)) (node (lf 47832447049751) (lf 1695939) (lf 3490077) (lf 47832447049751)) (node (lf 123705863938193) (lf 8120770585) (lf 126454038577176) (lf 123705863938193)) (node (lf 11879686313) (lf 1941739) (lf 109963242962996) (lf 11879686313))) (node (node (lf 110511187370117) (lf 565315) (lf 16577781975) (lf 110511187370117)) (node (lf 1269787) (lf 15101206735) (lf 3522871) (lf 1269787)) (node (lf 55528894341157) (lf 15101198496) (lf 13087522846) (lf 55528894341157)) (node (lf 11437512780695877238806) (lf 1957999) (lf 109964048269376) (lf 11437512780695877238806))) (node (node (lf 10134659219) (lf 125907571875973) (lf 8389615677) (lf 10134659219)) (node (lf 85837127663781805736230924) (lf 134154714497220) (lf 3408231) (lf 85837127663781805736230924)) (node (lf 8486322024707295297670) (lf 108203214782563847118798886) (lf 14227767331) (lf 8486322024707295297670)) (node (lf 16711590057) (lf 130857723298000) (lf 1925187) (lf 16711590057)))) (node (node (node (lf 1597573) (lf 139100906021021) (lf 8121131061) (lf 136353804124246)) (node (lf 117108257235077) (lf 110514274869385) (lf 3227907) (lf 117108257235077)) (node (lf 35736342749201) (lf 6510272537) (lf 10939990040) (lf 35736342749201)) (node (lf 11879702695) (lf 136904835915945) (lf 14228455508) (lf 11879702695))) (node (node (lf 4764917767) (lf 12953575583) (lf 8121147479) (lf 4764917767)) (node (lf 118208171548823) (lf 1053962173398220994) (lf 3244331) (lf 118208171548823)) (node (lf 7084274890716363292816) (lf 68725987057693) (lf 138548666662936) (lf 7084274890716363292816)) (node (lf 7084346957107568115856) (lf 1941613) (lf 125356405981236) (lf 7084346957107568115856))) (node (node (lf 7379382255801213173892) (lf 1630403) (lf 991337) (lf 7379382255801213173892)) (node (lf 102815008792731) (lf 15101206729) (lf 3195211) (lf 102815008792731)) (node (lf 125906229469349) (lf 15504023779) (lf 1376291) (lf 125906229469349)) (node (lf 12819292311) (lf 16040911023) (lf 15772155968) (lf 12819292311))) (node (node (lf 7748434236364146507923) (lf 8412634141899923931268) (lf 139105000063164) (lf 7748434236364146507923)) (node (lf 720662262378037388) (lf 1098995421161226388) (lf 3482023) (lf 720662262378037388)) (node (lf 10994736881380318609442) (lf 131407277777095) (lf 15033172003) (lf 10994736881380318609442)) (node (lf 16711688345) (lf 958547) (lf 16913031292) (lf 16711688345)))) (node (node (node (lf 1335443) (lf 139101174472861) (lf 7852433461) (lf 15772418144)) (node (lf 117110136283269) (lf 1044945627757707400) (lf 3350935) (lf 117110136283269)) (node (lf 53330676293661) (lf 6510256201) (lf 105563317338136) (lf 53330676293661)) (node (lf 16040583343) (lf 136904835899593) (lf 15436415078) (lf 16040583343))) (node (node (lf 13355901063) (lf 12819226783) (lf 7986667575) (lf 13355901063)) (node (lf 118208171532423) (lf 15906480325) (lf 3391797) (lf 118208171532423)) (node (lf 319523) (lf 52232641437727) (lf 10469531676) (lf 319523)) (node (lf 11363716799950764785700) (lf 15906676909) (lf 109963377180726) (lf 11363716799950764785700))) (node (node (lf 112710479093893) (lf 55530505183301) (lf 8389615675) (lf 112710479093893)) (node (lf 120409073885339) (lf 14698586323) (lf 3490133) (lf 120409073885339)) (node (lf 8412526040113556504708) (lf 107598678076773038304280612) (lf 12214255651) (lf 8412526040113556504708)) (node (lf 12953510041) (lf 16040911055) (lf 13423370312) (lf 12953510041))) (node (node (lf 29139004497941) (lf 56630687899719) (lf 137455464202430) (lf 29139004497941)) (node (lf 34636696870935) (lf 135254360342726) (lf 3219847) (lf 34636696870935)) (node (lf 1925293) (lf 9076870068535266394278) (lf 1925155) (lf 1925293)) (node (lf 94905178124558541550665754) (lf 2056437) (lf 15772221512) (lf 94905178124558541550665754)))) (node (node (node (lf 2483200005) (lf 7084401006900703232156) (lf 16712114357) (lf 15435915366)) (node (lf 30238650343447) (lf 1695949) (lf 3383707) (lf 30238650343447)) (node (lf 123705863954589) (lf 5704851481) (lf 116558433779736) (lf 123705863954589)) (node (lf 35737416605713) (lf 16712016041) (lf 16912810108) (lf 35737416605713))) (node (node (lf 92919001325703) (lf 12953575585) (lf 16712130743) (lf 92919001325703)) (node (lf 10330320810210796666888) (lf 1071971074416623758) (lf 3359031) (lf 10330320810210796666888)) (node (lf 1368227) (lf 794657) (lf 10603487262) (lf 1368227)) (node (lf 1499191) (lf 139104127590605) (lf 126456051843126) (lf 1499191))) (node (node (lf 43432789811215) (lf 125907840344261) (lf 2056411) (lf 43432789811215)) (node (lf 981886983952629915) (lf 14698569875) (lf 3391845) (lf 981886983952629915)) (node (lf 96218610196615) (lf 9003074085041039229092) (lf 1335363) (lf 96218610196615)) (node (lf 16711606425) (lf 16040927441) (lf 14362894422) (lf 16711606425))) (node (node (lf 46732801187861) (lf 127008023060679) (lf 137455464202430) (lf 46732801187861)) (node (lf 88521357615247) (lf 135254360244374) (lf 83572547584016) (lf 88521357615247)) (node (lf 1053944579064430754) (lf 66527500755045) (lf 16912449571) (lf 1053944579064430754)) (node (lf 16845856923) (lf 2023635) (lf 123159530176596) (lf 16845856923))))) (node (node (node (node (lf 1106053) (lf 68723570810909) (lf 2007157) (lf 125358687682646)) (node (lf 117110136283283) (lf 8486466154191170060422) (lf 211114555015264) (lf 117110136283283)) (node (lf 18144022470673) (lf 5839167513) (lf 85772107743256) (lf 18144022470673)) (node (lf 15906218149) (lf 16712016103) (lf 1376323) (lf 15906218149))) (node (node (lf 13221798021) (lf 12953575611) (lf 16443547829) (lf 138555109113976)) (node (lf 87421443301523) (lf 1794255) (lf 3490079) (lf 87421443301523)) (node (lf 123708011454621) (lf 14698569883) (lf 10201423896) (lf 123708011454621)) (node (lf 12953460909) (lf 1958123) (lf 116560312827956) (lf 12953460909))) (node (node (lf 110512261111941) (lf 680003) (lf 16577781943) (lf 110512261111941)) (node (lf 17044376608787) (lf 123709085556937) (lf 3391803) (lf 17044376608787)) (node (lf 55528894275589) (lf 15101198496) (lf 116558836432926) (lf 55528894275589)) (node (lf 11437512784544503480342) (lf 1648378493627121710) (lf 116561118134336) (lf 11437512784544503480342))) (node (node (lf 10403094675) (lf 125908377247941) (lf 139105000128748) (lf 10403094675)) (node (lf 103914654638235) (lf 117112082825364) (lf 3457383) (lf 103914654638235)) (node (lf 11879653543) (lf 108203214755541699262988326) (lf 14228414548) (lf 11879653543)) (node (lf 16711590041) (lf 130857723297968) (lf 16643981379) (lf 16711590041)))) (node (node (node (lf 1204359) (lf 139101174472885) (lf 8389566549) (lf 138552827412566)) (node (lf 117110136316053) (lf 114912455614601) (lf 3252619) (lf 117110136316053)) (node (lf 53330676293663) (lf 8120885321) (lf 11275534360) (lf 53330676293663)) (node (lf 12819243183) (lf 16712016101) (lf 14362673238) (lf 12819243183))) (node (node (lf 79187223900077411688054791) (lf 12819325111) (lf 8121147447) (lf 79187223900077411688054791)) (node (lf 118207768879239) (lf 100344827939109294114897932) (lf 3309867) (lf 118207768879239)) (node (lf 8265006124671624773776) (lf 68725718556701) (lf 10469269532) (lf 8265006124671624773776)) (node (lf 3691421747) (lf 68726792429645) (lf 136351522422836) (lf 3691421747))) (node (node (lf 15944059559941) (lf 1728707) (lf 16712114409) (lf 15944059559941)) (node (lf 120407194837147) (lf 15101206673) (lf 3293515) (lf 120407194837147)) (node (lf 125905424130181) (lf 8634112179769926238370) (lf 1376419) (lf 125905424130181)) (node (lf 12282290327) (lf 1958095) (lf 136352327729216) (lf 12282290327))) (node (node (lf 1220629) (lf 8412670170696942895236) (lf 1139548161054703804) (lf 1220629)) (node (lf 846764701413228692) (lf 134154714382484) (lf 3359091) (lf 846764701413228692)) (node (lf 1433773) (lf 128108608413863) (lf 15033720928) (lf 1433773)) (node (lf 16711491737) (lf 974899) (lf 116561655005256) (lf 16711491737)))) (node (node (node (lf 1597587) (lf 139100905971885) (lf 16980582645) (lf 136354475212896)) (node (lf 6641530511650192507012) (lf 1044949476249747592) (lf 3416479) (lf 6641530511650192507012)) (node (lf 53330676293649) (lf 8120967253) (lf 10201096216) (lf 53330676293649)) (node (lf 8781505959783715618958) (lf 136904835899561) (lf 1376363) (lf 8781505959783715618958))) (node (node (lf 13356032135) (lf 7084410014100092207262) (lf 2040055) (lf 13356032135)) (node (lf 6715326495144419672198) (lf 14027448519) (lf 3473717) (lf 6715326495144419672198)) (node (lf 417827) (lf 1843297) (lf 116558702215196) (lf 417827)) (node (lf 11363716799950764785684) (lf 16980484301) (lf 116560447045686) (lf 11363716799950764785684))) (node (node (lf 918828892453707908) (lf 55531042054213) (lf 2072827) (lf 918828892453707908)) (node (lf 120409073901723) (lf 14295916691) (lf 3490135) (lf 120409073901723)) (node (lf 1368103) (lf 107598678058756990325784612) (lf 12885426211) (lf 1368103)) (node (lf 16711688375) (lf 16040911023) (lf 14227767363) (lf 16711688375))) (node (node (lf 46731190542357) (lf 47833655336967) (lf 16779231422) (lf 46731190542357)) (node (lf 86441664369572614550798358) (lf 118211594469526) (lf 3416479) (lf 86441664369572614550798358)) (node (lf 1433763) (lf 8781695141208057757862) (lf 1925283) (lf 1433763)) (node (lf 12819341499) (lf 2007267) (lf 136352864600136) (lf 12819341499)))) (node (node (node (lf 13221568645) (lf 1564735) (lf 16980549861) (lf 136354877866086)) (node (lf 30238247673863) (lf 1679555) (lf 3457287) (lf 30238247673863)) (node (lf 123705863954585) (lf 8120868889) (lf 117657945423896) (lf 123705863954585)) (node (lf 1369121227842879504) (lf 15638012073) (lf 105565196386356) (lf 1369121227842879504))) (node (node (lf 110511187370119) (lf 12953559201) (lf 2023655) (lf 110511187370119)) (node (lf 10805780631) (lf 44535388905489) (lf 3408183) (lf 10805780631)) (node (lf 1466531) (lf 1843408) (lf 10940039198) (lf 1466531)) (node (lf 11437260579116744491030) (lf 139104127590573) (lf 136351656640566) (lf 11437260579116744491030))) (node (node (lf 113809185431687) (lf 112713432342661) (lf 2056379) (lf 113809185431687)) (node (lf 981886983818403986) (lf 1744981) (lf 3457381) (lf 981886983818403986)) (node (lf 127005338443943) (lf 9003056068993060733092) (lf 1597603) (lf 127005338443943)) (node (lf 12953493673) (lf 16040730801) (lf 15033172035) (lf 12953493673))) (node (node (lf 46732801122309) (lf 118210990497927) (lf 8389599329) (lf 46732801122309)) (node (lf 105014166282395) (lf 1108003719927611542) (lf 86871082516496) (lf 105014166282395)) (node (lf 3288703013) (lf 57731273498697) (lf 16912769148) (lf 3288703013)) (node (lf 1548349) (lf 2056419) (lf 15772319828) (lf 1548349))))) (node (node (node (node (lf 1204357) (lf 139101174472891) (lf 8121131109) (lf 126458199326806)) (node (lf 86321931657349) (lf 8486466157489704943750) (lf 3162371) (lf 86321931657349)) (node (lf 35736342749213) (lf 6510272585) (lf 86871619387416) (lf 35736342749213)) (node (lf 15906349229) (lf 15638257865) (lf 1597608) (lf 15906349229))) (node (node (lf 1105927) (lf 12953575607) (lf 16443416757) (lf 1105927)) (node (lf 118207768879251) (lf 1925327) (lf 3178789) (lf 118207768879251)) (node (lf 123705863905425) (lf 16846119067) (lf 15771828248) (lf 123705863905425)) (node (lf 12953460905) (lf 1925347) (lf 117659824472116) (lf 12953460905))) (node (node (lf 92919001391241) (lf 811075) (lf 16577650871) (lf 92919001391241)) (node (lf 32437673631771) (lf 14027432137) (lf 3375425) (lf 32437673631771)) (node (lf 10773348923200854310916) (lf 15101198496) (lf 123155906297886) (lf 10773348923200854310916)) (node (lf 12819292339) (lf 1958119) (lf 117660629778496) (lf 12819292339))) (node (node (lf 10403111059) (lf 125908377182341) (lf 1139548161054703804) (lf 10403111059)) (node (lf 103914654638229) (lf 134154714497172) (lf 3539303) (lf 103914654638229)) (node (lf 15637815465) (lf 108203214782563297027211302) (lf 14362001443) (lf 15637815465)) (node (lf 12953395353) (lf 130857454665904) (lf 16644595832) (lf 12953395353)))) (node (node (node (lf 1335431) (lf 106115557073053) (lf 8389566517) (lf 125359358771296)) (node (lf 117108525670533) (lf 128107132035269) (lf 3293443) (lf 117108525670533)) (node (lf 35736342732825) (lf 5839069209) (lf 98966247473176) (lf 35736342732825)) (node (lf 12819226791) (lf 15638241481) (lf 15033761888) (lf 12819226791))) (node (node (lf 13355786375) (lf 12819325087) (lf 7986798679) (lf 13355786375)) (node (lf 118209782161559) (lf 14027432133) (lf 3211569) (lf 118209782161559)) (node (lf 1335331) (lf 68725718491165) (lf 11275567132) (lf 1335331)) (node (lf 12550824083) (lf 16980484325) (lf 138550545711156) (lf 12550824083))) (node (node (lf 24740957921293) (lf 1859779) (lf 136905708437736) (lf 24740957921293)) (node (lf 102814874558611) (lf 5839167571) (lf 3342667) (lf 102814874558611)) (node (lf 125906229436549) (lf 1876069) (lf 12080021539) (lf 125906229436549)) (node (lf 12282405033) (lf 1958063) (lf 138551351017536) (lf 12282405033))) (node (node (lf 29139004465171) (lf 8412670172895966150788) (lf 139104597409980) (lf 29139004465171)) (node (lf 846764701413179532) (lf 1761367) (lf 3391859) (lf 846764701413179532)) (node (lf 1417379) (lf 131407143297191) (lf 15301640227) (lf 1417379)) (node (lf 864791196094234776) (lf 111830139851395718072385586) (lf 117661166649416) (lf 864791196094234776)))) (node (node (node (lf 873787397950718084) (lf 139100905971869) (lf 16712114405) (lf 138553498501216)) (node (lf 1237015) (lf 1044949476249731208) (lf 3514795) (lf 1237015)) (node (lf 88521357631641) (lf 6510256153) (lf 13087473688) (lf 88521357631641)) (node (lf 1450033) (lf 128108474212521) (lf 1925288) (lf 1450033))) (node (node (lf 40133315338247) (lf 1581121) (lf 16712130791) (lf 40133315338247)) (node (lf 7896026205551422750854) (lf 16040730831) (lf 3506485) (lf 7896026205551422750854)) (node (lf 811043) (lf 794719) (lf 123155772080156) (lf 811043)) (node (lf 11363716796102272647188) (lf 16980484269) (lf 117659958689846) (lf 11363716796102272647188))) (node (node (lf 17043571204103) (lf 55531042021381) (lf 16980599003) (lf 17043571204103)) (node (lf 837756402579759250) (lf 14698602707) (lf 3318163) (lf 837756402579759250)) (node (lf 56628540203047) (lf 130307766132933) (lf 12886237248) (lf 56628540203047)) (node (lf 12282306713) (lf 16040960209) (lf 14228676692) (lf 12282306713))) (node (node (lf 46732801155093) (lf 118211393167559) (lf 16779165886) (lf 46732801155093)) (node (lf 86441664369572614550765582) (lf 135254360342678) (lf 3383707) (lf 86441664369572614550765582)) (node (lf 1532079) (lf 9076870068535266164902) (lf 16643981347) (lf 1532079)) (node (lf 12685107355) (lf 2007251) (lf 138551887888456) (lf 12685107355)))) (node (node (node (lf 13221601413) (lf 35738356211759) (lf 16980549845) (lf 16643981419)) (node (lf 47832447000599) (lf 1794253) (lf 3178761) (lf 47832447000599)) (node (lf 123708011454623) (lf 6510157849) (lf 123155503644696) (lf 123708011454623)) (node (lf 11879702697) (lf 136904835670185) (lf 12080144436) (lf 11879702697))) (node (node (lf 110512261111943) (lf 869299194305052832) (lf 2023639) (lf 110512261111943)) (node (lf 10805780629) (lf 123709085573321) (lf 3473719) (lf 10805780629)) (node (lf 1859747) (lf 15101198496) (lf 11275583518) (lf 1859747)) (node (lf 11437512784544503578662) (lf 139104127393965) (lf 12885450816) (lf 11437512784544503578662))) (node (node (lf 97317584773257) (lf 125908377215173) (lf 2072701) (lf 97317584773257)) (node (lf 981886983952621714) (lf 5704818709) (lf 3539301) (lf 981886983952621714)) (node (lf 127005875364007) (lf 1892455) (lf 13422362659) (lf 127005875364007)) (node (lf 12953493657) (lf 15906709713) (lf 15033983072) (lf 12953493657))) (node (node (lf 86321931657363) (lf 127008023109831) (lf 8389599297) (lf 86321931657363)) (node (lf 105014032031895) (lf 6510272597) (lf 11275468816) (lf 105014032031895)) (node (lf 3288702989) (lf 66527500755017) (lf 12080971828) (lf 3288702989)) (node (lf 35738221977645) (lf 2056403) (lf 136353669906516) (lf 35738221977645))))) (node (node (node (node (lf 1335429) (lf 139100906021045) (lf 8121131093) (lf 15772336214)) (node (lf 117108525703317) (lf 1646665) (lf 3187075) (lf 117108525703317)) (node (lf 35736342749209) (lf 8120967255) (lf 10200834072) (lf 35736342749209)) (node (lf 7449468967) (lf 15638257833) (lf 13423149128) (lf 7449468967))) (node (node (lf 2617434119) (lf 12953575599) (lf 8121147495) (lf 2617434119)) (node (lf 87421443301511) (lf 1794243) (lf 3195179) (lf 87421443301511)) (node (lf 123708011454617) (lf 137453652033690) (lf 136349643374616) (lf 123708011454617)) (node (lf 11879653521) (lf 2056427) (lf 123157382692916) (lf 11879653521))) (node (node (lf 110512261243017) (lf 1614019) (lf 2039929) (lf 110512261243017)) (node (lf 50029859676187) (lf 15101206733) (lf 3408193) (lf 50029859676187)) (node (lf 125905692598437) (lf 6913040483) (lf 136350046027806) (lf 125905692598437)) (node (lf 12819292327) (lf 16040911055) (lf 123158187999296) (lf 12819292327))) (node (node (lf 14161240211) (lf 7822338331541218279556) (lf 139105000128700) (lf 14161240211)) (node (lf 6936696433977169445004) (lf 1098995421161226388) (lf 3211631) (lf 6936696433977169445004)) (node (lf 8560081976655523119240) (lf 128108608643271) (lf 14362632278) (lf 8560081976655523119240)) (node (lf 16711688361) (lf 129757943038128) (lf 16912449603) (lf 16711688361)))) (node (node (node (lf 1597575) (lf 139101174472877) (lf 7852564533) (lf 126458870415456)) (node (lf 117110136348821) (lf 1044949476249747652) (lf 3326211) (lf 117110136348821)) (node (lf 53328528777241) (lf 8120885273) (lf 100065759117336) (lf 53328528777241)) (node (lf 12819226767) (lf 15638241449) (lf 15302197348) (lf 12819226767))) (node (node (lf 11208417415) (lf 12819292335) (lf 7986798647) (lf 11208417415)) (node (lf 118208171532435) (lf 15906513101) (lf 3375413) (lf 118208171532435)) (node (lf 303139) (lf 52232909938719) (lf 98966515908636) (lf 303139)) (node (lf 1482805) (lf 15906676941) (lf 12214362166) (lf 1482805))) (node (node (lf 42333143965709) (lf 1613893) (lf 2056315) (lf 42333143965709)) (node (lf 120407060603027) (lf 14430150867) (lf 3391821) (lf 120407060603027)) (node (lf 6641602578041397330052) (lf 107598678076773038304280644) (lf 12080930868) (lf 6641602578041397330052)) (node (lf 12953510057) (lf 16040714415) (lf 13422362691) (lf 12953510057))) (node (node (lf 46732801122323) (lf 1630279) (lf 16779231470) (lf 46732801122323)) (node (lf 1302559) (lf 103367511432038389123694614) (lf 3252619) (lf 1302559)) (node (lf 1532077) (lf 9076870068535266394310) (lf 15435874339) (lf 1532077)) (node (lf 1116992775226982552) (lf 2023669) (lf 123158724870216) (lf 1116992775226982552)))) (node (node (node (lf 872488965) (lf 139100905906333) (lf 16712114389) (lf 136354743648356)) (node (lf 30238247673875) (lf 12175328519692063703106) (lf 3547567) (lf 30238247673875)) (node (lf 106113677910173) (lf 8120868937) (lf 109961363914776) (lf 106113677910173)) (node (lf 35737416622097) (lf 16712016073) (lf 16644374648) (lf 35737416622097))) (node (node (lf 9740205138888510980100) (lf 11806208975238779502624) (lf 16712130775) (lf 9740205138888510980100)) (node (lf 1253401) (lf 16040714439) (lf 3522869) (lf 1253401)) (node (lf 1351843) (lf 794717) (lf 136349911810076) (lf 1351843)) (node (lf 12685058197) (lf 15906480301) (lf 123157516910646) (lf 12685058197))) (node (node (lf 25840603766799) (lf 117111747322053) (lf 16980598971) (lf 25840603766799)) (node (lf 981871590655615122) (lf 14430134419) (lf 3514795) (lf 981871590655615122)) (node (lf 56628540137479) (lf 9003074085041039229124) (lf 1597475) (lf 56628540137479)) (node (lf 16711606441) (lf 16040960177) (lf 14362001475) (lf 16711606441))) (node (node (lf 29139004465157) (lf 113812943986823) (lf 16510730430) (lf 29139004465157)) (node (lf 88521357615255) (lf 1108003719927611542) (lf 3178881) (lf 88521357615255)) (node (lf 1532067) (lf 1908841) (lf 16644333688) (lf 1532067)) (node (lf 12819325083) (lf 2056439) (lf 117661971955796) (lf 12819325083)))) (node (node (node (lf 11074183301) (lf 35738356211743) (lf 16980549813) (lf 16644923512)) (node (lf 30238650327059) (lf 1925325) (lf 3490073) (lf 30238650327059)) (node (lf 123705863938201) (lf 8120967193) (lf 125354526933016) (lf 123705863938201)) (node (lf 12953460911) (lf 909419) (lf 13087703092) (lf 12953460911))) (node (node (lf 92919001325701) (lf 1597507) (lf 2023607) (lf 92919001325701)) (node (lf 720660063086346376) (lf 14027448521) (lf 3506487) (lf 720660063086346376)) (node (lf 1351717) (lf 1843360) (lf 10603749406) (lf 1351717)) (node (lf 11437512784544503578646) (lf 9298226494919463764140) (lf 13087801408) (lf 11437512784544503578646))) (node (node (lf 7674638247921714299016) (lf 117111478853765) (lf 8389615725) (lf 7674638247921714299016)) (node (lf 85837127663781805736280084) (lf 102762974726246480931749908) (lf 3359079) (lf 85837127663781805736280084)) (node (lf 6715398561535624495238) (lf 108203214782563847118798918) (lf 13423108168) (lf 6715398561535624495238)) (node (lf 12148088985) (lf 15906513073) (lf 15301640259) (lf 12148088985))) (node (node (lf 117108257235091) (lf 7896134315035445444742) (lf 8389402689) (lf 117108257235091)) (node (lf 855771900802187414) (lf 5839167561) (lf 123154966773776) (lf 855771900802187414)) (node (lf 12685025453) (lf 66527500738633) (lf 12215189558) (lf 12685025453)) (node (lf 35738221977629) (lf 1859795) (lf 138552693194836) (lf 35738221977629))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18962fb83070bf1 0x189418983010c01 0x88c11381788c4b 0x136627984d88447) (w 0x11a623683f108d1 0x6ac20880750365 0x189e21e82f088db 0x51225cc4f50971)) (q (w 0x42428487094a 0x14c02d805e828b 0xff423740538552 0x84134405b87f2) (w 0x118c17082e5075a 0x17e168841d08aa 0x3a407681f501b9 0xbac1fa82e281d3))) (q (q (w 0xb8e1fe82e481db 0x6fa175c41d08c6 0x18a605084a58356 0x1074315c45308c5) (w 0x18be21e82f48c5b 0xfe417c46318152 0x97c17342f385e6 0x1c40d946338122)) (q (w 0x172c0f585808c6b 0x18e6209862a8c6f 0x18ee20c841f0c45 0x160231ec3f708c5) (w 0xd7a0eec1df03ba 0x114c233463f868e 0x190e0f5857c8c83 0x13cc26346458b56)))) (q (q (q (w 0x19260f486368c8f 0x18dc32481e50b2d 0x1926164833a8c6f 0x82c325c41f0c81) (w 0x126427583ec8417 0x13ae209844c8933 0x165a326c4170899 0x119a327c1df03c6)) (q (w 0x12ba328c4530426 0x19560de86538972 0xa421b0c37706c1 0xe541ab465784ba) (w 0x8dc32384b08cb3 0x196e13c82f68c8f 0x142c28881e70a4d 0x95c170465d8c6e))) (q (q (w 0x198632786448cbf 0xbe2331c45308c9 0x183217cc43d04f6 0x12e4262466586f2) (w 0x19a612b80ec8ccf 0x6d2335c2c90689 0x104c2d6466d8356 0x125425044198832)) (q (w 0x166c0f2857c892b 0x135426541dd83ba 0x12860b482970956 0x119a265c27b0029) (w 0x7ec233466f883a 0x10ac32a866c8ce3 0x107c23346558356 0x10741724215842a))))) (q (q (q (q (w 0xa4415682928ce7 0x19de27984b08ceb 0x17962bb85e50029 0x19e60ea81eb0b75) (w 0x17ca33dc3b308d1 0x3b233ec58703d6 0x5e233fc2570102 0x10cc275422b8456)) (q (w 0x134626b84d08d03 0x1a0e2d381270b35 0x1712265c2490995 0xcfa342c601024e) (w 0x13d426f46878236 0x13d622a832689bf 0x1902255c4ab02d1 0x46c1a14689883a))) (q (q (w 0x16340f586128d17 0x1a3e15883e08d1b 0x33e16c80cf064d 0x12ea16cc3f108e5) (w 0x6ac25881bf0926 0x124e21584090cda 0x12c629d85410029 0xd6a29dc1eb0b15)) (q (w 0x75c285454184ba 0x114c237450f8a1e 0x12a427784888d23 0x84c0bc44ef8002) (w 0x6ac0d84207840e 0x1a4e06583268427 0x5e234ac1ab0379 0x123a34bc209042e)))) (q (q (q (w 0x135c269448f8922 0x134e22a84008923 0x162a34cc3f108dd 0xedc154469b83ce) (w 0x9241f283e30566 0x57c0bc81630d3b 0xe9c22c845b031a 0x4e421a846f08ee)) (q (w 0x57e1b6836b0066 0xf820b1c1c708ed 0x57a0c0c3e50302 0x57e1b6843502c6) (w 0xefa0b1c4310c51 0x5e20e3c3e10302 0x1cc297436b88b6 0x122c24480008a5f))) (q (q (w 0x32606480fe8913 0x5e2245c4970981 0x1d4336415b82b6 0x125e24b84b68983) (w 0x15f225bc4ef02d1 0x12a40b444ef83ce 0x18a622c846e8953 0x1a7e20880750369)) (q (w 0xd62297c0750a5d 0x121400043bb8776 0xe9c1b54485890e 0x4bc099869e86d7) (w 0x1a7e2298470890f 0x6ee0e183eb0375 0x3b20e1c26506b5 0xb3c17a43eb84ca)))))) (q (q (q (q (q (w 0x1a8e32981b28d43 0x1a961ad82b106b1 0xf8a19ec2b30679 0x1282353c3e5055e) (w 0xbc2063c0c5018e 0x89423946a985aa 0x138e27484e28d57 0x17aa356c2c10685)) (q (w 0x15c06346af872e 0x15402b84b68d63 0x3cc07a80c50186 0x13a426d40578206) (w 0x136e1278352896f 0x2359c3ad08c9 0x8bc115448f891e 0x1400180b48457))) (q (q (w 0x1ad61a38362816b 0x11c235bc42d04e2 0xc342f946b986d6 0x83c10281788d77) (w 0x1af61a4836e840b 0x118a35fc24f051d 0xf341b546c186aa 0x11ca361c47708e6)) (q (w 0x1b1e0df86c58436 0xdac0bc822d08e5 0x11d41fb84768d93 0xa16124828488eb) (w 0xd2a140c2490501 0x92413f434b849a 0x9b6123826c84ff 0x9a2133c24704cd)))) (q (q (q (w 0x91c1354269848e 0x58609c816084d7 0xefa141c2490505 0x4dc0a743bf8742) (w 0x54609b8150829f 0xf0a23bc4370c99 0x102433643c3873e 0x194620f86508cdb)) (q (w 0x130217cc0b105f1 0x10842a044c18822 0xeee20d83ba8a83 0x1ada0e1c4210385) (w 0x102432a46b786f6 0x5c60b8869c8cab 0x14a02fc2a700bd 0x4bc0a24053801e))) (q (q (w 0x62468000828b 0x5a2015c49b0055 0x130c0f84169894e 0x1236264829683e3) (w 0xaaa14bc4cd052d 0x13b41f642ab899e 0x7c627981f087db 0xfb2155c4f30555)) (q (w 0x13a401543ed89e6 0x126e26b849e8057 0x5a224fc4d70945 0x13c4246416989e2) (w 0x626a8000891b 0x52150c2a10029 0x91c00a424b8496 0x128e2ab8014848f))))) (q (q (q (q (w 0x5211fc23f0029 0x93400a42498492 0xa6e14d8014849b 0x52153c2a70029) (w 0x174400a44a78b0a 0x13262ea80148987 0x52266c5bf0029 0x176400a44cf8bd2)) (q (w 0x135e28a801489ab 0x52274c5dd0029 0x4c15440158b3e 0x13b62ad82a88027) (w 0xaa2004c0090551 0x15cc276400f801e 0xd2e09e834a8553 0x8fa251c12d0945))) (q (q (w 0x4f4126423f8ab2 0x129e2a584a6849b 0x1322261c55f0985 0x155426644c98ac6) (w 0x133e2bd84ce899b 0x135a26ac56709a9 0x15ac27444d78a12 0x562a7801489d3)) (q (w 0x14a02fc29d00bd 0x199c11b40538006 0x92a14ec21f02c6 0xb9407682d304be) (w 0x97414a44ed883a 0x4c2f244f1871a 0x13ce30f8009001e 0x145610f80a1037d)))) (q (q (q (w 0x155e1d782c707c1 0x17aa2adc18508cd 0xf8a2b9c3010616 0x8ca2c2c387078a) (w 0x114c34884730322 0x13c15d82aa8b3f 0x13e1d5832d04a2 0x16a2128c2c10675)) (q (w 0x3d2155c4050812 0x3d402c80f30d62 0x3ce0ff829c80b3 0x3d60d586a302c5) (w 0xc542fe429d843e 0xcb622984728577 0x1a4a04bc0970911 0xcb21d5c45505aa))) (q (q (w 0x115c23345a9887a 0x174613a86268b7f 0x15b22eac2290479 0xd46097813506a2) (w 0x6fa04bc09b012d 0x10f423c409b8132 0x1766212863288f3 0x177611183b50cc5)) (q (w 0xd8a08bc1170ba9 0x11ca013c0270052 0xf141f24029887a 0x17a61a3834e86c7) (w 0xdba319c2cf05c9 0x199e1e2838504f2 0x91a349c4270d69 0x173234ec1370046))))))) (q (q (q (q (q (q (w 0x7022e6c48108f6 0xf2c34846b18132 0x1b2e00982488d6b 0x5761e4815d06e1) (w 0x4c004800f09a9 0xb3c31346cd8c0e 0xb3c17d46cf84f6 0x1b4e11186c28da3)) (q (w 0x68c0cf82230d71 0xe141e286a68d73 0x13ca36ac3c50d72 0x9a236bc2bf058a) (w 0xfec1b846d98012 0x1b6e1c183c508de 0x57c23783fb06dd 0x57e1c186db078a))) (q (q (w 0x1b0a1c1c48b09c9 0x67c0bc448b8462 0xe9c237419f8346 0x9ec36546db8746) (w 0x20c12446cb84ea 0x1b7e16785d88dbb 0xd2a370c25b0529 0x6c147434b874a)) (q (w 0x20c173401b8526 0x1b8e1e581c6874b 0x11c2372c3b30c59 0x1132238c3cd0462) (w 0x6dc17246e78866 0xc742f946e988ce 0x87c0df46eb863e 0xac413446ed8132)))) (q (q (q (w 0x8740aa81bc8ddf 0x55c0e0421d885e 0x12a400080970de3 0x139c1e140018956) (w 0xf141c2836e812f 0x12ae21e86668787 0xa02000c42f0001 0x3721b4c369056e)) (q (w 0x10fc34f44e780ca 0x1bce1d684628ccf 0x1ae216fc4d105bd 0xbd2268c43b078a) (w 0x11ec2cc46b98152 0xee01d824a8deb 0x166237bc34906b1 0x84432046f988fe))) (q (q (w 0x1bf616782e08df7 0xb8237fc4330659 0xb241f3470184ba 0x1c1615e833a8e07) (w 0x6f609881330379 0x2cc383c1eb0b05 0x97c170470981de 0x6cc2e984030e17)) (q (w 0x179a386c1ab08da 0x125406f83290b52 0x1c4086870d096a 0x3f4298851303fe) (w 0x1c2429f80cb0152 0xbd4032823f0182 0x32e2d78323086e 0x32e065833f0bb5))))) (q (q (q (q (w 0x105c319802105c1 0x32c2e783190ba6 0x8fc28980b301ee 0x1c1c21b832305ea) (w 0xca623385e68197 0xc8c17a80650195 0x8417240cb886e 0x1c3620b870985c2)) (q (w 0x1c3e2de81e70b05 0x7842c140cb8196 0xcfa065c0cb0b3a 0x6ac3634711824e) (w 0x175c18685ce8d8f 0x192418485da8e27 0x160a389c5d70e26 0x1c1c28947158732))) (q (q (w 0x11d2065c0cb0e26 0x89e1138713879a 0x160a38bc3b50da5 0x76c2c1471983ca) (w 0x1c7603280b28e37 0xc8c19f862f023a 0x1c8618785d68e3f 0x178c38c85130e3e)) (q (w 0xc6c2e9471f8196 0x23412f80ec8e47 0x6cc03885308e4b 0x119c0fd82110e4f) (w 0xfbc38b47298bce 0x179c102846708d2 0x1c7c2ed847b044e 0x178c19285e10ab2)))) (q (q (q (w 0xdfc1a742278196 0xea41d685df080a 0x174a38bc2450482 0xb242e7805f062e) (w 0x176c2f3871f8676 0x16f406585e30902 0x11f42f1472b844e 0x16f423e872a8e5b)) (q (w 0x32e06585e3044e 0x89e21d83c508dd 0x18c2395c4810b79 0x12042ed472f859e) (w 0x11f42f347318b7a 0x2402880e88e67 0xcf42f0823f01ae 0x1ae431782f100ca))) (q (q (w 0x1943174051887a 0x1ae4028811f01ae 0x46c06b4051887a 0xcf619f80e9823e) (w 0xcf2028c05105ae 0x179a028c05100c6 0x173c27686b98e5a 0x18c180830b0ba6)) (q (w 0x175c223855901d2 0xb04004405180a2 0x1442f08341058e 0x3a606587310b7a) (w 0xd0416382c10025 0x144074823f0bc2 0x14606585bd0e62 0x8fa074c3cb08e9)))))) (q (q (q (q (q (w 0xb041a0c0130012 0x1cc603c81b28e5b 0x53a331c3ad0cc5 0x1c64028414f8306) (w 0x60e220865a80a3 0xb9a32dc2c70e59 0x7dc23942e784ba 0xfbc03180db0e5b)) (q (w 0x234391473587e2 0x1cd628987350e6f 0x4742ea81a503dd 0x7be223847b0bb6) (w 0x35c0fa81f90652 0x18c289873701b6 0x32c031823f0e6a 0x11aa06bc71b00a2))) (q (q (w 0x48c19f4329883a 0x175623d85db08d7 0x17542f3841d0df5 0x137424b87288bab) (w 0xb942e7871707fa 0x6ac2ac84ed05d6 0x13b620e845d0812 0xd3a37dc31f0bb5)) (q (w 0x126425b845f0892 0x80c0d984af0966 0x14c403884ed0bce 0x91412082430baa) (w 0x6ac02885130856 0x1c6c2ce84090b5e 0x144c39180d70bbe 0x11c406c40d780a2)))) (q (q (q (w 0x198c0fa8211040a 0x179c20d8453087a 0x8462f0855908f6 0x106c229820f08c9) (w 0xbec33582808483 0x374273812300ce 0x8a41e583c501b2 0x37621e847308de)) (q (w 0x8f404c821b037d 0x45e08b81230a7e 0x10ac08b81ef01b1 0x16bc2ce81ab0a26) (w 0x7ec106872681b3 0x126425d84af01b2 0x179c06e844f07da 0x5bc0d183b10482))) (q (q (w 0x17842ac843d0da6 0x144c21582450486 0x10242d781ab00a2 0x8442ed871b0b3a) (w 0x144c39080cb01ae 0x1ccc2de40cb80a2 0x19cc2e940cb8196 0x144c03180670636)) (q (w 0x1c2a033c0cb00a2 0x173c2eb82cf083a 0xc6c190830f0ba6 0x3661d9846281af) (w 0x32c02880d70a25 0x11c2028c067047e 0x104c320406788a6 0x35e24b84dc8197))))) (q (q (q (q (w 0x1b9a06ec43705e9 0x6ac04d4117872e 0x68e20982e48137 0x7be02887070bc5) (w 0x11ca106c39d0b05 0x1cb207ec0b301fa 0xf041af41f983f2 0x8f62f0865a8423)) (q (w 0x3f6317806501f9 0x174c07e83030bad 0x11341f883f5082e 0x178c21981ef0a26) (w 0x105c31940fd80a2 0x178c38a80fc83df 0xc417a405180a2 0x10dc167803185e2))) (q (q (w 0x8fe21b844c81fb 0x80423642418826 0xc41fa844c8487 0x91638a8051086e) (w 0xbda17dc3ad06b1 0x10d40af434f805e 0xfe41aa844c82bf 0x9a21d8c2eb01da)) (q (w 0x144a21ac3ad0766 0x1b0a224c30d0d0e 0x3540b781f70866 0x144a227c559023e) (w 0x112419f844f061a 0x11262eb85db0016 0x173c227c6490bb5 0x112612280510892)))) (q (q (q (w 0x1b9c20b82fd0ba5 0x9142eb820d08bf 0xc142e7420d8892 0x112412285d7041a) (w 0x6ac20681b2841b 0xb9e21082e6848b 0x1126167841d0cbd 0xc9622b832501b5)) (q (w 0x119620e808705c9 0xafc14a446d859e 0x178c38c872a88e3 0xc7c2894499841a) (w 0x126610685e30932 0x119c0fa871f01b5 0x144005841d064a 0x12642ed820d0bc6))) (q (q (w 0x13b620d86f2864b 0x178c19283010ba5 0x47c19f4325841a 0x12642ed83250a63) (w 0x14fe1fe8466864b 0x178c192830f0a25 0x10743914325841a 0x7dc2d4455988ce)) (q (w 0x36e00580db03ef 0x36c191c3230c5d 0x2c0fb80d50162 0xfdc1fe80308163) (w 0xcfc071855881b7 0x175c058851301b6 0x178c24c85db064a 0xcf2058c051041a)))))))) (q (q (q (q (q (q (q (w 0x2c405583230016 0x176c02883250bae 0x6ac1f640518932 0x83402886b88163) (w 0x7de0d581b280a3 0x173a191c499089d 0x1c6428983230642 0x8342f180510b7a)) (q (w 0x106c1d6862a80a3 0x8f6007823c841b 0x22e045825d01d9 0xd02191c2d305c9) (w 0x178411e4325801e 0x1784192423d8582 0xb9e16982e6864b 0x3aa19ec41b0d65))) (q (q (w 0xb1c1a240eb823e 0x113e22c83268683 0xb1c19d449985a2 0x167615a84748ab3) (w 0x16be17083fd08c5 0x175620e82ad055e 0x8f22efc2d109e9 0x14419d82c70932)) (q (w 0x14416a844e8933 0x12642e983010bae 0x178438283248bc3 0x12642e983170b9e) (w 0xc94161833a864b 0x12642e983170b9e 0x126616a8030864b 0x11341f883f5064d)))) (q (q (q (w 0xc942f180510732 0x10cc19d823d0b06 0xcec16383250bc6 0x8f610081b080a3) (w 0x176a192c2d70305 0x104c2f3805108fe 0x1c3c1cb8437089a 0x14422f85da8ba7)) (q (w 0x117e2e985d7072e 0x173c383831d0a25 0x117e02885db08be 0x117c2f180510df5) (w 0x174e15f83e48b9f 0xf8a2ebc43d00cd 0xa0417845e1879e 0x173c38c85128bcf))) (q (q (w 0x1442ed84810b7a 0x1bf2028c45f0bc6 0xb5417a445f84ba 0x173e0ea85828b7b) (w 0xffc1ad814f06ad 0xb2414a414f87ea 0x1fe03f82e68bb7 0x142173c41d05c1)) (q (w 0xac413640518b9e 0x1b8a2e7c28f0036 0x1322315c2990582 0x17ec00780090026) (w 0xadc01682848c67 0xdba32dc28f052a 0x110413f436f8876 0xdd232fc37106e6))))) (q (q (q (q (w 0x13ea1bac3c50876 0x13d2085c1130216 0xfe4239411385aa 0xb0c00744fb87fa) (w 0x8ac3334663857a 0x6140f981788ccf 0x117a359c46708c6 0x10f4354445f8842)) (q (w 0x1b8e0f085488d73 0x8f609781330479 0x8f2379c1eb0a91 0xe6c2a4423d881a) (w 0x1bf623e85748df7 0x4d4097825306a5 0x1c16240855284a7 0x15920e6c1cd0a91))) (q (q (w 0x15ba255c4290956 0x4c413782790d26 0x1c1e0ef85488d27 0x15bc0a483ad0ded) (w 0x107c1bf837d0ada 0x86c2d4414986ee 0x1bde215837d837a 0x2400780130945)) (q (w 0x70404e85648947 0x10ac09981310dee 0x1c1c18d85068e17 0x15740a485488e1f) (w 0x101426d41498c92 0x117c167856d05ce 0xc3c19085650aba 0x136438785610292)))) (q (q (q (w 0x4d4097870b0976 0x7342a887070a0e 0x154c0ed85488293 0x5243718574839b) (w 0x101604e81c08293 0x15a42a481db0e09 0x52637185750292 0x117e1e2843b0d3d)) (q (w 0xfb2001c00304d1 0x4d4099840b059a 0x4cc098840487db 0xf141b2856e89b7) (w 0x1b8c37e43658782 0x5260e681490af2 0x7361b982b30cbd 0x154c1b9c1e50a91))) (q (q (w 0x5242a682010cbf 0x153420681b08dc7 0x4cc33b812f0292 0x11ec2b446e38dc6) (w 0x52411e854c8e0b 0x1c2e0e785488e0f 0xc3c2ba81e70a91 0x1b8c28387070aa6)) (q (w 0xf2c2e946e38cee 0x1c1e20b86e68ba7 0x6c2387c3990a91 0x75c2a4446188c2) (w 0x11f438bc5750e2b 0x1542385c70b0aa6 0x4cc098870b080a 0x11d2202c6e30976)))))) (q (q (q (q (q (w 0x1a2c20b86e707b2 0x11fc23e85690aea 0x101428385610aa6 0x28429c81bd0436) (w 0x1b8c25d85510382 0x1a2a0dec1330262 0xdcc0de46e38592 0x15220dec4050a0e)) (q (w 0x101428381bd03aa 0x10160e08550837b 0x86c21982d90dcd 0x5242a681310d2a) (w 0xc042ba42d98e1e 0xb660de82d90e17 0x12ec33b846107d9 0x1034097813305b2))) (q (q (w 0xb660de81490a9a 0x11f40e8c1d10aa5 0x15d21f6c2d90aa2 0xb642a883ed03b2) (w 0x130432984da85b3 0xfb60a4854d025e 0x141a230c7150aa1 0x6f60de82d90606)) (q (w 0x4bc09986710361 0xb660a4854d0822 0x1c2c1f686f30a0d 0x15821f6c70b08c2) (w 0x1b9a230c3ed0e0e 0xff417444c1883a 0xea412783290de7 0xd441a9806b03f6)))) (q (q (q (w 0x125c26c81b50362 0x103c35b84e509c2 0xe242ae856d0ade 0x4cc098839d0726) (w 0x5242a68135025e 0x15e41f68561083a 0x15242308377037a 0xd4620e86708653)) (q (w 0x15d424086870ad1 0x70405085390652 0x8121c4c1330262 0xe2432f4461879a) (w 0x138602380be8713 0xb921c4c3890a0d 0x7ec29cc41d0a7e 0x19dc33681b100d6))) (q (q (w 0x4bc09983890976 0x6f42bc83ed0ac2 0x153419485750812 0x12040e843898292) (w 0x7fc388855283a3 0x7ec29c80870a56 0xcb229cc1490a9a 0x190431681850456)) (q (w 0x10742b8812d087e 0x15840de85790a7f 0xe261c4855107da 0x12e426d853f0aa1) (w 0x19040fd81b1095e 0x158420e812f0266 0x10240de857907da 0x5242a683290aea))))) (q (q (q (q (w 0x1c5c2a841bd8712 0x6f60de84310852 0x72410d81bb0aa1 0x4c43178473012a) (w 0xfc40de8565086e 0x8f425784b907ea 0x104c2bc81490a9a 0x10dc1cc844c8377)) (q (w 0x6ec0de8565047b 0xe6423b41bb8a92 0x6ec0f385528653 0x14c42b441bb8a92) (w 0x14ac0dd85750902 0x15d420481b500f2 0x158409781330376 0x197c0a4854d083a))) (q (q (w 0xfb62b884a28713 0x15d4204837f04a5 0x94e0a4854d0376 0xdfe0dd83130ae9) (w 0x12ac04a80ad0809 0x159409981310306 0xfcc0dd8575037a 0x1a4c35f418387ea)) (q (w 0x60c2b7837906a6 0x159409a812f0592 0x6ec2ba8409037a 0xdfc2b481490a9a) (w 0x137c25b82530aba 0xe2425784b30972 0x10742b0841b0ada 0x94e05283248307)))) (q (q (q (w 0x2b42a8842b0381 0x15940998131012a 0xc960dd8575037a 0xbd21bfc53f0ac1) (w 0x158416c83f707fa 0x6c40de85650a72 0x6ec2ba8409025e 0xe2609981490a9a)) (q (w 0x10160de85a90ac9 0x19dc1c484810ad1 0x4c421586950976 0x5242a681bb0aea) (w 0x117c11786b28947 0x4b4213856f08a6 0x117e0dd85750ae2 0x9bc23784df06c9))) (q (q (w 0x114c1c482f3095e 0x111422f81d10ad2 0x4d409884a30aa2 0x6ec2ba81bd0aca) (w 0x7461b985530306 0x7460e8821b0809 0x12042a985dd0809 0x6ec2ba8571025a)) (q (w 0x14ac27380ea86cb 0xb6403c845708aa 0xd942b485390ac2 0x6d40d8806b03f6) (w 0x2a419284bb0cee 0x4bc099818303a2 0x15d420481bd0aca 0x3ae0a4854d0376))))))) (q (q (q (q (q (q (w 0x121c0fd866f0ac1 0x102409781330362 0x5242a681bb0aea 0x15d418d837e8307) (w 0xed423441d18376 0x8bc115869705b3 0x15942b8812d0b52 0x194c0c1422f837a)) (q (w 0x1544215845306fa 0x141c0de8565045e 0x60e0dd857501d6 0x86c32a81d10aa1) (w 0x14ac0388131065a 0x15d407585070306 0x4bc0a4854d0376 0x3ae0de8565087a))) (q (q (w 0x60e0dd831f0ae9 0x7460dd84810ae9 0x1074369820f06c9 0x15c409683130ac2) (w 0x154c21e81bb0aea 0x15a40de856503a2 0x8be37d80ea83a3 0x1582192c33f03a1)) (q (w 0x1bdc2a8853f062e 0x6f42b284af0972 0x8bc2ae81bb0aea 0x154c29581ff0362) (w 0x7441928127023e 0x15d4204812f0266 0x7460a4854d0376 0xfb2117c2cf0ce5)))) (q (q (q (w 0xa342ea82c100be 0xb3c20e82e10676 0x158407581bd0aca 0x141c0c185690636) (w 0x15e40dd857503a2 0x3ac0dd86fc81d7 0x11bc1e282808307 0xfb422c86b90932)) (q (w 0x7461a186ad058e 0x11ec2b481270cd6 0x154c07581bb0aea 0x6f42b2843d0306) (w 0x19ac21e81d0851b 0x3ac38281bd0aca 0x15920e8c1bb0aea 0x1c12014c1bd0052))) (q (q (w 0x1954038852b0246 0x4c410d82250aa2 0x15340dd8575025e 0x137c1b043258292) (w 0xb1c1db84af07ce 0x15bc1f681b1084e 0xf041e283cb0406 0x48c36984750a56)) (q (w 0x4d409781330262 0x6f42b2843d0812 0x5242a681bb0aea 0xa422d819f08b2) (w 0xa3428381d1064a 0x154c096857101d6 0x6ec2ba87050306 0x144289402981d6))))) (q (q (q (q (w 0x37616780dc80a3 0x1452075c4210e01 0x41407941238862 0x4b6152862a81e7) (w 0x4be14f843b0da9 0x107404782e30429 0x6d406b8352811f 0x10b430d40d7881e)) (q (w 0x9c41af41318852 0xe0c0e04133868e 0x1b7209ac4310d6e 0x15a0a4c2e50122) (w 0xa406340578052 0x60e0148484818f 0x12220cfc029091d 0xa402c41b58052))) (q (q (w 0x6ee01484a880b3 0x12820b4c02902d1 0xa400041bd8052 0xdc0c1849c8003) (w 0xde21986908053 0x4c004800f09d1 0x118434f41d18c22 0x162418c8586842b)) (q (w 0xc8418c85fc84e3 0xa7e0388532851b 0x49c1a2407580ea 0x56e09c815a854b) (w 0x6c40d980190289 0x5ac0ba82188033 0x10440ff8730828b 0x17b418b85f685c7)))) (q (q (q (w 0x22407643258ae6 0x2740df425f84be 0xf8204ec1ab0862 0xd7e1d083a30592) (w 0x16521b0c38106e1 0x11f43104365834a 0x84031824886e7 0xe9c20e84628043)) (q (w 0xb3c17340638742 0x1074167870886fb 0xe9c21e846e86ff 0xc2c30343838746) (w 0x18441af85f10706 0xd7e1b285c90902 0x187c1b2c4330db5 0xc42f3435f86be))) (q (q (w 0xd7c0b285948713 0xd7e05482f282cb 0xa021a7c033069d 0xc842f843a78066) (w 0xe841d183e30736 0x16541b2861f02ca 0xc0430f41658a4a 0x2341f543a186ca)) (q (w 0xe8e1fa82f4811b 0xdcc03183a10bf5 0x18e1b2861f0b92 0x59403181e50b29) (w 0x18c1c1860680c7 0x1ee03d81b480c7 0x1a4208cc119067d 0xdd20b2c3c50876)))))) (q (q (q (q (q (w 0xd241b74365870a 0xd821b9c381078a 0xd2621d8349078a 0xd5a1b0c43f0d55) (w 0x18c111437587f6 0x5e603181788447 0x1a5a029c06300a5 0x18c0e3438380c6)) (q (w 0x8ae031822a838f 0x81a102c0630409 0x18c364420780c6 0x2603180088743) (w 0x4a007c063001d 0x18c369401380c6 0xfb603186d887d7 0x1b2a202c06309a1))) (q (q (w 0x18c359442980c6 0x1186031866688bf 0x56a242c0630cc5 0x18c10a415b80c6) (w 0x856004801480c7 0x16b2243c013099d 0xe6c2ed448988f6 0x3c10a448f808e)) (q (w 0x4c25342158026 0x8c4389449d8012 0x121a251c2070943 0xd4a243c009001e) (w 0x1e42864353868e 0x1c0a254c52f0a06 0x128c32544ab8736 0x77623e81dc8947)))) (q (q (q (w 0x13a2259c47d0b35 0x5e225bc07d010a 0x59c268c19d0342 0x7942e344db8736) (w 0x141e15b846e89cf 0xe6c1484513850a 0xcc1b682848a2b 0x107c22980d886db)) (q (w 0x10ec1e9869e8a4b 0xb241cd83e487a7 0x16340e785c68a57 0x139e273858c8a67) (w 0x5060fe81410361 0xdd20fec00f0939 0x13b41c783ad0836 0x127608f84e086eb))) (q (q (w 0x1ce29a80730a39 0x17920a3c1470775 0xdc2051c0a3014e 0x6041b540a78792) (w 0xeb41c783588777 0xf2624583a086b3 0x29a245c2270c35 0x14da053c17902b6)) (q (w 0x56e0358079093a 0xf9a064c22d0191 0xa7433c449d858a 0x48e0d5812289c3) (w 0x10c621684310b71 0x140a29cc1eb0a51 0x1a1c29345038656 0xfcc320453f8c26))))) (q (q (q (q (w 0x15261c1846687e7 0xd62118c23108bd 0x64422f454d826e 0x10cc2a8c46f08e6) (w 0x7642bf455388a6 0xe44226455d8a16 0x2c620880b08ac3 0xf922b2c1e70a15)) (q (w 0x8143204569878e 0x9840a6835a8adb 0x98620d82fa829b 0xf4a17dc1e50a11) (w 0xd6e102820f0446 0x4c004800f0985 0x29e21d80a687a7 0xf9a2b4c2bf0ad1))) (q (q (w 0xc9a2b7c2c50766 0x15c61fa83f101a2 0xe0c10b83cd08c1 0x15ce1dc8462842f) (w 0x11a210cc1f30431 0xe0e1c18179077a 0x15821dec1ab05c5 0x106c1ac4561882a)) (q (w 0x153609e854c86b3 0x7da0a6c4230299 0x110c0ae41f78812 0x102620d857282bb) (w 0x502099c42d0265 0x10940a44141881e 0x16608180588293 0x4ca081c41b0a99)))) (q (q (q (w 0xe5c2c3413386f6 0xdee17f84130dce 0x1b9a20dc4c5046d 0x110e28b8423873a) (w 0xdec18182ff0826 0x1b0a1bdc37b03d6 0x165a21fc43f0456 0xcfc309454d86f6)) (q (w 0x10440ff84e08ae7 0x14fc2a3854d0b56 0x49c2e5811f0a6e 0x184c18185270ae6) (w 0x149c327837b05fa 0x14721bdc37b0606 0x12c2270c30305fa 0x24009800f0742))) (q (q (w 0x1a441e583cd0552 0x7cc11943a18866 0x110a258c145065a 0x104c2a6830305fe) (w 0x15ca221c54d03d6 0xdec330815b0176 0xbfc2f982fd0c26 0x153422183030a4e)) (q (w 0x5c4053415b8602 0x199430740a789a2 0x81c2df817882e3 0x56c2c4437b883e) (w 0x2041698672883f 0xd6e1ad86408887 0x9940e1801f01d9 0x114c2ad862c803f))))))))) (q (q (q (q (q (q (q (q (w 0x62c0bc41c3883a 0x153615682688a7f 0x15222adc0810bc9 0xc3c35d4549883a) (w 0x3c00982468ae7 0x99613282630552 0xfb4009824b05d1 0xfb6154800f0012)) (q (w 0x17922bac26905cd 0x6540b3802f0646 0x6c411b80b5027e 0x1ac33b84c5017e) (w 0x58c14e84bb0972 0x107417680ef043e 0x16ec0d580470736 0x5e40fa80fe805f))) (q (q (w 0x70c233845f0146 0x114c2bb841d04be 0x9bc32b40a38942 0x103c24882ef0c2e) (w 0x58c01784bf07d2 0x28c2a3821f0142 0xbe2dd80470736 0x13cc05e82d105c9)) (q (w 0x10742e9862d0766 0xf5c23a40a38736 0x1524095822d0c5a 0x28c0d3819d09a2) (w 0x8d401784530aee 0xbe2cb845306a2 0xbc051c1d50b2d 0x149c19a83390666)))) (q (q (q (w 0xc1c18285f30612 0xc2432e81650262 0x107408b402f860e 0x145a017c02f016b) (w 0xc1c184802f0cfa 0x1984293402f860a 0x3fe01783070612 0x2d605a81e30b41)) (q (w 0x3fc05a81170a2d 0x10741848305005e 0x107416882e0805f 0x28e05185ba816b) (w 0x165a07fc2fb0a95 0x1c4a095c5bb039e 0x190410782050446 0x14a0b1c41d0263))) (q (q (w 0x88c0314053805a 0xb442004063841e 0x59609d813d0552 0x12c40e7c2090b3d) (w 0x5ac0b78232840b 0x32e10c80ca82d7 0x117c0b282a30741 0x114c20e81c30dfe)) (q (w 0x10cc03386e501de 0x92c04982e881df 0xaa40098009001e 0x59620e83b904ca) (w 0xb820b7c4530461 0x1074231870d0dde 0x83e1cb844c8413 0x8b61fb83f90411))))) (q (q (q (q (w 0x13b41ba845504c9 0x8ec33586ee8463 0x118c23382e70e12 0xbbe20e83f707f2) (w 0x163217dc30b0bdd 0x8ec19f4305805e 0xcd6324805e8477 0xecc19a825103f9)) (q (w 0x147219ac3050c5a 0x184c0f28339861e 0x92a1a8c02f066a 0x136c232844302b2) (w 0x5660238175028a 0x7d407485df03a1 0x5440ac845f02f2 0x15ac18585ef04be))) (q (q (w 0x114c23381c30dca 0x184a0a8c1df083a 0xcd41a881510672 0x5e20a8c02f0c26) (w 0x115c0a384d10bc2 0x51e1c783ad07f6 0xf8c2ce81f309a1 0x51c19e83cb07c2)) (q (w 0x51e1d6838f0462 0xcd4017856b02a2 0x56603881f682a3 0x8c6187830b0a2d) (w 0x58c388830f0a11 0x15dc098425f82a2 0xfb2098c25f083a 0x17c20e82eb0766)))) (q (q (q (w 0x17c37283d284bf 0xba2175c30b0c92 0xae407282830006 0x1ab422f818f0432) (w 0x70c1fc843b08ea 0x114c32086b50796 0xbb41608299083a 0xae402982828007)) (q (w 0x11d43568129031e 0xb0415182990946 0xe1c328837b079e 0xdec0ce83cf07ca) (w 0x1074384857480a7 0x4a612882ea81cb 0x4a4372805f09e5 0x63e0a8864902a2))) (q (q (w 0x4a40c785770005 0x14a001c1510262 0xc047865103be 0xcd4094857705da) (w 0x5440c782c10262 0x51a001c1510c92 0xe19a80030206 0x272029c0610125)) (q (w 0x79c2c6408f8d46 0x40e0178003013b 0x3bc0f0820508cd 0x6e420e84530866) (w 0x3be08183050006 0x3bc2db81d70b19 0x171a017c02f0006 0x1074374409d813a)))))) (q (q (q (q (q (w 0x12e40fd841a81df 0x4a61ce86808207 0x119c1d983fd01c9 0x160420e823b08d2) (w 0xff417340e5805e 0x11a423386ef0263 0x97a0a3c1b70122 0x7b419f80bd0d6a)) (q (w 0x157411a822d0372 0x5460728003005e 0x152c0e1822b0dfd 0x54405b81ed0006) (w 0x97a072c0e5046a 0x10740a3415184a2 0xe6401780e502a2 0xc20e822d089a))) (q (q (w 0x51e1fb864c81cb 0x54620e83b10345 0x3940a880bd067d 0x2d20c7c003005e) (w 0x81620e84550d82 0x11a423383550261 0x130411d8131883a 0x9940b285ae8433)) (q (w 0x8642c04165883a 0x8ae154824a8433 0x2341fe8409001e 0x9940b282e70886) (w 0xcec15a803682cb 0x10e4226820502ca 0x63c10c823503da 0xc01780e5083a)))) (q (q (q (w 0x119c0988146806f 0xe4c3734131883a 0x54409881b7006e 0xde001841d01ca) (w 0x19ac17780bd03d9 0xfe421c81a301de 0x107401b820f07ee 0x10742118003005e)) (q (w 0x1582017c0370006 0xdc01780eb07f2 0xbe20f80038006 0xc17683250bf9) (w 0x158c2a9403782b6 0xdc0ad80030826 0x17e418385fc806f 0xbc0f3815b0006))) (q (q (w 0xa1c3578680805f 0x170c24085fd006e 0xc0ad85f9005e 0xbea001c0370c92) (w 0xe142b4402f860e 0x39612b81d0806f 0x3be1cf81330c31 0x1adc2468187012d)) (q (w 0x92a04bc0ef0266 0x2240a740ef8012 0x4c60b784fa8113 0xb614a802d051d) (w 0x4ce15f82c50011 0x51e22281c908e5 0x1af20a8c2cf05e1 0xfd41784165878e))))) (q (q (q (q (w 0x6e00d824682df 0x226076808905c1 0x1940fa80e301a9 0xb2402f418781ee) (w 0x17ca0d1c5fd031f 0xb6c32481b7851a 0x46c19d85270346 0xc6428d41a3867e)) (q (w 0x118c1ee82410bda 0x17da102c4550826 0x8141ee824100be 0x115420984630592) (w 0xcec0d18003040b 0x14620d1c33f0236 0x340bc4219851a 0x11041d382810326))) (q (q (w 0xc9415185bd05e6 0x3e432483df07aa 0x68c06980f701f6 0x61419d833f031e) (w 0x34e22a846308ce 0x44c19385670261 0x34e001845501a6 0x3dc17a82c90649)) (q (w 0x34c1f783f5064e 0xcec22a81a3031e 0x2c14040d3867e 0x7d40c380d505e6) (w 0x3e601882808017 0x2c23383ef0711 0x44c07dc2270017 0xcfc08f80d305aa)))) (q (q (q (w 0xc9432484550546 0x5e2098c64905b6 0xa040e6815d0272 0x16f417880310166) (w 0xfbc1da83dd07aa 0x38c1f9846708d2 0xa8c16a811301a2 0x33c069833b067e)) (q (w 0xc5c28b40e388aa 0x72c1b8415d8636 0xfcc23483dd07aa 0xc403281870166) (w 0x44c00584410b7a 0x61622a82a305aa 0x4c6324813102b9 0x34c19d8185067d))) (q (q (w 0x81430440e381c6 0x4c40ad833b01c6 0x18220c2c33b0592 0x2ec2de41878a76) (w 0xb54089800b0882 0x61408f8649030e 0x1154151815b0262 0x3ea005c0d3067e)) (q (w 0xb5408980e3023e 0x34c19f84550546 0x63c00185f681a7 0xb24069800b0676) (w 0xfe4193400b8676 0x4ec09e840081a7 0x168c0ad85a481c7 0x44e001858a81f7))))))) (q (q (q (q (q (q (w 0x6da098c0030acd 0xd9c1a541858636 0x61616d8184831f 0x64e366815b0c65) (w 0x18f20d1c43d0d21 0xfbc0b741b787de 0xf4413e836e82df 0x56610181588397)) (q (w 0xd220e6c31f0575 0x129a102c3730066 0x11fc2ff422d83d6 0x23e0d5808e84bf) (w 0x94c147834f0035 0x169200dc2790882 0x4411642538006 0x15dc284800d000e))) (q (q (w 0xb3c20e80e2845b 0xc23e857a81c7 0x38e22980e284cb 0x133215cc1d5094d) (w 0x34003801104ca 0x10f40714265845a 0x1c00882b881c7 0x16a42bd42b9801a)) (q (w 0x1a1c2b542bb88fa 0x5dc0b982330902 0x340038011099a 0xaec284822d0572) (w 0x8b413284cd09aa 0x5de008800d000e 0x1502037c06f00f5 0x1ee09e8137071a)))) (q (q (q (w 0x5da116c2b30501 0x4dc35240ff81fe 0x38c0984137827a 0x8b408e8342827b) (w 0x47617a82f10166 0x47415b822508e9 0xbc208ec43d0502 0x10941704225886e)) (q (w 0x8ce20b82e0845b 0x116422d80a706dd 0x89c1e2838707f6 0x9960018622814f) (w 0xbca0b2c27d02c9 0x10941d2427d856e 0xe5c12042b985a6 0xaee0eb857c8483))) (q (q (w 0xbda173c3b70939 0x9d400442e9814a 0xe4c2be42eb8852 0x56052801485df) (w 0x89c018812d0501 0xfc41fa844b02de 0x2ac00a42f1886e 0xbbe1778476802b)) (q (w 0x1cbc236816b0195 0x822065c5ad03b2 0x16b422981ed0252 0x32e06582ef059e) (w 0x724200818f05ed 0x70c1114129838a 0x10642a781290196 0x16b423b84530866))))) (q (q (q (q (w 0x16b437f82ef059e 0x167a065c5ad04a6 0x32c07d81750bae 0x153c22f85ad0866) (w 0x75c2d684530832 0x3ec2d484ef0afa 0x852065c0cb0b5a 0xbc207dc2c1058e)) (q (w 0xe64094c23f082a 0x32c22e82bb03da 0x8920bac2870c86 0x36e1fe80db06d2) (w 0x83a0c7c4ef0b55 0xe2c22641c5882e 0x1a60d680688393 0xa020b2c44102c9))) (q (q (w 0x7b635c81ad8932 0xacc104c05b0c4d 0x10540e44223856a 0x10dc0a841c98866) (w 0x9e01386f0844b 0x169a01dc0410075 0x12042cd40418c92 0x16ac24080408503)) (q (w 0xb62020c45d0196 0xad621e83eb00c6 0x94c2a780410b36 0xaee1e581a28083) (w 0xcea0b2c38102c9 0xa02177c00b01f6 0xecc140c46900c6 0x5e41da828085e3)))) (q (q (q (w 0xfd421e84f503f2 0xf342a785a908be 0x16ac22982530346 0x852140c45d0196) (w 0x10f42a7828105e2 0x117406585ab04a6 0xbb41298488842b 0xa0623f85a684a7)) (q (w 0x1c220eec1dd0c89 0xb3c0ee85ad083a 0x56167862f002a 0x3f406e80610491) (w 0x8419341dd844a 0xc842d0402185c2 0x5419d82c90a1a 0x114c2a84225831e))) (q (q (w 0x7ba17bc41d05e3 0x7be167870d03ba 0xc7c2d382250965 0x1042d680150a1a) (w 0x1040f785aa8083 0x5d42d340418a9e 0xc8418e85ab031e 0x5428680410b42)) (q (w 0x2c2ac8632802b 0x17e400185f70576 0x10623e84810bfe 0x14fa0bac5390b31) (w 0x25a0bfc1f302fe 0x11ec2c6409786ba 0x89616a84d283e7 0x182411883210bd9)))))) (q (q (q (q (q (w 0x4242a242fb8ae6 0xb1414a410989fe 0x29c2c0430584ae 0xc6c07f43078aaa) (w 0x36606c82a8866b 0x155424086490ad5 0xcf6190855e8673 0x1a8219cc1770672)) (q (w 0x2dc17d4343887a 0xba616b82e885f7 0x22200dc1390035 0x10bc01340898842) (w 0x47608e8282804f 0x89a141c2c906c5 0x1a3c0e3434b88b2 0xdac0c48370838f))) (q (q (w 0x17ba0c4c43b07f6 0x80c31a4351862e 0x2ac2744355881a 0x10f401840a5814a) (w 0x20604083228063 0x5aa11fc38b047d 0x3540bc846b028e 0x3dc0fc80650322)) (q (w 0x1164227846f08e6 0x15ec24385bd05aa 0xb1c19d8223086e 0x5ba032c33f0676) (w 0xc0c0ba40d581f2 0x19430584170bfe 0x1962cc83990dce 0x3e603283010c45)))) (q (q (q (w 0x3e607c82fd0c29 0x45a0a3c45908e5 0x16842d5816b882e 0x111c181830d0b46) (w 0x8fa0bac6430a1a 0xfd406a41f9882a 0xc9c07b871c81ab 0xb5411e83f103ae)) (q (w 0x15f419f85bd0932 0x10dc321833b01f6 0x2ca07bc1750b4a 0x10c3704005800a) (w 0xb92059c0090266 0xa0207dc2cf03ba 0x63c2cd80cb01ee 0xb1437040cb888e))) (q (q (w 0x16b417785a681ef 0x32c2d5847d0902 0x5600a85a482eb 0x32c2d582530b4d) (w 0x16b415d8214831f 0x169c06585ab08f6 0xd8a0c7c18f0b4a 0x63a0eec1a5070e)) (q (w 0x5d42cd4215867e 0xc3c00a85a282eb 0x5606585ab0636 0x5428686830429) (w 0x63c1998175046a 0x32e0f2858a802b 0x12040bac33f0c01 0x5d2065c0cb0b8a))))) (q (q (q (q (w 0x32e065851b063e 0x32c093831b0a35 0x5d40b185f682eb 0x1ac17241638ace) (w 0x5d626e849703ee 0x5d42f4824f05c1 0x11841bc83f90b6a 0xf3430281fb00c6)) (q (w 0x15b41ad86410752 0x159c20e81c30c5a 0x8341558603002a 0x18e0b186250416) (w 0x1804223864905f5 0x8d423d86850a36 0x18e06580630c16 0x520b1c44705f5))) (q (q (w 0x34c196417583b6 0xf5c0db40d388a6 0x1a420c7c475065a 0x117c23483ef07ae) (w 0x5fe0bf818b08a6 0x6ac0ff86470365 0x159c0bf818e8317 0x18c2e2847d0c16)) (q (w 0x2c12886cc82ff 0x182c24086010a4a 0x5403185c508fa 0x174c059826c831f) (w 0x12ac1cd848f0766 0xc6c28d800b0b16 0x11f4305820d064a 0x18c2e284810c02)))) (q (q (q (w 0x1b32059c2db02fe 0x5e407481f501a6 0x1a2437281c308be 0x159c05985f7083a) (w 0x171423e860b08a6 0x58c28d40d380c6 0x5142c5811f0a56 0xf3405985f70d12)) (q (w 0x5fc0c781af01a6 0x11f4240860b0c02 0x2ce06580630b8a 0x161a065c3990b0d) (w 0x32c23b40d383ce 0x162a065c5eb0bda 0xc241cb858908ee 0xc2406581e7062a))) (q (q (w 0x32e0f48565062a 0x34c0f3866b0b19 0x6340b040cb8196 0xfc411c847281d3) (w 0x5161cb8437089a 0x5142c483030b15 0xe5c38380cb01a6 0x7a42b281e701a6)) (q (w 0x116406784ca8197 0x34e13e8208819f 0xa3a0a2c43d0b79 0x14bc14f416384ee) (w 0xc300417f802a 0x6ce0328614831f 0x14a20dbc1e10029 0x121407741c388fe)))))))) (q (q (q (q (q (q (q (w 0x8aa077c2c3057a 0x16c17241db8012 0x7de1fd822683eb 0x59a0edc00f03b5) (w 0x173c14485130066 0x65429587030cb6 0x13140d88237027e 0x87c25d84b90cee)) (q (w 0xbb40d581070246 0x86c04741078592 0x150c08c847302fe 0xfc42018201020e) (w 0x158434086e700ca 0x19340af85eb0b86 0x32c21981e1002a 0x4a42f641078606))) (q (q (w 0x194083845d0c92 0x19242d840658d02 0x145a032c1d700ca 0x1960f580650c92) (w 0x10cc23980db08e9 0x5bc28380d481b7 0xe64032410787e2 0x4a6080834480cb)) (q (w 0x2be16b80af05e9 0xb920b7c4370d51 0x8622a841d0042 0x36e1cb822901b5) (w 0x120bfc3190195 0x105c06e80fb01fa 0x6e42a5817f0b12 0x9c2002c0db016e)))) (q (q (q (w 0x142c065828708ee 0xc342c540db83d2 0x111c11a865d0196 0x74c002857e81bb) (w 0x3740f480db0a16 0x10dc1d1844c800b 0xd0435681fc81b7 0x9540a180d681bb)) (q (w 0x189c15b869081af 0x10f417840fb887a 0x152c001841d0b16 0x3f600285970dea) (w 0x165c07e83130b11 0xfc437940fd800a 0x49c190850a8287 0x16340028597067e))) (q (q (w 0x1634324858701fa 0x9d41af40fd81fa 0x26c3298158824f 0x22612e808882b3) (w 0x8420bfc3850505 0x36c137805b06ee 0xd1c04a82f30c5e 0x12e426f858f037e)) (q (w 0x9142c584af03f2 0x5420681ab053a 0x57c2c881e3085e 0x6c610f847d0b2e) (w 0x142a0dcc0bb067d 0x11fc2c6864904e2 0x16220e9c0050b02 0xbc20f0c54b03de))))) (q (q (q (q (w 0x7a620984370a96 0xb6c0f481d30b31 0xc342c341d383c2 0x7862c5850b0c92) (w 0x67c1978331052d 0x13c24f815700b2 0x12ec25f81350332 0x284079807700da)) (q (w 0x14b414e8123043e 0x47c2c7853d09fa 0xe2c2c3811b024a 0x160c32681c5067e) (w 0x10cc0af85910b26 0x142c08201081a 0x15fc22386610356 0x14c4296405983b2))) (q (q (w 0x1b8c29e829d00f2 0x1642c482ff0b0e 0x19842bf840d0402 0x166422381e103b2) (w 0x142c0858b0006 0x14b403c81b080b3 0xf6434585310a7a 0x36c02d857f0b12)) (q (w 0x6e431781d90686 0x5400285810402 0x16e02c81d303c6 0x27c0c184f70905) (w 0x12e426f81bf004e 0x1e417180d7095e 0xd1c29e852d043e 0x3742c7811b023e)))) (q (q (q (w 0x111c199858303f2 0xddc00580050b02 0x57c2c8842f09d6 0x16640ec857f0356) (w 0x74c0f1801500b6 0x1622013c059086e 0x37401380bd045e 0x74c02d85990016)) (q (w 0x15640fe402780b2 0x11f42cc800b0576 0x160202cc0270b2e 0x16602c805b81fa) (w 0x162a04fc47d00b5 0x27c2cc800300b2 0x16a013c0270b2e 0x166013858d0902))) (q (q (w 0x165c00181e90b15 0x142c086f900b2 0x9c2c680590b2e 0x9e15181ec800b) (w 0x5202cc1af0125 0x24400a405b8106 0x24621280148107 0x52049c1df0029)) (q (w 0x81c00a409f8c76 0x35e2ec8014817b 0x53a045c08b0029 0x1b7c00a40dd835e) (w 0x46e0a4801481fb 0x5209ac1af0951 0x6bc0294149829a 0x536116801480a7)))))) (q (q (q (q (q (w 0x22200ac2b90029 0x80c07a4089835e 0x156a07ac40b00f2 0xb3c2e8414f8e4a) (w 0x6660d284aa8307 0xdf20cfc43d0c51 0x1924234837f086a 0x3e60ad80f8835f)) (q (w 0x6ac0e080f10d29 0xebc1c6835681e3 0x1f414d415b84b2 0x11fc300407d810a) (w 0x6c634d8608810b 0x1fc03d803b09e1 0x2241c885968373 0xb440f586d68113))) (q (q (w 0x1662044c0890372 0xb4403d80ef03e6 0x22604481b900fe 0xa4415782b303b5) (w 0x97421083950cb2 0x1ec01d82d107fe 0x44a03fc1b900fe 0x22c03f8089059e)) (q (w 0x7c02c407f81d6 0xb8407683ff05a6 0xe3403f825d0842 0xf4238800e803f) (w 0xb4406e824b02b6 0xb84046808107fe 0xe3412e842100f6 0xafc0b1401f803e)))) (q (q (q (w 0x92c0a6407f801e 0x97400f801500f6 0x1fc162802c80f7 0x5241ff80d6805b) (w 0x974016807a80ff 0x7e1c6801f00fe 0x7e00f82d101d5 0x5ba016c3ef01a9)) (q (w 0x57c1518437035a 0x1fe0f2800480f7 0x6c2040c1e70009 0x15dc15a40898006) (w 0x8f4002408b8112 0x226044808b0826 0x22e22383170431 0x22e045815d0bd5))) (q (q (w 0x23638880890c92 0xc031823b035d 0x12031c089011a 0x614293408982ea) (w 0xe3c002408d82ba 0x29e053800481ab 0x12022c0450009 0x6dc00240d783ae)) (q (w 0x104c2b3855281bb 0x3be1c3800481d7 0x12089c39b0009 0x13641a940398072) (w 0x56e0f580048293 0x14520aec39d0009 0x72a0b1c2470492 0xabc0e8816f83ee))))) (q (q (q (q (w 0x10142c281dd070e 0x141e2819f0ad6 0x57c185861282eb 0x7420bac1750c02) (w 0x4bc20280370696 0xde2b581750bde 0xb3c224802105d5 0x42c084412f84f6)) (q (w 0x42e02381628213 0x11240b1c31b0991 0x133a0bac2410bca 0x98c0b1418588fa) (w 0xce20b1c1f90bca 0x99c1678151023a 0x1924123843d02c6 0xd2405b81f90bca))) (q (q (w 0x91c07f82470272 0x58c2a6833a82c7 0xc340bb41638c92 0x58c26a82570986) (w 0xc3426a41ad848e 0x6be15284d702c6 0x95c15684c3035a 0x7c1df8198835b)) (q (w 0x5b400281af0abe 0x66603181ad048e 0x1240d2838f02cd 0x9a407f80b7000a) (w 0x1a740cc82c90596 0x1260d682470272 0x9a205bc1670009 0x1c1a09cc1ad0c92)))) (q (q (q (w 0xc0c241678716 0x155409c81670bca 0x58c26a82470092 0x4dc32482668093) (w 0xc042bb838b082a 0x58c26a80490992 0x1741494137848e 0xf9c14283450352)) (q (w 0xa6415880cb00ca 0x9b414382c9072e 0x15dc0af813704d6 0x135402484c90602) (w 0x91c0b9816d02c6 0x18e423f84ce8093 0x32c2aa804909d2 0xac41358247050e))) (q (q (w 0xcd42f2405d84da 0x17612384c900ba 0x91c2bd84d501c6 0x19602484e908f6) (w 0x174071c3290009 0x91c26a80650aee 0x4de1cc800480cb 0x133a09cc0ff048d)) (q (w 0x124274800308f6 0xc34261416380ca 0x4e40328433038a 0x91c0b1857700ba) (w 0x11fc04084cc80bb 0x984267804909d2 0x93434e805d0716 0x15ec1ac800480cb))))))) (q (q (q (q (q (q (w 0x91c02e869d049a 0x179402484e908f6 0x5d4154404980ca 0xb24005828f04ea) (w 0x9042f2848109d2 0x1419e80490736 0x2e0bb84cf0aaa 0x89422982bb01b1)) (q (w 0x2c2bb8413086e 0x4c4267813b049a 0xc54274400b899e 0x133c00580ff00c6) (w 0x2c09e85628017 0xc267400b899e 0x133c024837c80bb 0x1202ec05d09aa))) (q (q (w 0x135a031c00b0216 0x9042f280630636 0xa6c153819307a6 0x1324267800b0542) (w 0x1fc266406380ba 0x17418b84c880cb 0x56c27940d980c6 0xa8414d82a701b2)) (q (w 0xc6403140d98016 0x36426b805d0992 0x18e00180ea80bb 0x1292005c0110015) (w 0x10f401340d98856 0x3fe21e83c8804f 0x562010c2d10041 0x10f4083410b8856)))) (q (q (q (w 0x3d607a80f8820f 0x1207cc1a10009 0x69c0024131834a 0x4ee0ce80048273) (w 0x12023c0470009 0xf4002403f807e 0x4f60ea8004807b 0x120a5c14b0009)) (q (w 0x24c00240438086 0x24604881f4800b 0x172049c47b00b9 0x11f42f2415988fa) (w 0x59e21d83c282c7 0x1920b6c09309d1 0x1792032c05d08fa 0x130a032c06502b6))) (q (q (w 0xc5418c84e90c92 0x13220b9c06509ae 0x1792071c17301c6 0x1792049c0e30126) (w 0x50a071c0e302b2 0x18bc113846b00a6 0x132416780650092 0x13a407184cd02e6)) (q (w 0x4740a841438126 0x50c32482cf087a 0x24c27480e3099a 0x24e03281730992) (w 0x38e1fc81370899 0x124235805901d9 0x38c119405980ca 0x13340b18049082e))))) (q (q (q (q (w 0x5b4024c05d00b2 0x16404085e480b3 0x13a402e847f099a 0xc0c26a40498092) (w 0x135c02484c90126 0x179406e804980ca 0x11f404484cc80b3 0x16602c805d0092)) (q (w 0x17607c813b02f1 0xa4a032c2010489 0x3b2049c0470226 0xf402184e900c2) (w 0x11f429940438522 0xb3c170841d0c2a 0xc6c2fc830f0c02 0x13a2030c31f0b6e))) (q (q (w 0xa3a00ac0fd002a 0x2d417581d1057e 0x19d205ac56b0892 0xf435c81d10226) (w 0x1c942b584e90996 0x17bc18786010306 0xc6c18f85f90642 0x17e419085ef0cfe)) (q (w 0x33c35c40e38636 0x38c0e840cf8e4a 0x18042f78183019e 0xc6c18783210bf2) (w 0x60c0e840e38ad6 0x139a076c56b019e 0x63c07ec61508fa 0x1474043866901da)))) (q (q (q (w 0x334034408781c6 0x1a402e83e680d3 0xac4052805905ae 0x9ec14a807d04b6) (w 0x11c2b58675058a 0xbac17440698226 0x15ac0528059028a 0x4cc049407d887a)) (q (w 0x40c07340a585d6 0x2ec08480d101b2 0x65409c805d000a 0x25400e8023016e) (w 0x8e1ed819e803b 0x5c425d82dd0291 0x52c06c84930c1a 0x8c05b8005027e))) (q (q (w 0x16dc10f801d052a 0x25405685450c1e 0x1ae40a2863104f2 0x139c03e80a505aa) (w 0x17e4203856b096e 0x18940348113008e 0x76071851d010e 0x51404982bf03a1)) (q (w 0x1a400e80ab04f6 0x21c31280e30a3a 0xbac15f8092803b 0x11e2011c56b03a2) (w 0x2b40b080e9079a 0x51422c834f04f2 0x1a401182d50d72 0x21c312843d003a)))))) (q (q (q (q (q (w 0x3f200ec0e30a3a 0x17e428e860108da 0x7401785ef062e 0x4dc373401d81c6) (w 0x17600e868c8047 0x90c25784b90d8d 0x113423b83f10bf2 0x3742e385b7085e)) (q (w 0x1a0430a808101ae 0x57c307843302ba 0x17428e801d0c26 0x34c0e84069812a) (w 0x1f60a2856b05d6 0x184c034815d01b5 0x105c0114069803a 0xc642fc86130047))) (q (q (w 0x17428e80690bde 0x1c1c2fc405d803a 0x184c02e860109c2 0xc342f7815d003a) (w 0x184c02e86010a3a 0x74309815b003a 0x3ec37281d0803b 0x176167847d0c2a)) (q (w 0x7ec10186890c29 0x1f407b84ca80d3 0xd7c2f782d70076 0x189418b86310152) (w 0xb6c2b5815b0c26 0x44c1a886128077 0x1a3201dc03b026e 0x1804001861508fa)))) (q (q (q (w 0x151401d85f90e5e 0x63c23e86148077 0x1ae40978614810f 0x21c2b5805d08fa) (w 0x21c0b58612810f 0x17402f8614810f 0x1a34017860108fa 0x57c307402f810e)) (q (w 0x3640df8613085e 0x87c0d584af0972 0x25405685b7077a 0x1854089856e80bb) (w 0x62c03e819508fa 0xc5c2db85ef043e 0x1e402e868d027a 0x14d401d81050822))) (q (q (w 0x1401785f9003a 0xec312868c8077 0x532017c4e7005e 0xb3c35c81d104ae) (w 0x9ec08d403b8306 0xee167856b0076 0x86c114810b0a89 0xd8423986150b6e)) (q (w 0x1ae422c827b0042 0xec089830503a2 0x10f428e85350ad6 0x60c2e380810c26) (w 0x91403040218bde 0xf0431f84e5092e 0xa2c05a83e50c2a 0x1834089826f0512))))) (q (q (q (w 0x109c19085ef003e 0x7429a806900e2 0x10a02ec02f0a3a 0x10f435c86d101ca) (w 0x52021c1130306 0x5c4021828900ba 0xdc098801f0c1e 0x184c19085ef007a)) (q (w 0x84017851d0102 0x7404086130642 0x562e3802f0a3a 0x184c010c56b03dd) (w 0xbc28e85ef0642 0x184c23e8014806f 0x1c2402940158042 0x1074224807d045e))) (q (w 0xbc00e80150c2a 0xdc01d8037059e 0x184c0b585ee802b 0x54300830f061a) (w 0x184a00ac02f0a3a 0x542fc831b01ba 0x10c02f0a3a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3456759802610970293228846808983953707041439748),(1,2072663),(2,1253428),(4,119860593524869),(5,89619191332988),(7,119860593524871),(9,119860593524883),(10,15034130528),(12,51177630844841242047513453179290402822),(13,574474001627545014367587459225),(14,15033671776),(15,15369674953),(16,15033172020),(17,2040021),(19,126458535796936),(20,21763099804354644795244548),(21,128450951049373550557331463),(22,1103508366973059272),(23,15033639008),(24,14430126215),(28,10268778631),(31,10268778629),(32,116556353404993),(34,10268844169),(35,13490135177),(36,80273342496821),(39,126035128835749417312296977),(40,548888),(43,389300641935207681905832873525591345864708),(44,9798992004),(45,117107988783156),(49,16980582614),(50,11363757335096324431892),(51,139104731127967),(55,14647097636781151133702),(57,8264843990133075779605),(58,954848886466486293),(61,136903896260808),(63,1581209),(65,117107988668468),(66,1008923972664475713),(68,1581108),(69,116561655562361),(70,136352864862293),(71,287228385538451353318900047892),(72,130856179105844),(73,114362699792537),(75,7261357684284088551168453196193858),(77,93696104730988573517668377),(78,136904230830144),(79,134698496884788),(81,136349710483510),(83,1892514),(87,135254359924883),(88,1032478869355378396349382189109),(89,14362288214),(91,1044931881714614408),(94,1139514621251829812),(99,2150128559605231334346751075393563),(100,842261101920100502),(101,16711688264),(103,8080642295316146831517),(106,1908965),(107,2039991),(110,2039860),(117,139104932773974),(119,1908967),(120,93696104699462275607814171),(121,26296534901074886576562205),(122,26297272802364132197392413),(124,1450157),(127,118209044037791),(131,134705611202760),(137,1908937),(139,16712106185),(140,15100797085),(145,11437373174605322559519),(147,968387732828315801),(148,15101198369),(149,136352394838070),(150,1135034664748851407),(152,1581233),(154,702645110458195989),(155,2040041),(158,1499289),(160,11363649248705133297709),(162,14698602646),(163,16510574782),(167,74961260034392255865340024),(168,135254360367302),(173,2039961),(175,2040039),(178,127008962699471),(179,127008761258182),(180,1769972931565568044),(181,16711852233),(183,127558852731087),(191,127008694149296),(192,130857454665901),(195,117658012811350),(196,75868876875959185482023074),(207,15973703895),(209,16980492503),(217,138555176222816),(218,1787965337157812228),(221,1783483730447679532),(222,262470492037476332793191841836),(225,1134990675491168280),(227,9298230997419579539653),(228,2040037),(230,136353669718041),(231,76473634753504604918628509),(232,1008926177124515936),(248,126035017979635242799349786),(258,15504023687),(263,136905708437705),(265,11363716799950899028004),(267,1139514621855809693),(270,11437445232199360462895),(275,2048231),(280,109961364316247),(288,139104932782281),(296,1843407),(303,1135023660840157249),(306,136347764326487),(319,963883583378350214),(322,1035945575865442438),(326,136353669521433),(334,287228385649131817761157406740),(346,139102650900642),(349,16980304079),(364,16980082861),(367,129661574212671980068962324),(371,1044947826982125741),(376,139104731693218),(379,139104731439266),(380,118210990170247),(381,136353804779545),(387,15503720512),(420,15504023718),(421,1892571),(426,11363757328498918924313),(433,127558852673712),(434,127007083511974),(438,1076477972511776935),(441,15504023750),(449,9334975841486903722141),(452,9076834030390989144264),(469,1139531116677685405),(477,9261337509270817980578),(478,11363577191111229612061),(536,126456051982423),(543,12282331298),(570,1949886),(571,136904768676053),(579,1135026966690889852),(581,137455597453414),(586,3514653),(589,3514649),(591,3514655),(604,3383607),(624,123155503571029),(625,3481959),(633,1117012568181407864),(641,5756068766866458976280),(647,136899398647832),(649,9224480048821309071494),(664,15100780697),(683,1071984270032773325),(684,1843405),(696,134704872775837),(697,136352864329753),(719,9335160492370966266014),(724,16980304062),(742,138551350992993),(743,71637415128354257066598598),(744,118211594543305),(745,127557242003632),(754,1116972980930379896),(795,10268639296),(804,1843401),(806,136905708339413),(813,72241878047169870420320452),(814,8053587992),(820,117111747322004),(821,15101141152),(827,3416373),(829,16980222140),(832,16980582632),(835,15100797081),(844,16510787822),(845,136903560536150),(851,130857454641328),(856,93696104699460626340372505),(860,14698602694),(866,16779231295),(871,118211795820679),(875,1117012568382709880),(880,8560226111637156855941),(881,123708548309145),(883,16712106216),(885,136352864411673),(886,93696104744499372198453273),(897,1062977070509400240)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xde219820f0bdd 0x3e4173832703a1 0x37c2a280c101fe 0x12d425c84950dda) (w 0xef40d5842f095e 0xcac1cb80d70b6e 0xfd420985d10c2a 0x4340ff803707e2)) (q (w 0x1cc28e85350ad6 0x17e40af860f0bde 0x184c3008021013a 0x17e418d84e10632) (w 0x74017851d002a 0x167c2b882f0802b 0x2a00ec43d0756 0x170a005c007001a))) (q (q (w 0x2c21e82f70626 0xc059800b056a 0x8600a848108f6 0x14a2017c43d05ed) (w 0x173423d831f00fe 0x162010c0150042 0x26004800f0026 0x89c324802d05e1)) (q (w 0x3e229843d0576 0x2cc22e800b0042 0xb6421f40138006 0x1174005800e805b) (w 0x10418b85f4801f 0x170201bc01308fa 0xde01b85c3062e 0xda01dc43d0711)))) (q (q (q (w 0xea01bc0210c92 0xb3c324803d84a2 0x1a6201bc0370042 0xc2c059404187de) (w 0x11f42fa8037806e 0xdc2e040438026 0x192401040378086 0x121a01bc0370087)) (q (w 0x14e1c081650aae 0x9fc159818d0775 0x8141b9834900a6 0x89c005834b0702) (w 0x121a029c3c508ea 0xdc23e834b0ab2 0x4b202ec0130042 0x11f4029805d01de))) (q (q (w 0x4e0098021006e 0x5fc0c0818908dd 0x2c00982c9070a 0x10ec1e2802108fa) (w 0xc1c01b400b806e 0x8e423a400b8016 0x54401d82b7067e 0x2c010843d059e)) (q (w 0x2c03f808a8027 0x1fc11840138026 0x4e00980b30016 0xd8c35382c10011) (w 0xf141a580ef0262 0x10c010800b0026 0xe401f80488017 0x862ac80088027))))) (q (q (q (q (w 0x44003800d00b1 0x2a40a28008800f 0x85c016400d824e 0x51c17380088023) (w 0x10f42e9822901fe 0x67c0b78008805b 0xf1407786a7078a 0x1c05340378262)) (q (w 0x1924167803d0073 0xbe003802e807b 0x33c0a7866909e5 0x1c16786cf0ba2) (w 0x10e23f8622807f 0x944010864900f5 0x8419b80148043 0x12601e85fc8043))) (q (q (w 0x14e01083370c26 0x184c02986490119 0x184c2988021066e 0x122029c3370042) (w 0x14dc00786230656 0x8419b861300a6 0x241a58026801f 0xcec12882c9058e)) (q (w 0x8628185188013 0x5c000804d0051 0x55c11080c30172 0x37c070809902aa) (w 0x12542a386b10136 0x12d401684b90936 0x188c1018355095e 0xc740e68113005e)))) (q (q (q (w 0x3c0d5842f0dd6 0x43c09885e30c3a 0x4ac003853700e2 0xdc29386130c36) (w 0x1bac01f81cc8003 0x600086130a4e 0x5e23f802f0c45 0x149c00085cb039a)) (q (w 0x1c05e40018c26 0xa60038382804f 0x72008c0070021 0xf41464007800e) (w 0x19242f985270002 0x7631b80018002 0x5c2fe83110be5 0x24309402d803a))) (q (q (w 0x12c0cd4009805a 0x5a40dd84ad036a 0x30c0ab823702fa 0x7fc078821f018a) (w 0xb60d5821d085e 0x2bc16286e10bc9 0x44c21e82f9001a 0xb4070400d808e)) (q (w 0x12e424a84c701be 0xef425784b50cee 0x3c00b85fd00f2 0x4440ff861d0bc6) (w 0x342a380a30a6e 0x7430d80010012 0x1b5c00d400d8c26 0x59c1b286b907fe)))))) (q (q (q (q (q (w 0x24006838504f2 0x2600486490002 0xeac033802909e5 0x324021843d0576) (w 0x19ea006c1150152 0x4400384f3039e 0x11fc21e86230576 0x240068000800f)) (q (w 0x7411a8009000e 0x14c400040078c26 0x1b9a000c0070012 0x40af8137020e) (w 0x32c18a85c2800f 0x1c1cb8477050e 0xc5412f40098002 0xe5c23b82410012))) (q (q (w 0x192400a8001000e 0x70c2884009800e 0x32c32480090a3a 0x400382870482) (w 0xbec000c00102b6 0xc2430440078a4e 0x992004c5270002 0x1924309400d88fe)) (q (w 0x18dc003c0070012 0x4304800d0013 0x343438612801b 0x54c015400f800e) (w 0x2dc1398055006a 0x461a680d50032 0x6f4063845103e1 0xcc40088617009e)))) (q (q (q (w 0x140402b8197065e 0x18742f180bf024a 0x6ac0068613000e 0x65425e80a1043e) (w 0x1b403584bf093e 0x5ec09f806500ee 0x48c25d86770426 0x7fc0018623081a)) (q (w 0x18242dd800901e6 0x25c24540118002 0x185c172804f07e2 0xb9200bc5f30bc6) (w 0xcbc19880170842 0x114169850100ae 0x1c30e85e30026 0x12f427180a1043e))) (q (q (w 0x1dc03584bf093e 0x19dc109817b00ca 0x188c20681230976 0x151c07981ff0006) (w 0x18242dd8009001e 0x2ec00340138002 0x151c0098011067e 0x3430985f3001e)) (q (w 0x462988536801f 0x343098007001e 0x3c17f85fc801f 0x3e00086090be6) (w 0x3430980070dc6 0x2dc15b836c8027 0xc0ca813f038e 0x19dc0ff80f30426))))) (q (q (q (q (w 0x103c00881230976 0xa54049801f0c2e 0x3c08980470592 0x151c0068613000e) (w 0x18242dd80090026 0x47c33540118002 0x442fe80f50a6e 0x3c0098547043e)) (q (w 0x430485bb0012 0x4f40068613000e 0x434d4007800e 0x2600085c5000e) (w 0x6ca006c1870a35 0x4199800700c6 0x46075860a801f 0x1c00080230bed))) (q (q (w 0x19242f640138632 0x4400480850026 0xc34004c001000e 0x17040b585c28023) (w 0x4600380110196 0x4600883030011 0x24009c3090029 0x5e0118006802b)) (q (w 0x144a007c00f0029 0x23a00cc0b70066 0xa2400c401b8d8a 0x1c0c1f285cf0cb6) (w 0x84c11b813f032a 0x12ec25c8677098a 0x4642a186ed043e 0x7241f8801b00ea)))) (q (q (q (w 0x4dc00084330dce 0x6ac003815f0862 0x440078201081a 0xc3400b85eb0592) (w 0xb2409480150012 0x2418680170bd6 0x5c2d9400f802a 0xc0c00380d7001e)) (q (w 0x3e32e80098012 0xbfc28c81370c99 0x1c2198001001a 0x93c16f40118012) (w 0x104032865b096a 0x57c08c81350042 0x72428f840f001e 0xb343408529022e))) (q (q (w 0x193428c84e10592 0x340038433072e 0x2400885170002 0x1bc0128284802b) (w 0x65c38181bb0b9e 0x48411b84f9032a 0xd140a084510202 0x4d433b80b1098a)) (q (w 0x87c14e84bb0972 0x6ac00a85050246 0x103c216852300a2 0x57c290851f068e) (w 0x3c2948201059a 0x1464270812d0592 0x400684330c9a 0x145c1cb86810392))))))) (q (q (q (w 0x143c00380090022 0x1c0ad80070012 0x1600280018016 0x372003c0010111) (w 0x1c2e540098002 0x36000805a800f 0x27a007c0010105 0x401340118002)) (q (w 0x60008090802b 0x1a00bc00b0c25 0x1429340078016 0x340078058800b) (w 0x2c0048004801b 0x64400a8466800b 0x4430485a90346 0xc005862308a6))) (q (q (w 0xe23f800b0c46 0xe0018649002d 0x10f40a882b70001 0xec1678031001a) (w 0x1824001835d059e 0xc2f9828d0016 0x4a000c0050016 0xe00080050c92)) (q (w 0xc00085730009 0x401c861a8003 0x2400380090016 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h44 h64 h92 h110 h111 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1513,(R u121 Z2945 121),Z4124⟩,⟨Z492,Z1814,(R u64 Z3283 64),Z492⟩,⟨Z777,(R u44 Z2226 44),Z3915,Z777⟩,⟨(R u85 Z1106 85),(R u120 Z2674 120),(R Z4019 u20 20),(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1565,(R u121 Z2980 121),Z4159⟩,⟨Z531,(R u101 Z1894 101),Z3456,Z531⟩,⟨Z818,(R u44 Z2243 44),Z3933,Z818⟩,⟨(R u120 Z1221 120),(R u101 (R u85 Z2736 85) 101),Z4038,(R u120 Z1221 120)⟩⟩,⟨⟨Z182,(R u37 (R u1 Z1666 1) 37),(R u121 Z3039 121),Z182⟩,⟨Z618,(R u120 Z2045 120),Z3579,Z618⟩,⟨Z901,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3968,Z901⟩,⟨(R Z1365 u28 28),Z2806,Z4067,(R Z1365 u28 28)⟩⟩,⟨⟨(R u65 Z434 65),Z1754,(R u64 Z3162 64),(R u65 Z434 65)⟩,⟨Z697,(R (R Z2164 u108 108) u110 110),Z3786,Z697⟩,⟨Z988,Z2616,Z3995,Z988⟩,⟨(R u92 Z1435 92),(R (R u120 Z2906 120) u128 128),Z4092,(R u92 Z1435 92)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1536,(R u57 Z2950 57),Z4130⟩,⟨Z500,Z1848,Z3321,Z500⟩,⟨Z785,(R u44 Z2230 44),Z3921,Z785⟩,⟨(R u85 Z1156 85),Z2682,(R Z4023 u20 20),(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u127 Z1589 127),(R u57 Z3002 57),(R u1 Z103 1)⟩,⟨Z545,(R u101 (R Z1904 u69 69) 101),Z3521,Z545⟩,⟨Z824,Z2345,Z3938,Z824⟩,⟨Z1229,Z2753,Z4042,Z1229⟩⟩,⟨⟨Z189,(R u101 (R u65 Z1698 65) 101),(R u64 (R u44 Z3069 44) 64),Z189⟩,⟨Z647,(R u120 Z2054 120),Z3663,Z647⟩,⟨Z924,(R u121 Z2516 121),(R Z3981 u20 20),Z924⟩,⟨(R u92 Z1373 92),(R u120 Z2839 120),Z4074,(R u92 Z1373 92)⟩⟩,⟨⟨Z455,Z1761,(R (R Z3208 u110 110) u128 128),Z455⟩,⟨(R Z719 u110 110),(R Z2168 u110 110),Z3830,(R Z719 u110 110)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2626,Z3999,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u92 Z1439 92),(R u57 Z2917 57),Z4100,(R u92 Z1439 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1542,(R u57 Z2956 57),Z4136⟩,⟨Z505,(R Z1868 u108 108),Z3328,Z505⟩,⟨Z793,(R u44 Z2234 44),Z3925,Z793⟩,⟨(R u85 Z1170 85),Z2687,(R Z4027 u20 20),(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u127 Z1599 127),(R u57 Z3015 57),(R u65 Z129 65)⟩,⟨Z556,(R u101 Z1937 101),Z3564,Z556⟩,⟨(R u21 (R u1 Z842 1) 21),Z2400,Z3947,(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1310 u28 28),(R u120 Z2792 120),Z4053,(R Z1310 u28 28)⟩⟩,⟨⟨Z291,Z1724,(R u57 Z3112 57),Z291⟩,⟨Z654,(R u121 Z2096 121),Z3713,Z654⟩,⟨Z934,Z2563,Z3985,Z934⟩,⟨(R u92 Z1426 92),(R u127 Z2849 127),Z4080,(R u92 Z1426 92)⟩⟩,⟨⟨Z471,Z1773,(R (R u127 Z3259 127) u128 128),Z471⟩,⟨Z736,(R (R Z2217 u108 108) u111 111),Z3868,Z736⟩,⟨(R u85 Z1064 85),Z2642,Z4006,(R u85 Z1064 85)⟩,⟨Z1470,(R u121 Z2931 121),Z4109,Z1470⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1547,(R u121 Z2976 121),Z4148⟩,⟨Z518,(R u101 Z1889 101),Z3341,Z518⟩,⟨Z807,(R u44 Z2238 44),Z3929,Z807⟩,⟨Z1196,(R u120 Z2691 120),(R Z4032 u20 20),Z1196⟩⟩,⟨⟨Z175,(R u92 Z1638 92),(R u121 Z3029 121),Z175⟩,⟨(R Z586 u28 28),(R Z2009 u111 111),Z3572,(R Z586 u28 28)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u64 (R u44 Z2454 44) 64),Z3961,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1341,Z2796,Z4058,Z1341⟩⟩,⟨⟨Z309,Z1750,(R u127 (R u121 Z3143 121) 127),Z309⟩,⟨(R Z668 u69 69),(R u121 Z2109 121),Z3776,(R Z668 u69 69)⟩,⟨Z968,Z2589,Z3991,Z968⟩,⟨(R u92 Z1430 92),(R u120 Z2891 120),Z4084,(R u92 Z1430 92)⟩⟩,⟨⟨Z478,Z1799,(R u127 (R Z3263 u111 111) 127),Z478⟩,⟨Z752,(R (R Z2221 u108 108) u111 111),Z3895,Z752⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2649,Z4013,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u85 Z1493 85),(R u121 Z2937 121),Z4115,(R u85 Z1493 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1519,Z2946,Z4125⟩,⟨Z495,Z1815,(R u64 (R (R Z3285 u56 56) u63 63) 64),Z495⟩,⟨Z779,(R u44 Z2227 44),Z3918,Z779⟩,⟨(R u85 Z1109 85),(R u120 Z2678 120),(R Z4020 u20 20),(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u127 Z1583 127),(R u121 Z2981 121),Z4165⟩,⟨Z539,(R u101 Z1895 101),Z3465,Z539⟩,⟨Z819,(R u101 Z2320 101),Z3934,Z819⟩,⟨(R u120 Z1223 120),(R u101 (R u85 Z2742 85) 101),Z4039,(R u120 Z1223 120)⟩⟩,⟨⟨Z183,(R u37 (R u1 Z1677 1) 37),(R u121 Z3040 121),Z183⟩,⟨Z619,Z2048,Z3591,Z619⟩,⟨Z903,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3970,Z903⟩,⟨(R Z1366 u28 28),(R (R Z2830 u56 56) u63 63),Z4068,(R Z1366 u28 28)⟩⟩,⟨⟨(R u65 Z437 65),Z1755,(R (R Z3205 u110 110) u128 128),(R u65 Z437 65)⟩,⟨Z700,(R (R Z2165 u108 108) u110 110),Z3789,Z700⟩,⟨(R u92 Z1020 92),Z2618,Z3996,(R u92 Z1020 92)⟩,⟨(R u92 Z1436 92),(R (R u120 Z2907 120) u128 128),Z4097,(R u92 Z1436 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1539,(R u57 Z2952 57),Z4131⟩,⟨Z501,Z1851,Z3322,Z501⟩,⟨Z787,(R u44 Z2231 44),(R Z3922 u20 20),Z787⟩,⟨(R u85 Z1157 85),(R u120 Z2684 120),(R Z4024 u20 20),(R u85 Z1157 85)⟩⟩,⟨⟨Z113,(R u127 Z1592 127),(R u57 Z3003 57),Z113⟩,⟨Z547,Z1931,Z3524,Z547⟩,⟨Z827,Z2348,Z3941,Z827⟩,⟨(R u57 Z1239 57),Z2770,Z4047,(R u57 Z1239 57)⟩⟩,⟨⟨Z258,(R u101 (R u65 Z1703 65) 101),(R u92 Z3093 92),Z258⟩,⟨Z648,(R u120 Z2057 120),Z3668,Z648⟩,⟨Z925,Z2537,(R Z3982 u20 20),Z925⟩,⟨(R u92 Z1375 92),(R u127 (R u120 Z2840 120) 127),Z4076,(R u92 Z1375 92)⟩⟩,⟨⟨Z459,Z1762,(R Z3209 u110 110),Z459⟩,⟨(R Z720 u110 110),(R (R Z2169 u108 108) u110 110),Z3833,(R Z720 u110 110)⟩,⟨(R u85 Z1060 85),Z2630,Z4000,(R u85 Z1060 85)⟩,⟨(R u92 Z1440 92),(R u57 Z2922 57),Z4103,(R u92 Z1440 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1544,(R u121 Z2973 121),Z4138⟩,⟨Z506,(R Z1869 u108 108),Z3331,Z506⟩,⟨Z797,(R u44 Z2235 44),Z3926,Z797⟩,⟨Z1180,Z2688,(R Z4028 u20 20),Z1180⟩⟩,⟨⟨(R u65 Z130 65),Z1600,(R u127 (R u121 Z3026 121) 127),(R u65 Z130 65)⟩,⟨Z559,(R u101 Z1985 101),Z3568,Z559⟩,⟨(R u21 (R u1 Z847 1) 21),Z2435,Z3950,(R u21 (R u1 Z847 1) 21)⟩,⟨(R Z1311 u28 28),(R u120 Z2793 120),Z4054,(R Z1311 u28 28)⟩⟩,⟨⟨(R Z298 u69 69),Z1726,(R u127 (R u121 Z3132 121) 127),(R Z298 u69 69)⟩,⟨Z660,(R u121 Z2100 121),Z3722,Z660⟩,⟨Z936,Z2565,Z3987,Z936⟩,⟨(R u92 Z1427 92),(R u127 Z2850 127),Z4081,(R u92 Z1427 92)⟩⟩,⟨⟨Z472,Z1774,(R (R u127 (R Z3260 u111 111) 127) u128 128),Z472⟩,⟨Z747,(R (R Z2218 u108 108) u111 111),Z3875,Z747⟩,⟨(R u85 Z1065 85),Z2643,Z4008,(R u85 Z1065 85)⟩,⟨(R u85 Z1475 85),(R u121 Z2932 121),Z4111,(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1553,(R u121 Z2977 121),Z4151⟩,⟨Z520,(R u101 Z1890 101),Z3345,Z520⟩,⟨Z810,(R u44 Z2239 44),Z3930,Z810⟩,⟨(R (R Z1205 u20 20) u56 56),(R u120 Z2692 120),Z4035,(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨Z176,(R u92 Z1644 92),(R u127 (R u121 Z3036 121) 127),Z176⟩,⟨(R u92 Z597 92),Z2024,Z3574,(R u92 Z597 92)⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),Z3962,(R u85 (R u65 Z873 65) 85)⟩,⟨(R Z1362 u28 28),Z2797,Z4062,(R Z1362 u28 28)⟩⟩,⟨⟨Z333,Z1751,(R u127 (R u121 Z3144 121) 127),Z333⟩,⟨(R Z669 u69 69),Z2117,Z3780,(R Z669 u69 69)⟩,⟨Z969,Z2591,Z3992,Z969⟩,⟨(R u92 Z1431 92),(R u120 Z2895 120),Z4085,(R u92 Z1431 92)⟩⟩,⟨⟨Z479,Z1800,(R u64 Z3276 64),Z479⟩,⟨Z753,(R Z2222 u111 111),Z3897,Z753⟩,⟨(R u21 Z1077 21),Z2650,Z4014,(R u21 Z1077 21)⟩,⟨Z1500,(R u121 Z2939 121),Z4119,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1530,(R u57 Z2948 57),Z4126⟩,⟨Z496,Z1817,Z3317,Z496⟩,⟨Z780,(R u44 Z2228 44),Z3919,Z780⟩,⟨(R u85 Z1111 85),(R u120 Z2679 120),(R Z4021 u20 20),(R u85 Z1111 85)⟩⟩,⟨⟨Z88,(R u127 Z1586 127),(R u121 Z2982 121),Z88⟩,⟨Z542,(R u101 Z1896 101),Z3488,Z542⟩,⟨Z821,(R u101 Z2322 101),Z3935,Z821⟩,⟨(R u120 Z1226 120),(R u101 (R u85 Z2745 85) 101),Z4040,(R u120 Z1226 120)⟩⟩,⟨⟨Z184,(R u37 (R u1 Z1678 1) 37),(R u121 Z3041 121),Z184⟩,⟨Z621,(R u120 Z2049 120),Z3614,Z621⟩,⟨(R Z906 u20 20),(R (R (R Z2487 u108 108) u110 110) u128 128),Z3972,(R Z906 u20 20)⟩,⟨(R u92 Z1368 92),(R u127 (R u120 Z2837 120) 127),Z4069,(R u92 Z1368 92)⟩⟩,⟨⟨(R u65 Z443 65),Z1758,(R Z3206 u128 128),(R u65 Z443 65)⟩,⟨Z709,(R (R Z2166 u108 108) u110 110),Z3792,Z709⟩,⟨(R u92 Z1033 92),Z2620,Z3997,(R u92 Z1033 92)⟩,⟨(R u92 Z1437 92),(R (R u120 Z2910 120) u128 128),Z4098,(R u92 Z1437 92)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1540,(R u57 Z2953 57),Z4133⟩,⟨Z503,Z1856,Z3325,Z503⟩,⟨Z789,(R u44 Z2232 44),Z3923,Z789⟩,⟨(R u85 Z1166 85),(R u120 Z2685 120),(R Z4025 u20 20),(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u127 Z1595 127),(R u57 Z3013 57),(R u65 Z118 65)⟩,⟨Z548,(R u101 Z1932 101),Z3546,Z548⟩,⟨Z830,Z2349,(R Z3943 u20 20),Z830⟩,⟨(R u121 Z1280 121),(R u120 Z2790 120),Z4048,(R u121 Z1280 121)⟩⟩,⟨⟨Z261,(R u101 (R u65 Z1704 65) 101),(R (R Z3099 u108 108) u128 128),Z261⟩,⟨Z650,(R u57 Z2067 57),Z3670,Z650⟩,⟨Z929,Z2541,Z3983,Z929⟩,⟨(R u92 Z1422 92),(R u127 (R u120 Z2841 120) 127),Z4077,(R u92 Z1422 92)⟩⟩,⟨⟨Z465,Z1763,(R (R Z3210 u110 110) u128 128),Z465⟩,⟨(R Z723 u110 110),Z2170,Z3835,(R Z723 u110 110)⟩,⟨(R u85 Z1061 85),Z2639,Z4001,(R u85 Z1061 85)⟩,⟨(R u92 Z1441 92),(R u57 Z2929 57),Z4104,(R u92 Z1441 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1545,(R u121 Z2974 121),Z4139⟩,⟨Z512,(R Z1870 u108 108),Z3337,Z512⟩,⟨Z804,(R u44 Z2236 44),Z3927,Z804⟩,⟨Z1182,Z2689,(R Z4029 u20 20),Z1182⟩⟩,⟨⟨Z148,Z1606,(R u121 Z3027 121),Z148⟩,⟨Z564,(R u101 Z1987 101),Z3569,Z564⟩,⟨(R u21 (R u1 Z849 1) 21),(R u64 (R u44 Z2441 44) 64),Z3952,(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1312 u28 28),(R u120 Z2794 120),Z4055,(R Z1312 u28 28)⟩⟩,⟨⟨Z305,Z1732,(R u121 Z3137 121),Z305⟩,⟨(R Z665 u69 69),(R u121 Z2102 121),Z3756,(R Z665 u69 69)⟩,⟨Z954,Z2579,Z3988,Z954⟩,⟨(R u92 Z1428 92),(R u120 Z2888 120),Z4082,(R u92 Z1428 92)⟩⟩,⟨⟨Z475,Z1796,(R (R u127 (R Z3261 u111 111) 127) u128 128),Z475⟩,⟨Z749,(R (R Z2219 u108 108) u111 111),Z3881,Z749⟩,⟨(R u85 Z1066 85),Z2645,Z4011,(R u85 Z1066 85)⟩,⟨(R u85 Z1481 85),(R u121 Z2933 121),Z4112,(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1558,(R u121 Z2978 121),Z4156⟩,⟨Z522,(R u101 Z1891 101),Z3351,Z522⟩,⟨Z813,(R u44 Z2241 44),Z3931,Z813⟩,⟨(R u120 Z1215 120),Z2693,Z4036,(R u120 Z1215 120)⟩⟩,⟨⟨Z177,(R Z1656 u128 128),(R u127 (R u121 Z3037 121) 127),Z177⟩,⟨(R u92 Z603 92),Z2042,Z3577,(R u92 Z603 92)⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R Z2483 u108 108) u110 110) u111 111),(R Z3963 u20 20),(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1363 u28 28),Z2799,Z4065,(R Z1363 u28 28)⟩⟩,⟨⟨Z396,Z1752,Z3158,Z396⟩,⟨(R Z670 u69 69),(R u44 Z2132 44),Z3783,(R Z670 u69 69)⟩,⟨Z980,Z2594,Z3993,Z980⟩,⟨(R u92 Z1432 92),(R u120 Z2897 120),Z4086,(R u92 Z1432 92)⟩⟩,⟨⟨Z486,Z1808,(R u64 Z3277 64),Z486⟩,⟨Z762,(R u44 Z2224 44),(R Z3900 u20 20),Z762⟩,⟨(R u21 Z1079 21),Z2655,(R Z4017 u20 20),(R u21 Z1079 21)⟩,⟨Z1511,(R u121 Z2940 121),Z4121,Z1511⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1533,(R u57 Z2949 57),Z4128⟩,⟨Z498,Z1818,Z3318,Z498⟩,⟨Z783,(R u44 Z2229 44),Z3920,Z783⟩,⟨(R u21 Z1142 21),(R u120 Z2680 120),(R Z4022 u20 20),(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u127 Z1588 127),(R u57 Z3001 57),(R u1 Z102 1)⟩,⟨Z543,(R u101 Z1898 101),Z3519,Z543⟩,⟨Z822,(R (R Z2325 u110 110) u111 111),Z3937,Z822⟩,⟨(R u120 Z1227 120),(R u101 (R u85 Z2746 85) 101),Z4041,(R u120 Z1227 120)⟩⟩,⟨⟨Z187,(R u101 (R u65 Z1692 65) 101),Z3052,Z187⟩,⟨Z622,(R u120 Z2051 120),Z3615,Z622⟩,⟨Z922,(R u57 Z2490 57),Z3978,Z922⟩,⟨(R u92 Z1372 92),(R u120 Z2838 120),Z4070,(R u92 Z1372 92)⟩⟩,⟨⟨(R u65 Z450 65),Z1760,(R (R Z3207 u110 110) u128 128),(R u65 Z450 65)⟩,⟨Z718,(R Z2167 u108 108),Z3820,Z718⟩,⟨Z1038,Z2623,Z3998,Z1038⟩,⟨(R u92 Z1438 92),(R (R u120 Z2911 120) u128 128),Z4099,(R u92 Z1438 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1541,(R u57 Z2955 57),Z4134⟩,⟨Z504,(R Z1865 u108 108),Z3327,Z504⟩,⟨Z790,(R u44 Z2233 44),Z3924,Z790⟩,⟨(R u85 Z1169 85),(R u120 Z2686 120),(R Z4026 u20 20),(R u85 Z1169 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u127 Z1597 127),(R u57 Z3014 57),(R u65 Z128 65)⟩,⟨Z551,(R u101 Z1934 101),Z3563,Z551⟩,⟨(R u21 (R u1 Z836 1) 21),Z2395,Z3944,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1288,(R u120 Z2791 120),Z4051,Z1288⟩⟩,⟨⟨Z262,Z1712,Z3105,Z262⟩,⟨Z651,(R u121 Z2093 121),Z3672,Z651⟩,⟨Z930,Z2562,Z3984,Z930⟩,⟨(R u92 Z1425 92),(R u120 Z2842 120),Z4079,(R u92 Z1425 92)⟩⟩,⟨⟨Z469,Z1765,(R (R u127 (R Z3258 u111 111) 127) u128 128),Z469⟩,⟨Z724,Z2196,Z3854,Z724⟩,⟨(R u85 Z1062 85),Z2641,Z4003,(R u85 Z1062 85)⟩,⟨(R u92 Z1444 92),(R u121 Z2930 121),Z4105,(R u92 Z1444 92)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1546,(R u121 Z2975 121),Z4145⟩,⟨Z515,(R u37 (R Z1888 u5 5) 37),Z3339,Z515⟩,⟨Z806,(R u44 Z2237 44),Z3928,Z806⟩,⟨Z1190,(R u120 Z2690 120),(R Z4031 u20 20),Z1190⟩⟩,⟨⟨(R Z164 u20 20),(R Z1627 u28 28),(R u121 Z3028 121),(R Z164 u20 20)⟩,⟨Z565,(R u101 Z1996 101),Z3570,Z565⟩,⟨(R u85 (R u65 Z862 65) 85),(R u64 (R u44 Z2447 44) 64),Z3958,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u92 Z1326 92),(R u120 Z2795 120),Z4056,(R u92 Z1326 92)⟩⟩,⟨⟨Z308,Z1749,(R u121 Z3138 121),Z308⟩,⟨(R Z666 u69 69),(R u121 Z2106 121),Z3763,(R Z666 u69 69)⟩,⟨Z956,Z2588,Z3990,Z956⟩,⟨(R u92 Z1429 92),(R u120 Z2889 120),Z4083,(R u92 Z1429 92)⟩⟩,⟨⟨Z476,Z1798,(R (R u127 (R Z3262 u111 111) 127) u128 128),Z476⟩,⟨Z751,(R Z2220 u108 108),Z3887,Z751⟩,⟨(R u85 Z1069 85),Z2647,Z4012,(R u85 Z1069 85)⟩,⟨(R u85 Z1487 85),(R u121 Z2935 121),Z4114,(R u85 Z1487 85)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1559,(R u121 Z2979 121),Z4157⟩,⟨Z524,(R u101 Z1892 101),Z3437,Z524⟩,⟨Z816,(R u44 Z2242 44),Z3932,Z816⟩,⟨(R u120 Z1217 120),(R u37 (R u21 Z2716 21) 37),Z4037,(R u120 Z1217 120)⟩⟩,⟨⟨Z181,Z1659,(R u127 (R u121 Z3038 121) 127),Z181⟩,⟨(R Z613 u108 108),(R u120 Z2043 120),Z3578,(R Z613 u108 108)⟩,⟨Z883,(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),Z3967,Z883⟩,⟨(R Z1364 u28 28),Z2804,Z4066,(R Z1364 u28 28)⟩⟩,⟨⟨Z402,Z1753,(R u64 Z3160 64),Z402⟩,⟨Z694,Z2142,Z3784,Z694⟩,⟨Z983,Z2615,Z3994,Z983⟩,⟨(R u92 Z1434 92),(R u120 Z2901 120),Z4087,(R u92 Z1434 92)⟩⟩,⟨⟨Z489,Z1813,(R u64 Z3280 64),Z489⟩,⟨(R Z773 u111 111),(R u44 Z2225 44),Z3909,(R Z773 u111 111)⟩,⟨(R u85 Z1104 85),Z2661,(R Z4018 u20 20),(R u85 Z1104 85)⟩,⟨Z1512,(R u121 Z2942 121),Z4122,Z1512⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
